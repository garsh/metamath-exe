package mm

import (
	"slices"
	"sort"
)

func hashMath(m []TokenId) uint64 {
	var h uint64 = 14695981039346656037
	for _, tok := range m {
		h ^= uint64(uint32(tok))
		h *= 1099511628211
	}
	return h
}

type pfMemoEntry struct {
	key   MathString
	proof ProofString
	found bool
}

type pipIndex struct {
	targetSteps     map[uint64][]int
	stepHasDummy    []bool
	stepSublen      []int
	stepUniqueId    []int32
	uniqueTarget    []MathString
	uniqueFirstCon     []TokenId
	uniqueSecondCon    []TokenId
	uniqueLastCon      []TokenId
	uniqueConstMask    []uint64
	uniqueDepthMask    []uint64
	uniqueTokDepthPool []uint16
	uniqueTokDepthOff  []uint32
	bracketMatchOn     bool
	stepsByFirstCon    [][]int
	stepsByVarFirst []int
	// Inverted constant index over non-dummy steps (ascending step order).
	stepsByCon     [][]int32
	maxSublenByCon []int32
	dummySteps     []int32
	prevSameTarget []int
	// Touched bucket tracking for O(touched) reuse across rebuilds.
	usedFirstCons []TokenId
	usedCons      []TokenId
}

const (
	matchLimit          = 100
	proveFloatMaxDepth  = 40
	maxGrowthFactor     = 2
)

func hasDummyVarToken(m []TokenId, numMathTokens TokenId) bool {
	for _, tok := range m {
		if tok > numMathTokens {
			return true
		}
	}
	return false
}

func replaceAllToken(str MathString, targetTok TokenId, replacement []TokenId) (out MathString, numSubs int, changed bool) {
	hits := 0
	for _, tok := range str {
		if tok == targetTok {
			hits++
		}
	}
	if hits == 0 {
		return str, 0, false
	}
	extra := 0
	if len(replacement) > 1 {
		extra = hits * (len(replacement) - 1)
	}
	out = make(MathString, 0, len(str)+extra)
	for _, tok := range str {
		if tok == targetTok {
			out = append(out, replacement...)
		} else {
			out = append(out, tok)
		}
	}
	return out, hits, true
}

func cloneMathSlice(src []MathString) []MathString {
	if src == nil {
		return nil
	}
	dst := make([]MathString, len(src))
	for i, s := range src {
		dst[i] = slices.Clone(s)
	}
	return dst
}

// ProofInProgress holds a proof in progress for the Proof Assistant.
type ProofInProgress struct {
	Proof  ProofString
	Target []MathString
	Source []MathString
	User   []MathString
}

func (p *ProofInProgress) Clear() {
	p.Proof = nil
	p.Target = nil
	p.Source = nil
	p.User = nil
}

func (p *ProofInProgress) Clone() ProofInProgress {
	// Inner []TokenId elements are replaced wholesale (never mutated in place),
	// so shallow-cloning the outer slice headers is exact and cuts RSS sharply.
	return ProofInProgress{
		Proof:  slices.Clone(p.Proof),
		Target: slices.Clone(p.Target),
		Source: slices.Clone(p.Source),
		User:   slices.Clone(p.User),
	}
}

// UndoEntry stores a snapshot on the PA undo/redo stack.
type UndoEntry struct {
	Pip          ProofInProgress
	Info         string
	PipDummyVars TokenId
}

// UndoAction matches mm::UndoAction in cpp/src/proof_asst.hpp.
type UndoAction int

const (
	UndoInit UndoAction = iota
	UndoPush
	UndoDo
	UndoRedo
	UndoNewSize
	UndoGetSize
	UndoGetStatus
)

type constRunSkeleton struct {
	runs         []ConstRun
	trailingVars uint32
	totalVars    uint32
	totalConsts  uint32
}

func buildConstRuns(db *Database, pat []TokenId, out *constRunSkeleton) {
	out.runs = out.runs[:0]
	out.trailingVars = 0
	out.totalVars = 0
	out.totalConsts = 0

	numDecl := int(db.NumMathTokens)
	useIsVar := len(db.TokenIsVar) >= numDecl
	isVar := db.TokenIsVar
	mathToks := db.MathTokens
	isCon := func(tok TokenId) bool {
		if tok < 0 || int(tok) >= numDecl {
			return false
		}
		if useIsVar {
			return isVar[tok] == 0
		}
		return mathToks[tok].TokenType == TokCon
	}

	var varRun uint32
	n := len(pat)
	for i := 0; i < n; {
		if !isCon(pat[i]) {
			varRun++
			out.totalVars++
			i++
		} else {
			start := i
			for i < n && isCon(pat[i]) {
				i++
			}
			l := uint32(i - start)
			out.runs = append(out.runs, ConstRun{Offset: uint32(start), Length: l, VarsBefore: varRun, Depth: DepthUnknown})
			out.totalConsts += l
			varRun = 0
		}
	}
	out.trailingVars = varRun
}

func matchConstRunsRaw(pat []TokenId, runs []ConstRun, trailingVars, totalVars, totalConsts uint32, target []TokenId, targetDepths []uint16, minSubstLen int) bool {
	n := len(target)
	tc := int(totalConsts)
	if tc > n {
		return false
	}
	minGap := 0
	if minSubstLen > 0 {
		minGap = minSubstLen
	}
	if minGap > 0 && totalVars > 0 {
		if int(totalVars) > (n-tc)/minGap {
			return false
		}
	}
	numRuns := len(runs)
	if numRuns == 0 {
		return true
	}
	hasDepths := len(targetDepths) > 0

	eqRun := func(tPos int, r ConstRun) bool {
		if hasDepths && r.Depth != DepthUnknown && targetDepths[tPos] != r.Depth {
			return false
		}
		off := int(r.Offset)
		l := int(r.Length)
		for k := 0; k < l; k++ {
			if target[tPos+k] != pat[off+k] {
				return false
			}
		}
		return true
	}
	findRun := func(pos, limit int, r ConstRun) int {
		rLen := int(r.Length)
		if pos+rLen > limit {
			return -1
		}
		maxStart := limit - rLen
		off := int(r.Offset)
		b0 := pat[off]
		checkD := hasDepths && r.Depth != DepthUnknown
		rd := r.Depth
		if rLen == 1 {
			for p := pos; p <= maxStart; p++ {
				if target[p] == b0 && (!checkD || targetDepths[p] == rd) {
					return p
				}
			}
			return -1
		}
		if rLen == 2 {
			b1 := pat[off+1]
			for p := pos; p <= maxStart; p++ {
				if target[p] == b0 && target[p+1] == b1 && (!checkD || targetDepths[p] == rd) {
					return p
				}
			}
			return -1
		}
		for p := pos; p <= maxStart; p++ {
			if target[p] != b0 {
				continue
			}
			if checkD && targetDepths[p] != rd {
				continue
			}
			ok := true
			for k := 1; k < rLen; k++ {
				if target[p+k] != pat[off+k] {
					ok = false
					break
				}
			}
			if ok {
				return p
			}
		}
		return -1
	}

	if numRuns == 1 {
		r0 := runs[0]
		if r0.VarsBefore == 0 && trailingVars == 0 {
			return n == int(r0.Length) && eqRun(0, r0)
		}
		if r0.VarsBefore == 0 {
			return eqRun(0, r0)
		}
		if trailingVars == 0 {
			return eqRun(n-int(r0.Length), r0)
		}
		pos := int(r0.VarsBefore) * minGap
		limit := n - int(trailingVars)*minGap
		return findRun(pos, limit, r0) >= 0
	}

	pos := 0
	firstIdx := 0
	first := runs[0]
	if first.VarsBefore == 0 {
		if !eqRun(0, first) {
			return false
		}
		pos = int(first.Length)
		firstIdx = 1
	} else {
		pos = int(first.VarsBefore) * minGap
	}

	limit := n
	endIdx := numRuns
	last := runs[numRuns-1]
	if trailingVars == 0 {
		if !eqRun(n-int(last.Length), last) {
			return false
		}
		limit = n - int(last.Length) - int(last.VarsBefore)*minGap
		endIdx = numRuns - 1
	} else {
		limit = n - int(trailingVars)*minGap
	}

	for ri := firstIdx; ri < endIdx; ri++ {
		r := runs[ri]
		if ri > 0 {
			pos += int(r.VarsBefore) * minGap
		}
		hit := findRun(pos, limit, r)
		if hit < 0 {
			return false
		}
		pos = hit + int(r.Length)
	}
	return true
}

func matchConstRuns(pat []TokenId, skel *constRunSkeleton, target []TokenId, minSubstLen int) bool {
	return matchConstRunsRaw(pat, skel.runs, skel.trailingVars, skel.totalVars, skel.totalConsts, target, nil, minSubstLen)
}

// ProofAssistant implements the Metamath Proof Assistant (mirroring cpp/src/proof_asst.cpp).
type uidState uint8

const (
	uidNoMatch uidState = iota
	uidSol0Exhausted
	uidSol0HasMore
	uidSol0Timeout
	uidSol0ImpExhausted
	uidSol0ImpHasMore
)

type sol0Hyp struct {
	subst           MathString
	constMask       uint64
	prefLen         int
	sufLen          int
	groundBucket    []int
	minStep         int
	maxStep         int
	ngBucket        []int32
	matchProvReqIdx int
	dummyVarFlag    bool
	hasNgBucket     bool
}

type sol0Entry struct {
	hyps       []sol0Hyp
	impossible bool
}

type ProofAssistant struct {
	db       *Database
	parser   *Parser
	verifier *Verifier
	unifier  *Unifier
	io       *ConsoleIO

	Pip              ProofInProgress
	UndoStack        []UndoEntry
	UndoPos          int
	MaxUndoStackSize int
	ProofChangedFlag bool
	PipDummyVars     TokenId
	UserMaxProveFloat int

	InDiffMathboxesFn func(cand, target StmtId) bool
	GetMathboxUserFn  func(stmt StmtId) string

	undoOverflowed     bool
	undoAborted        bool
	pfDepth            int
	pfTrials           int
	pfMaxDepthExceeded bool
	pfSawMathbox       bool
	qmfMark            []uint32
	qmfGen             uint32
	newVarMark         []uint32
	newVarGen          uint32
	// schemeBuf is reused by CheckStmtMatch for dummy-variable remaps.
	schemeBuf MathString

	// Pip.Target lookup index and syntax-only ProveFloating memoization.
	pipIdx         *pipIndex
	pipIdxPool     *pipIndex
	pipIdxShared   bool
	pipIndexValid  bool
	pipStack       []int
	pipUniqueMap   map[uint64][]int32
	pipLastUidStep []int
	pipConSeen     []uint32
	pipConGen      uint32
	pipDepthBuf    []uint16
	stmtMatchStamp  []uint32
	stmtMatchVal    []uidState
	stmtMatchSolIdx []int32
	sol0Pool        []sol0Entry
	sol0PoolLen     int
	minConstRuns    constRunSkeleton
	stmtMatchGen    uint32
	pfMemoEnabled  bool
	pfMemoStmt     StmtId
	pfMemo         map[uint64][]pfMemoEntry
	pfOptHypsStmt  StmtId
	pfOptHyps      []StmtId

	// Per-ProofAssistant dummy variable map (avoids mutating db.MathTokens[v].Tmp).
	varDummyMap []TokenId

	// Reusable scratch slices for non-recursive ReplaceStatement calls.
	rsScheme     MathString
	rsHypList    []MathString
	rsHypSortMap []int
	rsHypProofs  []ProofString
	rsHypState   []UnifyState
	rsHypReEntry []byte
	rsHypStep     []int
	rsHypSubst    []MathString
	rsHypSubstTmp MathString
	rsHasFloat    []bool
	rsTryLater   []bool
	rsState      UnifyState
	checkState   UnifyState
	pfStates     []UnifyState
	pfFrames     []pfFrame

	// Worker-only isolation flags for parallel ScreenCandidate / MINIMIZE_ALL.
	isMinimizeWorker    bool
	forbidDummyAlloc    bool
	workerNeedsFallback bool
	proveStmtOverride   StmtId
	lastTryReachedF     bool
	lastTryHitTimeout   bool
}

func (pa *ProofAssistant) SetForbidDummyAlloc(v bool) {
	pa.forbidDummyAlloc = v
}

func (pa *ProofAssistant) SetProveStmtOverride(s StmtId) {
	pa.proveStmtOverride = s
}

func (pa *ProofAssistant) ActiveProveStmt() StmtId {
	if pa.proveStmtOverride != 0 {
		return pa.proveStmtOverride
	}
	return pa.db.ProveStatement
}

func (pa *ProofAssistant) TakeWorkerNeedsFallback() bool {
	r := pa.workerNeedsFallback
	pa.workerNeedsFallback = false
	return r
}

type pfFrame struct {
	scheme       MathString
	hypList      []MathString
	hypOrdMap    []int
	hypProofList []ProofString
	subst        MathString
}

// NewMinimizeWorker builds a worker ProofAssistant sharing read-only Database, Pip, and pipIdx
// with parent, using isolated scratch buffers and quiet ConsoleIO for race-free speculative screening.
func NewMinimizeWorker(parent *ProofAssistant) *ProofAssistant {
	parent.pipIdxShared = true
	wio := NewConsoleIO()
	wio.OutputToString = true
	w := &ProofAssistant{
		db:                parent.db,
		unifier:           NewWorkerUnifier(parent.unifier, wio),
		io:                wio,
		InDiffMathboxesFn: parent.InDiffMathboxesFn,
		GetMathboxUserFn:  parent.GetMathboxUserFn,
		Pip:               parent.Pip,
		pipIdx:            parent.pipIdx,
		pipIndexValid:     parent.pipIndexValid,
		PipDummyVars:      parent.PipDummyVars,
		UserMaxProveFloat: parent.UserMaxProveFloat,
		qmfGen:            1,
		newVarGen:         1,
		pfMemoEnabled:     parent.pfMemoEnabled,
		pfMemoStmt:        parent.pfMemoStmt,
		isMinimizeWorker:  true,
	}
	return w
}

// SyncMinimizeWorker refreshes the worker's read-only view of parent's proof snapshot and caches.
func (w *ProofAssistant) SyncMinimizeWorker(parent *ProofAssistant) {
	parent.pipIdxShared = true
	w.Pip = parent.Pip
	w.pipIdx = parent.pipIdx
	w.pipIndexValid = parent.pipIndexValid
	w.PipDummyVars = parent.PipDummyVars
	w.pfMemoEnabled = parent.pfMemoEnabled
	w.pfMemoStmt = parent.pfMemoStmt
	if len(w.pfMemo) > 0 {
		clear(w.pfMemo)
	}
	w.clearSol0PoolRefs()
	w.unifier.MinSubstLen = parent.unifier.MinSubstLen
	w.unifier.UserMaxUnifTrials = parent.unifier.UserMaxUnifTrials
	w.unifier.HentyFilter = parent.unifier.HentyFilter
	w.unifier.constCacheInit = parent.unifier.constCacheInit
	w.unifier.firstConst = parent.unifier.firstConst
	w.unifier.lastConst = parent.unifier.lastConst
	w.unifier.oneConst = parent.unifier.oneConst
	w.unifier.bracketMatchInit = parent.unifier.bracketMatchInit
	w.unifier.bracketMatchOn = parent.unifier.bracketMatchOn
	w.unifier.bracketClass = parent.unifier.bracketClass
	w.workerNeedsFallback = false
	w.io.PrintString.Reset()
}

func NewProofAssistant(db *Database, parser *Parser, verifier *Verifier, unifier *Unifier, ioCtx *ConsoleIO) *ProofAssistant {
	return &ProofAssistant{
		db:                db,
		parser:            parser,
		verifier:          verifier,
		unifier:           unifier,
		io:                ioCtx,
		UndoPos:           -1,
		MaxUndoStackSize:  20,
		UserMaxProveFloat: 50000,
		qmfGen:            1,
		newVarGen:         1,
	}
}

func (pa *ProofAssistant) ResetAll() {
	pa.Pip.Clear()
	pa.UndoStack = nil
	pa.UndoPos = -1
	pa.undoOverflowed = false
	pa.undoAborted = false
	pa.ProofChangedFlag = false
	pa.PipDummyVars = 0
	pa.pfDepth = 0
	pa.pfTrials = 0
	pa.pfMaxDepthExceeded = false
	pa.qmfMark = nil
	pa.qmfGen = 1
	pa.newVarMark = nil
	pa.newVarGen = 1
	pa.schemeBuf = nil
	pa.pfMemoEnabled = false
	pa.pfMemoStmt = 0
	pa.varDummyMap = nil
	pa.InvalidatePipIndex()
	pa.pipIdxPool = nil
	pa.pipIdxShared = false
}

func (pa *ProofAssistant) clearSol0PoolRefs() {
	for i := range pa.sol0Pool {
		hyps := pa.sol0Pool[i].hyps
		for j := range hyps {
			hyps[j].groundBucket = nil
			hyps[j].ngBucket = nil
		}
	}
	pa.sol0PoolLen = 0
}

// InvalidatePipIndex drops cached proof-in-progress lookup tables and memoized floating proofs.
func (pa *ProofAssistant) InvalidatePipIndex() {
	pa.pipIndexValid = false
	pa.pipIdx = nil
	pa.clearSol0PoolRefs()
	if len(pa.pfMemo) > 0 {
		clear(pa.pfMemo)
	}
}

// ReleaseLargeScratch drops oversized worker buffers after processing very large proofs.
func (pa *ProofAssistant) ReleaseLargeScratch() {
	if cap(pa.Pip.Source) > 2048 || cap(pa.Pip.Proof) > 2048 {
		pa.Pip = ProofInProgress{}
	}
	if cap(pa.sol0Pool) > 512 {
		pa.sol0Pool = nil
		pa.sol0PoolLen = 0
	}
	if pa.pipIdxPool != nil && cap(pa.pipIdxPool.uniqueTokDepthPool) > 1024*1024 {
		pa.pipIdxPool = nil
	}
}

// SetProveFloatMemo toggles syntax-only ProveFloating memoization for stmt.
func (pa *ProofAssistant) SetProveFloatMemo(enabled bool, stmt StmtId) {
	pa.pfMemoEnabled = enabled
	pa.pfMemoStmt = stmt
	if len(pa.pfMemo) > 0 {
		clear(pa.pfMemo)
	}
}

func (pa *ProofAssistant) ensurePipIndex() {
	if pa.pipIndexValid && pa.pipIdx != nil {
		return
	}
	plen := len(pa.Pip.Proof)
	numMathToks := pa.db.NumMathTokens
	nToks := int(numMathToks)
	mathToks := pa.db.MathTokens
	isCon := func(tok TokenId) bool {
		return tok >= 0 && int(tok) < nToks && mathToks[tok].TokenType == TokCon
	}

	if !pa.isMinimizeWorker {
		pa.unifier.ensureConstAndBracketCaches()
		pa.unifier.ensureBracketClass()
	}
	bmOn := pa.unifier.BracketMatchOn()
	bcRef := pa.unifier.BracketClass()

	var idx *pipIndex
	if pa.pipIdxPool != nil && !pa.pipIdxShared {
		idx = pa.pipIdxPool
		idx.bracketMatchOn = bmOn
		clear(idx.targetSteps)
		if cap(idx.stepHasDummy) < plen {
			idx.stepHasDummy = make([]bool, plen)
		} else {
			idx.stepHasDummy = idx.stepHasDummy[:plen]
			clear(idx.stepHasDummy)
		}
		if cap(idx.stepSublen) < plen {
			idx.stepSublen = make([]int, plen)
		} else {
			idx.stepSublen = idx.stepSublen[:plen]
		}
		if cap(idx.stepUniqueId) < plen {
			idx.stepUniqueId = make([]int32, plen)
		} else {
			idx.stepUniqueId = idx.stepUniqueId[:plen]
		}
		idx.uniqueTarget = idx.uniqueTarget[:0]
		idx.uniqueFirstCon = idx.uniqueFirstCon[:0]
		idx.uniqueSecondCon = idx.uniqueSecondCon[:0]
		idx.uniqueLastCon = idx.uniqueLastCon[:0]
		idx.uniqueConstMask = idx.uniqueConstMask[:0]
		idx.uniqueDepthMask = idx.uniqueDepthMask[:0]
		idx.uniqueTokDepthPool = idx.uniqueTokDepthPool[:0]
		idx.uniqueTokDepthOff = idx.uniqueTokDepthOff[:0]
		if len(idx.stepsByFirstCon) != nToks {
			idx.stepsByFirstCon = make([][]int, nToks)
		} else {
			for _, tok := range idx.usedFirstCons {
				idx.stepsByFirstCon[tok] = idx.stepsByFirstCon[tok][:0]
			}
		}
		idx.usedFirstCons = idx.usedFirstCons[:0]
		idx.stepsByVarFirst = idx.stepsByVarFirst[:0]
		if len(idx.stepsByCon) != nToks {
			idx.stepsByCon = make([][]int32, nToks)
			idx.maxSublenByCon = make([]int32, nToks)
		} else {
			for _, tok := range idx.usedCons {
				idx.stepsByCon[tok] = idx.stepsByCon[tok][:0]
				idx.maxSublenByCon[tok] = 0
			}
		}
		idx.usedCons = idx.usedCons[:0]
		idx.dummySteps = idx.dummySteps[:0]
		if cap(idx.prevSameTarget) < plen {
			idx.prevSameTarget = make([]int, plen)
		} else {
			idx.prevSameTarget = idx.prevSameTarget[:plen]
		}
	} else {
		idx = &pipIndex{
			bracketMatchOn:  bmOn,
			targetSteps:     make(map[uint64][]int, min(plen, 4096)),
			stepHasDummy:    make([]bool, plen),
			stepSublen:      make([]int, plen),
			stepUniqueId:    make([]int32, plen),
			stepsByFirstCon: make([][]int, nToks),
			stepsByCon:      make([][]int32, nToks),
			maxSublenByCon:  make([]int32, nToks),
			prevSameTarget:  make([]int, plen),
		}
		pa.pipIdxPool = idx
		pa.pipIdxShared = false
	}
	idx.uniqueTokDepthOff = append(idx.uniqueTokDepthOff, 0)

	// Single O(N) forward stack pass for stepSublen.
	stack := pa.pipStack[:0]
	for step := 0; step < plen; step++ {
		stmt := pa.Pip.Proof[step]
		sz := 1
		if stmt >= 1 && stmt <= pa.db.NumStatements {
			t := pa.db.Statements[stmt].Type
			if t != StmtE && t != StmtF {
				nh := len(pa.db.ReqHypSpan(stmt))
				if nh > len(stack) {
					nh = len(stack)
				}
				for i := 0; i < nh; i++ {
					sz += stack[len(stack)-1]
					stack = stack[:len(stack)-1]
				}
			}
		}
		stack = append(stack, sz)
		idx.stepSublen[step] = sz
	}
	pa.pipStack = stack

	// Forward pass: targetSteps, unique target IDs, prevSameTarget, dummy flags.
	if pa.pipUniqueMap == nil {
		pa.pipUniqueMap = make(map[uint64][]int32, min(plen, 1024))
	} else {
		clear(pa.pipUniqueMap)
	}
	uniqueMap := pa.pipUniqueMap
	lastStepForUid := pa.pipLastUidStep[:0]
	for step := 0; step < plen; step++ {
		tgt := pa.Pip.Target[step]
		idx.prevSameTarget[step] = -1
		if len(tgt) == 0 {
			idx.stepUniqueId[step] = -1
			continue
		}
		h := hashMath(tgt)
		idx.targetSteps[h] = append(idx.targetSteps[h], step)

		hasDummy := hasDummyVarToken(tgt, numMathToks)
		idx.stepHasDummy[step] = hasDummy

		uid := int32(-1)
		for _, cand := range uniqueMap[h] {
			if slices.Equal(tgt, idx.uniqueTarget[cand]) {
				uid = cand
				break
			}
		}
		if uid < 0 {
			uid = int32(len(idx.uniqueTarget))
			idx.uniqueTarget = append(idx.uniqueTarget, tgt)
			uniqueMap[h] = append(uniqueMap[h], uid)
			lastStepForUid = append(lastStepForUid, -1)

			f, s, l := TokenId(-1), TokenId(-1), TokenId(-1)
			if isCon(tgt[0]) {
				f = tgt[0]
				if len(tgt) > 1 && isCon(tgt[1]) {
					s = tgt[1]
				}
			}
			if isCon(tgt[len(tgt)-1]) {
				l = tgt[len(tgt)-1]
			}
			idx.uniqueFirstCon = append(idx.uniqueFirstCon, f)
			idx.uniqueSecondCon = append(idx.uniqueSecondCon, s)
			idx.uniqueLastCon = append(idx.uniqueLastCon, l)
			idx.uniqueConstMask = append(idx.uniqueConstMask, pa.db.MathConstMask(tgt))
			if bmOn {
				pa.pipDepthBuf = ComputeBracketDepths(tgt, bcRef, true, pa.pipDepthBuf)
				var dMask uint64
				isVar := pa.db.TokenIsVar
				isVarLen := len(isVar)
				for ti, tok := range tgt {
					if tok < 0 || int(tok) >= nToks {
						continue
					}
					if int(tok) < isVarLen {
						if isVar[tok] != 0 {
							continue
						}
					} else if mathToks[tok].TokenType == TokVar {
						continue
					}
					if d := pa.pipDepthBuf[ti]; d != DepthUnknown {
						dMask |= HashConDepthBit(tok, d)
					}
				}
				idx.uniqueDepthMask = append(idx.uniqueDepthMask, dMask)
				idx.uniqueTokDepthPool = append(idx.uniqueTokDepthPool, pa.pipDepthBuf...)
				idx.uniqueTokDepthOff = append(idx.uniqueTokDepthOff, uint32(len(idx.uniqueTokDepthPool)))
			}
		}
		idx.stepUniqueId[step] = uid
		idx.prevSameTarget[step] = lastStepForUid[uid]
		lastStepForUid[uid] = step
	}
	pa.pipLastUidStep = lastStepForUid

	// Descending step buckets by leading constant token (excluding dummy-containing steps).
	for step := plen - 1; step >= 0; step-- {
		if idx.stepHasDummy[step] {
			continue
		}
		uid := idx.stepUniqueId[step]
		if uid < 0 {
			continue
		}
		f := idx.uniqueFirstCon[uid]
		if f >= 0 {
			if len(idx.stepsByFirstCon[f]) == 0 {
				idx.usedFirstCons = append(idx.usedFirstCons, f)
			}
			idx.stepsByFirstCon[f] = append(idx.stepsByFirstCon[f], step)
		} else {
			idx.stepsByVarFirst = append(idx.stepsByVarFirst, step)
		}
	}

	// Inverted constant index (ascending step indices) over non-dummy steps.
	isVar := pa.db.TokenIsVar
	isVarLen := len(isVar)
	if len(pa.pipConSeen) < nToks {
		pa.pipConSeen = make([]uint32, nToks)
		pa.pipConGen = 0
	}
	conSeen := pa.pipConSeen
	for step := 0; step < plen; step++ {
		if idx.stepHasDummy[step] {
			idx.dummySteps = append(idx.dummySteps, int32(step))
			continue
		}
		tgt := pa.Pip.Target[step]
		if len(tgt) == 0 {
			continue
		}
		slen := int32(idx.stepSublen[step])
		pa.pipConGen++
		if pa.pipConGen == 0 {
			clear(conSeen)
			pa.pipConGen = 1
		}
		conGen := pa.pipConGen
		for _, tok := range tgt {
			if tok < 0 || int(tok) >= nToks {
				continue
			}
			if int(tok) < isVarLen {
				if isVar[tok] != 0 {
					continue
				}
			} else if mathToks[tok].TokenType != TokCon {
				continue
			}
			if conSeen[tok] == conGen {
				continue
			}
			conSeen[tok] = conGen
			if len(idx.stepsByCon[tok]) == 0 {
				idx.usedCons = append(idx.usedCons, tok)
			}
			idx.stepsByCon[tok] = append(idx.stepsByCon[tok], int32(step))
			if slen > idx.maxSublenByCon[tok] {
				idx.maxSublenByCon[tok] = slen
			}
		}
	}

	pa.pipIdx = idx
	pa.pipIndexValid = true
}

func (pa *ProofAssistant) lacksDummyVarMapping(stmtNum StmtId) bool {
	if stmtNum < 1 || stmtNum > pa.db.NumStatements {
		return true
	}
	if pa.db.Statements[stmtNum].HasVarWithoutHyp {
		return true
	}
	for _, hyp := range pa.db.ReqHypSpan(stmtNum) {
		if hyp < 1 || hyp > pa.db.NumStatements {
			return true
		}
		if pa.db.Statements[hyp].HasVarWithoutHyp {
			return true
		}
	}
	return false
}

func (pa *ProofAssistant) mapReqVarsToDummyVars(stmtNum StmtId, numVars int) {
	if TokenId(numVars)+pa.PipDummyVars > pa.db.DummyVars {
		if pa.isMinimizeWorker || pa.forbidDummyAlloc {
			pa.workerNeedsFallback = true
			return
		}
		pa.DeclareDummyVars(TokenId(numVars) + pa.PipDummyVars - pa.db.DummyVars)
	}
	nToks := len(pa.db.MathTokens)
	if len(pa.varDummyMap) < nToks {
		grown := make([]TokenId, nToks)
		copy(grown, pa.varDummyMap)
		pa.varDummyMap = grown
	}
	reqVars := pa.db.ReqVarSpan(stmtNum)
	count := numVars
	if len(reqVars) < count {
		count = len(reqVars)
	}
	base := pa.db.DummyVarBase + 1 + pa.PipDummyVars
	for v := 0; v < count; v++ {
		vTok := reqVars[v]
		if vTok >= 0 && int(vTok) < nToks {
			pa.varDummyMap[vTok] = base + TokenId(v)
		}
	}
}

func (pa *ProofAssistant) applyDummyMap(tokens MathString) {
	nToks := len(pa.db.MathTokens)
	vmap := pa.varDummyMap
	mapSz := len(vmap)
	mathToks := pa.db.MathTokens
	for i, sym := range tokens {
		if sym >= 0 && int(sym) < nToks && mathToks[sym].TokenType == TokVar {
			if int(sym) < mapSz {
				tokens[i] = vmap[sym]
			} else {
				tokens[i] = 0
			}
		}
	}
}

// mappedScheme copies mString into a reusable buffer and applies the current
// required-variable dummy map. The returned slice is valid until the next call.
func (pa *ProofAssistant) mappedScheme(stmt StmtId, mString []TokenId) MathString {
	if cap(pa.schemeBuf) < len(mString) {
		pa.schemeBuf = make(MathString, len(mString))
	}
	pa.schemeBuf = pa.schemeBuf[:len(mString)]
	copy(pa.schemeBuf, mString)
	pa.mapReqVarsToDummyVars(stmt, len(pa.db.ReqVarSpan(stmt)))
	pa.applyDummyMap(pa.schemeBuf)
	return pa.schemeBuf
}

func (pa *ProofAssistant) DeclareDummyVars(numNewVars TokenId) {
	pa.db.DeclareDummyVars(numNewVars)
}

func (pa *ProofAssistant) InteractiveMatch(step, maxEssential int) {
	if step < 0 || step >= len(pa.Pip.Proof) {
		return
	}
	pa.io.PrintLongLine("Step "+FormatInt(int64(step+1))+":  "+pa.db.CvtMToString(pa.Pip.Target[step]), "  ", " ")
	if len(pa.Pip.User[step]) > 0 {
		pa.io.PrintLongLine("Step "+FormatInt(int64(step+1))+"(user):  "+pa.db.CvtMToString(pa.Pip.User[step]), "  ", " ")
	}

	proveStmt := pa.ActiveProveStmt()
	var matchList, timeoutList []StmtId

	for stmt := StmtId(1); stmt < proveStmt && stmt <= pa.db.NumStatements; stmt++ {
		t := pa.db.Statements[stmt].Type
		if t != StmtE && t != StmtF && t != StmtA && t != StmtP {
			continue
		}
		if maxEssential != -1 {
			essCount := 0
			for _, hyp := range pa.db.ReqHypSpan(stmt) {
				if hyp >= 1 && hyp <= pa.db.NumStatements && pa.db.Statements[hyp].Type == StmtE {
					essCount++
					if essCount > maxEssential {
						break
					}
				}
			}
			if essCount > maxEssential {
				continue
			}
		}
		flag := pa.CheckStmtMatch(stmt, step)
		if flag == 1 {
			matchList = append(matchList, stmt)
		} else if flag == 2 {
			timeoutList = append(timeoutList, stmt)
		}
	}

	if len(matchList) == 0 && len(timeoutList) == 0 {
		pa.io.Print("No statements match step %d.  The proof has an error.\n", step+1)
		return
	}
	if len(matchList) > matchLimit {
		ans := pa.io.CmdInput1("There are " + FormatInt(int64(len(matchList))) +
			" matches for step " + FormatInt(int64(step+1)) + ".  View them (Y, N) <N>? ")
		if ans == "" || (ans[0] != 'Y' && ans[0] != 'y') {
			return
		}
	}

	matchStr := pa.db.CvtRToString(matchList, false, 0, pa.io)
	timeoutStr := pa.db.CvtRToString(timeoutList, false, 0, pa.io)
	pa.io.PrintLongLine("Step "+FormatInt(int64(step+1))+" matches statements:  "+matchStr, "  ", " ")
	if len(timeoutList) > 0 {
		pa.io.PrintLongLine(
			"In addition, there were unification timeouts with the following steps, "+
				"which may or may not match:  "+timeoutStr, "  ", " ")
	}

	chosenStmt := StmtId(0)
	if len(matchList) == 1 && len(timeoutList) == 0 && maxEssential == -1 {
		chosenStmt = matchList[0]
		pa.io.Print("Step %d was assigned statement %s since it is the only match.\n",
			step+1, pa.db.StmtMeta[chosenStmt].LabelName)
	} else {
		choices := " " + matchStr + " " + timeoutStr + " "
		for {
			ans := pa.io.CmdInput1("What statement to select for step " +
				FormatInt(int64(step+1)) + " (<return> to bypass)? ")
			if ans == "" {
				return
			}
			found := false
			if Instr(1, choices, " "+ans+" ") != 0 {
				for _, st := range matchList {
					if pa.db.StmtMeta[st].LabelName == ans {
						chosenStmt = st
						found = true
						break
					}
				}
				if !found {
					for _, st := range timeoutList {
						if pa.db.StmtMeta[st].LabelName == ans {
							chosenStmt = st
							found = true
							break
						}
					}
				}
			}
			if !found {
				pa.io.Print("\"%s\" is not one of the choices.  Try again.\n", ans)
			} else {
				break
			}
		}
		pa.io.Print("Step %d was assigned statement %s.\n",
			step+1, pa.db.StmtMeta[chosenStmt].LabelName)
	}

	pa.AssignStatement(chosenStmt, step)
	pa.ProofChangedFlag = true
}

func (pa *ProofAssistant) AssignStatement(statemNum StmtId, step int) {
	if step < 0 || step >= len(pa.Pip.Proof) || statemNum < 1 || statemNum > pa.db.NumStatements {
		return
	}
	if pa.Pip.Proof[step] != ProofUnknown {
		pa.io.Bug(1802)
		return
	}
	numHyps := len(pa.db.ReqHypSpan(statemNum))
	hypList := make(ProofString, numHyps+1)
	for i := 0; i < numHyps; i++ {
		hypList[i] = ProofUnknown
	}
	hypList[numHyps] = statemNum
	pa.AddSubProof(hypList, step)
	pa.InitStep(step + numHyps)
	pa.InvalidatePipIndex()
}

func (pa *ProofAssistant) ProveByReplacement(prfStmt StmtId, prfStep int,
	noDistinct, dummyVarFlag, searchMethod bool, improveDepth, overrideFlag int, mathboxFlag bool) ProofString {
	if prfStmt < 1 || prfStmt > pa.db.NumStatements || prfStep < 0 || prfStep >= len(pa.Pip.Target) {
		return nil
	}
	prfMath := pa.Pip.Target[prfStep]
	if len(prfMath) == 0 {
		return nil
	}
	for trialStmt := StmtId(1); trialStmt < prfStmt; trialStmt++ {
		if pa.QuickMatchFilter(trialStmt, prfMath, dummyVarFlag) == 0 {
			continue
		}
		if overrideFlag == 0 && pa.db.GetMarkupFlag(trialStmt, MarkupUsageDiscouraged) {
			continue
		}
		if !mathboxFlag && pa.InDiffMathboxesFn != nil && pa.InDiffMathboxesFn(trialStmt, prfStmt) {
			continue
		}
		if noDistinct && len(pa.db.ReqDisjASpan(trialStmt)) > 0 {
			continue
		}
		trialPrf := pa.ReplaceStatement(trialStmt, prfStep, prfStmt, false, noDistinct, searchMethod, improveDepth, overrideFlag, mathboxFlag)
		if len(trialPrf) > 0 {
			if overrideFlag == 1 && pa.db.GetMarkupFlag(trialStmt, MarkupUsageDiscouraged) {
				pa.io.Print(">>> ?Warning: Overriding discouraged usage of statement \"%s\".\n",
					pa.db.StmtMeta[trialStmt].LabelName)
			}
			return trialPrf
		}
	}
	return nil
}

func (pa *ProofAssistant) ReplaceStatement(replStatemNum StmtId, prfStep int, provStmtNum StmtId,
	subProofFlag, noDistinct, searchMethod bool, improveDepth, overrideFlag int, mathboxFlag bool) ProofString {
	if replStatemNum < 1 || replStatemNum > pa.db.NumStatements ||
		provStmtNum < 1 || provStmtNum > pa.db.NumStatements ||
		prfStep < 0 || prfStep >= len(pa.Pip.Proof) {
		return nil
	}
	if overrideFlag == 0 && pa.db.GetMarkupFlag(replStatemNum, MarkupUsageDiscouraged) {
		pa.io.Bug(1868)
	}
	prfMath := pa.Pip.Target[prfStep]
	if len(prfMath) == 0 {
		return nil
	}

	var scanUpperBound, scanLowerBound int
	if subProofFlag {
		var subPfLen int
		if (pa.isMinimizeWorker || pa.pipIndexValid) && pa.pipIdx != nil && prfStep < len(pa.pipIdx.stepSublen) {
			subPfLen = pa.pipIdx.stepSublen[prfStep]
		} else {
			subPfLen = pa.SubproofLen(pa.Pip.Proof, prfStep)
		}
		scanUpperBound = prfStep
		scanLowerBound = scanUpperBound - subPfLen + 1
	} else {
		scanUpperBound = len(pa.Pip.Proof) - 1
		scanLowerBound = 0
	}

	replType := pa.db.Statements[replStatemNum].Type
	if replType != StmtA && replType != StmtP {
		pa.io.Bug(1822)
		return nil
	}
	if pa.lacksDummyVarMapping(replStatemNum) {
		return nil
	}

	replReqHyps := pa.db.ReqHypSpan(replStatemNum)
	schReqHyps := len(replReqHyps)
	reqVars := len(pa.db.ReqVarSpan(replStatemNum))

	replMath := pa.db.MathSpan(replStatemNum)
	pa.rsScheme = append(pa.rsScheme[:0], replMath...)
	scheme := pa.rsScheme
	pa.mapReqVarsToDummyVars(replStatemNum, reqVars)
	if pa.workerNeedsFallback {
		return nil
	}
	pa.applyDummyMap(scheme)

	if cap(pa.rsHypList) < schReqHyps {
		pa.rsHypList = make([]MathString, schReqHyps)
		pa.rsHypSortMap = make([]int, schReqHyps)
		pa.rsHypProofs = make([]ProofString, schReqHyps)
		pa.rsHypState = make([]UnifyState, schReqHyps)
		pa.rsHypReEntry = make([]byte, schReqHyps)
		pa.rsHypStep = make([]int, schReqHyps)
		pa.rsHypSubst = make([]MathString, schReqHyps)
		pa.rsHasFloat = make([]bool, schReqHyps)
		pa.rsTryLater = make([]bool, schReqHyps)
	}
	hypList := pa.rsHypList[:schReqHyps]
	hypSortMap := pa.rsHypSortMap[:schReqHyps]
	hypProofList := pa.rsHypProofs[:schReqHyps]
	for hyp := 0; hyp < schReqHyps; hyp++ {
		hm := pa.db.MathSpan(replReqHyps[hyp])
		hypList[hyp] = append(hypList[hyp][:0], hm...)
		pa.applyDummyMap(hypList[hyp])
		hypSortMap[hyp] = hyp
		hypProofList[hyp] = nil
	}

	schEHyps := 0
	for hyp := 0; hyp < schReqHyps; hyp++ {
		hStmt := replReqHyps[hypSortMap[hyp]]
		if pa.db.Statements[hStmt].Type == StmtE {
			hypSortMap[hyp], hypSortMap[schEHyps] = hypSortMap[schEHyps], hypSortMap[hyp]
			schEHyps++
		}
	}
	for hyp := 0; hyp < schEHyps; hyp++ {
		for i := hyp + 1; i < schEHyps; i++ {
			if len(hypList[hypSortMap[i]]) > len(hypList[hypSortMap[hyp]]) {
				hypSortMap[hyp], hypSortMap[i] = hypSortMap[i], hypSortMap[hyp]
			}
		}
	}

	var indepKnownSteps string
	if !subProofFlag {
		indepKnownSteps = pa.GetIndepKnownSteps(provStmtNum, prfStep)
	}

	const (
		hypFresh          byte = 1
		hypReEntry        byte = 2
		hypFromProveFloat byte = 3
	)
	hypStateVectorList := pa.rsHypState[:schReqHyps]
	hypReEntryFlagList := pa.rsHypReEntry[:schReqHyps]
	hypStepList := pa.rsHypStep[:schReqHyps]
	hypMakeSubstList := pa.rsHypSubst[:schReqHyps]
	hasFloatingProof := pa.rsHasFloat[:schReqHyps]
	tryFloatingProofLater := pa.rsTryLater[:schReqHyps]
	for i := 0; i < schReqHyps; i++ {
		hypStateVectorList[i].Clear()
		hypReEntryFlagList[i] = hypFresh
		hypStepList[i] = 0
		hypMakeSubstList[i] = hypMakeSubstList[i][:0]
		hasFloatingProof[i] = false
		tryFloatingProofLater[i] = false
	}

	stateVector := &pa.rsState
	stateVector.Clear()
	pa.unifier.UnifTrialCount = 1
	reEntryFlag := false

	provReqHyps := pa.db.ReqHypSpan(provStmtNum)
	reqHyps := len(provReqHyps)
	nToks := len(pa.db.MathTokens)
	numMathToks := pa.db.NumMathTokens
	useIndexedHyp := subProofFlag && pa.pipIndexValid && pa.pipIdx != nil

	for {
		tmpFlag := pa.unifier.UnifyH(scheme, prfMath, stateVector, reEntryFlag)
		if tmpFlag == 0 {
			break
		}
		if tmpFlag == 2 {
			pa.io.Print("Unification timed out.  Larger SET UNIFICATION_TIMEOUT may improve results.\n")
			pa.unifier.UnifTrialCount = 1
			break
		}
		reEntryFlag = true

		noHypMatch := false
		for hyp := 0; hyp < schReqHyps; hyp++ {
			mapped := hypSortMap[hyp]
			var dummyVarFlag bool
			hypMakeSubstList[mapped], dummyVarFlag = pa.unifier.MakeSubstUnifInto(hypList[mapped], stateVector, hypMakeSubstList[mapped])
			hasFloatingProof[hyp] = false
			tryFloatingProofLater[hyp] = false

			if dummyVarFlag {
				for i := 0; i < hyp && i < schEHyps; i++ {
					if hasFloatingProof[i] {
						continue
					}
					mappedI := hypSortMap[i]
					if hypStateVectorList[mappedI].StackTop < 0 {
						continue
					}
					var tmpD bool
					pa.rsHypSubstTmp, tmpD = pa.unifier.MakeSubstUnifInto(hypMakeSubstList[mapped], &hypStateVectorList[mappedI], pa.rsHypSubstTmp)
					hypMakeSubstList[mapped], pa.rsHypSubstTmp = pa.rsHypSubstTmp, hypMakeSubstList[mapped]
					dummyVarFlag = tmpD
				}
			}

			hType := pa.db.Statements[replReqHyps[mapped]].Type
			if hyp < schEHyps {
				if hType != StmtE {
					pa.io.Bug(1823)
				}
			} else if hType != StmtF {
				pa.io.Bug(1824)
			}

			foundTrialStepMatch := false
			reenterFFlag := false
			trialStep := 0
			switch hypReEntryFlagList[mapped] {
			case hypReEntry:
				trialStep = hypStepList[mapped]
				if hyp >= schEHyps || hasFloatingProof[hyp] {
					reenterFFlag = true
				}
			case hypFresh:
				trialStep = scanLowerBound - reqHyps
			case hypFromProveFloat:
				hypReEntryFlagList[mapped] = hypFresh
				reenterFFlag = true
				trialStep = scanUpperBound
			default:
				pa.io.Bug(1826)
			}

			hSubst := hypMakeSubstList[mapped]
			var groundBucket []int
			groundBucketPos := 0
			useGroundBucket := useIndexedHyp && !dummyVarFlag && hypReEntryFlagList[mapped] == hypFresh
			if useGroundBucket {
				// Only scan matching steps >= scanLowerBound if provReqHyps don't match first.
				groundBucket = pa.pipIdx.targetSteps[hashMath(hSubst)]
				groundBucketPos = sort.SearchInts(groundBucket, scanLowerBound)
			}

			var ngBucket []int32
			ngBucketPos := 0
			var hSubstMask uint64
			useNgBucket := useIndexedHyp && dummyVarFlag && len(pa.pipIdx.dummySteps) == 0 && hypReEntryFlagList[mapped] == hypFresh
			if useNgBucket {
				hSubstMask = pa.db.MathConstMask(hSubst)
				numDecl := int(pa.db.NumMathTokens)
				isVar := pa.db.TokenIsVar
				bestSz := int(^uint(0) >> 1)
				for _, tok := range hSubst {
					if tok < 0 || int(tok) >= numDecl || isVar[tok] != 0 {
						continue
					}
					b := pa.pipIdx.stepsByCon[tok]
					if len(b) < bestSz {
						bestSz = len(b)
						ngBucket = b
						if bestSz == 0 {
							break
						}
					}
				}
				if len(ngBucket) > 0 {
					lb32 := int32(scanLowerBound)
					ngBucketPos, _ = slices.BinarySearch(ngBucket, lb32)
				}
			}

			for ; trialStep < scanUpperBound; trialStep++ {
				if useGroundBucket && hypReEntryFlagList[mapped] == hypFresh && trialStep >= scanLowerBound {
					for groundBucketPos < len(groundBucket) && groundBucket[groundBucketPos] < trialStep {
						groundBucketPos++
					}
					if groundBucketPos >= len(groundBucket) || groundBucket[groundBucketPos] >= scanUpperBound {
						break
					}
					trialStep = groundBucket[groundBucketPos]
					groundBucketPos++
				} else if useNgBucket && hypReEntryFlagList[mapped] == hypFresh && trialStep >= scanLowerBound {
					for ngBucketPos < len(ngBucket) && int(ngBucket[ngBucketPos]) < trialStep {
						ngBucketPos++
					}
					if ngBucketPos >= len(ngBucket) || int(ngBucket[ngBucketPos]) >= scanUpperBound {
						break
					}
					trialStep = int(ngBucket[ngBucketPos])
					ngBucketPos++
				}

				var hypTestPtr []TokenId
				hypOrSubproofFlag := false
				if trialStep < scanLowerBound {
					rIdx := trialStep - (scanLowerBound - reqHyps)
					hypTestPtr = pa.db.MathSpan(provReqHyps[rIdx])
				} else {
					hypOrSubproofFlag = true
					hypTestPtr = pa.Pip.Target[trialStep]
					if !subProofFlag {
						flag := indepKnownSteps[trialStep]
						if flag != 'Y' {
							if flag != 'N' {
								pa.io.Bug(1836)
							}
							continue
						}
					}
				}

				if !dummyVarFlag && !slices.Equal(hypTestPtr, hSubst) {
					continue
				}
				if len(hypTestPtr) > 0 && len(hSubst) > 0 {
					t0, s0 := hypTestPtr[0], hSubst[0]
					if t0 >= 0 && int(t0) < nToks && s0 >= 0 && int(s0) < nToks &&
						pa.db.MathTokens[t0].TokenType == TokCon && pa.db.MathTokens[s0].TokenType == TokCon &&
						t0 != s0 {
						continue
					}
				}

				// Move duplicate-target check BEFORE UnifyH for fresh subproof trials!
				if subProofFlag && useIndexedHyp && trialStep >= scanLowerBound && hypReEntryFlagList[mapped] == hypFresh {
					if pa.pipIdx.prevSameTarget[trialStep] >= scanLowerBound {
						continue
					}
				}

				if dummyVarFlag && useNgBucket && trialStep >= scanLowerBound && hypReEntryFlagList[mapped] == hypFresh {
					if pa.unifier.MinSubstLen > 0 && len(hypTestPtr) < len(hSubst) {
						continue
					}
					if uid := pa.pipIdx.stepUniqueId[trialStep]; uid >= 0 {
						if (hSubstMask &^ pa.pipIdx.uniqueConstMask[uid]) != 0 {
							continue
						}
					}
				}

				var uFlag byte
				isGroundExact := !dummyVarFlag && hypReEntryFlagList[mapped] == hypFresh
				if isGroundExact {
					if trialStep < scanLowerBound {
						isGroundExact = !hasDummyVarToken(hypTestPtr, pa.db.NumMathTokens)
					} else {
						isGroundExact = useIndexedHyp && !pa.pipIdx.stepHasDummy[trialStep]
					}
				}
				hReEntry := hypReEntryFlagList[mapped] == hypReEntry
				if isGroundExact {
					hypStateVectorList[mapped].Clear()
					hypStateVectorList[mapped].StackTop = -1
					hypStateVectorList[mapped].Active = true
					uFlag = 1
				} else {
					pa.unifier.UnifTrialCount = 1
					if hypReEntryFlagList[mapped] != hypFresh && hypReEntryFlagList[mapped] != hypReEntry {
						pa.io.Bug(1851)
					}
					uFlag = pa.unifier.UnifyH(hSubst, hypTestPtr, &hypStateVectorList[mapped], hReEntry)
				}
				if uFlag == 0 || uFlag == 2 {
					if uFlag == 2 {
						pa.lastTryHitTimeout = true
						pa.io.Print("Unification timed out.  SET UNIFICATION_TIMEOUT larger for better results.\n")
						pa.unifier.UnifTrialCount = 1
						hypStateVectorList[mapped].Clear()
					}
					if !dummyVarFlag && hReEntry {
						trialStep = scanUpperBound - 1
					}
					hypReEntryFlagList[mapped] = hypFresh
					continue
				}
				if uFlag != 1 {
					pa.io.Bug(1828)
				}

				if hypReEntryFlagList[mapped] == hypFresh {
					dup := false
					if useIndexedHyp && trialStep >= scanLowerBound {
						if pa.pipIdx.prevSameTarget[trialStep] >= scanLowerBound {
							dup = true
						} else {
							for rIdx := 0; rIdx < reqHyps; rIdx++ {
								if slices.Equal(hypTestPtr, pa.db.MathSpan(provReqHyps[rIdx])) {
									dup = true
									break
								}
							}
						}
					} else {
						for i := scanLowerBound - reqHyps; i < trialStep; i++ {
							var prev []TokenId
							if i < scanLowerBound {
								prev = pa.db.MathSpan(provReqHyps[i-(scanLowerBound-reqHyps)])
							} else {
								prev = pa.Pip.Target[i]
							}
							if slices.Equal(hypTestPtr, prev) {
								dup = true
								break
							}
						}
					}
					if dup {
						hypStateVectorList[mapped].Clear()
						continue
					}
				}

				hypReEntryFlagList[mapped] = hypReEntry
				hypStepList[mapped] = trialStep
				if !hypOrSubproofFlag {
					rIdx := trialStep - (scanLowerBound - reqHyps)
					hypProofList[mapped] = provReqHyps[rIdx : rIdx+1]
				} else {
					var spLen int
					if useIndexedHyp && trialStep < len(pa.pipIdx.stepSublen) {
						spLen = pa.pipIdx.stepSublen[trialStep]
					} else {
						spLen = pa.SubproofLen(pa.Pip.Proof, trialStep)
					}
					hypProofList[mapped] = pa.Pip.Proof[trialStep-spLen+1 : trialStep+1]
				}
				foundTrialStepMatch = true
				break
			}

			if !foundTrialStepMatch {
				hasDummy := hasDummyVarToken(hypMakeSubstList[mapped], numMathToks)
				if (hyp >= schEHyps || searchMethod) && !reenterFFlag {
					if hasDummy {
						if hyp < schEHyps {
							tryFloatingProofLater[hyp] = true
							hReEntry := hypReEntryFlagList[mapped] == hypReEntry
							selfUnif := pa.unifier.UnifyH(hypMakeSubstList[mapped], hypMakeSubstList[mapped],
								&hypStateVectorList[mapped], hReEntry)
							if selfUnif != 1 {
								pa.io.Bug(1849)
							}
							foundTrialStepMatch = true
						}
					} else {
						saveTrialCount := pa.unifier.UnifTrialCount
						hypProof := pa.ProveFloating(hypMakeSubstList[mapped], provStmtNum, improveDepth, prfStep,
							noDistinct, overrideFlag, mathboxFlag)
						pa.unifier.UnifTrialCount = saveTrialCount
						if len(hypProof) > 0 {
							hypProofList[mapped] = hypProof
							foundTrialStepMatch = true
							hypReEntryFlagList[mapped] = hypFromProveFloat
							hasFloatingProof[hyp] = true
						}
					}
				}
			}

			if hyp == schEHyps-1 && foundTrialStepMatch {
				for i := 0; i < schEHyps; i++ {
					if !tryFloatingProofLater[i] {
						continue
					}
					mappedI := hypSortMap[i]
					for j := i + 1; j < schEHyps; j++ {
						if hasFloatingProof[j] {
							continue
						}
						mappedJ := hypSortMap[j]
						pa.rsHypSubstTmp, _ = pa.unifier.MakeSubstUnifInto(hypMakeSubstList[mappedI], &hypStateVectorList[mappedJ], pa.rsHypSubstTmp)
						hypMakeSubstList[mappedI], pa.rsHypSubstTmp = pa.rsHypSubstTmp, hypMakeSubstList[mappedI]
					}
					if hasDummyVarToken(hypMakeSubstList[mappedI], numMathToks) {
						foundTrialStepMatch = false
						hyp = 0
						break
					}
					saveTrialCount := pa.unifier.UnifTrialCount
					hypProof := pa.ProveFloating(hypMakeSubstList[mappedI], provStmtNum, improveDepth, prfStep,
						noDistinct, overrideFlag, mathboxFlag)
					pa.unifier.UnifTrialCount = saveTrialCount
					if len(hypProof) > 0 {
						hypProofList[mappedI] = hypProof
						foundTrialStepMatch = true
						hypReEntryFlagList[mappedI] = hypFromProveFloat
						hasFloatingProof[i] = true
					} else {
						foundTrialStepMatch = false
						hyp = 0
						break
					}
				}
			}

			if !foundTrialStepMatch {
				for i := hyp - 1; i >= 0; i-- {
					if !tryFloatingProofLater[i] {
						break
					}
					hyp--
				}
				if hyp == 0 {
					noHypMatch = true
					break
				}
				hyp -= 2
			}
		}

		if noHypMatch {
			continue
		}

		totalLen := 1
		for hyp := 0; hyp < schReqHyps; hyp++ {
			if len(hypProofList[hyp]) == 0 {
				pa.io.Bug(1852)
			}
			totalLen += len(hypProofList[hyp])
		}
		proof := make(ProofString, 0, totalLen)
		for hyp := 0; hyp < schReqHyps; hyp++ {
			proof = append(proof, hypProofList[hyp]...)
			hypProofList[hyp] = nil
		}
		proof = append(proof, replStatemNum)
		return proof
	}
	for hyp := 0; hyp < schReqHyps; hyp++ {
		hypProofList[hyp] = nil
	}
	return nil
}

func (pa *ProofAssistant) GetIndepKnownSteps(_ StmtId, refStep int) string {
	proofLen := len(pa.Pip.Proof)
	indep := make([]byte, proofLen)
	for i := range indep {
		indep[i] = 'N'
	}
	for prfStep := proofLen - 2; prfStep >= 0; prfStep-- {
		wrkLen := pa.SubproofLen(pa.Pip.Proof, prfStep)
		if prfStep >= refStep && prfStep-wrkLen+1 <= refStep {
			continue
		}
		for step2 := prfStep - wrkLen + 1; step2 <= prfStep; step2++ {
			if indep[step2] == 'Y' {
				pa.io.Bug(1832)
			}
			indep[step2] = 'Y'
		}
		prfStep = prfStep - wrkLen + 1
	}

	for prfStep := 0; prfStep < proofLen; prfStep++ {
		if indep[prfStep] == 'N' {
			continue
		}
		st := pa.Pip.Proof[prfStep]
		if st < 0 {
			if st != ProofUnknown {
				pa.io.Bug(1833)
			}
		} else if st >= 1 && st <= pa.db.NumStatements {
			t := pa.db.Statements[st].Type
			if t == StmtE || t == StmtF {
				indep[prfStep] = 'N'
			} else if t != StmtP && t != StmtA {
				pa.io.Bug(1834)
			}
		} else {
			indep[prfStep] = 'N'
		}
		if indep[prfStep] == 'N' {
			continue
		}
		content := pa.Pip.Target[prfStep]
		if len(content) == 0 {
			pa.io.Bug(1835)
			indep[prfStep] = 'N'
			continue
		}
		if hasDummyVarToken(content, pa.db.NumMathTokens) {
			indep[prfStep] = 'N'
		}
	}

	knownSubPrf := pa.GetKnownSubProofs()
	for prfStep := 0; prfStep < proofLen; prfStep++ {
		if prfStep < len(knownSubPrf) && knownSubPrf[prfStep] == 'U' {
			indep[prfStep] = 'N'
		}
	}
	return string(indep)
}

func (pa *ProofAssistant) GetKnownSubProofs() string {
	proofLen := len(pa.Pip.Proof)
	known := make([]byte, proofLen)
	stack := make([]byte, 0, proofLen)
	for prfStep, stmt := range pa.Pip.Proof {
		if stmt < 0 {
			if stmt != ProofUnknown {
				pa.io.Bug(1837)
			}
			known[prfStep] = 'U'
			stack = append(stack, 'U')
			continue
		}
		if stmt < 1 || stmt > pa.db.NumStatements {
			pa.io.Bug(1838)
			known[prfStep] = 'U'
			stack = append(stack, 'U')
			continue
		}
		t := pa.db.Statements[stmt].Type
		if t == StmtE || t == StmtF {
			known[prfStep] = 'K'
			stack = append(stack, 'K')
			continue
		}
		if t != StmtA && t != StmtP {
			pa.io.Bug(1838)
		}
		status := byte('K')
		numHyps := len(pa.db.ReqHypSpan(stmt))
		for hyp := 0; hyp < numHyps; hyp++ {
			if len(stack) == 0 {
				pa.io.Bug(1839)
				status = 'U'
				break
			}
			if stack[len(stack)-1] == 'U' {
				status = 'U'
			}
			stack = stack[:len(stack)-1]
		}
		known[prfStep] = status
		stack = append(stack, status)
	}
	if len(stack) != 1 {
		pa.io.Bug(1841)
	}
	return string(known)
}

func (pa *ProofAssistant) AddSubProof(subProof []StmtId, step int) {
	if step < 0 || step >= len(pa.Pip.Proof) || len(subProof) == 0 {
		return
	}
	if pa.Pip.Proof[step] != ProofUnknown {
		pa.io.Bug(1803)
	}
	if len(pa.Pip.Source[step]) != 0 {
		pa.io.Bug(1804)
	}
	extra := len(subProof) - 1
	pa.Pip.Proof[step] = subProof[extra]
	if extra > 0 {
		pa.Pip.Proof = slices.Insert(pa.Pip.Proof, step, subProof[:extra]...)
		zeros := make([]MathString, extra)
		pa.Pip.Target = slices.Insert(pa.Pip.Target, step, zeros...)
		pa.Pip.Source = slices.Insert(pa.Pip.Source, step, zeros...)
		pa.Pip.User = slices.Insert(pa.Pip.User, step, zeros...)
	}
	pa.InvalidatePipIndex()
}

func (pa *ProofAssistant) ExpandProof(rawTargetProof []StmtId, sourceStmtNum StmtId) ProofString {
	sourceProof := UnsquishProof(pa.db, pa.parser.GetProof(sourceStmtNum, false), pa.io)
	origTargetProof := UnsquishProof(pa.db, rawTargetProof, pa.io)
	expanded := slices.Clone(origTargetProof)

	if sourceStmtNum < 1 || sourceStmtNum > pa.db.NumStatements || pa.db.Statements[sourceStmtNum].Type != StmtP {
		pa.io.Bug(1871)
		return expanded
	}
	sourceReqHyps := pa.db.ReqHypSpan(sourceStmtNum)
	sourceHyps := len(sourceReqHyps)
	hypSubproofs := make([]ProofString, sourceHyps)
	hasDummyVar := false
	hasUnknownStep := false

	for {
		targetProof := expanded
		foundMatch := false
		for targetStep := len(targetProof) - 1; targetStep >= 0; targetStep-- {
			if targetProof[targetStep] != sourceStmtNum {
				continue
			}
			foundMatch = true
			targetSubpLen := pa.SubproofLen(targetProof, targetStep)
			hypStep := targetStep - 1
			totalSubpLen := 0
			for srcHyp := sourceHyps - 1; srcHyp >= 0; srcHyp-- {
				spLen := pa.SubproofLen(targetProof, hypStep)
				hypSubproofs[srcHyp] = slices.Clone(targetProof[hypStep+1-spLen : hypStep+1])
				hypStep -= spLen
				totalSubpLen += spLen
			}
			if totalSubpLen != targetSubpLen-1 {
				pa.io.Bug(1872)
				return targetProof
			}

			expandedSub := make(ProofString, 0, len(sourceProof)+targetSubpLen)
			for _, srcStmt := range sourceProof {
				if srcStmt < 0 {
					if srcStmt == ProofUnknown {
						hasUnknownStep = true
					} else {
						pa.io.Bug(1873)
					}
					expandedSub = append(expandedSub, ProofUnknown)
					continue
				}
				srcType := pa.db.Statements[srcStmt].Type
				if srcType == StmtE || srcType == StmtF {
					srcHypNum := -1
					for srcHyp := 0; srcHyp < sourceHyps; srcHyp++ {
						if sourceReqHyps[srcHyp] == srcStmt {
							srcHypNum = srcHyp
							break
						}
					}
					if srcHypNum >= 0 {
						expandedSub = append(expandedSub, hypSubproofs[srcHypNum]...)
					} else if srcType == StmtE {
						pa.io.Bug(1874)
					} else {
						hasDummyVar = true
						expandedSub = append(expandedSub, ProofUnknown)
					}
				} else if srcType != StmtA && srcType != StmtP {
					pa.io.Bug(1875)
				} else {
					expandedSub = append(expandedSub, srcStmt)
				}
			}

			eraseStart := targetStep + 1 - targetSubpLen
			eraseEnd := targetStep + 1
			next := make(ProofString, 0, len(targetProof)-targetSubpLen+len(expandedSub))
			next = append(next, targetProof[:eraseStart]...)
			next = append(next, expandedSub...)
			next = append(next, targetProof[eraseEnd:]...)
			expanded = next
			break
		}
		if !foundMatch {
			break
		}
	}

	if !slices.Equal(origTargetProof, expanded) {
		label := pa.db.StmtMeta[sourceStmtNum].LabelName
		if hasDummyVar {
			pa.io.PrintLongLine("******* Note: The expansion of \""+label+
				"\" has dummy variable(s) that need to be assigned.", " ", " ")
		}
		if hasUnknownStep {
			pa.io.PrintLongLine("******* Note: The expansion of \""+label+
				"\" has unknown step(s) that need to be assigned.", " ", " ")
		}
	}
	return expanded
}

func (pa *ProofAssistant) DeleteSubProof(step int) {
	if step < 0 || step >= len(pa.Pip.Proof) || pa.Pip.Proof[step] == ProofUnknown {
		return
	}
	sbPfLen := pa.SubproofLen(pa.Pip.Proof, step)
	start := step - sbPfLen + 1
	pa.Pip.Proof[step] = ProofUnknown
	pa.Pip.Source[step] = nil
	if start < step {
		pa.Pip.Proof = slices.Delete(pa.Pip.Proof, start, step)
		pa.Pip.Target = slices.Delete(pa.Pip.Target, start, step)
		pa.Pip.Source = slices.Delete(pa.Pip.Source, start, step)
		pa.Pip.User = slices.Delete(pa.Pip.User, start, step)
	}
	pa.InvalidatePipIndex()
}

func (pa *ProofAssistant) CheckStmtMatch(statemNum StmtId, step int) byte {
	if step < 0 || step >= len(pa.Pip.Target) || statemNum < 1 || statemNum > pa.db.NumStatements {
		return 0
	}
	target := pa.Pip.Target[step]
	if len(target) == 0 {
		pa.io.Bug(1807)
		return 0
	}
	t := pa.db.Statements[statemNum].Type
	mString := pa.db.MathSpan(statemNum)
	if len(mString) == 0 {
		return 0
	}

	stateVector := &pa.checkState
	targetFlag := byte(0)
	userFlag := byte(1)

	if t == StmtE || t == StmtF {
		pStmt := pa.ActiveProveStmt()
		if pStmt < 1 || pStmt > pa.db.NumStatements {
			return 0
		}
		isHyp := pa.db.IsReqHyp(pStmt, statemNum) ||
			pa.db.IsOptHyp(pStmt, statemNum)
		if !isHyp {
			return 0
		}
		pa.unifier.UnifTrialCount = 1
		targetFlag = pa.unifier.Unify(target, mString, stateVector, false)
		if len(pa.Pip.User[step]) > 0 {
			pa.unifier.UnifTrialCount = 1
			userFlag = pa.unifier.Unify(pa.Pip.User[step], mString, stateVector, false)
		}
	} else {
		nToks := len(pa.db.MathTokens)
		isCon := func(tok TokenId) bool {
			return tok >= 0 && int(tok) < nToks && pa.db.MathTokens[tok].TokenType == TokCon
		}
		firstSymbsAreConsts := false
		s0, t0 := mString[0], target[0]
		if isCon(s0) && isCon(t0) {
			firstSymbsAreConsts = true
			if s0 != t0 {
				return 0
			}
		}
		sLast, tLast := mString[len(mString)-1], target[len(target)-1]
		if sLast != tLast && isCon(sLast) && isCon(tLast) {
			return 0
		}
		if len(target) > 1 && len(mString) > 1 && firstSymbsAreConsts {
			s1, t1 := mString[1], target[1]
			if s1 != t1 && isCon(s1) && isCon(t1) {
				return 0
			}
		}
		if pa.lacksDummyVarMapping(statemNum) {
			return 0
		}
		// Constant-set reject: a candidate conclusion that contains a constant
		// absent from the step target cannot unify. Endpoint checks above already
		// ran; QuickMatchFilter repeats them and adds the set test.
		if (t == StmtA || t == StmtP) && pa.QuickMatchFilter(statemNum, target, false) == 0 {
			return 0
		}
		scheme := pa.mappedScheme(statemNum, mString)
		pa.unifier.UnifTrialCount = 1
		targetFlag = pa.unifier.Unify(target, scheme, stateVector, false)
		if len(pa.Pip.User[step]) > 0 {
			pa.unifier.UnifTrialCount = 1
			userFlag = pa.unifier.Unify(pa.Pip.User[step], scheme, stateVector, false)
		}
	}

	if targetFlag == 0 || userFlag == 0 {
		return 0
	}
	if targetFlag == 1 && userFlag == 1 {
		return 1
	}
	return 2
}

func (pa *ProofAssistant) CheckMStringMatch(mString []TokenId, step int) byte {
	if step < 0 || step >= len(pa.Pip.Target) {
		return 0
	}
	var stateVector UnifyState
	pa.unifier.UnifTrialCount = 1
	targetFlag := pa.unifier.UnifyH(mString, pa.Pip.Target[step], &stateVector, false)
	sourceFlag := byte(1)
	if len(pa.Pip.Source[step]) > 0 {
		pa.unifier.UnifTrialCount = 1
		sourceFlag = pa.unifier.UnifyH(mString, pa.Pip.Source[step], &stateVector, false)
	}
	if targetFlag == 0 || sourceFlag == 0 {
		return 0
	}
	if targetFlag == 1 && sourceFlag == 1 {
		return 1
	}
	return 2
}

func (pa *ProofAssistant) ProveFloating(mString []TokenId, statemNum StmtId, maxEDepth, step int,
	noDistinct bool, overrideFlag int, mathboxFlag bool) ProofString {
	if len(mString) == 0 || statemNum < 1 || statemNum > pa.db.NumStatements {
		return nil
	}
	if pa.pfDepth == 0 {
		pa.pfTrials = 0
		pa.pfMaxDepthExceeded = false
		pa.pfSawMathbox = false
	} else {
		pa.pfTrials++
	}
	pa.pfDepth++
	defer func() { pa.pfDepth-- }()

	if pa.pfTrials > pa.UserMaxProveFloat {
		pa.io.Print("Exceeded trial limit at step %d.  You may increase with SET SEARCH_LIMIT.\n", step+1)
		return nil
	}
	if pa.pfMaxDepthExceeded {
		return nil
	}
	if pa.pfDepth > proveFloatMaxDepth {
		pa.io.PrintLongLine(
			"?Warning: A possible infinite loop was found in $f hypothesis backtracking "+
				"(i.e., depth > "+FormatInt(proveFloatMaxDepth)+
				").  The last proof attempt was for math string \""+pa.db.CvtMToString(mString)+
				"\".  Your axiom system may have an error or you may have to SET EMPTY_SUBSTITUTION ON.",
			" ", " ")
		pa.pfMaxDepthExceeded = true
		return nil
	}

	for _, h := range pa.db.ReqHypSpan(statemNum) {
		if slices.Equal(mString, pa.db.MathSpan(h)) {
			return ProofString{h}
		}
	}
	if pa.pfOptHypsStmt != statemNum {
		pa.pfOptHypsStmt = statemNum
		pa.pfOptHyps = pa.db.GetOptHypList(statemNum)
	}
	for _, h := range pa.pfOptHyps {
		if slices.Equal(mString, pa.db.MathSpan(h)) {
			return ProofString{h}
		}
	}

	useMemo := pa.pfMemoEnabled && statemNum == pa.pfMemoStmt && maxEDepth == 0 && !noDistinct && overrideFlag == 2
	var memoHash uint64
	if useMemo {
		memoHash = hashMath(mString)
		for _, e := range pa.pfMemo[memoHash] {
			if slices.Equal(mString, e.key) {
				if e.found {
					return slices.Clone(e.proof)
				}
				return nil
			}
		}
	}
	storeMemo := func(res ProofString) ProofString {
		if useMemo && !pa.pfSawMathbox && !pa.pfMaxDepthExceeded && pa.pfTrials <= pa.UserMaxProveFloat {
			if pa.pfMemo == nil {
				pa.pfMemo = make(map[uint64][]pfMemoEntry, 1024)
			}
			pa.pfMemo[memoHash] = append(pa.pfMemo[memoHash], pfMemoEntry{
				key:   slices.Clone(mString),
				proof: slices.Clone(res),
				found: len(res) > 0,
			})
		}
		return res
	}

	pa.ensurePipIndex()
	if bucket := pa.pipIdx.targetSteps[hashMath(mString)]; len(bucket) > 0 {
		for bi := len(bucket) - 1; bi >= 0; bi-- {
			selfScan := bucket[bi]
			if !slices.Equal(mString, pa.Pip.Target[selfScan]) {
				continue
			}
			spLen := pa.SubproofLen(pa.Pip.Proof, selfScan)
			spStart := selfScan - spLen + 1
			if !slices.Contains(pa.Pip.Proof[spStart:selfScan+1], ProofUnknown) {
				return storeMemo(slices.Clone(pa.Pip.Proof[spStart : selfScan+1]))
			}
		}
	}

	pa.db.EnsureAssertionIndex()
	matchInfos := pa.db.stmtMatchInfo
	var conList, varList []StmtId
	useIndex := false
	c0 := mString[0]
	nToks := int(pa.db.NumMathTokens)
	mathToks := pa.db.MathTokens
	if c0 >= 0 && int(c0) < nToks && mathToks[c0].TokenType == TokCon {
		useIndex = true
		if pa.pfDepth > maxEDepth {
			conList = pa.db.syntaxByFirstCon[c0]
			varList = pa.db.syntaxByVarFirst
		} else {
			conList = pa.db.assertByFirstCon[c0]
			varList = pa.db.assertByVarFirst
		}
	}
	conIdx := -1
	varIdx := -1
	scanStmt := statemNum - 1
	if useIndex {
		conIdx = sort.Search(len(conList), func(i int) bool { return conList[i] >= statemNum }) - 1
		varIdx = sort.Search(len(varList), func(i int) bool { return varList[i] >= statemNum }) - 1
	}

	mFirst, mSecond, mLast := TokenId(-1), TokenId(-1), TokenId(-1)
	if c0 >= 0 && int(c0) < nToks && mathToks[c0].TokenType == TokCon {
		mFirst = c0
		if len(mString) > 1 {
			c1 := mString[1]
			if c1 >= 0 && int(c1) < nToks && mathToks[c1].TokenType == TokCon {
				mSecond = c1
			}
		}
	}
	if cl := mString[len(mString)-1]; cl >= 0 && int(cl) < nToks && mathToks[cl].TokenType == TokCon {
		mLast = cl
	}
	mMask := pa.db.MathConstMask(mString)

	if len(pa.pfStates) < pa.pfDepth {
		grown := make([]UnifyState, pa.pfDepth)
		copy(grown, pa.pfStates)
		pa.pfStates = grown
	}
	stateVector := &pa.pfStates[pa.pfDepth-1]
	stateVector.Clear()
	for {
		var stmt StmtId
		if useIndex {
			if varIdx < 0 {
				if conIdx < 0 {
					break
				}
				stmt = conList[conIdx]
				conIdx--
			} else if conIdx < 0 {
				stmt = varList[varIdx]
				varIdx--
			} else if conList[conIdx] > varList[varIdx] {
				stmt = conList[conIdx]
				conIdx--
			} else {
				stmt = varList[varIdx]
				varIdx--
			}
		} else {
			if scanStmt < 1 {
				break
			}
			stmt = scanStmt
			scanStmt--
		}
		if pa.quickMatchWithMeta(&matchInfos[stmt], stmt, mString, mFirst, mSecond, mLast, mMask) == 0 {
			continue
		}
		if overrideFlag == 0 && pa.db.GetMarkupFlag(stmt, MarkupUsageDiscouraged) {
			continue
		}
		if !mathboxFlag && pa.InDiffMathboxesFn != nil && pa.InDiffMathboxesFn(stmt, statemNum) {
			continue
		}
		if noDistinct && len(pa.db.ReqDisjASpan(stmt)) > 0 {
			continue
		}

		stmtMath := pa.db.MathSpan(stmt)
		stmtReqHyps := pa.db.ReqHypSpan(stmt)
		stmtReqVars := pa.db.ReqVarSpan(stmt)
		schReqHyps := len(stmtReqHyps)

		skipStmt := false
		firstEHyp := true
		for _, hypStmt := range stmtReqHyps {
			if pa.db.Statements[hypStmt].Type != StmtE {
				continue
			}
			if pa.pfDepth > maxEDepth {
				skipStmt = true
				break
			}
			if firstEHyp {
				if len(pa.newVarMark) < len(pa.db.MathTokens) {
					pa.newVarMark = make([]uint32, len(pa.db.MathTokens))
				}
				pa.newVarGen++
				if pa.newVarGen == 0 {
					clear(pa.newVarMark)
					pa.newVarGen = 1
				}
				for _, v := range stmtReqVars {
					if v >= 0 && int(v) < len(pa.newVarMark) {
						pa.newVarMark[v] = pa.newVarGen
					}
				}
				for _, sym := range stmtMath {
					if sym >= 0 && int(sym) < len(pa.newVarMark) {
						pa.newVarMark[sym] = 0
					}
				}
				for _, v := range stmtReqVars {
					if v >= 0 && int(v) < len(pa.newVarMark) && pa.newVarMark[v] == pa.newVarGen {
						skipStmt = true
						break
					}
				}
				if skipStmt {
					break
				}
				firstEHyp = false
			}
		}
		if skipStmt || pa.lacksDummyVarMapping(stmt) {
			continue
		}

		for len(pa.pfFrames) < pa.pfDepth {
			pa.pfFrames = append(pa.pfFrames, pfFrame{})
		}
		frame := &pa.pfFrames[pa.pfDepth-1]
		frame.scheme = append(frame.scheme[:0], stmtMath...)
		scheme := frame.scheme
		pa.mapReqVarsToDummyVars(stmt, len(stmtReqVars))
		if pa.workerNeedsFallback {
			return nil
		}
		pa.applyDummyMap(scheme)

		if cap(frame.hypList) < schReqHyps {
			frame.hypList = make([]MathString, schReqHyps)
		} else {
			frame.hypList = frame.hypList[:schReqHyps]
		}
		if cap(frame.hypOrdMap) < schReqHyps {
			frame.hypOrdMap = make([]int, schReqHyps)
		} else {
			frame.hypOrdMap = frame.hypOrdMap[:schReqHyps]
		}
		if cap(frame.hypProofList) < schReqHyps {
			frame.hypProofList = make([]ProofString, schReqHyps)
		} else {
			frame.hypProofList = frame.hypProofList[:schReqHyps]
		}
		hypList := frame.hypList
		hypOrdMap := frame.hypOrdMap
		hypProofList := frame.hypProofList
		for hyp := 0; hyp < schReqHyps; hyp++ {
			hypList[hyp] = append(hypList[hyp][:0], pa.db.MathSpan(stmtReqHyps[hyp])...)
			pa.applyDummyMap(hypList[hyp])
			hypOrdMap[hyp] = hyp
		}

		pa.unifier.UnifTrialCount = 1
		reEntryFlag := false
		for {
			tmpFlag := pa.unifier.UnifyH(scheme, mString, stateVector, reEntryFlag)
			if tmpFlag == 0 {
				break
			}
			if tmpFlag == 2 {
				pa.io.Print("Unification timed out.  SET UNIFICATION_TIMEOUT larger for better results.\n")
				pa.unifier.UnifTrialCount = 1
				break
			}
			reEntryFlag = true

			breakFlag := false
			failedHyp := 0
			for hyp := 0; hyp < schReqHyps; hyp++ {
				mapped := hypOrdMap[hyp]
				var newVar bool
				frame.subst, newVar = pa.unifier.MakeSubstUnifInto(hypList[mapped], stateVector, frame.subst)
				if newVar {
					pa.io.Bug(1808)
					breakFlag = true
					failedHyp = hyp
					break
				}
				saveTrialCount := pa.unifier.UnifTrialCount
				hypProof := pa.ProveFloating(frame.subst, statemNum, maxEDepth, step, noDistinct, overrideFlag, mathboxFlag)
				pa.unifier.UnifTrialCount = saveTrialCount
				if len(hypProof) == 0 {
					breakFlag = true
					failedHyp = hyp
					break
				}
				hypProofList[mapped] = hypProof
			}

			if breakFlag {
				if pa.pfTrials > pa.UserMaxProveFloat {
					return nil
				}
				j := hypOrdMap[failedHyp]
				for i := failedHyp; i >= 1; i-- {
					hypOrdMap[i] = hypOrdMap[i-1]
				}
				hypOrdMap[0] = j
				continue
			}

			totalLen := 1
			for _, hp := range hypProofList {
				totalLen += len(hp)
			}
			proof := make(ProofString, 0, totalLen)
			for _, hp := range hypProofList {
				proof = append(proof, hp...)
			}

			if !pa.isMinimizeWorker && pa.db.GetMarkupFlag(stmt, MarkupUsageDiscouraged) {
				switch overrideFlag {
				case 0:
					pa.io.Bug(1869)
				case 2:
				case 1:
					pa.io.Print(">>> ?Warning: Overriding discouraged usage of statement \"%s\".\n",
						pa.db.StmtMeta[stmt].LabelName)
				default:
					pa.io.Bug(1870)
				}
			}
			if mathboxFlag && pa.InDiffMathboxesFn != nil && pa.InDiffMathboxesFn(stmt, pa.ActiveProveStmt()) {
				pa.pfSawMathbox = true
				mboxUser := ""
				if pa.GetMathboxUserFn != nil {
					mboxUser = pa.GetMathboxUserFn(stmt)
				}
				pa.io.PrintLongLine("Used \""+pa.db.StmtMeta[stmt].LabelName+"\" from the mathbox for "+mboxUser+".", "  ", " ")
			}
			proof = append(proof, stmt)
			return storeMemo(proof)
		}
	}
	return storeMemo(nil)
}

func (pa *ProofAssistant) quickMatchWithMeta(info *StmtMatchInfo, trialStmt StmtId, mString []TokenId, mFirst, mSecond, mLast TokenId, mMask uint64) byte {
	if info.MinLen == 0 {
		return 0
	}
	if mFirst >= 0 && info.FirstCon >= 0 && mFirst != info.FirstCon {
		return 0
	}
	if mSecond >= 0 && info.SecondCon >= 0 && mSecond != info.SecondCon {
		return 0
	}
	if mLast >= 0 && info.LastCon >= 0 && mLast != info.LastCon {
		return 0
	}
	if pa.unifier.MinSubstLen > 0 && len(mString) < int(info.MinLen) {
		return 0
	}
	if (info.ConstMask &^ mMask) != 0 {
		return 0
	}
	stmtMath := pa.db.MathSpan(trialStmt)
	nToks := len(pa.db.MathTokens)
	if len(pa.qmfMark) < nToks {
		pa.qmfMark = make([]uint32, nToks)
	}
	pa.qmfGen++
	if pa.qmfGen == 0 {
		clear(pa.qmfMark)
		pa.qmfGen = 1
	}
	gen := pa.qmfGen
	qmfMark := pa.qmfMark
	for _, sym := range stmtMath {
		if sym >= 0 && int(sym) < len(qmfMark) {
			qmfMark[sym] = gen
		}
	}
	for _, sym := range mString {
		if sym >= 0 && int(sym) < len(qmfMark) {
			qmfMark[sym] = 0
		}
	}
	mathToks := pa.db.MathTokens
	for _, sym := range stmtMath {
		if sym >= 0 && int(sym) < len(qmfMark) && mathToks[sym].TokenType == TokCon && qmfMark[sym] == gen {
			return 0
		}
	}
	return 1
}

func (pa *ProofAssistant) QuickMatchFilter(trialStmt StmtId, mString []TokenId, dummyVarFlag bool) byte {
	if trialStmt < 1 || trialStmt > pa.db.NumStatements || len(mString) == 0 {
		return 0
	}
	t := pa.db.Statements[trialStmt].Type
	if t != StmtP && t != StmtA {
		return 0
	}
	if pa.db.assertIndexReady {
		info := &pa.db.stmtMatchInfo[trialStmt]
		if info.MinLen == 0 {
			return 0
		}
		nToks := int(pa.db.NumMathTokens)
		mathToks := pa.db.MathTokens
		mFirst, mSecond, mLast := TokenId(-1), TokenId(-1), TokenId(-1)
		if c0 := mString[0]; c0 >= 0 && int(c0) < nToks && mathToks[c0].TokenType == TokCon {
			mFirst = c0
			if len(mString) > 1 {
				if c1 := mString[1]; c1 >= 0 && int(c1) < nToks && mathToks[c1].TokenType == TokCon {
					mSecond = c1
				}
			}
		}
		if cl := mString[len(mString)-1]; cl >= 0 && int(cl) < nToks && mathToks[cl].TokenType == TokCon {
			mLast = cl
		}
		if mFirst >= 0 && info.FirstCon >= 0 && mFirst != info.FirstCon {
			return 0
		}
		if mSecond >= 0 && info.SecondCon >= 0 && mSecond != info.SecondCon {
			return 0
		}
		if mLast >= 0 && info.LastCon >= 0 && mLast != info.LastCon {
			return 0
		}
		if pa.unifier.MinSubstLen > 0 && len(mString) < int(info.MinLen) {
			return 0
		}
		if !dummyVarFlag {
			mMask := pa.db.MathConstMask(mString)
			return pa.quickMatchWithMeta(info, trialStmt, mString, mFirst, mSecond, mLast, mMask)
		}
		return 1
	}
	stmtMath := pa.db.MathSpan(trialStmt)
	if len(stmtMath) == 0 {
		return 0
	}
	nToks := len(pa.db.MathTokens)
	isCon := func(tok TokenId) bool {
		return tok >= 0 && int(tok) < nToks && pa.db.MathTokens[tok].TokenType == TokCon
	}

	firstSym := TokenId(0)
	if isCon(mString[0]) {
		firstSym = mString[0]
	}
	secondSym := TokenId(0)
	if firstSym != 0 && len(mString) > 1 && isCon(mString[1]) {
		secondSym = mString[1]
	}
	lastSym := TokenId(0)
	if isCon(mString[len(mString)-1]) {
		lastSym = mString[len(mString)-1]
	}

	if firstSym != 0 && firstSym != stmtMath[0] && isCon(stmtMath[0]) {
		return 0
	}
	if secondSym != 0 && len(stmtMath) > 1 && secondSym != stmtMath[1] && isCon(stmtMath[0]) && isCon(stmtMath[1]) {
		return 0
	}
	if lastSym != 0 && lastSym != stmtMath[len(stmtMath)-1] && isCon(stmtMath[len(stmtMath)-1]) {
		return 0
	}

	if !dummyVarFlag {
		if len(pa.qmfMark) < nToks {
			pa.qmfMark = make([]uint32, nToks)
		}
		pa.qmfGen++
		if pa.qmfGen == 0 {
			clear(pa.qmfMark)
			pa.qmfGen = 1
		}
		gen := pa.qmfGen
		for _, sym := range stmtMath {
			if sym >= 0 && int(sym) < len(pa.qmfMark) {
				pa.qmfMark[sym] = gen
			}
		}
		for _, sym := range mString {
			if sym >= 0 && int(sym) < len(pa.qmfMark) {
				pa.qmfMark[sym] = 0
			}
		}
		for _, sym := range stmtMath {
			if isCon(sym) && pa.qmfMark[sym] == gen {
				return 0
			}
		}
	}
	return 1
}

func (pa *ProofAssistant) populateSol0(prvStatemNum StmtId, schReqHyps, schEHyps int,
	stateVector *UnifyState, entry *sol0Entry) {
	if len(entry.hyps) < schReqHyps {
		grown := make([]sol0Hyp, schReqHyps)
		copy(grown, entry.hyps)
		entry.hyps = grown
	}
	entry.impossible = false

	provReqHyps := pa.db.ReqHypSpan(prvStatemNum)
	reqHyps := len(provReqHyps)
	numDecl := int(pa.db.NumMathTokens)
	isVar := pa.db.TokenIsVar
	noDummySteps := len(pa.pipIdx.dummySteps) == 0
	minSubstPos := pa.unifier.MinSubstLen > 0
	mathToks := pa.db.MathTokens
	nToks := len(mathToks)
	isCon := func(tok TokenId) bool {
		return tok >= 0 && int(tok) < nToks && mathToks[tok].TokenType == TokCon
	}

	for hyp := 0; hyp < schReqHyps; hyp++ {
		mapped := pa.rsHypSortMap[hyp]
		s0 := &entry.hyps[hyp]
		s0.constMask = 0
		s0.prefLen = 0
		s0.sufLen = 0
		s0.groundBucket = nil
		s0.minStep = 0
		s0.maxStep = -1
		s0.ngBucket = nil
		s0.matchProvReqIdx = -1
		s0.dummyVarFlag = false
		s0.hasNgBucket = false

		var dummyVarFlag bool
		s0.subst, dummyVarFlag = pa.unifier.MakeSubstUnifInto(pa.rsHypList[mapped], stateVector, s0.subst)
		s0.dummyVarFlag = dummyVarFlag

		if !dummyVarFlag {
			for rIdx := 0; rIdx < reqHyps; rIdx++ {
				if slices.Equal(pa.db.MathSpan(provReqHyps[rIdx]), s0.subst) {
					s0.matchProvReqIdx = rIdx
					break
				}
			}
			if b := pa.pipIdx.targetSteps[hashMath(s0.subst)]; len(b) > 0 {
				s0.groundBucket = b
				s0.minStep = b[0]
				s0.maxStep = b[len(b)-1]
			}
			if hyp < schEHyps && s0.matchProvReqIdx < 0 && len(s0.groundBucket) == 0 {
				entry.impossible = true
				return
			}
		} else {
			s0.constMask = pa.db.MathConstMask(s0.subst)
			{
				sLen := len(s0.subst)
				numTok := pa.db.NumMathTokens
				p := 0
				for p < sLen && s0.subst[p] < numTok {
					p++
				}
				sf := 0
				for sf < sLen && s0.subst[sLen-1-sf] < numTok {
					sf++
				}
				s0.prefLen = p
				s0.sufLen = sf
			}
			if noDummySteps {
				bestSz := int(^uint(0) >> 1)
				for _, tok := range s0.subst {
					if tok < 0 || int(tok) >= numDecl || isVar[tok] != 0 {
						continue
					}
					b := pa.pipIdx.stepsByCon[tok]
					if len(b) < bestSz {
						bestSz = len(b)
						s0.ngBucket = b
						s0.hasNgBucket = true
						if bestSz == 0 {
							break
						}
					}
				}
			}
			if hyp == 0 && hyp < schEHyps && s0.hasNgBucket && len(s0.ngBucket) == 0 {
				anyReqHyp := false
				s0FirstCon := len(s0.subst) > 0 && isCon(s0.subst[0])
				for rIdx := 0; rIdx < reqHyps; rIdx++ {
					hSpan := pa.db.MathSpan(provReqHyps[rIdx])
					if minSubstPos && len(hSpan) < len(s0.subst) {
						continue
					}
					if s0FirstCon && len(hSpan) > 0 && isCon(hSpan[0]) && hSpan[0] != s0.subst[0] {
						continue
					}
					if (s0.constMask &^ pa.db.MathConstMask(hSpan)) != 0 {
						continue
					}
					anyReqHyp = true
					break
				}
				if !anyReqHyp {
					entry.impossible = true
					return
				}
			}
		}
	}
}

func (pa *ProofAssistant) tryMinimizeSolution(replStatemNum StmtId, prfStep, sublen int,
	provStmtNum StmtId, schReqHyps, schEHyps int,
	stateVector *UnifyState, cachedSol0 *sol0Entry) ProofString {
	scanUpperBound := prfStep
	scanLowerBound := scanUpperBound - sublen + 1
	replReqHyps := pa.db.ReqHypSpan(replStatemNum)
	provReqHyps := pa.db.ReqHypSpan(provStmtNum)
	reqHyps := len(provReqHyps)
	nToks := len(pa.db.MathTokens)
	numDecl := int(pa.db.NumMathTokens)
	numMathToks := pa.db.NumMathTokens
	isVar := pa.db.TokenIsVar
	noDummySteps := len(pa.pipIdx.dummySteps) == 0

	const (
		hypFresh          byte = 1
		hypReEntry        byte = 2
		hypFromProveFloat byte = 3
	)
	hypList := pa.rsHypList[:schReqHyps]
	hypSortMap := pa.rsHypSortMap[:schReqHyps]
	hypProofList := pa.rsHypProofs[:schReqHyps]
	hypStateVectorList := pa.rsHypState[:schReqHyps]
	hypReEntryFlagList := pa.rsHypReEntry[:schReqHyps]
	hypStepList := pa.rsHypStep[:schReqHyps]
	hypMakeSubstList := pa.rsHypSubst[:schReqHyps]
	hasFloatingProof := pa.rsHasFloat[:schReqHyps]
	for i := 0; i < schReqHyps; i++ {
		hypProofList[i] = nil
		hypStateVectorList[i].Clear()
		hypReEntryFlagList[i] = hypFresh
		hypStepList[i] = 0
		hypMakeSubstList[i] = hypMakeSubstList[i][:0]
		hasFloatingProof[i] = false
	}
	clearProofRefs := func() {
		for i := 0; i < schReqHyps; i++ {
			hypProofList[i] = nil
		}
	}

	noHypMatch := false
	pa.lastTryReachedF = schReqHyps == 0
	pa.lastTryHitTimeout = false
	for hyp := 0; hyp < schReqHyps; hyp++ {
		if hyp >= schEHyps {
			pa.lastTryReachedF = true
		}
		mapped := hypSortMap[hyp]
		var dummyVarFlag bool
		var hSubst MathString
		var hSubstMask uint64
		var hPrefLen, hSufLen int
		hasPrePrefSuf := false
		var groundBucket []int
		gMinStep := 0
		gMaxStep := -1
		gProvReqIdx := -2 // -2 = unknown (non-cached)
		var ngBucket []int32
		hasPreNgBucket := false

		if cachedSol0 != nil {
			s0 := &cachedSol0.hyps[hyp]
			dummyVarFlag = s0.dummyVarFlag
			if !dummyVarFlag {
				hSubst = s0.subst
				groundBucket = s0.groundBucket
				gMinStep = s0.minStep
				gMaxStep = s0.maxStep
				gProvReqIdx = s0.matchProvReqIdx
			} else {
				anyChain := false
				if hyp > 0 {
					for i := 0; i < hyp && i < schEHyps; i++ {
						if hasFloatingProof[i] {
							continue
						}
						mappedI := hypSortMap[i]
						if hypStateVectorList[mappedI].StackTop >= 0 {
							anyChain = true
							break
						}
					}
				}
				if !anyChain {
					hSubst = s0.subst
					hSubstMask = s0.constMask
					hPrefLen = s0.prefLen
					hSufLen = s0.sufLen
					hasPrePrefSuf = true
					ngBucket = s0.ngBucket
					hasPreNgBucket = s0.hasNgBucket
				} else {
					hypMakeSubstList[mapped] = append(hypMakeSubstList[mapped][:0], s0.subst...)
					for i := 0; i < hyp && i < schEHyps; i++ {
						if hasFloatingProof[i] {
							continue
						}
						mappedI := hypSortMap[i]
						if hypStateVectorList[mappedI].StackTop < 0 {
							continue
						}
						var tmpD bool
						pa.rsHypSubstTmp, tmpD = pa.unifier.MakeSubstUnifInto(hypMakeSubstList[mapped], &hypStateVectorList[mappedI], pa.rsHypSubstTmp)
						hypMakeSubstList[mapped], pa.rsHypSubstTmp = pa.rsHypSubstTmp, hypMakeSubstList[mapped]
						dummyVarFlag = tmpD
					}
					hSubst = hypMakeSubstList[mapped]
				}
			}
		} else {
			hypMakeSubstList[mapped], dummyVarFlag = pa.unifier.MakeSubstUnifInto(hypList[mapped], stateVector, hypMakeSubstList[mapped])
			if dummyVarFlag {
				for i := 0; i < hyp && i < schEHyps; i++ {
					if hasFloatingProof[i] {
						continue
					}
					mappedI := hypSortMap[i]
					if hypStateVectorList[mappedI].StackTop < 0 {
						continue
					}
					var tmpD bool
					pa.rsHypSubstTmp, tmpD = pa.unifier.MakeSubstUnifInto(hypMakeSubstList[mapped], &hypStateVectorList[mappedI], pa.rsHypSubstTmp)
					hypMakeSubstList[mapped], pa.rsHypSubstTmp = pa.rsHypSubstTmp, hypMakeSubstList[mapped]
					dummyVarFlag = tmpD
				}
			}
			hSubst = hypMakeSubstList[mapped]
		}

		hasFloatingProof[hyp] = false

		hType := pa.db.Statements[replReqHyps[mapped]].Type
		if hyp < schEHyps {
			if hType != StmtE {
				pa.io.Bug(1823)
			}
		} else if hType != StmtF {
			pa.io.Bug(1824)
		}

		foundTrialStepMatch := false
		reenterFFlag := false
		trialStep := 0
		switch hypReEntryFlagList[mapped] {
		case hypReEntry:
			trialStep = hypStepList[mapped]
			if hyp >= schEHyps || hasFloatingProof[hyp] {
				reenterFFlag = true
			}
		case hypFresh:
			trialStep = scanLowerBound - reqHyps
		case hypFromProveFloat:
			hypReEntryFlagList[mapped] = hypFresh
			reenterFFlag = true
			trialStep = scanUpperBound
		default:
			pa.io.Bug(1826)
		}

		isFresh := hypReEntryFlagList[mapped] == hypFresh
		useGroundBucket := !dummyVarFlag && isFresh
		groundBucketPos := 0
		groundSkipAll := false
		if useGroundBucket {
			if gProvReqIdx == -2 {
				if b := pa.pipIdx.targetSteps[hashMath(hSubst)]; len(b) > 0 {
					groundBucket = b
					gMinStep = b[0]
					gMaxStep = b[len(b)-1]
				}
			} else if gProvReqIdx >= 0 {
				trialStep = scanLowerBound - reqHyps + gProvReqIdx
			} else {
				trialStep = scanLowerBound
				if len(groundBucket) == 0 || gMaxStep < scanLowerBound || gMinStep >= scanUpperBound {
					groundSkipAll = true
				}
			}
			if !groundSkipAll && len(groundBucket) > 0 {
				if gMaxStep < scanLowerBound || gMinStep >= scanUpperBound {
					groundBucket = nil
				} else {
					groundBucketPos = sort.SearchInts(groundBucket, scanLowerBound)
				}
			}
		}

		useNgBucket := dummyVarFlag && noDummySteps && isFresh
		ngBucketPos := 0
		if useNgBucket {
			if !hasPreNgBucket {
				hSubstMask = pa.db.MathConstMask(hSubst)
				bestSz := int(^uint(0) >> 1)
				for _, tok := range hSubst {
					if tok < 0 || int(tok) >= numDecl || isVar[tok] != 0 {
						continue
					}
					b := pa.pipIdx.stepsByCon[tok]
					if len(b) < bestSz {
						bestSz = len(b)
						ngBucket = b
						if bestSz == 0 {
							break
						}
					}
				}
			}
			if len(ngBucket) > 0 {
				ngBucketPos, _ = slices.BinarySearch(ngBucket, int32(scanLowerBound))
			}
		}

		if !groundSkipAll {
			for ; trialStep < scanUpperBound; trialStep++ {
				if useGroundBucket && hypReEntryFlagList[mapped] == hypFresh && trialStep >= scanLowerBound {
					for groundBucketPos < len(groundBucket) && groundBucket[groundBucketPos] < trialStep {
						groundBucketPos++
					}
					if groundBucketPos >= len(groundBucket) || groundBucket[groundBucketPos] >= scanUpperBound {
						break
					}
					trialStep = groundBucket[groundBucketPos]
					groundBucketPos++
				} else if useNgBucket && hypReEntryFlagList[mapped] == hypFresh && trialStep >= scanLowerBound && ngBucket != nil {
					for ngBucketPos < len(ngBucket) && int(ngBucket[ngBucketPos]) < trialStep {
						ngBucketPos++
					}
					if ngBucketPos >= len(ngBucket) || int(ngBucket[ngBucketPos]) >= scanUpperBound {
						break
					}
					trialStep = int(ngBucket[ngBucketPos])
					ngBucketPos++
				}

				var hypTestPtr []TokenId
				hypOrSubproofFlag := false
				if trialStep < scanLowerBound {
					rIdx := trialStep - (scanLowerBound - reqHyps)
					hypTestPtr = pa.db.MathSpan(provReqHyps[rIdx])
				} else {
					hypOrSubproofFlag = true
					hypTestPtr = pa.Pip.Target[trialStep]
				}

				if !dummyVarFlag && !slices.Equal(hypTestPtr, hSubst) {
					continue
				}
				if len(hypTestPtr) > 0 && len(hSubst) > 0 {
					t0, s0 := hypTestPtr[0], hSubst[0]
					if t0 >= 0 && int(t0) < nToks && s0 >= 0 && int(s0) < nToks &&
						pa.db.MathTokens[t0].TokenType == TokCon && pa.db.MathTokens[s0].TokenType == TokCon &&
						t0 != s0 {
						continue
					}
				}

				if trialStep >= scanLowerBound && hypReEntryFlagList[mapped] == hypFresh {
					if pa.pipIdx.prevSameTarget[trialStep] >= scanLowerBound {
						continue
					}
				}

				if dummyVarFlag && hypReEntryFlagList[mapped] == hypFresh {
					if !hasPrePrefSuf {
						sLen := len(hSubst)
						p := 0
						for p < sLen && hSubst[p] < numMathToks {
							p++
						}
						sf := 0
						for sf < sLen && hSubst[sLen-1-sf] < numMathToks {
							sf++
						}
						hPrefLen = p
						hSufLen = sf
						hasPrePrefSuf = true
					}
					targetNoDummy := false
					if trialStep < scanLowerBound {
						targetNoDummy = !hasDummyVarToken(hypTestPtr, numMathToks)
					} else {
						targetNoDummy = !pa.pipIdx.stepHasDummy[trialStep]
					}
					if targetNoDummy {
						if pa.unifier.MinSubstLen > 0 && len(hypTestPtr) < len(hSubst) {
							continue
						}
						if hPrefLen > 0 && (len(hypTestPtr) < hPrefLen || !slices.Equal(hypTestPtr[:hPrefLen], hSubst[:hPrefLen])) {
							continue
						}
						if hSufLen > 0 && (len(hypTestPtr) < hSufLen || !slices.Equal(hypTestPtr[len(hypTestPtr)-hSufLen:], hSubst[len(hSubst)-hSufLen:])) {
							continue
						}
					}
					if useNgBucket && trialStep >= scanLowerBound {
						if uid := pa.pipIdx.stepUniqueId[trialStep]; uid >= 0 {
							if (hSubstMask &^ pa.pipIdx.uniqueConstMask[uid]) != 0 {
								continue
							}
						}
					}
				}

				var uFlag byte
				isGroundExact := !dummyVarFlag && hypReEntryFlagList[mapped] == hypFresh
				if isGroundExact {
					if trialStep < scanLowerBound {
						isGroundExact = !hasDummyVarToken(hypTestPtr, numMathToks)
					} else {
						isGroundExact = !pa.pipIdx.stepHasDummy[trialStep]
					}
				}
				hReEntry := hypReEntryFlagList[mapped] == hypReEntry
				if isGroundExact {
					hypStateVectorList[mapped].Clear()
					hypStateVectorList[mapped].StackTop = -1
					hypStateVectorList[mapped].Active = true
					uFlag = 1
				} else {
					pa.unifier.UnifTrialCount = 1
					if hypReEntryFlagList[mapped] != hypFresh && hypReEntryFlagList[mapped] != hypReEntry {
						pa.io.Bug(1851)
					}
					uFlag = pa.unifier.UnifyH(hSubst, hypTestPtr, &hypStateVectorList[mapped], hReEntry)
				}
				if uFlag == 0 || uFlag == 2 {
					if uFlag == 2 {
						pa.lastTryHitTimeout = true
						pa.io.Print("Unification timed out.  SET UNIFICATION_TIMEOUT larger for better results.\n")
						pa.unifier.UnifTrialCount = 1
						hypStateVectorList[mapped].Clear()
					}
					if !dummyVarFlag && hReEntry {
						trialStep = scanUpperBound - 1
					}
					hypReEntryFlagList[mapped] = hypFresh
					continue
				}
				if uFlag != 1 {
					pa.io.Bug(1828)
				}

				if hypReEntryFlagList[mapped] == hypFresh {
					dup := false
					if trialStep >= scanLowerBound {
						if pa.pipIdx.prevSameTarget[trialStep] >= scanLowerBound {
							dup = true
						} else if gProvReqIdx != -1 {
							for rIdx := 0; rIdx < reqHyps; rIdx++ {
								if slices.Equal(hypTestPtr, pa.db.MathSpan(provReqHyps[rIdx])) {
									dup = true
									break
								}
							}
						}
					} else {
						for i := scanLowerBound - reqHyps; i < trialStep; i++ {
							if slices.Equal(hypTestPtr, pa.db.MathSpan(provReqHyps[i-(scanLowerBound-reqHyps)])) {
								dup = true
								break
							}
						}
					}
					if dup {
						hypStateVectorList[mapped].Clear()
						continue
					}
				}

				hypReEntryFlagList[mapped] = hypReEntry
				hypStepList[mapped] = trialStep
				if !hypOrSubproofFlag {
					rIdx := trialStep - (scanLowerBound - reqHyps)
					hypProofList[mapped] = provReqHyps[rIdx : rIdx+1]
				} else {
					var spLen int
					if trialStep < len(pa.pipIdx.stepSublen) {
						spLen = pa.pipIdx.stepSublen[trialStep]
					} else {
						spLen = pa.SubproofLen(pa.Pip.Proof, trialStep)
					}
					hypProofList[mapped] = pa.Pip.Proof[trialStep-spLen+1 : trialStep+1]
				}
				foundTrialStepMatch = true
				break
			}
		}

		if !foundTrialStepMatch {
			if hyp >= schEHyps && !reenterFFlag && !hasDummyVarToken(hSubst, numMathToks) {
				saveTrialCount := pa.unifier.UnifTrialCount
				hypProof := pa.ProveFloating(hSubst, provStmtNum, 0, prfStep, false, 2, true)
				pa.unifier.UnifTrialCount = saveTrialCount
				if len(hypProof) > 0 {
					hypProofList[mapped] = hypProof
					foundTrialStepMatch = true
					hypReEntryFlagList[mapped] = hypFromProveFloat
					hasFloatingProof[hyp] = true
				}
			}
		}

		if !foundTrialStepMatch {
			if hyp == 0 {
				noHypMatch = true
				break
			}
			hyp -= 2
		}
	}

	if noHypMatch {
		clearProofRefs()
		return nil
	}

	totalLen := 1
	for hyp := 0; hyp < schReqHyps; hyp++ {
		if len(hypProofList[hyp]) == 0 {
			pa.io.Bug(1852)
		}
		totalLen += len(hypProofList[hyp])
	}
	proof := make(ProofString, 0, totalLen)
	for hyp := 0; hyp < schReqHyps; hyp++ {
		proof = append(proof, hypProofList[hyp]...)
		hypProofList[hyp] = nil
	}
	proof = append(proof, replStatemNum)
	return proof
}

// findMinimizeStep scans candidate steps for repStatemNum and returns the first
// valid replacement step (step >= 0) without mutating Pip.
func (pa *ProofAssistant) findMinimizeStep(repStatemNum, prvStatemNum StmtId, allowGrowthFlag bool) (int, int, ProofString) {
	return pa.findMinimizeStepCore(repStatemNum, prvStatemNum, allowGrowthFlag, nil)
}

func (pa *ProofAssistant) findMinimizeStepCore(repStatemNum, prvStatemNum StmtId, allowGrowthFlag bool, outBatch *[]MinimizeEdit) (int, int, ProofString) {
	if outBatch != nil {
		*outBatch = (*outBatch)[:0]
	}
	if repStatemNum < 1 || repStatemNum > pa.db.NumStatements {
		return -1, 0, nil
	}
	if !pa.isMinimizeWorker {
		pa.db.EnsureAssertionIndex()
	}
	repInfo := &pa.db.stmtMatchInfo[repStatemNum]
	if repInfo.MinLen == 0 || repInfo.LacksDummyMap {
		return -1, 0, nil
	}
	replReqHyps := pa.db.ReqHypSpan(repStatemNum)
	schReqHyps := len(replReqHyps)
	minReplLen := 1 + schReqHyps
	repFirst := repInfo.FirstCon
	repSecond := repInfo.SecondCon
	repLast := repInfo.LastCon
	repMask := repInfo.ConstMask
	repMinLen := int(repInfo.MinLen)
	minSubstPositive := pa.unifier.MinSubstLen > 0
	repFirstIsCon := repFirst >= 0

	plen := len(pa.Pip.Proof)
	if !pa.isMinimizeWorker {
		pa.ensurePipIndex()
	}
	idx := pa.pipIdx
	if outBatch != nil && (allowGrowthFlag || pa.isMinimizeWorker || len(idx.dummySteps) > 0) {
		outBatch = nil
	}
	canBatch := false
	type watchAncEntry struct {
		step int
		lo   int
	}
	var watchAnc []watchAncEntry
	maxAllowedStep := plen - 1
	if outBatch != nil {
		canBatch = true
		numDecl := len(pa.db.TokenIsVar)
		isVar := pa.db.TokenIsVar
		for _, hStmt := range replReqHyps {
			if hStmt < 1 || hStmt > pa.db.NumStatements {
				canBatch = false
				break
			}
			if pa.db.Statements[hStmt].Type != StmtE {
				continue
			}
			hMath := pa.db.MathSpan(hStmt)
			if len(hMath) == 0 || hMath[0] < 0 || int(hMath[0]) >= numDecl ||
				isVar[hMath[0]] != 0 || pa.db.IsFloatTypecode(hMath[0]) {
				canBatch = false
				break
			}
		}
	}
	popWatchAnc := func(curStep int) {
		for len(watchAnc) > 0 && curStep < watchAnc[len(watchAnc)-1].lo {
			watchAnc = watchAnc[:len(watchAnc)-1]
		}
	}
	pushWatchAnc := func(curStep, curSublen int) {
		popWatchAnc(curStep)
		if len(watchAnc) == 0 || watchAnc[len(watchAnc)-1].step != curStep {
			watchAnc = append(watchAnc, watchAncEntry{step: curStep, lo: curStep - curSublen + 1})
		}
	}
	const (
		acceptReject byte = iota
		acceptStopNow
		acceptContinueBatch
	)
	acceptProof := func(step, sublen int, cand ProofString, stepReachedF *bool) byte {
		if pa.workerNeedsFallback || (pa.isMinimizeWorker && pa.io.PrintString.Len() > 0) {
			if outBatch != nil {
				*outBatch = (*outBatch)[:0]
			}
			return acceptStopNow
		}
		if len(cand) > 0 && !slices.Contains(cand, ProofUnknown) && (sublen > len(cand) || allowGrowthFlag) {
			if outBatch != nil {
				lo := step - sublen + 1
				*outBatch = append(*outBatch, MinimizeEdit{Step: step, Lo: lo, NewSub: cand})
				popWatchAnc(step)
				if !canBatch || len(watchAnc) > 0 {
					return acceptStopNow
				}
				maxAllowedStep = lo - 1
				return acceptContinueBatch
			}
			return acceptStopNow
		}
		if outBatch != nil && (pa.lastTryReachedF || len(cand) > 0) {
			*stepReachedF = true
		}
		return acceptReject
	}
	numUnique := len(idx.uniqueTarget)
	if len(pa.stmtMatchStamp) < numUnique {
		pa.stmtMatchStamp = make([]uint32, numUnique)
		pa.stmtMatchVal = make([]uidState, numUnique)
		pa.stmtMatchSolIdx = make([]int32, numUnique)
	}
	pa.stmtMatchGen++
	if pa.stmtMatchGen == 0 {
		clear(pa.stmtMatchStamp)
		pa.stmtMatchGen = 1
	}
	gen := pa.stmtMatchGen
	stamp := pa.stmtMatchStamp
	cachedVal := pa.stmtMatchVal
	cachedSolIdx := pa.stmtMatchSolIdx
	pa.sol0PoolLen = 0

	theoremPrepared := false
	schEHyps := 0
	ensurePrepared := func() bool {
		if theoremPrepared {
			return true
		}
		reqVars := len(pa.db.ReqVarSpan(repStatemNum))
		replMath := pa.db.MathSpan(repStatemNum)
		pa.rsScheme = append(pa.rsScheme[:0], replMath...)
		pa.mapReqVarsToDummyVars(repStatemNum, reqVars)
		if pa.workerNeedsFallback {
			return false
		}
		pa.applyDummyMap(pa.rsScheme)

		if cap(pa.rsHypList) < schReqHyps {
			pa.rsHypList = make([]MathString, schReqHyps)
			pa.rsHypSortMap = make([]int, schReqHyps)
			pa.rsHypProofs = make([]ProofString, schReqHyps)
			pa.rsHypState = make([]UnifyState, schReqHyps)
			pa.rsHypReEntry = make([]byte, schReqHyps)
			pa.rsHypStep = make([]int, schReqHyps)
			pa.rsHypSubst = make([]MathString, schReqHyps)
			pa.rsHasFloat = make([]bool, schReqHyps)
			pa.rsTryLater = make([]bool, schReqHyps)
		}
		hypList := pa.rsHypList[:schReqHyps]
		hypSortMap := pa.rsHypSortMap[:schReqHyps]
		for hyp := 0; hyp < schReqHyps; hyp++ {
			hm := pa.db.MathSpan(replReqHyps[hyp])
			hypList[hyp] = append(hypList[hyp][:0], hm...)
			pa.applyDummyMap(hypList[hyp])
			hypSortMap[hyp] = hyp
		}
		schEHyps = 0
		for hyp := 0; hyp < schReqHyps; hyp++ {
			hStmt := replReqHyps[hypSortMap[hyp]]
			if pa.db.Statements[hStmt].Type == StmtE {
				hypSortMap[hyp], hypSortMap[schEHyps] = hypSortMap[schEHyps], hypSortMap[hyp]
				schEHyps++
			}
		}
		for hyp := 0; hyp < schEHyps; hyp++ {
			for i := hyp + 1; i < schEHyps; i++ {
				if len(hypList[hypSortMap[i]]) > len(hypList[hypSortMap[hyp]]) {
					hypSortMap[hyp], hypSortMap[i] = hypSortMap[i], hypSortMap[hyp]
				}
			}
		}
		theoremPrepared = true
		return true
	}

	repSpan := pa.db.MathSpan(repStatemNum)
	mci := pa.db.MinCandIdx()
	havePreRun := mci.Ready && int(repStatemNum) < len(mci.StmtRunMeta) && mci.StmtRunMeta[repStatemNum].Valid
	var repRunMeta *StmtRunMeta
	if havePreRun {
		repRunMeta = &mci.StmtRunMeta[repStatemNum]
	}
	useDepth := idx.bracketMatchOn && havePreRun && mci.BracketMatchOn
	var repDepthMask uint64
	if useDepth {
		repDepthMask = mci.StmtDepthMask[repStatemNum]
	}
	constRunsBuilt := havePreRun

	var rareConSteps []int32
	hasRareCon := false
	if !repInfo.LacksDummyMap {
		numDecl := int(pa.db.NumMathTokens)
		isVar := pa.db.TokenIsVar
		bestSz := int(^uint(0) >> 1)
		for _, tok := range repSpan {
			if tok < 0 || int(tok) >= numDecl || isVar[tok] != 0 {
				continue
			}
			maxSl := int(idx.maxSublenByCon[tok])
			if maxSl == 0 || (!allowGrowthFlag && maxSl <= minReplLen) {
				return -1, 0, nil
			}
			bucket := idx.stepsByCon[tok]
			if len(bucket) < bestSz {
				bestSz = len(bucket)
				rareConSteps = bucket
				hasRareCon = true
			}
		}
	}

	var conSteps, varSteps []int
	rareIdx := len(rareConSteps)
	if !hasRareCon && repFirstIsCon {
		conSteps = idx.stepsByFirstCon[repFirst]
		varSteps = idx.stepsByVarFirst
	}
	ci, vi := 0, 0
	scanStep := plen - 1
	for {
		var step int
		if hasRareCon {
			if rareIdx == 0 {
				break
			}
			rareIdx--
			step = int(rareConSteps[rareIdx])
		} else if repFirstIsCon {
			if vi >= len(varSteps) {
				if ci >= len(conSteps) {
					break
				}
				step = conSteps[ci]
				ci++
			} else if ci >= len(conSteps) {
				step = varSteps[vi]
				vi++
			} else if conSteps[ci] > varSteps[vi] {
				step = conSteps[ci]
				ci++
			} else {
				step = varSteps[vi]
				vi++
			}
		} else {
			if scanStep < 0 {
				break
			}
			step = scanStep
			scanStep--
			if idx.stepHasDummy[step] {
				continue
			}
		}

		if outBatch != nil {
			if step > maxAllowedStep {
				continue
			}
			popWatchAnc(step)
		}

		sublen := idx.stepSublen[step]
		if !allowGrowthFlag && sublen <= minReplLen {
			continue
		}
		if allowGrowthFlag && pa.Pip.Proof[step] == repStatemNum {
			continue
		}

		uid := idx.stepUniqueId[step]
		if !idx.stepHasDummy[step] && uid >= 0 && len(pa.Pip.User[step]) == 0 {
			target := idx.uniqueTarget[uid]
			if stamp[uid] != gen {
				uf := idx.uniqueFirstCon[uid]
				us := idx.uniqueSecondCon[uid]
				ul := idx.uniqueLastCon[uid]
				uMask := idx.uniqueConstMask[uid]
				if (uf >= 0 && repFirst >= 0 && uf != repFirst) ||
					(us >= 0 && repSecond >= 0 && us != repSecond) ||
					(ul >= 0 && repLast >= 0 && ul != repLast) ||
					(minSubstPositive && len(target) < repMinLen) ||
					(repMask&^uMask) != 0 ||
					(useDepth && (repDepthMask&^idx.uniqueDepthMask[uid]) != 0) {
					stamp[uid] = gen
					cachedVal[uid] = uidNoMatch
					cachedSolIdx[uid] = -1
					continue
				}
				runsOk := false
				if havePreRun {
					var tDepths []uint16
					if useDepth {
						dOff := idx.uniqueTokDepthOff[uid]
						dEnd := idx.uniqueTokDepthOff[uid+1]
						tDepths = idx.uniqueTokDepthPool[dOff:dEnd]
					}
					runsOk = matchConstRunsRaw(repSpan,
						mci.RunPool[repRunMeta.RunOff:repRunMeta.RunOff+repRunMeta.RunLen],
						repRunMeta.TrailingVars, repRunMeta.TotalVars, repRunMeta.TotalConsts,
						target, tDepths, pa.unifier.MinSubstLen)
				} else {
					if !constRunsBuilt {
						buildConstRuns(pa.db, repSpan, &pa.minConstRuns)
						constRunsBuilt = true
					}
					runsOk = matchConstRuns(repSpan, &pa.minConstRuns, target, pa.unifier.MinSubstLen)
				}
				if !runsOk {
					stamp[uid] = gen
					cachedVal[uid] = uidNoMatch
					cachedSolIdx[uid] = -1
					continue
				}
				if !ensurePrepared() {
					if outBatch != nil {
						*outBatch = (*outBatch)[:0]
						return -1, 0, nil
					}
					return step, sublen, nil
				}
				pa.unifier.UnifTrialCount = 1
				r0 := pa.unifier.UnifyH(pa.rsScheme, target, &pa.rsState, false)
				if r0 == 0 {
					stamp[uid] = gen
					cachedVal[uid] = uidNoMatch
					cachedSolIdx[uid] = -1
					continue
				}
				if r0 == 2 {
					if outBatch != nil {
						canBatch = false
						if len(*outBatch) > 0 {
							return -1, 0, nil
						}
					}
					pa.io.Print("Unification timed out.  Larger SET UNIFICATION_TIMEOUT may improve results.\n")
					pa.unifier.UnifTrialCount = 1
					stamp[uid] = gen
					cachedVal[uid] = uidSol0Timeout
					cachedSolIdx[uid] = -1
					if pa.workerNeedsFallback || (pa.isMinimizeWorker && pa.io.PrintString.Len() > 0) {
						return step, sublen, nil
					}
					continue
				}

				willRevisit := idx.prevSameTarget[step] >= 0
				if !willRevisit {
					stepReachedF := false
					r := byte(1)
					for r == 1 {
						newSub := pa.tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum, schReqHyps, schEHyps, &pa.rsState, nil)
						if pa.lastTryHitTimeout {
							canBatch = false
							if outBatch != nil && len(*outBatch) > 0 {
								return -1, 0, nil
							}
						}
						ar := acceptProof(step, sublen, newSub, &stepReachedF)
						if ar == acceptStopNow {
							if outBatch != nil {
								return -1, 0, nil
							}
							return step, sublen, newSub
						}
						if ar == acceptContinueBatch {
							r = 0
							break
						}
						r = pa.unifier.UnifyH(pa.rsScheme, target, &pa.rsState, true)
					}
					if r == 2 {
						if outBatch != nil {
							canBatch = false
							if len(*outBatch) > 0 {
								return -1, 0, nil
							}
						}
						pa.io.Print("Unification timed out.  Larger SET UNIFICATION_TIMEOUT may improve results.\n")
						pa.unifier.UnifTrialCount = 1
						if pa.workerNeedsFallback || (pa.isMinimizeWorker && pa.io.PrintString.Len() > 0) {
							return step, sublen, nil
						}
					}
					if outBatch != nil && stepReachedF && (len(*outBatch) == 0 || (*outBatch)[len(*outBatch)-1].Step != step) {
						pushWatchAnc(step, sublen)
					}
					continue
				}

				entryIdx := int32(pa.sol0PoolLen)
				if pa.sol0PoolLen >= len(pa.sol0Pool) {
					pa.sol0Pool = append(pa.sol0Pool, sol0Entry{})
				}
				entry := &pa.sol0Pool[entryIdx]
				pa.populateSol0(prvStatemNum, schReqHyps, schEHyps, &pa.rsState, entry)
				stamp[uid] = gen

				if entry.impossible {
					// Do not advance sol0PoolLen: recycle slot immediately.
					for j := range entry.hyps {
						entry.hyps[j].groundBucket = nil
						entry.hyps[j].ngBucket = nil
					}
					cachedSolIdx[uid] = -1
					r := pa.unifier.UnifyH(pa.rsScheme, target, &pa.rsState, true)
					if r == 0 {
						cachedVal[uid] = uidSol0ImpExhausted
						continue
					}
					cachedVal[uid] = uidSol0ImpHasMore
					stepReachedF := false
					for r == 1 {
						newSub := pa.tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum, schReqHyps, schEHyps, &pa.rsState, nil)
						if pa.lastTryHitTimeout {
							canBatch = false
							if outBatch != nil && len(*outBatch) > 0 {
								return -1, 0, nil
							}
						}
						ar := acceptProof(step, sublen, newSub, &stepReachedF)
						if ar == acceptStopNow {
							if outBatch != nil {
								return -1, 0, nil
							}
							return step, sublen, newSub
						}
						if ar == acceptContinueBatch {
							r = 0
							break
						}
						r = pa.unifier.UnifyH(pa.rsScheme, target, &pa.rsState, true)
					}
					if r == 2 {
						if outBatch != nil {
							canBatch = false
							if len(*outBatch) > 0 {
								return -1, 0, nil
							}
						}
						pa.io.Print("Unification timed out.  Larger SET UNIFICATION_TIMEOUT may improve results.\n")
						pa.unifier.UnifTrialCount = 1
						if pa.workerNeedsFallback || (pa.isMinimizeWorker && pa.io.PrintString.Len() > 0) {
							return step, sublen, nil
						}
					}
					if outBatch != nil && stepReachedF && (len(*outBatch) == 0 || (*outBatch)[len(*outBatch)-1].Step != step) {
						pushWatchAnc(step, sublen)
					}
					continue
				}

				pa.sol0PoolLen++
				cachedSolIdx[uid] = entryIdx
				cachedVal[uid] = uidSol0HasMore

				stepReachedF := false
				newSub := pa.tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum, schReqHyps, schEHyps, &pa.rsState, entry)
				if pa.lastTryHitTimeout {
					canBatch = false
					if outBatch != nil && len(*outBatch) > 0 {
						return -1, 0, nil
					}
				}
				ar := acceptProof(step, sublen, newSub, &stepReachedF)
				if ar == acceptStopNow {
					if outBatch != nil {
						return -1, 0, nil
					}
					return step, sublen, newSub
				}
				if ar == acceptContinueBatch {
					continue
				}

				r := pa.unifier.UnifyH(pa.rsScheme, target, &pa.rsState, true)
				if r == 0 {
					cachedVal[uid] = uidSol0Exhausted
					if outBatch != nil && stepReachedF {
						pushWatchAnc(step, sublen)
					}
					continue
				}
				cachedVal[uid] = uidSol0HasMore
				for r == 1 {
					newSub := pa.tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum, schReqHyps, schEHyps, &pa.rsState, nil)
					if pa.lastTryHitTimeout {
						canBatch = false
						if outBatch != nil && len(*outBatch) > 0 {
							return -1, 0, nil
						}
					}
					ar := acceptProof(step, sublen, newSub, &stepReachedF)
					if ar == acceptStopNow {
						if outBatch != nil {
							return -1, 0, nil
						}
						return step, sublen, newSub
					}
					if ar == acceptContinueBatch {
						r = 0
						break
					}
					r = pa.unifier.UnifyH(pa.rsScheme, target, &pa.rsState, true)
				}
				if r == 2 {
					if outBatch != nil {
						canBatch = false
						if len(*outBatch) > 0 {
							return -1, 0, nil
						}
					}
					pa.io.Print("Unification timed out.  Larger SET UNIFICATION_TIMEOUT may improve results.\n")
					pa.unifier.UnifTrialCount = 1
					if pa.workerNeedsFallback || (pa.isMinimizeWorker && pa.io.PrintString.Len() > 0) {
						return step, sublen, nil
					}
				}
				if outBatch != nil && stepReachedF && (len(*outBatch) == 0 || (*outBatch)[len(*outBatch)-1].Step != step) {
					pushWatchAnc(step, sublen)
				}
				continue
			}

			st := cachedVal[uid]
			if st == uidNoMatch || st == uidSol0ImpExhausted {
				continue
			}
			if st == uidSol0Timeout {
				if outBatch != nil {
					canBatch = false
					if len(*outBatch) > 0 {
						return -1, 0, nil
					}
				}
				pa.io.Print("Unification timed out.  Larger SET UNIFICATION_TIMEOUT may improve results.\n")
				pa.unifier.UnifTrialCount = 1
				if pa.workerNeedsFallback || (pa.isMinimizeWorker && pa.io.PrintString.Len() > 0) {
					return step, sublen, nil
				}
				continue
			}
			stepReachedF := false
			if st != uidSol0ImpHasMore {
				entry := &pa.sol0Pool[cachedSolIdx[uid]]
				newSub := pa.tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum, schReqHyps, schEHyps, &pa.rsState, entry)
				if pa.lastTryHitTimeout {
					canBatch = false
					if outBatch != nil && len(*outBatch) > 0 {
						return -1, 0, nil
					}
				}
				ar := acceptProof(step, sublen, newSub, &stepReachedF)
				if ar == acceptStopNow {
					if outBatch != nil {
						return -1, 0, nil
					}
					return step, sublen, newSub
				}
				if ar == acceptContinueBatch {
					continue
				}
				if st == uidSol0Exhausted {
					if outBatch != nil && stepReachedF {
						pushWatchAnc(step, sublen)
					}
					continue
				}
			}

			pa.unifier.UnifTrialCount = 1
			r := pa.unifier.UnifyH(pa.rsScheme, target, &pa.rsState, false)
			if r == 1 {
				r = pa.unifier.UnifyH(pa.rsScheme, target, &pa.rsState, true)
				for r == 1 {
					newSub := pa.tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum, schReqHyps, schEHyps, &pa.rsState, nil)
					if pa.lastTryHitTimeout {
						canBatch = false
						if outBatch != nil && len(*outBatch) > 0 {
							return -1, 0, nil
						}
					}
					ar := acceptProof(step, sublen, newSub, &stepReachedF)
					if ar == acceptStopNow {
						if outBatch != nil {
							return -1, 0, nil
						}
						return step, sublen, newSub
					}
					if ar == acceptContinueBatch {
						r = 0
						break
					}
					r = pa.unifier.UnifyH(pa.rsScheme, target, &pa.rsState, true)
				}
			}
			if r == 2 {
				if outBatch != nil {
					canBatch = false
					if len(*outBatch) > 0 {
						return -1, 0, nil
					}
				}
				pa.io.Print("Unification timed out.  Larger SET UNIFICATION_TIMEOUT may improve results.\n")
				pa.unifier.UnifTrialCount = 1
				if pa.workerNeedsFallback || (pa.isMinimizeWorker && pa.io.PrintString.Len() > 0) {
					return step, sublen, nil
				}
			}
			if outBatch != nil && stepReachedF && (len(*outBatch) == 0 || (*outBatch)[len(*outBatch)-1].Step != step) {
				pushWatchAnc(step, sublen)
			}
			continue
		}

		if outBatch != nil {
			canBatch = false
		}
		match := pa.CheckStmtMatch(repStatemNum, step)
		if match == 0 {
			continue
		}
		newSub := pa.ReplaceStatement(repStatemNum, step, prvStatemNum, true, false, false, 0, 2, true)
		stepReachedF := false
		ar := acceptProof(step, sublen, newSub, &stepReachedF)
		if ar == acceptStopNow {
			if outBatch != nil {
				return -1, 0, nil
			}
			return step, sublen, newSub
		}
		if ar == acceptContinueBatch {
			continue
		}
		if outBatch != nil && stepReachedF {
			pushWatchAnc(step, sublen)
		}
	}
	return -1, 0, nil
}

// ScreenCandidate performs a read-only speculative check for repStatemNum in worker mode.
// It returns true if repStatemNum can shorten the proof or would emit a diagnostic.
// PipIdxSnapshot returns the current valid immutable pipIndex pointer (or nil).
func (pa *ProofAssistant) PipIdxSnapshot() *pipIndex {
	if pa.pipIndexValid {
		pa.pipIdxShared = true
		return pa.pipIdx
	}
	return nil
}

// RestorePipIndexSnapshot restores a previously saved immutable pipIndex snapshot.
func (pa *ProofAssistant) RestorePipIndexSnapshot(snap *pipIndex) {
	pa.pipIdx = snap
	pa.pipIndexValid = snap != nil
	if snap != nil && pa.pipIdxPool == snap {
		pa.pipIdxShared = true
	}
}

// MinimizeEdit holds one non-overlapping replacement collected during a right-to-left batch scan.
type MinimizeEdit struct {
	Step   int
	Lo     int
	NewSub ProofString
}

// FindMinimizeBatch scans pip right-to-left and collects independent shrinking replacements.
func (pa *ProofAssistant) FindMinimizeBatch(repStatemNum, prvStatemNum StmtId) []MinimizeEdit {
	var edits []MinimizeEdit
	pa.findMinimizeStepCore(repStatemNum, prvStatemNum, false, &edits)
	return edits
}

func (pa *ProofAssistant) applyMinimizeBatch(edits []MinimizeEdit) {
	if len(edits) == 0 {
		return
	}
	oldPlen := len(pa.Pip.Proof)
	type assignRange struct {
		start int
		len   int
	}
	assignRanges := make([]assignRange, 0, len(edits))
	readPos := 0
	writePos := 0
	for ri := len(edits) - 1; ri >= 0; ri-- {
		e := &edits[ri]
		if pa.Pip.Proof[e.Step] == ProofUnknown {
			pa.io.Bug(1831)
		}
		newLen := len(e.NewSub)
		if writePos != readPos && e.Lo > readPos {
			for p := readPos; p < e.Lo; p++ {
				wp := writePos + (p - readPos)
				pa.Pip.Proof[wp] = pa.Pip.Proof[p]
				pa.Pip.Target[wp] = pa.Pip.Target[p]
				pa.Pip.Source[wp] = pa.Pip.Source[p]
				pa.Pip.User[wp] = pa.Pip.User[p]
			}
		}
		writePos += e.Lo - readPos
		savedTarget := pa.Pip.Target[e.Step]
		savedUser := pa.Pip.User[e.Step]
		insStart := writePos
		for j := 0; j < newLen; j++ {
			wp := insStart + j
			pa.Pip.Proof[wp] = e.NewSub[j]
			pa.Pip.Source[wp] = nil
			if j+1 < newLen {
				pa.Pip.Target[wp] = nil
				pa.Pip.User[wp] = nil
			} else {
				pa.Pip.Target[wp] = savedTarget
				pa.Pip.User[wp] = savedUser
			}
		}
		assignRanges = append(assignRanges, assignRange{start: insStart, len: newLen})
		writePos += newLen
		readPos = e.Step + 1
	}
	if writePos != readPos && readPos < oldPlen {
		for p := readPos; p < oldPlen; p++ {
			wp := writePos + (p - readPos)
			pa.Pip.Proof[wp] = pa.Pip.Proof[p]
			pa.Pip.Target[wp] = pa.Pip.Target[p]
			pa.Pip.Source[wp] = pa.Pip.Source[p]
			pa.Pip.User[wp] = pa.Pip.User[p]
		}
	}
	writePos += oldPlen - readPos
	clear(pa.Pip.Target[writePos:])
	clear(pa.Pip.Source[writePos:])
	clear(pa.Pip.User[writePos:])
	pa.Pip.Proof = pa.Pip.Proof[:writePos]
	pa.Pip.Target = pa.Pip.Target[:writePos]
	pa.Pip.Source = pa.Pip.Source[:writePos]
	pa.Pip.User = pa.Pip.User[:writePos]
	pa.InvalidatePipIndex()
	for _, ar := range assignRanges {
		pa.AssignKnownSteps(ar.start, ar.len)
		if pa.workerNeedsFallback {
			return
		}
	}
}

// MinimizeProofWithBatch applies initialBatch and continues batch-minimizing until fixed point.
func (pa *ProofAssistant) MinimizeProofWithBatch(repStatemNum, prvStatemNum StmtId, initialBatch []MinimizeEdit) bool {
	if repStatemNum < 1 || repStatemNum > pa.db.NumStatements {
		return false
	}
	if len(initialBatch) == 0 {
		return pa.MinimizeProofWithFirstHit(repStatemNum, prvStatemNum, false, MinimizeHit{})
	}
	pa.db.EnsureAssertionIndex()
	repInfo := &pa.db.stmtMatchInfo[repStatemNum]
	if repInfo.MinLen == 0 || repInfo.LacksDummyMap {
		return false
	}
	pa.applyMinimizeBatch(initialBatch)
	if pa.workerNeedsFallback {
		return false
	}
	for {
		pa.ensurePipIndex()
		if len(pa.pipIdx.dummySteps) == 0 {
			batch := pa.FindMinimizeBatch(repStatemNum, prvStatemNum)
			if pa.workerNeedsFallback {
				return false
			}
			if len(batch) == 0 {
				break
			}
			pa.applyMinimizeBatch(batch)
			if pa.workerNeedsFallback {
				return false
			}
			continue
		}
		step, sublen, newSub := pa.findMinimizeStep(repStatemNum, prvStatemNum, false)
		if pa.workerNeedsFallback {
			return false
		}
		if step < 0 {
			break
		}
		if pa.Pip.Proof[step] == ProofUnknown {
			pa.io.Bug(1831)
		} else {
			pa.DeleteSubProof(step)
		}
		insertStep := step - sublen + 1
		pa.AddSubProof(newSub, insertStep)
		pa.AssignKnownSteps(insertStep, len(newSub))
		if pa.workerNeedsFallback {
			return false
		}
	}
	return true
}

// MinimizeHit holds a pre-computed first replacement returned by ScreenCandidateHit.
type MinimizeHit struct {
	Valid  bool
	Step   int
	Sublen int
	NewSub ProofString
}

// ScreenCandidate performs a read-only speculative check for repStatemNum in worker mode.
// It returns true if repStatemNum can shorten the proof or would emit a diagnostic.
func (pa *ProofAssistant) ScreenCandidate(repStatemNum, prvStatemNum StmtId) bool {
	ok, _ := pa.ScreenCandidateHit(repStatemNum, prvStatemNum)
	return ok
}

// ScreenCandidateHit performs a read-only speculative check and returns the winning replacement.
func (pa *ProofAssistant) ScreenCandidateHit(repStatemNum, prvStatemNum StmtId) (bool, MinimizeHit) {
	if repStatemNum < 1 || repStatemNum > pa.db.NumStatements {
		return false, MinimizeHit{}
	}
	repInfo := &pa.db.stmtMatchInfo[repStatemNum]
	if repInfo.MinLen == 0 || repInfo.LacksDummyMap {
		return false, MinimizeHit{}
	}
	pa.workerNeedsFallback = false
	pa.io.PrintString.Reset()
	step, sublen, newSub := pa.findMinimizeStep(repStatemNum, prvStatemNum, false)
	if step < 0 {
		return false, MinimizeHit{}
	}
	if len(newSub) > 0 && !pa.workerNeedsFallback && pa.io.PrintString.Len() == 0 {
		return true, MinimizeHit{Valid: true, Step: step, Sublen: sublen, NewSub: newSub}
	}
	return pa.workerNeedsFallback || pa.io.PrintString.Len() > 0, MinimizeHit{}
}

// MinimizeProof tries to shorten the in-progress proof by replacing subproofs
// with repStatemNum. It reports whether the proof was modified.
func (pa *ProofAssistant) MinimizeProof(repStatemNum, prvStatemNum StmtId, allowGrowthFlag bool) bool {
	return pa.MinimizeProofWithFirstHit(repStatemNum, prvStatemNum, allowGrowthFlag, MinimizeHit{})
}

// FindMinimizeStep scans pip for a single replacement step without modifying pip.
func (pa *ProofAssistant) FindMinimizeStep(repStatemNum, prvStatemNum StmtId, allowGrowthFlag bool) (int, int, ProofString) {
	return pa.findMinimizeStep(repStatemNum, prvStatemNum, allowGrowthFlag)
}

// MinimizeProofWithFirstHit applies an optional precomputed first hit before continuing to scan.
func (pa *ProofAssistant) MinimizeProofWithFirstHit(repStatemNum, prvStatemNum StmtId, allowGrowthFlag bool, firstHit MinimizeHit) bool {
	if repStatemNum < 1 || repStatemNum > pa.db.NumStatements {
		return false
	}
	pa.db.EnsureAssertionIndex()
	repInfo := &pa.db.stmtMatchInfo[repStatemNum]
	if repInfo.MinLen == 0 || repInfo.LacksDummyMap {
		return false
	}
	startingPlen := 0
	if allowGrowthFlag {
		startingPlen = len(pa.Pip.Proof)
	}
	changed := false
	usedFirst := false
	for {
		plen := len(pa.Pip.Proof)
		var step, sublen int
		var newSub ProofString
		if !usedFirst && firstHit.Valid && len(firstHit.NewSub) > 0 {
			usedFirst = true
			step = firstHit.Step
			sublen = firstHit.Sublen
			newSub = firstHit.NewSub
		} else if !allowGrowthFlag {
			pa.ensurePipIndex()
			if len(pa.pipIdx.dummySteps) == 0 {
				batch := pa.FindMinimizeBatch(repStatemNum, prvStatemNum)
				if pa.workerNeedsFallback {
					return false
				}
				if len(batch) == 0 {
					break
				}
				pa.applyMinimizeBatch(batch)
				if pa.workerNeedsFallback {
					return false
				}
				changed = true
				continue
			}
			step, sublen, newSub = pa.findMinimizeStep(repStatemNum, prvStatemNum, false)
			if pa.workerNeedsFallback {
				return false
			}
			if step < 0 {
				break
			}
		} else {
			step, sublen, newSub = pa.findMinimizeStep(repStatemNum, prvStatemNum, allowGrowthFlag)
			if pa.workerNeedsFallback {
				return false
			}
			if step < 0 {
				break
			}
		}
		if pa.Pip.Proof[step] == ProofUnknown {
			if !allowGrowthFlag {
				pa.io.Bug(1831)
			}
		} else {
			pa.DeleteSubProof(step)
		}
		insertStep := step - sublen + 1
		pa.AddSubProof(newSub, insertStep)
		pa.AssignKnownSteps(insertStep, len(newSub))
		if pa.workerNeedsFallback {
			return false
		}
		changed = true
		if allowGrowthFlag && plen > maxGrowthFactor*startingPlen {
			pa.io.Print("Suppressed excessive MAY_GROW growth.\n")
			break
		}
	}
	return changed
}

func (pa *ProofAssistant) InitStep(step int) {
	if step < 0 || step >= len(pa.Pip.Proof) {
		return
	}
	stmt := pa.Pip.Proof[step]
	if stmt < 0 {
		if stmt == ProofUnknown {
			pa.Pip.Source[step] = nil
		} else {
			pa.io.Print("step %d stmt %d\n", step, stmt)
			pa.io.Bug(1809)
		}
		return
	}
	if stmt < 1 || stmt > pa.db.NumStatements {
		return
	}
	t := pa.db.Statements[stmt].Type
	pa.Pip.Source[step] = slices.Clone(pa.db.MathSpan(stmt))
	if t == StmtE || t == StmtF {
		return
	}

	reqHyps := pa.db.ReqHypSpan(stmt)
	numHyps := len(reqHyps)
	reqHypPos := make([]int, numHyps)
	pos := step - 1
	for hyp := numHyps - 1; hyp >= 0; hyp-- {
		if pos < 0 || pos >= len(pa.Pip.Target) {
			break
		}
		reqHypPos[hyp] = pos
		pa.Pip.Target[pos] = slices.Clone(pa.db.MathSpan(reqHyps[hyp]))
		if hyp > 0 {
			pos -= pa.SubproofLen(pa.Pip.Proof, pos)
		}
	}
	if pa.lacksDummyVarMapping(stmt) {
		return
	}
	reqVars := len(pa.db.ReqVarSpan(stmt))
	pa.mapReqVarsToDummyVars(stmt, reqVars)
	if pa.workerNeedsFallback {
		return
	}
	pa.applyDummyMap(pa.Pip.Source[step])
	for hyp := 0; hyp < numHyps; hyp++ {
		hPos := reqHypPos[hyp]
		if hPos >= 0 && hPos < len(pa.Pip.Target) {
			pa.applyDummyMap(pa.Pip.Target[hPos])
		}
	}
	pa.PipDummyVars += TokenId(reqVars)
	pa.InvalidatePipIndex()
}

func (pa *ProofAssistant) AssignKnownSubProofs() {
	plen := len(pa.Pip.Proof)
	for pos := plen - 1; pos >= 0; pos-- {
		subplen := pa.SubproofLen(pa.Pip.Proof, pos)
		if !slices.Contains(pa.Pip.Proof[pos-subplen+1:pos+1], ProofUnknown) {
			pa.AssignKnownSteps(pos-subplen+1, subplen)
			pos = pos - subplen + 1
		}
	}
}

func (pa *ProofAssistant) AssignKnownSteps(startStep, sbProofLen int) {
	if sbProofLen <= 0 || startStep < 0 || startStep+sbProofLen > len(pa.Pip.Proof) {
		return
	}
	stack := make([]int, 0, sbProofLen)
	var instance, scheme, assertion MathString
	var stateVector UnifyState
	sep := pa.db.NumMathTokens

	assignTargets := func() {
		for pos := startStep; pos < startStep+sbProofLen-1; pos++ {
			pa.Pip.Target[pos] = pa.Pip.Source[pos]
		}
	}

	for pos := startStep; pos < startStep+sbProofLen; pos++ {
		stmt := pa.Pip.Proof[pos]
		if stmt <= 0 {
			if stmt != ProofUnknown {
				pa.io.Bug(1810)
			} else {
				pa.io.Bug(1830)
			}
			assignTargets()
			return
		}
		t := pa.db.Statements[stmt].Type
		if t == StmtE || t == StmtF {
			pa.Pip.Source[pos] = pa.db.MathSpan(stmt)
			stack = append(stack, pos)
			continue
		}
		reqHyps := pa.db.ReqHypSpan(stmt)
		numHyps := len(reqHyps)
		if len(stack) < numHyps {
			pa.io.Bug(1850)
			assignTargets()
			return
		}

		instance = instance[:0]
		instance = append(instance, sep)
		for k := len(stack) - numHyps; k < len(stack); k++ {
			instance = append(instance, pa.Pip.Source[stack[k]]...)
			instance = append(instance, sep)
		}

		scheme = scheme[:0]
		scheme = append(scheme, sep)
		for _, h := range reqHyps {
			scheme = append(scheme, pa.db.MathSpan(h)...)
			scheme = append(scheme, sep)
		}

		if pa.lacksDummyVarMapping(stmt) {
			assignTargets()
			return
		}
		pa.mapReqVarsToDummyVars(stmt, len(pa.db.ReqVarSpan(stmt)))
		if pa.workerNeedsFallback {
			return
		}
		pa.applyDummyMap(scheme)
		assertion = append(assertion[:0], pa.db.MathSpan(stmt)...)
		pa.applyDummyMap(assertion)

		pa.unifier.UnifTrialCount = 0
		if pa.unifier.UnifyH(scheme, instance, &stateVector, false) == 0 {
			pa.io.PrintLongLine(
				"?Error in step "+FormatInt(int64(pos+1))+
					":  Could not simultaneously unify the hypotheses of \""+
					pa.db.StmtMeta[stmt].LabelName+"\":\n    "+pa.db.CvtMToString(scheme)+
					"\nwith the following statement list:\n    "+pa.db.CvtMToString(instance)+
					"\n(The $|$ tokens are internal statement separation markers)"+
					"\nZapping targets so we can proceed (but you should exit the "+
					"Proof Assistant and fix this problem)\n(This may take a while; please wait...)",
				"", " ")
			assignTargets()
			return
		}
		var newVar bool
		pa.Pip.Source[pos], newVar = pa.unifier.MakeSubstUnif(assertion, &stateVector)
		if newVar {
			pa.io.Bug(1814)
		}
		if pa.unifier.UnifyH(scheme, instance, &stateVector, true) != 0 {
			pa.io.Bug(1815)
		}
		stack = stack[:len(stack)-numHyps]
		stack = append(stack, pos)
	}
	if len(stack) != 1 {
		pa.io.Bug(1816)
	}
	assignTargets()
	pa.InvalidatePipIndex()
}

func (pa *ProofAssistant) InteractiveUnifyStep(step int, messageFlag byte) {
	if step < 0 || step >= len(pa.Pip.Target) {
		return
	}
	if len(pa.Pip.Target[step]) == 0 {
		pa.io.Bug(1817)
		return
	}
	var stateVector UnifyState
	unifFlag := byte(0)
	attempted := false

	if len(pa.Pip.User[step]) > 0 {
		if !slices.Equal(pa.Pip.Target[step], pa.Pip.User[step]) {
			if messageFlag == 0 {
				pa.io.Print("Step %d:\n", step+1)
			}
			unifFlag = pa.InteractiveUnify(pa.Pip.Target[step], pa.Pip.User[step], &stateVector)
			attempted = true
		} else if len(pa.Pip.Source[step]) > 0 && !slices.Equal(pa.Pip.Source[step], pa.Pip.User[step]) {
			if messageFlag == 0 {
				pa.io.Print("Step %d:\n", step+1)
			}
			unifFlag = pa.InteractiveUnify(pa.Pip.Source[step], pa.Pip.User[step], &stateVector)
			attempted = true
		}
	} else if len(pa.Pip.Source[step]) > 0 && !slices.Equal(pa.Pip.Target[step], pa.Pip.Source[step]) {
		if messageFlag == 0 {
			pa.io.Print("Step %d:\n", step+1)
		}
		unifFlag = pa.InteractiveUnify(pa.Pip.Target[step], pa.Pip.Source[step], &stateVector)
		attempted = true
	}

	if !attempted {
		if messageFlag == 1 {
			pa.io.Print("?Step %d is already unified.\n", step+1)
		}
		return
	}
	if unifFlag == 1 {
		pa.ProofChangedFlag = true
		pa.MakeSubstAll(&stateVector)
	}
}

func (pa *ProofAssistant) InteractiveUnify(schemeA, schemeB []TokenId, state *UnifyState) byte {
	if slices.Equal(schemeA, schemeB) {
		pa.io.Bug(1818)
	}
	pa.unifier.UnifTrialCount = 1
	unifCount := 0
	reEntryFlag := false
	minWeight := -1
	maxWeight := 0
	var weights []int
	numMathToks := pa.db.NumMathTokens

	for {
		flag := pa.unifier.UnifyH(schemeA, schemeB, state, reEntryFlag)
		if flag == 2 {
			pa.io.PrintLongLine("Unify:  "+pa.db.CvtMToString(schemeA), "    ", " ")
			pa.io.PrintLongLine(" with:  "+pa.db.CvtMToString(schemeB), "    ", " ")
			pa.io.PrintRaw("The unification timed out.  Increase timeout (SET UNIFICATION_TIMEOUT) or\n")
			pa.io.PrintRaw("assign some variables (LET VARIABLE) or the step (LET STEP) manually.\n")
			return 2
		}
		if flag == 0 {
			break
		}
		reEntryFlag = true

		w := state.StackTop * 2
		onesCount := 0
		unkCount := 0
		for v := 0; v <= state.StackTop; v++ {
			ln := state.StackUnkVarLen[v]
			w += ln
			if ln == 1 {
				onesCount++
			}
			st := state.StackUnkVarStart[v]
			for k := 0; k < ln; k++ {
				if state.UnifiedScheme[st+k] > numMathToks {
					unkCount++
				}
			}
		}
		w = w - onesCount + 7*unkCount
		if minWeight == -1 || w < minWeight {
			minWeight = w
		}
		if w > maxWeight {
			maxWeight = w
		}
		weights = append(weights, w)
		unifCount++
	}

	if unifCount == 0 {
		pa.io.PrintRaw("The unification is not possible.  The proof has an error.\n")
		return 0
	}
	if unifCount > 1 {
		pa.io.PrintLongLine("There are "+FormatInt(int64(unifCount))+
			" possible unifications.  Please select the correct one or QUIT if "+
			"you want to UNIFY later.", "    ", " ")
		pa.io.PrintLongLine("Unify:  "+pa.db.CvtMToString(schemeA), "    ", " ")
		pa.io.PrintLongLine(" with:  "+pa.db.CvtMToString(schemeB), "    ", " ")
	}

	unifTrials := 0
	for trialWeight := minWeight; trialWeight <= maxWeight; trialWeight++ {
		if !slices.Contains(weights, trialWeight) {
			continue
		}
		pa.unifier.UnifTrialCount = 1
		reEntryFlag = false
		for unifNum := 1; unifNum <= unifCount; unifNum++ {
			if pa.unifier.UnifyH(schemeA, schemeB, state, reEntryFlag) != 1 {
				pa.io.Bug(1819)
			}
			reEntryFlag = true
			if weights[unifNum-1] != trialWeight {
				continue
			}
			if unifCount == 1 {
				pa.io.PrintRaw("Step was successfully unified.\n")
				return 1
			}
			unifTrials++
			pa.io.Print("Unification #%d of %d (weight = %d):\n", unifTrials, unifCount, trialWeight)
			for v := 0; v <= state.StackTop; v++ {
				st := state.StackUnkVarStart[v]
				ln := state.StackUnkVarLen[v]
				vName := pa.db.MathTokens[state.StackUnkVar[v]].TokenName
				pa.io.PrintLongLine("  Replace \""+vName+"\" with \""+
					pa.db.CvtMToString(state.UnifiedScheme[st:st+ln])+"\"", "    ", " ")
			}
			for {
				ans := pa.io.CmdInput1("  Accept (A), reject (R), or quit (Q) <A>? ")
				if ans == "" {
					return 1
				}
				if len(ans) == 1 {
					if ans[0] == 'R' || ans[0] == 'r' {
						break
					}
					if ans[0] == 'Q' || ans[0] == 'q' {
						return 3
					}
					if ans[0] == 'A' || ans[0] == 'a' {
						return 1
					}
				}
			}
		}
	}
	if unifTrials != unifCount {
		pa.io.Bug(1829)
	}
	return 3
}

func (pa *ProofAssistant) AutoUnify(congrats bool) {
	plen := len(pa.Pip.Proof)
	var stateVector UnifyState
	somethingChanged := true
	somethingNotUnified := false

	for somethingChanged {
		somethingChanged = false
		for step := 0; step < plen; step++ {
			for pass := 0; pass < 3; pass++ {
				var schemeA, schemeB []TokenId
				switch pass {
				case 0:
					schemeA = pa.Pip.Target[step]
					if len(schemeA) == 0 {
						pa.io.PrintRaw("?Bad unification selected:  A proof step should never be completely empty\n")
					}
					schemeB = pa.Pip.User[step]
				case 1:
					schemeA = pa.Pip.Source[step]
					schemeB = pa.Pip.User[step]
				case 2:
					schemeA = pa.Pip.Target[step]
					schemeB = pa.Pip.Source[step]
				}
				if len(schemeA) == 0 || len(schemeB) == 0 || slices.Equal(schemeA, schemeB) {
					continue
				}
				pa.unifier.UnifTrialCount = 1
				unifFlag := pa.unifier.UniqueUnif(schemeA, schemeB, &stateVector)
				if unifFlag != 1 {
					somethingNotUnified = true
				}
				if unifFlag == 2 {
					pa.io.Print("A unification timeout occurred at step %d.\n", step+1)
				}
				if unifFlag == 0 {
					pa.io.Print("Step %d cannot be unified.  THERE IS AN ERROR IN THE PROOF.\n", step+1)
					continue
				}
				if unifFlag == 1 {
					pa.MakeSubstAll(&stateVector)
					somethingChanged = true
					pa.ProofChangedFlag = true
				}
			}
		}
	}

	if congrats && !somethingNotUnified && !slices.Contains(pa.Pip.Proof, ProofUnknown) {
		pa.io.PrintRaw("CONGRATULATIONS!  The proof is complete.  Use SAVE NEW_PROOF to save it.\n")
		pa.io.PrintRaw("Note:  The Proof Assistant does not detect $d violations.  After saving\n")
		pa.io.PrintRaw("the proof, you should verify it with VERIFY PROOF.\n")
	}
}

func (pa *ProofAssistant) MakeSubstAll(state *UnifyState) {
	for step := range pa.Pip.Proof {
		pa.Pip.Target[step], _ = pa.unifier.MakeSubstUnif(pa.Pip.Target[step], state)
		if len(pa.Pip.Source[step]) > 0 {
			pa.Pip.Source[step], _ = pa.unifier.MakeSubstUnif(pa.Pip.Source[step], state)
		}
		if len(pa.Pip.User[step]) > 0 {
			pa.Pip.User[step], _ = pa.unifier.MakeSubstUnif(pa.Pip.User[step], state)
		}
	}
	pa.InvalidatePipIndex()
}

func (pa *ProofAssistant) ReplaceDummyVar(dummyVar TokenId, mString []TokenId) {
	numSubs := 0
	numSteps := 0
	targetTok := dummyVar + pa.db.DummyVarBase
	for step := range pa.Pip.Proof {
		var s1, s2, s3 int
		var c1, c2, c3 bool
		pa.Pip.Target[step], s1, c1 = replaceAllToken(pa.Pip.Target[step], targetTok, mString)
		pa.Pip.Source[step], s2, c2 = replaceAllToken(pa.Pip.Source[step], targetTok, mString)
		pa.Pip.User[step], s3, c3 = replaceAllToken(pa.Pip.User[step], targetTok, mString)
		numSubs += s1 + s2 + s3
		if c1 || c2 || c3 {
			numSteps++
		}
	}
	if numSubs > 0 {
		pa.ProofChangedFlag = true
		pa.InvalidatePipIndex()
		pa.io.Print("%d substitutions were made in %d steps.\n", numSubs, numSteps)
	} else {
		pa.io.Print("?The dummy variable $%d is nowhere in the proof.\n", dummyVar)
	}
}

func (pa *ProofAssistant) SubproofLen(proof []StmtId, endStep int) int {
	if len(proof) == 0 || endStep < 0 || endStep >= len(proof) {
		pa.io.Bug(1821)
		return 0
	}
	lvl := 1
	p := endStep + 1
	for lvl > 0 {
		p--
		lvl--
		if p < 0 {
			pa.io.Bug(1821)
			return endStep + 1
		}
		stmt := proof[p]
		if stmt < 0 || stmt < 1 || stmt > pa.db.NumStatements {
			continue
		}
		t := pa.db.Statements[stmt].Type
		if t == StmtE || t == StmtF {
			continue
		}
		lvl += len(pa.db.ReqHypSpan(stmt))
	}
	return endStep - p + 1
}

func (pa *ProofAssistant) CheckDummyVarIsolation(testStep int) byte {
	if testStep < 0 || testStep >= len(pa.Pip.Proof) {
		return 0
	}
	numMathToks := pa.db.NumMathTokens
	var dummyList []TokenId
	for _, tok := range pa.Pip.Target[testStep] {
		if tok > numMathToks && !slices.Contains(dummyList, tok) {
			dummyList = append(dummyList, tok)
		}
	}
	if len(dummyList) == 0 {
		return 0
	}
	if testStep == len(pa.Pip.Proof)-1 {
		return 1
	}
	parentStep := pa.GetParentStep(testStep)
	if parentStep < 0 || parentStep >= len(pa.Pip.Proof) {
		return 1
	}
	for _, tok := range pa.Pip.Target[parentStep] {
		if tok > numMathToks && slices.Contains(dummyList, tok) {
			return 2
		}
	}
	parentStmt := pa.Pip.Proof[parentStep]
	if parentStmt < 0 {
		pa.io.Bug(1845)
		return 1
	}
	pType := pa.db.Statements[parentStmt].Type
	if pType != StmtA && pType != StmtP {
		pa.io.Bug(1846)
		return 1
	}
	parentHyps := pa.db.ReqHypSpan(parentStmt)
	sawTestStep := false
	prfStep := parentStep - 1
	for hyp := len(parentHyps) - 1; hyp >= 0; hyp-- {
		if hyp < len(parentHyps)-1 {
			prfStep -= pa.SubproofLen(pa.Pip.Proof, prfStep)
		}
		if prfStep == testStep {
			sawTestStep = true
			continue
		}
		hypType := pa.db.Statements[parentHyps[hyp]].Type
		if hypType == StmtE {
			for _, tok := range pa.Pip.Target[prfStep] {
				if tok > numMathToks && slices.Contains(dummyList, tok) {
					return 2
				}
			}
		} else if hypType != StmtF {
			pa.io.Bug(1848)
		}
	}
	if !sawTestStep {
		pa.io.Bug(1847)
	}
	return 1
}

func (pa *ProofAssistant) GetParentStep(startStep int) int {
	proofLen := len(pa.Pip.Proof)
	if startStep < 0 || startStep >= proofLen {
		return startStep
	}
	stackPtr := 0
	for prfStep := startStep + 1; prfStep < proofLen; prfStep++ {
		stmt := pa.Pip.Proof[prfStep]
		if stmt < 0 {
			if stmt != ProofUnknown {
				pa.io.Bug(1842)
			}
			stackPtr++
		} else if stmt >= 1 && stmt <= pa.db.NumStatements {
			t := pa.db.Statements[stmt].Type
			if t == StmtE || t == StmtF {
				stackPtr++
			} else {
				if t != StmtA && t != StmtP {
					pa.io.Bug(1843)
				}
				stackPtr = stackPtr - len(pa.db.ReqHypSpan(stmt)) + 1
				if stackPtr <= 0 {
					return prfStep
				}
			}
		} else {
			pa.io.Bug(1843)
			stackPtr++
		}
	}
	if startStep != proofLen-1 {
		pa.io.Bug(1844)
	}
	return startStep
}

// InitProofStructFast uses Verifier.VerifyRawProofFast when the proof is complete
// and clean, falling back to InitProofStruct otherwise. Returns true if fast path ran.
func (pa *ProofAssistant) InitProofStructFast(proof []StmtId, proveStmt StmtId) bool {
	if len(pa.Pip.Proof) > 0 {
		pa.io.Bug(1876)
	}
	tmpProof := UnsquishProof(pa.db, proof, pa.io)
	if len(tmpProof) > 0 && proveStmt >= 1 && proveStmt <= pa.db.NumStatements &&
		pa.verifier.VerifyRawProofFast(proveStmt, tmpProof, &pa.Pip) {
		pa.PipDummyVars = 0
		pa.InvalidatePipIndex()
		return true
	}
	pa.InitProofStruct(proof, proveStmt)
	return false
}

func (pa *ProofAssistant) InitProofStruct(proof []StmtId, proveStmt StmtId) {
	tmpProof := UnsquishProof(pa.db, proof, pa.io)
	if len(pa.Pip.Proof) > 0 {
		pa.io.Bug(1876)
	}
	pa.Pip.Proof = tmpProof
	plen := len(pa.Pip.Proof)
	pa.Pip.Target = make([]MathString, plen)
	pa.Pip.Source = make([]MathString, plen)
	pa.Pip.User = make([]MathString, plen)
	pa.InvalidatePipIndex()
	if plen > 0 && proveStmt >= 1 && proveStmt <= pa.db.NumStatements {
		pa.Pip.Target[plen-1] = slices.Clone(pa.db.MathSpan(proveStmt))
		pa.PipDummyVars = 0
		pa.AssignKnownSubProofs()
		for step := 0; step < plen; step++ {
			if len(pa.Pip.Source[step]) == 0 {
				pa.InitStep(step)
			}
		}
		pa.AutoUnify(false)
	}
}

func (pa *ProofAssistant) ProcessUndoStack(action UndoAction, info string, newStackSize int) int {
	stackEnd := len(pa.UndoStack) - 1
	if pa.UndoPos < -1 || pa.UndoPos > stackEnd || pa.UndoPos > pa.MaxUndoStackSize ||
		stackEnd < -1 || stackEnd > pa.MaxUndoStackSize {
		pa.io.Bug(1858)
	}
	switch action {
	case UndoGetSize, UndoGetStatus:
	case UndoInit:
		pa.UndoStack = nil
		pa.UndoPos = -1
		pa.undoOverflowed = false
		pa.undoAborted = false
	case UndoNewSize:
		if pa.UndoPos > 0 {
			pa.io.PrintRaw("The previous UNDOs are no longer available.\n")
			pa.undoAborted = true
		}
		if pa.undoOverflowed {
			pa.undoAborted = true
		}
		pa.UndoStack = nil
		pa.UndoPos = -1
		pa.undoOverflowed = false
		if newStackSize < 0 {
			pa.io.Bug(1867)
			newStackSize = 0
		}
		pa.MaxUndoStackSize = newStackSize
	case UndoPush:
		if len(pa.Pip.Proof) == 0 {
			pa.io.Bug(1854)
			break
		}
		if pa.UndoPos < stackEnd {
			pa.UndoStack = pa.UndoStack[:pa.UndoPos+1]
		}
		if pa.UndoPos == pa.MaxUndoStackSize {
			pa.undoOverflowed = true
			if len(pa.UndoStack) > 0 {
				pa.UndoStack = pa.UndoStack[1:]
				pa.UndoPos--
			}
		}
		pa.UndoPos++
		pa.UndoStack = append(pa.UndoStack, UndoEntry{
			Pip:          pa.Pip.Clone(),
			Info:         info,
			PipDummyVars: pa.PipDummyVars,
		})
	case UndoDo:
		if pa.UndoPos < 0 {
			pa.io.Bug(1864)
			break
		}
		if pa.UndoPos == 0 {
			if !pa.undoOverflowed {
				pa.io.PrintRaw("There is nothing to undo.\n")
			} else {
				pa.io.PrintLongLine("Exceeded maximum of "+FormatInt(int64(pa.MaxUndoStackSize))+
					" UNDOs.  To increase the number, see HELP SET UNDO.", "", " ")
			}
			break
		}
		pa.io.PrintLongLine("Undid:  "+pa.UndoStack[pa.UndoPos].Info, "", " ")
		pa.UndoPos--
		pa.Pip = pa.UndoStack[pa.UndoPos].Pip.Clone()
		pa.PipDummyVars = pa.UndoStack[pa.UndoPos].PipDummyVars
		pa.InvalidatePipIndex()
	case UndoRedo:
		if pa.UndoPos >= stackEnd {
			pa.io.PrintRaw("There is nothing more to redo.\n")
			break
		}
		pa.UndoPos++
		pa.Pip = pa.UndoStack[pa.UndoPos].Pip.Clone()
		pa.PipDummyVars = pa.UndoStack[pa.UndoPos].PipDummyVars
		pa.InvalidatePipIndex()
		pa.io.PrintLongLine("Redid:  "+pa.UndoStack[pa.UndoPos].Info, "", " ")
	default:
		pa.io.Bug(1865)
	}

	newEnd := len(pa.UndoStack) - 1
	if pa.UndoPos < -1 || pa.UndoPos > newEnd || pa.UndoPos > pa.MaxUndoStackSize ||
		newEnd < -1 || newEnd > pa.MaxUndoStackSize {
		pa.io.Bug(1866)
	}
	if action == UndoGetStatus {
		if pa.undoOverflowed || pa.undoAborted || pa.UndoPos != 0 {
			return 1
		}
		return 0
	}
	return pa.MaxUndoStackSize
}
