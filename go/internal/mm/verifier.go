package mm

import (
	"math"
	"math/bits"
	"slices"
)

// GetStepInfo mirrors mm::GetStepInfo in cpp/src/verifier.hpp.
type GetStepInfo struct {
	StepNum          int // 1-based step #, 0 = disabled
	SourceStmt       StmtId
	TargetStmt       StmtId
	TargetParentStep int
	TargetParentStmt StmtId
	SourceHyps       []int
	SourceSubstVars  []TokenId
	SourceSubstVals  []MathString
	TargetSubstVars  []TokenId
	TargetSubstVals  []MathString
}

func (g *GetStepInfo) Clear() {
	g.StepNum = 0
	g.SourceStmt = 0
	g.TargetStmt = 0
	g.TargetParentStep = 0
	g.TargetParentStmt = 0
	g.SourceHyps = g.SourceHyps[:0]
	g.SourceSubstVars = g.SourceSubstVars[:0]
	g.SourceSubstVals = g.SourceSubstVals[:0]
	g.TargetSubstVars = g.TargetSubstVars[:0]
	g.TargetSubstVals = g.TargetSubstVals[:0]
}

type sliceRef struct {
	offset     uint32
	length     uint32
	inMathPool bool
	valid      bool
}

func packTokenPair(a, b TokenId) uint64 {
	if a > b {
		a, b = b, a
	}
	return (uint64(uint32(a)) << 32) | uint64(uint32(b))
}

// Verifier implements the zero-allocation fast-path proof verifier with exact
// backtracking assignVar fallback (mirroring cpp/src/verifier.cpp).
type Verifier struct {
	db     *Database
	parser *Parser
	io     *ConsoleIO

	GetStep GetStepInfo

	// Reusable per-proof pointer-free scratch slices.
	tokenArena       []TokenId
	stepSlices       []sliceRef
	rpnSliceStack    []sliceRef
	varSubst         []sliceRef
	varMark          []uint32
	aVars            []TokenId
	markGen          uint32
	cachedDisjStmt   StmtId
	useDisjBitmatrix bool
	disjMask         [64]uint64
	disjVarSlot      []int8
	disjVarList      []TokenId
	theoremDisjPairs []uint64
	hypInstBuf       []sliceRef
	bigSchemeBuf     MathString
	bigInstBuf       MathString
}

func NewVerifier(db *Database, parser *Parser, ioCtx *ConsoleIO) *Verifier {
	return &Verifier{
		db:             db,
		parser:         parser,
		io:             ioCtx,
		markGen:        1,
		cachedDisjStmt: -1,
	}
}

// ReleaseLargeScratch drops oversized arena/stack buffers after verifying very large proofs.
func (v *Verifier) ReleaseLargeScratch() {
	if cap(v.tokenArena) > 4*1024*1024 {
		v.tokenArena = nil
	}
	if cap(v.stepSlices) > 8192 {
		v.stepSlices = nil
		v.rpnSliceStack = nil
	}
}

func (v *Verifier) sliceData(ref sliceRef) []TokenId {
	if !ref.valid || ref.length == 0 {
		return nil
	}
	if ref.inMathPool {
		return v.db.MathPool[ref.offset : ref.offset+ref.length]
	}
	return v.tokenArena[ref.offset : ref.offset+ref.length]
}

func (v *Verifier) ensureScratchSize() {
	need := len(v.db.MathTokens) + 4
	if len(v.varSubst) < need {
		v.varSubst = make([]sliceRef, need)
		v.varMark = make([]uint32, need)
		v.disjVarSlot = make([]int8, need)
		for i := range v.disjVarSlot {
			v.disjVarSlot[i] = -1
		}
	}
}

func (v *Verifier) buildTheoremDisjCache(theoremStmt StmtId) {
	if v.cachedDisjStmt == theoremStmt {
		return
	}
	v.cachedDisjStmt = theoremStmt
	v.theoremDisjPairs = v.theoremDisjPairs[:0]
	for _, dv := range v.disjVarList {
		v.disjVarSlot[dv] = -1
	}
	v.disjVarList = v.disjVarList[:0]
	v.useDisjBitmatrix = false

	reqA := v.db.ReqDisjASpan(theoremStmt)
	reqB := v.db.ReqDisjBSpan(theoremStmt)
	meta := &v.db.StmtMeta[theoremStmt]
	total := len(reqA) + len(meta.OptDisjVarsA)
	if total == 0 {
		return
	}

	fits64 := true
	ensureSlot := func(tok TokenId) int {
		s := v.disjVarSlot[tok]
		if s >= 0 {
			return int(s)
		}
		if len(v.disjVarList) >= 64 {
			fits64 = false
			return -1
		}
		ns := len(v.disjVarList)
		v.disjVarSlot[tok] = int8(ns)
		v.disjVarList = append(v.disjVarList, tok)
		v.disjMask[ns] = 0
		return ns
	}
	for i := 0; i < len(reqA) && fits64; i++ {
		sa := ensureSlot(reqA[i])
		sb := ensureSlot(reqB[i])
		if fits64 {
			v.disjMask[sa] |= uint64(1) << uint(sb)
			v.disjMask[sb] |= uint64(1) << uint(sa)
		}
	}
	for i := 0; i < len(meta.OptDisjVarsA) && fits64; i++ {
		sa := ensureSlot(meta.OptDisjVarsA[i])
		sb := ensureSlot(meta.OptDisjVarsB[i])
		if fits64 {
			v.disjMask[sa] |= uint64(1) << uint(sb)
			v.disjMask[sb] |= uint64(1) << uint(sa)
		}
	}
	if fits64 {
		v.useDisjBitmatrix = true
		return
	}
	for _, dv := range v.disjVarList {
		v.disjVarSlot[dv] = -1
	}
	v.disjVarList = v.disjVarList[:0]

	if cap(v.theoremDisjPairs) < total {
		v.theoremDisjPairs = make([]uint64, 0, total)
	}
	for i := range reqA {
		v.theoremDisjPairs = append(v.theoremDisjPairs, packTokenPair(reqA[i], reqB[i]))
	}
	for i := range meta.OptDisjVarsA {
		v.theoremDisjPairs = append(v.theoremDisjPairs, packTokenPair(meta.OptDisjVarsA[i], meta.OptDisjVarsB[i]))
	}
	if len(v.theoremDisjPairs) > 16 {
		slices.Sort(v.theoremDisjPairs)
	}
}

func (v *Verifier) theoremAllowsDisjoint(a, b TokenId) bool {
	if v.useDisjBitmatrix {
		sa := v.disjVarSlot[a]
		sb := v.disjVarSlot[b]
		if sa < 0 || sb < 0 {
			return false
		}
		return (v.disjMask[sa] & (uint64(1) << uint(sb))) != 0
	}
	pairs := v.theoremDisjPairs
	if len(pairs) == 0 {
		return false
	}
	key := packTokenPair(a, b)
	if len(pairs) <= 16 {
		for _, p := range pairs {
			if p == key {
				return true
			}
		}
		return false
	}
	_, found := slices.BinarySearch(pairs, key)
	return found
}

func (v *Verifier) reportStepError(step int, statemNum StmtId, errMsg string) {
	wp := &v.db.WrkProof
	sp := wp.StepSpans[step]
	psec := &v.db.StmtMeta[statemNum].ProofSection
	if sp.IsChangedSection {
		v.parser.SourceError(sp.Offset, sp.Length, statemNum, errMsg, true, psec.View(v.db.SourceBuf))
	} else {
		v.parser.SourceError(sp.Offset, sp.Length, statemNum, errMsg, false, "")
	}
}

func (v *Verifier) tryFastAssignVar(substScheme StmtId, hypInstances []sliceRef) (sliceRef, bool) {
	db := v.db
	scheme := &db.Statements[substScheme]
	reqHyps := db.ReqHypSpan(substScheme)
	isVar := db.TokenIsVar
	numDeclared := len(isVar)
	tokIsVar := func(t TokenId) bool {
		if int(t) < numDeclared {
			return isVar[t] != 0
		}
		return db.MathTokens[t].TokenType == TokVar
	}
	varSubst := v.varSubst
	mathPool := db.MathPool

	// Pass 1: Bind every variable from its unique 2-token $f hypothesis.
	for j, hStmt := range reqHyps {
		hs := &db.Statements[hStmt]
		if hs.Type != StmtF {
			continue
		}
		hSpan := mathPool[hs.MathOffset : hs.MathOffset+hs.MathLen]
		inst := hypInstances[j]
		if inst.length == 0 {
			return sliceRef{}, false
		}
		var ip0 TokenId
		if inst.inMathPool {
			ip0 = mathPool[inst.offset]
		} else {
			ip0 = v.tokenArena[inst.offset]
		}
		if ip0 != hSpan[0] {
			return sliceRef{}, false
		}
		varSubst[hSpan[1]] = sliceRef{
			offset:     inst.offset + 1,
			length:     inst.length - 1,
			inMathPool: inst.inMathPool,
			valid:      true,
		}
	}

	// Pass 2: Verify every $e hypothesis matches the substituted instance.
	if scheme.NumReqFHyps != uint32(len(reqHyps)) {
		for j, hStmt := range reqHyps {
			hs := &db.Statements[hStmt]
			if hs.Type != StmtE {
				continue
			}
			hSpan := mathPool[hs.MathOffset : hs.MathOffset+hs.MathLen]
			inst := hypInstances[j]
			ip := v.sliceData(inst)
			q := 0
			for _, tok := range hSpan {
				if !tokIsVar(tok) {
					if q >= len(ip) || ip[q] != tok {
						return sliceRef{}, false
					}
					q++
				} else {
					sub := varSubst[tok]
					if q+int(sub.length) > len(ip) {
						return sliceRef{}, false
					}
					if sub.length > 0 {
						sp := v.sliceData(sub)
						if !slices.Equal(ip[q:q+int(sub.length)], sp) {
							return sliceRef{}, false
						}
						q += int(sub.length)
					}
				}
			}
			if q != len(ip) {
				return sliceRef{}, false
			}
		}
	}

	// Pass 3: Verify all required $d pairs on the applied assertion.
	if scheme.ReqDisjLen > 0 {
		dA := db.ReqDisjASpan(substScheme)
		dB := db.ReqDisjBSpan(substScheme)
		for pos := range dA {
			subA := varSubst[dA[pos]]
			subB := varSubst[dB[pos]]
			pA := v.sliceData(subA)
			pB := v.sliceData(subB)

			if subA.length == 1 && subB.length == 1 {
				a := pA[0]
				b := pB[0]
				if !tokIsVar(a) || !tokIsVar(b) {
					continue
				}
				if a == b || !v.theoremAllowsDisjoint(a, b) {
					return sliceRef{}, false
				}
				continue
			}

			if v.useDisjBitmatrix {
				var maskA uint64
				for _, tok := range pA {
					if !tokIsVar(tok) {
						continue
					}
					sa := v.disjVarSlot[tok]
					if sa < 0 {
						return sliceRef{}, false
					}
					maskA |= uint64(1) << uint(sa)
				}
				if maskA == 0 {
					continue
				}
				var maskB uint64
				for _, tok := range pB {
					if !tokIsVar(tok) {
						continue
					}
					sb := v.disjVarSlot[tok]
					if sb < 0 {
						return sliceRef{}, false
					}
					maskB |= uint64(1) << uint(sb)
				}
				if maskB == 0 {
					continue
				}
				if maskA&maskB != 0 {
					return sliceRef{}, false
				}
				m := maskA
				for m != 0 {
					sa := bits.TrailingZeros64(m)
					m &= m - 1
					if v.disjMask[sa]&maskB != maskB {
						return sliceRef{}, false
					}
				}
				continue
			}

			if v.markGen >= math.MaxUint32-2 {
				clear(v.varMark)
				v.markGen = 1
			}
			v.markGen++
			genA := v.markGen
			v.markGen++
			genB := v.markGen
			v.aVars = v.aVars[:0]
			for _, tok := range pA {
				if tokIsVar(tok) && v.varMark[tok] != genA {
					v.varMark[tok] = genA
					v.aVars = append(v.aVars, tok)
				}
			}
			if len(v.aVars) == 0 {
				continue
			}
			for _, b := range pB {
				if !tokIsVar(b) {
					continue
				}
				mk := v.varMark[b]
				if mk == genA {
					return sliceRef{}, false
				}
				if mk == genB {
					continue
				}
				v.varMark[b] = genB
				for _, a := range v.aVars {
					if !v.theoremAllowsDisjoint(a, b) {
						return sliceRef{}, false
					}
				}
			}
		}
	}

	// Pass 4: Pre-compute exact conclusion length, grow arena once, and copy tightly.
	conclSpan := mathPool[scheme.MathOffset : scheme.MathOffset+scheme.MathLen]
	outLen := 0
	for _, tok := range conclSpan {
		if !tokIsVar(tok) {
			outLen++
		} else {
			outLen += int(varSubst[tok].length)
		}
	}
	startOff := len(v.tokenArena)
	if cap(v.tokenArena) < startOff+outLen {
		newCap := cap(v.tokenArena) * 2
		if newCap < startOff+outLen {
			newCap = startOff + outLen + 256
		}
		grown := make([]TokenId, startOff+outLen, newCap)
		copy(grown, v.tokenArena)
		v.tokenArena = grown
	} else {
		v.tokenArena = v.tokenArena[:startOff+outLen]
	}
	dst := startOff
	arena := v.tokenArena
	for _, tok := range conclSpan {
		if !tokIsVar(tok) {
			arena[dst] = tok
			dst++
		} else {
			sub := varSubst[tok]
			if sub.length > 0 {
				if sub.inMathPool {
					copy(arena[dst:], mathPool[sub.offset:sub.offset+sub.length])
				} else {
					copy(arena[dst:], arena[sub.offset:sub.offset+sub.length])
				}
				dst += int(sub.length)
			}
		}
	}
	return sliceRef{
		offset:     uint32(startOff),
		length:     uint32(outLen),
		inMathPool: false,
		valid:      true,
	}, true
}

// VerifyProofFast is a thread-safe fast-path verifier for clean proofs loaded into wp.
// Returns true iff verified cleanly without assignVar fallback or diagnostics.
func (v *Verifier) VerifyProofFast(statemNum StmtId, wp *WorkingProof) bool {
	db := v.db
	if db.Statements[statemNum].Type != StmtP || wp.NumSteps == 0 {
		return false
	}
	v.ensureScratchSize()
	v.tokenArena = v.tokenArena[:0]
	if cap(v.stepSlices) < wp.NumSteps {
		v.stepSlices = make([]sliceRef, wp.NumSteps)
	} else {
		v.stepSlices = v.stepSlices[:wp.NumSteps]
	}
	if cap(v.rpnSliceStack) < wp.NumSteps+4 {
		v.rpnSliceStack = make([]sliceRef, wp.NumSteps+4)
	} else {
		v.rpnSliceStack = v.rpnSliceStack[:wp.NumSteps+4]
	}
	v.cachedDisjStmt = -1
	v.buildTheoremDisjCache(statemNum)

	statements := db.Statements
	proof := wp.ProofString
	stepSlices := v.stepSlices
	rpn := v.rpnSliceStack
	sp := 0

	for step := 0; step < wp.NumSteps; step++ {
		stmt := proof[step]
		if stmt < 0 {
			if stmt <= -1000 {
				sl := stepSlices[-1000-stmt]
				stepSlices[step] = sl
				rpn[sp] = sl
				sp++
				continue
			}
			return false
		}
		st := &statements[stmt]
		if st.Type == StmtE || st.Type == StmtF {
			sl := sliceRef{offset: st.MathOffset, length: st.MathLen, inMathPool: true, valid: true}
			stepSlices[step] = sl
			rpn[sp] = sl
			sp++
			continue
		}
		if st.Type != StmtA && st.Type != StmtP {
			return false
		}
		if !st.CanFastVerify {
			return false
		}
		numReqHyp := int(st.ReqHypLen)
		if sp < numReqHyp {
			return false
		}
		base := sp - numReqHyp
		outSlice, ok := v.tryFastAssignVar(stmt, rpn[base:sp])
		if !ok {
			return false
		}
		stepSlices[step] = outSlice
		rpn[base] = outSlice
		sp = base + 1
	}

	if sp != 1 {
		return false
	}
	finalSlice := rpn[0]
	expected := db.MathSpan(statemNum)
	if !finalSlice.valid || int(finalSlice.length) != len(expected) {
		return false
	}
	if len(expected) > 0 && !slices.Equal(v.sliceData(finalSlice), expected) {
		return false
	}
	return true
}

// VerifyRawProofFast verifies an unsquished raw proof (all StmtId >= 1) using the
// zero-allocation fast path. When outPip != nil and verification succeeds, outPip is
// populated with proof, source, target, and empty user slices directly.
func (v *Verifier) VerifyRawProofFast(statemNum StmtId, rawProof []StmtId, outPip *ProofInProgress) bool {
	db := v.db
	if statemNum < 1 || statemNum > db.NumStatements {
		return false
	}
	if db.Statements[statemNum].Type != StmtP || len(rawProof) == 0 {
		return false
	}
	plen := len(rawProof)
	v.ensureScratchSize()
	v.tokenArena = v.tokenArena[:0]
	if cap(v.stepSlices) < plen {
		v.stepSlices = make([]sliceRef, plen)
	} else {
		v.stepSlices = v.stepSlices[:plen]
	}
	if cap(v.rpnSliceStack) < plen+4 {
		v.rpnSliceStack = make([]sliceRef, plen+4)
	} else {
		v.rpnSliceStack = v.rpnSliceStack[:plen+4]
	}
	v.cachedDisjStmt = -1
	v.buildTheoremDisjCache(statemNum)

	statements := db.Statements
	numStmts := db.NumStatements
	stepSlices := v.stepSlices
	rpn := v.rpnSliceStack
	sp := 0

	for step := 0; step < plen; step++ {
		stmt := rawProof[step]
		if stmt < 1 || stmt > numStmts {
			return false
		}
		st := &statements[stmt]
		if st.Type == StmtE || st.Type == StmtF {
			sl := sliceRef{offset: st.MathOffset, length: st.MathLen, inMathPool: true, valid: true}
			stepSlices[step] = sl
			rpn[sp] = sl
			sp++
			continue
		}
		if st.Type != StmtA && st.Type != StmtP {
			return false
		}
		if !st.CanFastVerify {
			return false
		}
		numReqHyp := int(st.ReqHypLen)
		if sp < numReqHyp {
			return false
		}
		base := sp - numReqHyp
		outSlice, ok := v.tryFastAssignVar(stmt, rpn[base:sp])
		if !ok {
			return false
		}
		stepSlices[step] = outSlice
		rpn[base] = outSlice
		sp = base + 1
	}

	if sp != 1 {
		return false
	}
	finalSlice := rpn[0]
	expected := db.MathSpan(statemNum)
	if !finalSlice.valid || int(finalSlice.length) != len(expected) {
		return false
	}
	if len(expected) > 0 && !slices.Equal(v.sliceData(finalSlice), expected) {
		return false
	}
	if outPip != nil {
		outPip.Proof = slices.Clone(rawProof)
		outPip.Source = make([]MathString, plen)
		outPip.Target = make([]MathString, plen)
		outPip.User = make([]MathString, plen)
		for step := 0; step < plen; step++ {
			ms := slices.Clone(v.sliceData(stepSlices[step]))
			outPip.Source[step] = ms
			outPip.Target[step] = ms
		}
	}
	return true
}

// DisjointCheck reports the result of pure read-only in-memory $d / proof verification.
type DisjointCheck uint8

const (
	DisjointOk DisjointCheck = iota
	DisjointFail
	DisjointNeedsFallback
)

// CheckDisjointVars runs VerifyRawProofFast with zero compression and zero Database mutation.
func (v *Verifier) CheckDisjointVars(proveStmt StmtId, rawProof []StmtId) DisjointCheck {
	if v.VerifyRawProofFast(proveStmt, rawProof, nil) {
		return DisjointOk
	}
	numStmts := v.db.NumStatements
	for _, s := range rawProof {
		if s < 1 || s > numStmts {
			return DisjointNeedsFallback
		}
		st := &v.db.Statements[s]
		if (st.Type == StmtA || st.Type == StmtP) && !st.CanFastVerify {
			return DisjointNeedsFallback
		}
	}
	return DisjointFail
}

func (v *Verifier) VerifyProof(statemNum StmtId, populateStepMathStrings bool) byte {
	db := v.db
	if db.Statements[statemNum].Type != StmtP {
		return 4
	}
	wp := &db.WrkProof
	if wp.ErrorSeverity > 2 {
		if populateStepMathStrings {
			wp.StepMathStrings = make([]MathString, wp.NumSteps)
			wp.MathStringAlias = make([]StmtId, wp.NumSteps)
		}
		return wp.ErrorSeverity
	}

	wp.RpnStackPtr = 0
	if wp.NumSteps == 0 {
		return 2
	}
	if cap(wp.RpnStack) < wp.NumSteps+4 {
		wp.RpnStack = make([]int, wp.NumSteps+4)
	} else {
		wp.RpnStack = wp.RpnStack[:wp.NumSteps+4]
	}

	v.ensureScratchSize()
	v.tokenArena = v.tokenArena[:0]
	if cap(v.stepSlices) < wp.NumSteps {
		v.stepSlices = make([]sliceRef, wp.NumSteps)
	} else {
		v.stepSlices = v.stepSlices[:wp.NumSteps]
		clear(v.stepSlices)
	}
	v.cachedDisjStmt = -1
	v.buildTheoremDisjCache(statemNum)

	returnFlag := byte(0)
	wantGetStep := v.GetStep.StepNum != 0
	sepTok := db.NumMathTokens
	statements := db.Statements
	proofString := wp.ProofString
	rpnStack := wp.RpnStack
	stepSlices := v.stepSlices

	for step := 0; step < wp.NumSteps; step++ {
		stmt := proofString[step]
		if stmt == ProofUnknown {
			if returnFlag < 1 {
				returnFlag = 1
			}
			rpnStack[wp.RpnStackPtr] = step
			wp.RpnStackPtr++
			continue
		}
		if stmt < 0 {
			if stmt > -1000 {
				v.io.Bug(2101)
			}
			ref := int(-1000 - stmt)
			rpnStack[wp.RpnStackPtr] = step
			wp.RpnStackPtr++
			stepSlices[step] = stepSlices[ref]
			continue
		}
		st := &statements[stmt]
		if st.Type == StmtE || st.Type == StmtF {
			rpnStack[wp.RpnStackPtr] = step
			wp.RpnStackPtr++
			stepSlices[step] = sliceRef{offset: st.MathOffset, length: st.MathLen, inMathPool: true, valid: true}
			continue
		}
		if st.Type != StmtA && st.Type != StmtP {
			v.io.Bug(2102)
		}

		numReqHyp := int(st.ReqHypLen)
		base := wp.RpnStackPtr - numReqHyp
		unkHypFlag := false
		if cap(v.hypInstBuf) < numReqHyp {
			v.hypInstBuf = make([]sliceRef, numReqHyp)
		} else {
			v.hypInstBuf = v.hypInstBuf[:numReqHyp]
		}
		for j := 0; j < numReqHyp; j++ {
			hStep := rpnStack[base+j]
			sl := stepSlices[hStep]
			v.hypInstBuf[j] = sl
			if !sl.valid {
				unkHypFlag = true
			}
			if wantGetStep {
				if hStep == v.GetStep.StepNum-1 {
					v.GetStep.TargetParentStep = step + 1
					v.GetStep.TargetParentStmt = stmt
				}
				if step == v.GetStep.StepNum-1 {
					v.GetStep.SourceHyps = append(v.GetStep.SourceHyps, hStep)
				}
			}
		}

		var outSlice sliceRef
		fastOK := false
		if !unkHypFlag && !wantGetStep && st.CanFastVerify {
			outSlice, fastOK = v.tryFastAssignVar(stmt, v.hypInstBuf)
		}
		if fastOK {
			stepSlices[step] = outSlice
		} else {
			v.bigSchemeBuf = v.bigSchemeBuf[:0]
			v.bigInstBuf = v.bigInstBuf[:0]
			reqHyps := db.ReqHypSpan(stmt)
			for j := 0; j < numReqHyp; j++ {
				sl := v.hypInstBuf[j]
				if !sl.valid {
					v.bigSchemeBuf = append(v.bigSchemeBuf, sepTok)
					v.bigInstBuf = append(v.bigInstBuf, sepTok)
				} else {
					v.bigSchemeBuf = append(v.bigSchemeBuf, db.MathSpan(reqHyps[j])...)
					v.bigSchemeBuf = append(v.bigSchemeBuf, sepTok)
					v.bigInstBuf = append(v.bigInstBuf, v.sliceData(sl)...)
					v.bigInstBuf = append(v.bigInstBuf, sepTok)
				}
			}
			if numReqHyp == 0 {
				v.bigSchemeBuf = append(v.bigSchemeBuf, sepTok)
				v.bigInstBuf = append(v.bigInstBuf, sepTok)
			}

			res := v.assignVar(v.bigSchemeBuf, v.bigInstBuf, stmt, statemNum, step, unkHypFlag)
			if len(res) == 0 {
				stepSlices[step] = sliceRef{}
				if !unkHypFlag {
					returnFlag = 2
				}
			} else {
				off := len(v.tokenArena)
				v.tokenArena = append(v.tokenArena, res...)
				stepSlices[step] = sliceRef{
					offset:     uint32(off),
					length:     uint32(len(res)),
					inMathPool: false,
					valid:      true,
				}
			}
		}

		wp.RpnStackPtr = base
		rpnStack[wp.RpnStackPtr] = step
		wp.RpnStackPtr++
	}

	if wp.RpnStackPtr != 1 {
		v.io.Bug(2108)
	}

	if returnFlag == 0 {
		finalSlice := stepSlices[wp.NumSteps-1]
		expected := db.MathSpan(statemNum)
		fp := v.sliceData(finalSlice)
		eq := finalSlice.valid && len(fp) == len(expected) && slices.Equal(fp, expected)
		if !eq {
			if wp.ErrorCount == 0 {
				v.reportStepError(wp.NumSteps-1, statemNum,
					"The result of the proof (step "+FormatInt(int64(wp.NumSteps))+
						") does not match the statement being proved.  The result is \""+
						db.CvtMToString(fp)+"\" but the statement is \""+
						db.CvtMToString(expected)+"\".  Type \"SHOW PROOF "+
						db.StmtMeta[statemNum].LabelName+"\" to see the proof attempt.")
			}
			wp.ErrorCount++
			returnFlag = 2
		}
	}

	if populateStepMathStrings {
		wp.StepMathStrings = make([]MathString, wp.NumSteps)
		wp.MathStringAlias = make([]StmtId, wp.NumSteps)
		for i := 0; i < wp.NumSteps; i++ {
			sl := stepSlices[i]
			if sl.valid {
				wp.StepMathStrings[i] = slices.Clone(v.sliceData(sl))
			}
		}
	}

	return returnFlag
}

func (v *Verifier) assignVar(bigSubstSchemeAss, bigSubstInstAss []TokenId,
	substScheme, statementNum StmtId, step int, unkHypFlag bool) MathString {
	db := v.db
	wp := &db.WrkProof
	scheme := &db.Statements[substScheme]
	schemeMeta := &db.StmtMeta[substScheme]
	if scheme.HasVarWithoutHyp {
		return nil
	}

	bigSchemeLen := len(bigSubstSchemeAss)
	bigInstLen := len(bigSubstInstAss)
	sepTok := db.NumMathTokens

	vars := db.ExtractVars(bigSubstSchemeAss)
	numVars := len(vars)
	if numVars != int(scheme.ReqVarLen) {
		if !unkHypFlag && wp.ErrorCount == 0 {
			v.io.Bug(2103)
		}
		return nil
	}

	firstSchemeOcc := make([]int, numVars)
	for i := range firstSchemeOcc {
		firstSchemeOcc[i] = -1
	}
	varAssLen := make([]int, numVars)
	firstInstOcc := make([]int, numVars)

	for i, vt := range vars {
		db.MathTokens[vt].Tmp = int32(i)
	}
	for i, tok := range bigSubstSchemeAss {
		if db.MathTokens[tok].TokenType == TokVar {
			vi := db.MathTokens[tok].Tmp
			if firstSchemeOcc[vi] == -1 {
				firstSchemeOcc[vi] = i
			}
		}
	}

	vi := -1
	p := 0
	q := 0
	ambiguityCheck := false
	var result, saveResult MathString

	backtrack := func() bool {
		for {
			if vi < 0 {
				return false
			}
			varAssLen[vi]++
			p = firstSchemeOcc[vi] + 1
			q = firstInstOcc[vi] + varAssLen[vi]
			if q > 0 && q <= bigInstLen && bigSubstInstAss[q-1] == sepTok {
				vi--
				continue
			}
			if q >= bigInstLen {
				vi--
				v.io.Bug(2104)
				continue
			}
			return true
		}
	}

	for {
		breakFlag := false
		for p != bigSchemeLen-1 || q != bigInstLen-1 {
			tok := bigSubstSchemeAss[p]
			if db.MathTokens[tok].TokenType == TokCon {
				if q < bigInstLen && tok == bigSubstInstAss[q] {
					p++
					q++
					continue
				}
				if !backtrack() {
					breakFlag = true
					break
				}
			} else {
				v1 := int(db.MathTokens[tok].Tmp)
				if v1 > vi {
					if v1 != vi+1 {
						v.io.Bug(2105)
					}
					vi = v1
					varAssLen[vi] = 0
					firstInstOcc[vi] = q
					p++
					continue
				}
				vlen := varAssLen[v1]
				vstart := firstInstOcc[v1]
				match := true
				for i := 0; i < vlen; i++ {
					if q+i >= bigInstLen || bigSubstInstAss[vstart+i] != bigSubstInstAss[q+i] {
						match = false
						break
					}
				}
				if !match {
					if !backtrack() {
						breakFlag = true
						break
					}
				} else {
					p++
					q += vlen
				}
			}
		}

		if breakFlag {
			if ambiguityCheck {
				return result
			}
			if wp.ErrorCount == 0 {
				var details string
				reqHyps := db.ReqHypSpan(substScheme)
				jCount := len(reqHyps)
				for i := 0; i < jCount; i++ {
					k := wp.RpnStack[wp.RpnStackPtr-jCount+i]
					sl := v.stepSlices[k]
					instStr := "? (Unknown step or previous error; unification ignored)"
					if sl.valid {
						instStr = db.CvtMToString(v.sliceData(sl))
					}
					details += "\n  Hypothesis " + FormatInt(int64(i+1)) + ":  " +
						db.CvtMToString(db.MathSpan(reqHyps[i])) +
						"\n  Step " + FormatInt(int64(k+1)) + ":  " + instStr
				}
				v.reportStepError(step, statementNum,
					"The hypotheses of statement \""+schemeMeta.LabelName+
						"\" at proof step "+FormatInt(int64(step+1))+
						" cannot be unified."+details)
			}
			wp.ErrorCount++
			return nil
		}

		if ambiguityCheck {
			if unkHypFlag {
				return nil
			}
			saveResult = slices.Clone(result)
			result = result[:0]
		} else if v.GetStep.StepNum != 0 {
			if step+1 == v.GetStep.StepNum {
				v.GetStep.SourceSubstVars = db.ExtractVars(db.MathSpan(substScheme))
				v.GetStep.SourceSubstVals = make([]MathString, len(v.GetStep.SourceSubstVars))
				for m, sv := range v.GetStep.SourceSubstVars {
					pos := db.MathTokens[sv].Tmp
					start := firstInstOcc[pos]
					length := varAssLen[pos]
					v.GetStep.SourceSubstVals[m] = slices.Clone(bigSubstInstAss[start : start+length])
				}
			}
			reqHyps := db.ReqHypSpan(substScheme)
			for j, hStmt := range reqHyps {
				if wp.RpnStack[wp.RpnStackPtr-len(reqHyps)+j] == v.GetStep.StepNum-1 {
					v.GetStep.TargetSubstVars = db.ExtractVars(db.MathSpan(hStmt))
					v.GetStep.TargetSubstVals = make([]MathString, len(v.GetStep.TargetSubstVars))
					for m, tv := range v.GetStep.TargetSubstVars {
						pos := db.MathTokens[tv].Tmp
						start := firstInstOcc[pos]
						length := varAssLen[pos]
						v.GetStep.TargetSubstVals[m] = slices.Clone(bigSubstInstAss[start : start+length])
					}
				}
			}
		}

		// Disjoint variable check (first unification only).
		if !ambiguityCheck && scheme.ReqDisjLen > 0 {
			dA := db.ReqDisjASpan(substScheme)
			dB := db.ReqDisjBSpan(substScheme)
			for pos := range dA {
				sA := db.MathTokens[dA[pos]].Tmp
				sB := db.MathTokens[dB[pos]].Tmp
				offA := firstInstOcc[sA]
				lenA := varAssLen[sA]
				offB := firstInstOcc[sB]
				lenB := varAssLen[sB]
				for a := 0; a < lenA; a++ {
					aTok := bigSubstInstAss[offA+a]
					if db.MathTokens[aTok].TokenType == TokCon {
						continue
					}
					for b := 0; b < lenB; b++ {
						bTok := bigSubstInstAss[offB+b]
						if db.MathTokens[bTok].TokenType == TokCon {
							continue
						}
						if aTok == bTok {
							if wp.ErrorCount == 0 {
								v.reportStepError(step, statementNum,
									"There is a disjoint variable ($d) violation at proof step "+
										FormatInt(int64(step+1))+".  Assertion \""+schemeMeta.LabelName+
										"\" requires that variables \""+db.MathTokens[dA[pos]].TokenName+
										"\" and \""+db.MathTokens[dB[pos]].TokenName+
										"\" be disjoint.  But \""+db.MathTokens[dA[pos]].TokenName+
										"\" was substituted with \""+db.CvtMToString(bigSubstInstAss[offA:offA+lenA])+
										"\" and \""+db.MathTokens[dB[pos]].TokenName+
										"\" was substituted with \""+db.CvtMToString(bigSubstInstAss[offB:offB+lenB])+
										"\".  These substitutions have variable \""+db.MathTokens[aTok].TokenName+
										"\" in common.")
							}
						} else if !v.theoremAllowsDisjoint(aTok, bTok) {
							if wp.ErrorCount == 0 {
								v.reportStepError(step, statementNum,
									"There is a disjoint variable ($d) violation at proof step "+
										FormatInt(int64(step+1))+".  Assertion \""+schemeMeta.LabelName+
										"\" requires that variables \""+db.MathTokens[dA[pos]].TokenName+
										"\" and \""+db.MathTokens[dB[pos]].TokenName+
										"\" be disjoint.  But \""+db.MathTokens[dA[pos]].TokenName+
										"\" was substituted with \""+db.CvtMToString(bigSubstInstAss[offA:offA+lenA])+
										"\" and \""+db.MathTokens[dB[pos]].TokenName+
										"\" was substituted with \""+db.CvtMToString(bigSubstInstAss[offB:offB+lenB])+
										"\".")
								n1 := db.MathTokens[aTok].TokenName
								n2 := db.MathTokens[bTok].TokenName
								lo, hi := n1, n2
								if n2 < n1 {
									lo, hi = n2, n1
								}
								v.io.PrintLongLine("Variables \""+lo+"\" and \""+hi+
									"\" do not have a disjoint variable requirement in the "+
									"assertion being proved, \""+db.StmtMeta[statementNum].LabelName+"\".",
									"", " ")
							}
						}
					}
				}
			}
		}

		concl := db.MathSpan(substScheme)
		result = result[:0]
		for _, tok := range concl {
			if db.MathTokens[tok].TokenType == TokCon {
				result = append(result, tok)
			} else {
				idx := db.MathTokens[tok].Tmp
				start := firstInstOcc[idx]
				length := varAssLen[idx]
				result = append(result, bigSubstInstAss[start:start+length]...)
			}
		}

		if ambiguityCheck {
			if wp.ErrorCount == 0 {
				v.reportStepError(step, statementNum,
					"The unification with the hypotheses of the statement at proof step "+
						FormatInt(int64(step+1))+" is not unique.  Two possible results at this step are \""+
						db.CvtMToString(saveResult)+"\" and \""+db.CvtMToString(result)+
						"\".  Type \"SHOW PROOF "+db.StmtMeta[statementNum].LabelName+
						"\" to see the proof attempt.")
			}
			wp.ErrorCount++
			return result
		}

		hasNext := false
		for {
			vi--
			if vi < 0 {
				break
			}
			varAssLen[vi]++
			p = firstSchemeOcc[vi] + 1
			q = firstInstOcc[vi] + varAssLen[vi]
			if q <= bigInstLen && bigSubstInstAss[q-1] != sepTok {
				hasNext = true
				break
			}
		}
		if !hasNext {
			return result
		}
		ambiguityCheck = true
	}
}

func (v *Verifier) CleanWrkProof() {
	v.db.WrkProof.CleanMathStrings()
}
