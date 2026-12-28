package mm

import (
	"slices"
	"sort"
)

// HentyEntry mirrors mm::HentyEntry in cpp/src/unifier.hpp.
type HentyEntry struct {
	Vars      []TokenId
	VarStart  []int
	VarLen    []int
	SubstList MathString
}

func (h HentyEntry) clone() HentyEntry {
	return HentyEntry{
		Vars:      slices.Clone(h.Vars),
		VarStart:  slices.Clone(h.VarStart),
		VarLen:    slices.Clone(h.VarLen),
		SubstList: slices.Clone(h.SubstList),
	}
}

// UnifyState holds strongly typed unification backtracking state.
type UnifyState struct {
	UnkVars              []TokenId
	SchemeAUnkVarsLen    int
	AHasUnk              bool
	BHasUnk              bool
	StackTop             int
	StackUnkVar          []TokenId
	StackUnkVarStart     []int
	StackUnkVarLen       []int
	StackSaveUnkVarStart []int // flattened nUnk x nUnk matrix (row st = st*SaveStride)
	StackSaveUnkVarLen   []int // flattened nUnk x nUnk matrix (row st = st*SaveStride)
	SaveStride           int
	StackSaveSchemeA     []MathString
	StackSaveSchemeB     []MathString
	UnifiedScheme        MathString
	OneDirSavedStart     []int
	OneDirSavedLen       []int
	HentyEntries         []HentyEntry
	HentyFirstPending    bool
	Active               bool
	SingleVarExact       bool
}

func (s *UnifyState) Clear() {
	s.UnkVars = s.UnkVars[:0]
	s.SchemeAUnkVarsLen = 0
	s.AHasUnk = false
	s.BHasUnk = false
	s.StackTop = -1
	s.StackUnkVar = s.StackUnkVar[:0]
	s.StackUnkVarStart = s.StackUnkVarStart[:0]
	s.StackUnkVarLen = s.StackUnkVarLen[:0]
	s.StackSaveUnkVarStart = s.StackSaveUnkVarStart[:0]
	s.StackSaveUnkVarLen = s.StackSaveUnkVarLen[:0]
	s.SaveStride = 0
	s.StackSaveSchemeA = s.StackSaveSchemeA[:0]
	s.StackSaveSchemeB = s.StackSaveSchemeB[:0]
	s.UnifiedScheme = s.UnifiedScheme[:0]
	s.OneDirSavedStart = s.OneDirSavedStart[:0]
	s.OneDirSavedLen = s.OneDirSavedLen[:0]
	s.HentyEntries = s.HentyEntries[:0]
	s.HentyFirstPending = false
	s.Active = false
	s.SingleVarExact = false
}

func (s *UnifyState) clone() UnifyState {
	out := UnifyState{
		UnkVars:              slices.Clone(s.UnkVars),
		SchemeAUnkVarsLen:    s.SchemeAUnkVarsLen,
		AHasUnk:              s.AHasUnk,
		BHasUnk:              s.BHasUnk,
		StackTop:             s.StackTop,
		StackUnkVar:          slices.Clone(s.StackUnkVar),
		StackUnkVarStart:     slices.Clone(s.StackUnkVarStart),
		StackUnkVarLen:       slices.Clone(s.StackUnkVarLen),
		StackSaveUnkVarStart: slices.Clone(s.StackSaveUnkVarStart),
		StackSaveUnkVarLen:   slices.Clone(s.StackSaveUnkVarLen),
		SaveStride:           s.SaveStride,
		UnifiedScheme:        slices.Clone(s.UnifiedScheme),
		OneDirSavedStart:     slices.Clone(s.OneDirSavedStart),
		OneDirSavedLen:       slices.Clone(s.OneDirSavedLen),
		HentyFirstPending:    s.HentyFirstPending,
		Active:               s.Active,
	}
	if len(s.StackSaveSchemeA) > 0 {
		out.StackSaveSchemeA = make([]MathString, len(s.StackSaveSchemeA))
		for i, v := range s.StackSaveSchemeA {
			out.StackSaveSchemeA[i] = slices.Clone(v)
		}
	}
	if len(s.StackSaveSchemeB) > 0 {
		out.StackSaveSchemeB = make([]MathString, len(s.StackSaveSchemeB))
		for i, v := range s.StackSaveSchemeB {
			out.StackSaveSchemeB[i] = slices.Clone(v)
		}
	}
	if len(s.HentyEntries) > 0 {
		out.HentyEntries = make([]HentyEntry, len(s.HentyEntries))
		for i, e := range s.HentyEntries {
			out.HentyEntries[i] = e.clone()
		}
	}
	return out
}

// Unifier implements Proof Assistant unification (mirroring cpp/src/unifier.cpp).
type Unifier struct {
	db *Database
	io *ConsoleIO

	MinSubstLen       int
	UserMaxUnifTrials int
	UnifTrialCount    int
	UnifTimeouts      int
	HentyFilter       bool

	constCacheInit   bool
	firstConst       []byte
	lastConst        []byte
	oneConst         []byte
	bracketMatchInit bool
	bracketMatchOn   bool

	// Reusable scratch slices to avoid per-call GC allocations.
	stackPos []int32
	tokSlot  []int
	schABuf  MathString
	schBBuf  MathString
	substBuf MathString
	tmpBuf   MathString

	// bracketClass[token] is a small opcode for the bracket-matching heuristic.
	// Rebuilt when the math-token table grows (dummy variables).
	bracketClass []byte
	unkMark      []uint32
	unkMarkGen   uint32
}

func NewUnifier(db *Database, ioCtx *ConsoleIO) *Unifier {
	return &Unifier{
		db:                db,
		io:                ioCtx,
		MinSubstLen:       1,
		UserMaxUnifTrials: 100000,
		HentyFilter:       true,
		bracketMatchOn:    true,
	}
}

// NewWorkerUnifier clones read-only caches from parent for race-free parallel screening.
// Caller must have called parent.ensureConstAndBracketCaches() and parent.ensureBracketClass().
func NewWorkerUnifier(parent *Unifier, ioCtx *ConsoleIO) *Unifier {
	return &Unifier{
		db:                parent.db,
		io:                ioCtx,
		MinSubstLen:       parent.MinSubstLen,
		UserMaxUnifTrials: parent.UserMaxUnifTrials,
		HentyFilter:       parent.HentyFilter,
		constCacheInit:    parent.constCacheInit,
		firstConst:        parent.firstConst,
		lastConst:         parent.lastConst,
		oneConst:          parent.oneConst,
		bracketMatchInit:  parent.bracketMatchInit,
		bracketMatchOn:    parent.bracketMatchOn,
		bracketClass:      parent.bracketClass,
	}
}

func (u *Unifier) ResetDatabaseCache() {
	u.constCacheInit = false
	u.firstConst = nil
	u.lastConst = nil
	u.oneConst = nil
	u.bracketMatchInit = false
	u.bracketMatchOn = true
	u.bracketClass = nil
	u.unkMark = nil
	u.unkMarkGen = 1
}

// BracketMatchOn reports whether the bracket-matching unification heuristic is active.
func (u *Unifier) BracketMatchOn() bool { return u.bracketMatchOn }

// BracketClass returns the read-only per-token bracket opcode table.
func (u *Unifier) BracketClass() []byte { return u.bracketClass }

// Bracket opcodes for the matching heuristic.
const (
	brOpenParen    byte = 1
	brCloseParen   byte = 2
	brOpenBrace    byte = 3
	brCloseBrace   byte = 4
	brOpenBracket  byte = 5
	brCloseBracket byte = 6
	brOpenAngle    byte = 7
	brCloseAngle   byte = 8
	brOpenUnder    byte = 9
	brCloseUnder   byte = 10
)

func bracketClassOf(name string) byte {
	if len(name) == 1 {
		switch name[0] {
		case '(':
			return brOpenParen
		case ')':
			return brCloseParen
		case '{':
			return brOpenBrace
		case '}':
			return brCloseBrace
		case '[':
			return brOpenBracket
		case ']':
			return brCloseBracket
		}
		return 0
	}
	if len(name) == 2 {
		if name[0] == '<' && name[1] == '.' {
			return brOpenAngle
		}
		if name[0] == '>' && name[1] == '.' {
			return brCloseAngle
		}
		if name[0] == '[' && name[1] == '_' {
			return brOpenUnder
		}
		if name[0] == ']' && name[1] == '_' {
			return brCloseUnder
		}
	}
	return 0
}

func (u *Unifier) ensureBracketClass() {
	toks := u.db.MathTokens
	// Names are immutable once assigned, so a table of this length stays valid.
	if len(u.bracketClass) == len(toks) && u.bracketClass != nil {
		return
	}
	if cap(u.bracketClass) < len(toks) {
		u.bracketClass = make([]byte, len(toks))
	} else {
		u.bracketClass = u.bracketClass[:len(toks)]
	}
	for i := range toks {
		u.bracketClass[i] = bracketClassOf(toks[i].TokenName)
	}
}

// hasBracketMismatch3 returns 0=OK, 1=unclosed open bracket, 2=negative (unmatched close) bracket.
func (u *Unifier) hasBracketMismatch3(m []TokenId) int {
	if len(u.bracketClass) < len(u.db.MathTokens) {
		u.ensureBracketClass()
	}
	cls := u.bracketClass
	clsLen := len(cls)
	if len(m) == 1 {
		tok := m[0]
		if tok >= 0 && int(tok) < clsLen {
			c := cls[tok]
			if c != 0 {
				if c&1 != 0 {
					return 1
				}
				return 2
			}
		}
		return 0
	}
	var pCount, bCount, kCount, tCount, uCount int
	for _, tok := range m {
		if tok < 0 || int(tok) >= clsLen {
			continue
		}
		c := cls[tok]
		if c == 0 {
			continue
		}
		switch c {
		case brOpenParen:
			pCount++
		case brCloseParen:
			pCount--
			if pCount < 0 {
				return 2
			}
		case brOpenBrace:
			bCount++
		case brCloseBrace:
			bCount--
			if bCount < 0 {
				return 2
			}
		case brOpenBracket:
			kCount++
		case brCloseBracket:
			kCount--
			if kCount < 0 {
				return 2
			}
		case brOpenAngle:
			tCount++
		case brCloseAngle:
			tCount--
			if tCount < 0 {
				return 2
			}
		case brOpenUnder:
			uCount++
		case brCloseUnder:
			uCount--
			if uCount < 0 {
				return 2
			}
		}
	}
	if pCount != 0 || bCount != 0 || kCount != 0 || tCount != 0 || uCount != 0 {
		return 1
	}
	return 0
}

func (u *Unifier) hasBracketMismatch(m []TokenId) bool {
	return u.hasBracketMismatch3(m) != 0
}

func (u *Unifier) applySubstUnif(target, substitution MathString, substToken TokenId, delta int, state *UnifyState, adjustP bool, p *int) MathString {
	count := 0
	for _, t := range target {
		if t == substToken {
			count++
		}
	}
	if count == 0 {
		return target
	}
	need := len(target) + count*delta
	next := u.tmpBuf[:0]
	if cap(next) < need {
		next = make(MathString, 0, need)
	}
	curP := *p
	stackTop := state.StackTop
	for _, t := range target {
		if t == substToken {
			if adjustP {
				k0 := len(next)
				if k0 <= curP {
					if k0 < curP {
						for i := 0; i <= stackTop; i++ {
							if k0 < state.StackUnkVarStart[i] {
								state.StackUnkVarStart[i] += delta
							} else if k0 < state.StackUnkVarStart[i]+state.StackUnkVarLen[i] {
								state.StackUnkVarLen[i] += delta
							}
						}
					}
					curP += delta
				}
			}
			next = append(next, substitution...)
		} else {
			next = append(next, t)
		}
	}
	if adjustP {
		*p = curP
	}
	u.tmpBuf = target[:0]
	return next
}

func (u *Unifier) ensureConstAndBracketCaches() {
	if !u.constCacheInit {
		u.constCacheInit = true
		n := int(u.db.NumMathTokens)
		u.firstConst = make([]byte, n)
		u.lastConst = make([]byte, n)
		u.oneConst = make([]byte, n)
		for stmt := StmtId(1); stmt <= u.db.NumStatements; stmt++ {
			if u.db.Statements[stmt].Type != StmtA {
				continue
			}
			ms := u.db.MathSpan(stmt)
			if len(ms) < 2 {
				continue
			}
			if int(ms[1]) < n && u.db.MathTokens[ms[1]].TokenType == TokCon {
				u.firstConst[ms[1]] = 1
				if len(ms) == 2 {
					u.oneConst[ms[1]] = 1
				}
			}
			last := ms[len(ms)-1]
			if int(last) < n && u.db.MathTokens[last].TokenType == TokCon {
				u.lastConst[last] = 1
			}
		}
	}
	if !u.bracketMatchInit {
		u.bracketMatchInit = true
		u.bracketMatchOn = true
		for stmt := StmtId(1); stmt <= u.db.NumStatements; stmt++ {
			if u.db.Statements[stmt].Type != StmtA {
				continue
			}
			if u.hasBracketMismatch(u.db.MathSpan(stmt)) {
				u.io.PrintLongLine(
					"The bracket matching unification heuristic was turned off for this database "+
						"because of a bracket mismatch in statement \""+
						u.db.StmtMeta[stmt].LabelName+"\".",
					"    ", " ")
				u.bracketMatchOn = false
				break
			}
		}
	}
}

func (u *Unifier) MakeSubstUnif(trialScheme []TokenId, state *UnifyState) (result MathString, newVarFlag bool) {
	stackTop := state.StackTop
	unkThreshold := u.db.NumMathTokens
	nToks := len(u.db.MathTokens)
	if len(u.tokSlot) < nToks {
		u.tokSlot = make([]int, nToks)
		for i := range u.tokSlot {
			u.tokSlot[i] = -1
		}
	}
	tokSlot := u.tokSlot
	for i := 0; i <= stackTop; i++ {
		tokSlot[state.StackUnkVar[i]] = i
	}
	result = result[:0]
	for _, tok := range trialScheme {
		if tok < 0 || int(tok) >= nToks {
			continue
		}
		if u.db.MathTokens[tok].TokenType == TokCon || tok <= unkThreshold {
			result = append(result, tok)
		} else {
			slot := tokSlot[tok]
			if slot != -1 {
				start := state.StackUnkVarStart[slot]
				length := state.StackUnkVarLen[slot]
				result = append(result, state.UnifiedScheme[start:start+length]...)
			} else {
				newVarFlag = true
				result = append(result, tok)
			}
		}
	}
	for i := 0; i <= stackTop; i++ {
		tokSlot[state.StackUnkVar[i]] = -1
	}
	return result, newVarFlag
}

func (u *Unifier) MakeSubstUnifInto(trialScheme []TokenId, state *UnifyState, dst MathString) (MathString, bool) {
	stackTop := state.StackTop
	unkThreshold := u.db.NumMathTokens
	nToks := len(u.db.MathTokens)
	if stackTop < 0 {
		dst = append(dst[:0], trialScheme...)
		newVar := false
		for _, tok := range dst {
			if tok >= 0 && int(tok) < nToks && u.db.MathTokens[tok].TokenType != TokCon && tok > unkThreshold {
				newVar = true
				break
			}
		}
		return dst, newVar
	}
	if len(u.tokSlot) < nToks {
		u.tokSlot = make([]int, nToks)
		for i := range u.tokSlot {
			u.tokSlot[i] = -1
		}
	}
	tokSlot := u.tokSlot
	for i := 0; i <= stackTop; i++ {
		tokSlot[state.StackUnkVar[i]] = i
	}
	dst = dst[:0]
	newVar := false
	for _, tok := range trialScheme {
		if tok < 0 || int(tok) >= nToks {
			continue
		}
		if u.db.MathTokens[tok].TokenType == TokCon || tok <= unkThreshold {
			dst = append(dst, tok)
		} else {
			slot := tokSlot[tok]
			if slot != -1 {
				start := state.StackUnkVarStart[slot]
				length := state.StackUnkVarLen[slot]
				dst = append(dst, state.UnifiedScheme[start:start+length]...)
			} else {
				newVar = true
				dst = append(dst, tok)
			}
		}
	}
	for i := 0; i <= stackTop; i++ {
		tokSlot[state.StackUnkVar[i]] = -1
	}
	return dst, newVar
}

func (u *Unifier) Unify(schemeA, schemeB []TokenId, state *UnifyState, reEntry bool) byte {
	if len(schemeA) == 0 || len(schemeB) == 0 {
		u.io.Bug(1901)
		return 0
	}
	sep := u.db.NumMathTokens
	mathToks := u.db.MathTokens

	if mathToks[schemeA[0]].TokenType == TokCon && mathToks[schemeB[0]].TokenType == TokCon &&
		schemeA[0] != schemeB[0] {
		return 0
	}
	if mathToks[schemeA[len(schemeA)-1]].TokenType == TokCon && mathToks[schemeB[len(schemeB)-1]].TokenType == TokCon &&
		schemeA[len(schemeA)-1] != schemeB[len(schemeB)-1] {
		return 0
	}

	var schA, schB, substitution MathString
	p := 0
	timeoutAbort := false
	nToks := len(mathToks)
	u.ensureConstAndBracketCaches()
	if u.bracketMatchOn && len(u.bracketClass) < nToks {
		u.ensureBracketClass()
	}

	// Exact 1-dummy-var fast path (zero backtracking, zero scratch scheme copies).
	if reEntry && state.SingleVarExact {
		state.Clear()
		return 0
	}
	if !reEntry {
		varPos := 0
		varCount := 0
		hasSep := false
		aLen := len(schemeA)
		for i := 0; i < aLen; i++ {
			tok := schemeA[i]
			if tok == sep {
				hasSep = true
				break
			}
			if tok > sep {
				varPos = i
				varCount++
				if varCount > 1 {
					break
				}
			}
		}
		if !hasSep && varCount == 1 {
			bLen := len(schemeB)
			prefLen := varPos
			sufLen := aLen - varPos - 1
			minGap := 0
			if u.MinSubstLen > 0 {
				minGap = u.MinSubstLen
			}
			if bLen < prefLen+sufLen+minGap {
				return 0
			}
			bHasSpecial := false
			for _, tok := range schemeB {
				if tok >= sep {
					bHasSpecial = true
					break
				}
			}
			if !bHasSpecial {
				if prefLen > 0 && !slices.Equal(schemeA[:prefLen], schemeB[:prefLen]) {
					return 0
				}
				if sufLen > 0 && !slices.Equal(schemeA[varPos+1:], schemeB[bLen-sufLen:]) {
					return 0
				}
				cand := schemeB[prefLen : bLen-sufLen]
				candLen := len(cand)
				if candLen > 0 && u.MinSubstLen > 0 {
					f := cand[0]
					if f >= 0 && int(f) < len(u.firstConst) && mathToks[f].TokenType == TokCon {
						if u.firstConst[f] == 0 {
							return 0
						}
						if candLen == 1 && u.oneConst[f] == 0 {
							return 0
						}
					}
					l := cand[candLen-1]
					if l >= 0 && int(l) < len(u.lastConst) && mathToks[l].TokenType == TokCon {
						if u.lastConst[l] == 0 {
							return 0
						}
					}
				}
				if u.bracketMatchOn && candLen > 0 && u.hasBracketMismatch3(cand) != 0 {
					return 0
				}
				unkVar := schemeA[varPos]
				state.Clear()
				state.Active = true
				state.AHasUnk = true
				state.BHasUnk = false
				state.SingleVarExact = true
				state.SchemeAUnkVarsLen = 1
				state.UnkVars = append(state.UnkVars, unkVar)
				state.StackTop = 0
				state.StackUnkVar = append(state.StackUnkVar, unkVar)
				state.StackUnkVarStart = append(state.StackUnkVarStart, prefLen)
				state.StackUnkVarLen = append(state.StackUnkVarLen, candLen)
				state.UnifiedScheme = append(state.UnifiedScheme, schemeB...)
				return 1
			}
		}
	}
	if len(u.stackPos) < nToks {
		u.stackPos = make([]int32, nToks)
		for i := range u.stackPos {
			u.stackPos[i] = -1
		}
	}
	stackPos := u.stackPos
	defer func() {
		for i := 0; i <= state.StackTop; i++ {
			stackPos[state.StackUnkVar[i]] = -1
		}
	}()

	if !reEntry {
		state.Clear()
		// First-seen order must match the previous linear scan.
		if len(u.unkMark) < nToks {
			u.unkMark = make([]uint32, nToks)
			u.unkMarkGen = 1
		}
		u.unkMarkGen++
		if u.unkMarkGen == 0 {
			clear(u.unkMark)
			u.unkMarkGen = 1
		}
		gen := u.unkMarkGen
		unkMark := u.unkMark
		addUnk := func(t TokenId) {
			if t > sep && int(t) < len(unkMark) && unkMark[t] != gen {
				unkMark[t] = gen
				state.UnkVars = append(state.UnkVars, t)
			}
		}
		for _, t := range schemeA {
			addUnk(t)
		}
		state.SchemeAUnkVarsLen = len(state.UnkVars)
		for _, t := range schemeB {
			addUnk(t)
		}

		nUnk := len(state.UnkVars)
		state.AHasUnk = state.SchemeAUnkVarsLen > 0
		state.BHasUnk = nUnk > state.SchemeAUnkVarsLen
		state.StackTop = -1
		if cap(state.StackUnkVar) < nUnk {
			state.StackUnkVar = make([]TokenId, nUnk)
		} else {
			state.StackUnkVar = state.StackUnkVar[:nUnk]
		}
		if cap(state.StackUnkVarStart) < nUnk {
			state.StackUnkVarStart = make([]int, nUnk)
		} else {
			state.StackUnkVarStart = state.StackUnkVarStart[:nUnk]
		}
		if cap(state.StackUnkVarLen) < nUnk {
			state.StackUnkVarLen = make([]int, nUnk)
		} else {
			state.StackUnkVarLen = state.StackUnkVarLen[:nUnk]
		}
		state.SaveStride = nUnk
		matNeed := nUnk * nUnk
		if cap(state.StackSaveUnkVarStart) < matNeed {
			state.StackSaveUnkVarStart = make([]int, matNeed)
		} else {
			state.StackSaveUnkVarStart = state.StackSaveUnkVarStart[:matNeed]
		}
		if cap(state.StackSaveUnkVarLen) < matNeed {
			state.StackSaveUnkVarLen = make([]int, matNeed)
		} else {
			state.StackSaveUnkVarLen = state.StackSaveUnkVarLen[:matNeed]
		}
		if state.AHasUnk {
			if cap(state.StackSaveSchemeA) < nUnk {
				state.StackSaveSchemeA = make([]MathString, nUnk)
			} else {
				state.StackSaveSchemeA = state.StackSaveSchemeA[:nUnk]
			}
		}
		if state.BHasUnk {
			if cap(state.StackSaveSchemeB) < nUnk {
				state.StackSaveSchemeB = make([]MathString, nUnk)
			} else {
				state.StackSaveSchemeB = state.StackSaveSchemeB[:nUnk]
			}
		}

		schA = append(u.schABuf[:0], schemeA...)
		schA = append(schA, sep)
		schB = append(u.schBBuf[:0], schemeB...)
		schB = append(schB, sep)
		substitution = u.substBuf[:0]
	} else {
		for i := 0; i <= state.StackTop; i++ {
			stackPos[state.StackUnkVar[i]] = int32(i)
		}
		if !state.AHasUnk {
			schA = append(u.schABuf[:0], schemeA...)
			schA = append(schA, sep)
		} else {
			schA = u.schABuf[:0]
		}
		if !state.BHasUnk {
			schB = append(u.schBBuf[:0], schemeB...)
			schB = append(schB, sep)
		} else {
			schB = u.schBBuf[:0]
		}
		substitution = u.substBuf[:0]
		goto backtrack
	}

reEntry1:
	reEntry = false

scan:
	for p+1 < len(schA) && p+1 < len(schB) && schA[p] == schB[p] {
		p++
	}
	if p >= len(schA) || p >= len(schB) {
		goto backtrack
	}
	if schA[p] == sep || schB[p] == sep {
		if schA[p] != schB[p] {
			if schA[p] <= sep && schB[p] <= sep {
				goto backtrack
			}
		} else if p+1 == len(schA) {
			u.schABuf = schA[:0]
			u.schBBuf = schB[:0]
			u.substBuf = substitution[:0]
			state.UnifiedScheme = append(state.UnifiedScheme[:0], schA[:len(schA)-1]...)
			state.Active = true
			return 1
		}
	}

	{
		aUnk := schA[p] > sep
		bUnk := schB[p] > sep
		useA := false
		if aUnk && bUnk {
			useA = stackPos[schB[p]] == -1
		} else if aUnk {
			useA = true
		} else if bUnk {
			useA = false
		} else {
			goto backtrack
		}

		srcSch := schB
		otherSch := schA
		if useA {
			srcSch = schA
			otherSch = schB
		}
		substToken := srcSch[p]

		if stackPos[substToken] == -1 {
			state.StackTop++
			st := state.StackTop
			state.StackUnkVar[st] = substToken
			stackPos[substToken] = int32(st)
			state.StackUnkVarStart[st] = p
			state.StackUnkVarLen[st] = u.MinSubstLen
			row := st * state.SaveStride
			copy(state.StackSaveUnkVarStart[row:row+st+1], state.StackUnkVarStart[:st+1])
			copy(state.StackSaveUnkVarLen[row:row+st+1], state.StackUnkVarLen[:st+1])
			if state.AHasUnk {
				state.StackSaveSchemeA[st] = append(state.StackSaveSchemeA[st][:0], schA...)
			}
			if state.BHasUnk {
				state.StackSaveSchemeB[st] = append(state.StackSaveSchemeB[st][:0], schB...)
			}
		}

		st := state.StackTop
		if substToken != state.StackUnkVar[st] {
			if useA {
				u.io.Bug(1904)
			} else {
				u.io.Bug(1903)
			}
			goto abort
		}

		length := state.StackUnkVarLen[st]
		if p+length > len(otherSch) {
			stackPos[state.StackUnkVar[st]] = -1
			state.StackTop--
			goto backtrack
		}
		cand := otherSch[p : p+length]

		if len(cand) > 0 && cand[0] == sep {
			stackPos[state.StackUnkVar[st]] = -1
			state.StackTop--
			goto backtrack
		}
		if len(cand) > 0 && u.MinSubstLen > 0 {
			f := cand[0]
			if f >= 0 && int(f) < len(u.firstConst) && mathToks[f].TokenType == TokCon {
				if u.firstConst[f] == 0 {
					// Leading token never changes as length increases -> exhaust variable immediately.
					stackPos[state.StackUnkVar[st]] = -1
					state.StackTop--
					goto backtrack
				}
				if len(cand) == 1 && u.oneConst[f] == 0 {
					goto backtrack
				}
			}
			l := cand[len(cand)-1]
			if l >= 0 && int(l) < len(u.lastConst) && mathToks[l].TokenType == TokCon {
				if u.lastConst[l] == 0 {
					goto backtrack
				}
			}
		}
		if u.bracketMatchOn && len(cand) > 0 {
			bm := u.hasBracketMismatch3(cand)
			if bm == 2 {
				stackPos[state.StackUnkVar[st]] = -1
				state.StackTop--
				goto backtrack
			}
			if bm != 0 {
				goto backtrack
			}
		}
		if slices.Contains(cand, substToken) {
			goto backtrack
		}
		substitution = append(substitution[:0], cand...)

		delta := len(substitution) - 1
		if state.AHasUnk {
			schA = u.applySubstUnif(schA, substitution, substToken, delta, state, useA, &p)
		}
		if state.BHasUnk {
			schB = u.applySubstUnif(schB, substitution, substToken, delta, state, !useA, &p)
		}
		p++
		goto scan
	}

backtrack:
	if state.StackTop < 0 {
		goto abort
	}
	if u.UnifTrialCount > 0 {
		u.UnifTrialCount++
		if u.UnifTrialCount > u.UserMaxUnifTrials {
			u.UnifTimeouts++
			timeoutAbort = true
			goto abort
		}
	}
	{
		st := state.StackTop
		row := st * state.SaveStride
		state.StackSaveUnkVarLen[row+st]++
		copy(state.StackUnkVarStart[:st+1], state.StackSaveUnkVarStart[row:row+st+1])
		if state.AHasUnk {
			schA = append(schA[:0], state.StackSaveSchemeA[st]...)
		}
		if state.BHasUnk {
			schB = append(schB[:0], state.StackSaveSchemeB[st]...)
		}
		p = state.StackUnkVarStart[st]
	}

switchVarToB:
	{
		st := state.StackTop
		row := st * state.SaveStride
		copy(state.StackUnkVarLen[:st+1], state.StackSaveUnkVarLen[row:row+st+1])
		vlen := state.StackUnkVarLen[st]
		checkIdx := p - 1 + vlen
		if p < len(schA) && state.StackUnkVar[st] == schA[p] {
			if checkIdx >= 0 && (checkIdx >= len(schB) || schB[checkIdx] == sep) {
				stackPos[state.StackUnkVar[st]] = -1
				if p < len(schB) && schB[p] > sep {
					if stackPos[schB[p]] != -1 {
						u.io.Bug(1905)
					}
					state.StackUnkVar[st] = schB[p]
					stackPos[schB[p]] = int32(st)
					state.StackUnkVarLen[st] = u.MinSubstLen
					state.StackSaveUnkVarLen[row+st] = u.MinSubstLen
					goto switchVarToB
				}
				state.StackTop--
				goto backtrack
			}
		} else {
			if checkIdx >= 0 && (checkIdx >= len(schA) || schA[checkIdx] == sep) {
				stackPos[state.StackUnkVar[st]] = -1
				state.StackTop--
				goto backtrack
			}
		}
	}
	if reEntry {
		goto reEntry1
	}
	goto scan

abort:
	u.schABuf = schA[:0]
	u.schBBuf = schB[:0]
	u.substBuf = substitution[:0]
	for i := 0; i <= state.StackTop; i++ {
		stackPos[state.StackUnkVar[i]] = -1
	}
	state.Clear()
	if timeoutAbort {
		return 2
	}
	return 0
}

func (u *Unifier) OneDirUnif(schemeA, schemeB []TokenId, state *UnifyState, reEntry bool) byte {
	if !reEntry {
		r := u.Unify(schemeA, schemeB, state, false)
		if r == 1 {
			state.OneDirSavedStart = slices.Clone(state.StackUnkVarStart)
			state.OneDirSavedLen = slices.Clone(state.StackUnkVarLen)
		}
		return r
	}
	for {
		r := u.Unify(schemeA, schemeB, state, true)
		if r != 1 {
			return r
		}
		for i := 0; i < state.SchemeAUnkVarsLen; i++ {
			if state.StackUnkVarStart[i] != state.OneDirSavedStart[i] ||
				state.StackUnkVarLen[i] != state.OneDirSavedLen[i] {
				state.OneDirSavedStart = slices.Clone(state.StackUnkVarStart)
				state.OneDirSavedLen = slices.Clone(state.StackUnkVarLen)
				return 1
			}
		}
	}
}

func (u *Unifier) hentyNormalize(state *UnifyState) HentyEntry {
	vars := state.StackTop + 1
	out := HentyEntry{
		Vars:     slices.Clone(state.StackUnkVar[:vars]),
		VarStart: slices.Clone(state.StackUnkVarStart[:vars]),
		VarLen:   slices.Clone(state.StackUnkVarLen[:vars]),
	}
	raw := slices.Clone(state.UnifiedScheme)
	sep := u.db.NumMathTokens
	for i := 0; i < vars; i++ {
		if out.VarLen[i] == 1 {
			s := out.VarStart[i]
			var2 := raw[s]
			if var2 > sep && out.Vars[i] > var2 {
				var1 := out.Vars[i]
				out.Vars[i] = var2
				if raw[s] == var2 {
					raw[s] = var1
				}
			}
		}
	}
	order := make([]int, vars)
	for i := range order {
		order[i] = i
	}
	sort.Slice(order, func(i, j int) bool {
		return out.Vars[order[i]] < out.Vars[order[j]]
	})
	sorted := HentyEntry{
		Vars:     make([]TokenId, 0, vars),
		VarStart: make([]int, 0, vars),
		VarLen:   make([]int, 0, vars),
	}
	pos := 0
	for _, idx := range order {
		sorted.Vars = append(sorted.Vars, out.Vars[idx])
		sorted.VarStart = append(sorted.VarStart, pos)
		sorted.VarLen = append(sorted.VarLen, out.VarLen[idx])
		st := out.VarStart[idx]
		ln := out.VarLen[idx]
		sorted.SubstList = append(sorted.SubstList, raw[st:st+ln]...)
		pos += ln
	}
	return sorted
}

func (u *Unifier) hentyMatch(state *UnifyState, entry HentyEntry) bool {
	for _, e := range state.HentyEntries {
		if slices.Equal(e.Vars, entry.Vars) && slices.Equal(e.VarStart, entry.VarStart) && slices.Equal(e.SubstList, entry.SubstList) {
			return true
		}
	}
	return false
}

func (u *Unifier) UnifyH(schemeA, schemeB []TokenId, state *UnifyState, reEntry bool) byte {
	if !u.HentyFilter {
		return u.Unify(schemeA, schemeB, state, reEntry)
	}
	if !reEntry {
		r := u.Unify(schemeA, schemeB, state, false)
		if r == 1 && state.AHasUnk && state.BHasUnk {
			// Defer Henty normalization until a second solution is actually requested.
			state.HentyFirstPending = true
		}
		return r
	}
	if !(state.AHasUnk && state.BHasUnk) {
		return u.Unify(schemeA, schemeB, state, true)
	}
	if state.HentyFirstPending {
		state.HentyFirstPending = false
		e := u.hentyNormalize(state)
		state.HentyEntries = append(state.HentyEntries, e)
	}
	for {
		r := u.Unify(schemeA, schemeB, state, true)
		if r != 1 {
			return r
		}
		e := u.hentyNormalize(state)
		if !u.hentyMatch(state, e) {
			state.HentyEntries = append(state.HentyEntries, e)
			return 1
		}
	}
}

func (u *Unifier) UniqueUnif(schemeA, schemeB []TokenId, state *UnifyState) byte {
	r1 := u.UnifyH(schemeA, schemeB, state, false)
	if r1 != 1 {
		return r1
	}
	saved := state.clone()
	r2 := u.UnifyH(schemeA, schemeB, state, true)
	if r2 == 0 {
		*state = saved
		return 1
	}
	state.Clear()
	if r2 == 2 {
		return 2
	}
	return 3
}

func (u *Unifier) PrintSubst(state *UnifyState) {
	for d := 0; d <= state.StackTop; d++ {
		st := state.StackUnkVarStart[d]
		ln := state.StackUnkVarLen[d]
		u.io.PrintLongLine(
			" Variable '"+u.db.MathTokens[state.StackUnkVar[d]].TokenName+
				"' was replaced with '"+u.db.CvtMToString(state.UnifiedScheme[st:st+ln])+"'.",
			"    ", " ")
	}
}
