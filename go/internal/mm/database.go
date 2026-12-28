package mm

import (
	"slices"
	"strings"
)

// Core ID types mirroring cpp/src/database.hpp.
type TokenId = int32
type StmtId = int32
type MathString = []TokenId
type ProofString = []StmtId

// Token types matching enum mTokenType in src/mmdata.h.
const (
	TokVar byte = 0
	TokCon byte = 1
)

// Statement type characters matching src/mmdata.h.
const (
	StmtLb      byte = '{' // ${
	StmtRb      byte = '}' // $}
	StmtV       byte = 'v' // $v
	StmtC       byte = 'c' // $c
	StmtA       byte = 'a' // $a
	StmtD       byte = 'd' // $d
	StmtE       byte = 'e' // $e
	StmtF       byte = 'f' // $f
	StmtP       byte = 'p' // $p
	StmtEq      byte = '=' // $=
	StmtSc      byte = '.' // $.
	StmtIllegal byte = '?' // anything else
)

// Markup constants matching src/mmdata.h.
const (
	ProofDiscouragedMarkup = "(Proof modification is discouraged.)"
	UsageDiscouragedMarkup = "(New usage is discouraged.)"
	DefaultContributor     = "?who?"

	MarkupReset            byte = 0
	MarkupProofDiscouraged byte = 1
	MarkupUsageDiscouraged byte = 2
)

// Modes for GetContrib().
const (
	GcReset            byte = 0
	GcContributor      byte = 1
	GcContribDate      byte = 2
	GcReviser          byte = 3
	GcReviseDate       byte = 4
	GcShortener        byte = 5
	GcShortenDate      byte = 6
	GcMostRecentDate   byte = 7
	GcErrorCheckSilent byte = 8
	GcErrorCheckPrint  byte = 9
	GcResetStmt        byte = 10
)

// Section heading decorations matching src/mmwtex.h.
const (
	HugeDecoration  = "####"
	BigDecoration   = "#*#*"
	SmallDecoration = "=-=-"
	TinyDecoration  = "-.-."
)

// ProofUnknown is the sentinel for unknown step '?' in a ProofString.
const ProofUnknown StmtId = -StmtId('?')

// SectionSlice is a zero-copy slice into Database.SourceBuf unless mutated.
type SectionSlice struct {
	Offset  int
	Length  int
	Changed bool
	Owned   string
}

func (s *SectionSlice) View(sourceBuf string) string {
	if s.Changed {
		return s.Owned
	}
	if s.Length == 0 || s.Offset > len(sourceBuf) {
		return ""
	}
	avail := len(sourceBuf) - s.Offset
	take := s.Length
	if take > avail {
		take = avail
	}
	return sourceBuf[s.Offset : s.Offset+take]
}

func (s *SectionSlice) SetOwned(str string) {
	s.Owned = str
	s.Length = len(str)
	s.Changed = true
}

func (s *SectionSlice) Clear() {
	s.Offset = 0
	s.Length = 0
	s.Changed = false
	s.Owned = ""
}

// Statement holds hot pointer-free statement fields (GC noscan).
type Statement struct {
	MathOffset       uint32
	MathLen          uint32
	ReqHypOffset     uint32
	ReqHypLen        uint32
	ReqVarOffset     uint32
	ReqVarLen        uint32
	ReqDisjOffset    uint32
	ReqDisjLen       uint32
	NumReqFHyps      uint32
	BeginScopeStmt   StmtId
	EndScopeStmt     StmtId
	Scope            int32
	Type             byte
	UniqueLabel      bool
	HasVarWithoutHyp bool
	CanFastVerify    bool
}

// StatementMeta holds cold statement metadata.
type StatementMeta struct {
	LineNum         int64
	FileName        string
	LabelName       string
	StatementOffset int
	LabelSection    SectionSlice
	MathSection     SectionSlice
	ProofSection    SectionSlice
	OptDisjVarsA    []TokenId
	OptDisjVarsB    []TokenId
	OptDisjVarsStmt []StmtId
	ReqDisjVarsStmt []StmtId
	PinkNumber      int32
	HeaderStartStmt StmtId
}

// MathToken holds symbol declaration metadata.
type MathToken struct {
	TokenName    string
	TokenType    byte
	Active       bool
	Scope        int32
	Tmp          int32
	Statement    StmtId
	EndStatement StmtId
}

// IncludeCall records $[ ... $] file inclusions.
type IncludeCall struct {
	SourceFn             string
	IncludedFn           string
	CurrentOffset        int64
	CurrentLine          int64
	PushOrPop            bool // false = included file, true = continuation of parent
	CurrentIncludeSource string
	CurrentIncludeLength int64
}

// TokenSpan records a source span for proof diagnostics.
type TokenSpan struct {
	Offset           int
	Length           int
	IsChangedSection bool
	Literal          string
}

// WorkingProof is reused across all proofs without repeated allocations.
type WorkingProof struct {
	NumTokens            int
	NumSteps             int
	RpnStackPtr          int
	ErrorCount           int
	ErrorSeverity        byte // 0=OK, 1=unknown('?'), 2=error, 3=severe, 4=not $p
	TokenSpans           []TokenSpan
	StepSpans            []TokenSpan
	LabelSpans           []TokenSpan // reused across compressed proofs
	LocalLabelFlag       []bool
	ProofString          ProofString
	RpnStack             []int
	HypAndLocMap         map[string]StmtId
	LocalLabels          []string
	CompressedPfLabelMap []StmtId
	StepMathStrings      []MathString
	MathStringAlias      []StmtId
}

func (w *WorkingProof) ClearForProof() {
	w.NumTokens = 0
	w.NumSteps = 0
	w.RpnStackPtr = 0
	w.ErrorCount = 0
	w.ErrorSeverity = 0
	w.TokenSpans = w.TokenSpans[:0]
	w.StepSpans = w.StepSpans[:0]
	w.LabelSpans = w.LabelSpans[:0]
	w.LocalLabelFlag = w.LocalLabelFlag[:0]
	w.ProofString = w.ProofString[:0]
	w.RpnStack = w.RpnStack[:0]
	clear(w.HypAndLocMap)
	w.LocalLabels = w.LocalLabels[:0]
	w.CompressedPfLabelMap = w.CompressedPfLabelMap[:0]
}

func (w *WorkingProof) CleanMathStrings() {
	w.StepMathStrings = w.StepMathStrings[:0]
	w.MathStringAlias = w.MathStringAlias[:0]
}

func (w *WorkingProof) ReleaseAll() {
	w.NumTokens = 0
	w.NumSteps = 0
	w.RpnStackPtr = 0
	w.ErrorCount = 0
	w.ErrorSeverity = 0
	w.TokenSpans = nil
	w.StepSpans = nil
	w.LabelSpans = nil
	w.LocalLabelFlag = nil
	w.ProofString = nil
	w.RpnStack = nil
	w.HypAndLocMap = make(map[string]StmtId)
	w.LocalLabels = nil
	w.CompressedPfLabelMap = nil
	w.StepMathStrings = nil
	w.MathStringAlias = nil
}

// StmtMatchInfo stores compact pointer-free precomputed matching metadata per statement.
type StmtMatchInfo struct {
	ConstMask     uint64
	FirstCon      TokenId // -1 if not a constant
	SecondCon     TokenId // -1 if not both FirstCon and token[1] constants
	LastCon       TokenId // -1 if not a constant
	MinLen        uint16
	LacksDummyMap bool
	HasEHyps      bool
}

// Database owns all Metamath database state (mirroring cpp/src/database.hpp).
type Database struct {
	SourceBuf     string
	Statements    []Statement     // 1-indexed; [0] = "(N/A)", [NumStatements+1] = EOF dummy
	StmtMeta      []StatementMeta // parallel 1-indexed cold metadata
	NumStatements StmtId

	// Contiguous flat pointer-free pools backing Statement spans.
	MathPool     []TokenId
	ReqHypPool   []StmtId
	ReqVarPool   []TokenId
	ReqDisjAPool []TokenId
	ReqDisjBPool []TokenId

	// Math tokens (0-indexed).
	MathTokens    []MathToken
	TokenIsVar           []byte  // Dense 1-byte L1-resident cache (1 = TokVar, 0 = TokCon)
	TokenIsFloatTypecode []byte  // 1 if token appears as leading typecode of any $f
	NumMathTokens TokenId // Declared symbols ($c and $v); "$|$" boundary sits at [NumMathTokens]
	DummyVarBase  TokenId // Index of "$|$" directly below PA dummy variables
	DummyVars     TokenId // Count of PA dummy variables declared

	// O(1) lookup maps.
	// When !HasDuplicateLabels (all valid DBs), LookupLabel checks AllLabelMap + type.
	HasDuplicateLabels   bool
	DupAssertionLabelMap map[string]StmtId
	AllLabelMap          map[string]StmtId
	AllFStmts            []StmtId
	AllVDecls            []VarDeclEntry
	MathTokenFirst       map[string]TokenId
	MathTokenMulti       map[TokenId][]TokenId
	MaxSymbolLen         int
	SymbolLenExists      []byte

	IncludeCalls []IncludeCall
	WrkProof     WorkingProof

	ProveStatement         StmtId
	ContributorName        string
	ProofDiscouragedMarkup string
	UsageDiscouragedMarkup string
	GlobalDiscouragement   bool
	CurrentScope           int32
	SourceHasBeenRead      bool
	SourceChanged          bool
	HasEmptySubst          bool

	// Markup cache.
	markupCacheInit  bool
	commentSearched  []byte
	proofDiscouraged []byte
	usageDiscouraged []byte

	// Contrib cache.
	contribCacheInit   bool
	contribList        []string
	contribDateList    []string
	reviserList        []string
	reviseDateList     []string
	shortenerList      []string
	shortenDateList    []string
	mostRecentDateList []string
	contribErrList     []byte
	// Last normalized contribution description, so a second GetContrib on the
	// same statement does not rebuild it.
	contribNormStmt StmtId
	contribNorm     string

	// usageDirect[stmt] lists later $p statements whose proof directly
	// references stmt, in ascending order. Built once per read database.
	usageDirect     [][]StmtId
	usageIndexReady bool

	// Assertion index by leading constant token for Proof Assistant lookup.
	assertIndexReady    bool
	assertByFirstCon    [][]StmtId
	assertByVarFirst    []StmtId
	syntaxByFirstCon    [][]StmtId
	syntaxByVarFirst    []StmtId
	stmtMatchInfo       []StmtMatchInfo
	maxAssertionReqVars int

	// Transitive essential-axiom bitset index (built lazily by Commands.EnsureAxiomTraceIndex).
	axiomTrace AxiomTraceIndex

	// Disjoint rarest-(con, depth) candidate index for wildcard minimization.
	minCandIdx MinimizeCandIndex
}

// DepthUnknown marks an overflowed or negative bracket-depth state (unconstrained).
const DepthUnknown uint16 = 0xFFFF

// PackConDepthKey packs a constant token ID and bracket depth into a uint64 key.
func PackConDepthKey(tok TokenId, depth uint16) uint64 {
	return (uint64(uint32(tok)) << 16) | uint64(depth)
}

// HashConDepthBit maps a (constant token, bracket depth) pair to a 64-bit Bloom bit.
func HashConDepthBit(tok TokenId, depth uint16) uint64 {
	h := (uint64(uint32(tok)) * 2654435761) ^ (uint64(depth) * 40503)
	return uint64(1) << (h & 63)
}

// ComputeBracketDepths computes packed bracket depth immediately BEFORE each token in ms.
func ComputeBracketDepths(ms []TokenId, bracketClass []byte, bracketMatchOn bool, out []uint16) []uint16 {
	n := len(ms)
	if cap(out) < n {
		out = make([]uint16, n)
	} else {
		out = out[:n]
	}
	if !bracketMatchOn {
		clear(out)
		return out
	}
	bcSz := len(bracketClass)
	var p, b, k, t, u int
	bad := false
	for i, tok := range ms {
		if bad || p < 0 || b < 0 || k < 0 || t < 0 || u < 0 ||
			p >= 15 || b >= 7 || k >= 7 || t >= 7 || u >= 7 {
			out[i] = DepthUnknown
		} else {
			out[i] = uint16(p | (b << 4) | (k << 7) | (t << 10) | (u << 13))
		}
		if tok < 0 || int(tok) >= bcSz {
			continue
		}
		c := bracketClass[tok]
		if c == 0 {
			continue
		}
		switch c {
		case 1:
			p++
		case 2:
			p--
			if p < 0 {
				bad = true
			}
		case 3:
			b++
		case 4:
			b--
			if b < 0 {
				bad = true
			}
		case 5:
			k++
		case 6:
			k--
			if k < 0 {
				bad = true
			}
		case 7:
			t++
		case 8:
			t--
			if t < 0 {
				bad = true
			}
		case 9:
			u++
		case 10:
			u--
			if u < 0 {
				bad = true
			}
		}
	}
	return out
}

// CandEntry is a compact pointer-free entry in MinimizeCandIndex.
type CandEntry struct {
	ConclMask      uint64
	DepthConclMask uint64
	EHypMask       uint64
	Stmt           StmtId
	RareCon2       TokenId
	RareECon       TokenId
	ConclConsOff   uint32
	EHypConsOff    uint32
	ConclConsLen   uint16
	EHypConsLen    uint16
	MinReplLen     uint16
	KeyFromEHyp    byte
}

// ConstRun holds a contiguous constant-run skeleton entry (shared with ProofAssistant).
type ConstRun struct {
	Offset     uint32
	Length     uint32
	VarsBefore uint32
	Depth      uint16
}

// StmtRunMeta points to an assertion's precomputed ConstRun slice inside MinimizeCandIndex.
type StmtRunMeta struct {
	RunOff       uint32
	RunLen       uint32
	TrailingVars uint32
	TotalVars    uint32
	TotalConsts  uint32
	Valid        bool
}

// MinimizeCandIndex stores disjoint rarest-(con, depth) buckets of assertions.
type MinimizeCandIndex struct {
	Ready          bool
	BracketMatchOn bool
	KeyToBucket    map[uint64]uint32
	Buckets        [][]CandEntry
	Fallback       []CandEntry
	ConsPool       []TokenId
	RunPool        []ConstRun
	StmtRunMeta    []StmtRunMeta
	StmtDepthMask  []uint64
}

func (m *MinimizeCandIndex) Clear() {
	m.Ready = false
	m.BracketMatchOn = false
	m.KeyToBucket = nil
	m.Buckets = nil
	m.Fallback = nil
	m.ConsPool = nil
	m.RunPool = nil
	m.StmtRunMeta = nil
	m.StmtDepthMask = nil
}

// MinCandIdx returns the Database's MinimizeCandIndex.
func (db *Database) MinCandIdx() *MinimizeCandIndex { return &db.minCandIdx }

// AxiomTraceIndex stores precomputed transitive essential-axiom bitsets per assertion ($a/$p).
type AxiomTraceIndex struct {
	Ready           bool
	NeedsPropagate  bool
	NumA            StmtId
	AxWords         int
	AStmtIds        []StmtId
	StmtToAxBit     []int32
	StmtToAssertIdx []int32
	EssAxBits       []uint64
	EssRefs         [][]StmtId

	// Cached restricted-axiom projection for (AllowList, NoNewList).
	MaskValid      bool
	MaskAllow      string
	MaskNoNew      string
	MaskAllZero    bool
	RestrictedMask []uint64
	NzWords        []int
	UseProj2       bool
	ProjBits       []uint16
	Proj2          []uint64
}

func (ax *AxiomTraceIndex) Clear() {
	ax.Ready = false
	ax.NeedsPropagate = false
	ax.NumA = 0
	ax.AxWords = 0
	ax.AStmtIds = nil
	ax.StmtToAxBit = nil
	ax.StmtToAssertIdx = nil
	ax.EssAxBits = nil
	ax.EssRefs = nil
	ax.InvalidateMask()
}

func (ax *AxiomTraceIndex) InvalidateMask() {
	ax.MaskValid = false
	ax.MaskAllow = ""
	ax.MaskNoNew = ""
	ax.MaskAllZero = false
	ax.RestrictedMask = nil
	ax.NzWords = nil
	ax.UseProj2 = false
	ax.ProjBits = nil
	ax.Proj2 = nil
}

// VarDeclEntry tracks a $v declaration for lazy GetOptVarList computation.
type VarDeclEntry struct {
	TokenNum       TokenId
	DeclStmt       StmtId
	BeginScopeStmt StmtId
}

// NewDatabase allocates and initializes an empty Database.
func NewDatabase() *Database {
	db := &Database{
		GlobalDiscouragement: true,
	}
	db.Clear()
	return db
}

// Clear resets all database contents.
func (db *Database) Clear() {
	db.SourceBuf = ""

	db.Statements = make([]Statement, 1)
	db.StmtMeta = make([]StatementMeta, 1)
	db.StmtMeta[0].LabelName = "(N/A)"
	db.NumStatements = 0

	db.MathPool = nil
	db.ReqHypPool = nil
	db.ReqVarPool = nil
	db.ReqDisjAPool = nil
	db.ReqDisjBPool = nil

	db.MathTokens = nil
	db.TokenIsVar = nil
	db.TokenIsFloatTypecode = nil
	db.NumMathTokens = 0
	db.DummyVarBase = 0
	db.DummyVars = 0

	db.HasDuplicateLabels = false
	db.DupAssertionLabelMap = make(map[string]StmtId)
	db.AllLabelMap = make(map[string]StmtId)
	db.AllFStmts = nil
	db.AllVDecls = nil
	db.MathTokenFirst = make(map[string]TokenId)
	db.MathTokenMulti = make(map[TokenId][]TokenId)
	db.MaxSymbolLen = 0
	db.SymbolLenExists = nil

	db.IncludeCalls = nil
	db.WrkProof.ReleaseAll()

	db.ProveStatement = 0
	db.CurrentScope = 0
	db.SourceHasBeenRead = false
	db.SourceChanged = false
	db.HasEmptySubst = false

	db.ResetMarkupCache()
	db.contribCacheInit = false
	db.contribList = nil
	db.contribDateList = nil
	db.reviserList = nil
	db.reviseDateList = nil
	db.shortenerList = nil
	db.shortenDateList = nil
	db.mostRecentDateList = nil
	db.contribErrList = nil
	db.contribNormStmt = 0
	db.contribNorm = ""
	db.InvalidateUsageIndex()
	db.InvalidateAssertionIndex()
	db.InvalidateAxiomTraceIndex()
}

// InvalidateAssertionIndex drops the leading-constant assertion index.
func (db *Database) InvalidateAssertionIndex() {
	db.assertIndexReady = false
	db.assertByFirstCon = nil
	db.assertByVarFirst = nil
	db.syntaxByFirstCon = nil
	db.syntaxByVarFirst = nil
	db.stmtMatchInfo = nil
	db.TokenIsFloatTypecode = nil
	db.maxAssertionReqVars = 0
	db.minCandIdx.Clear()
}

// IsFloatTypecode reports whether tok appears as the leading typecode of any $f statement.
func (db *Database) IsFloatTypecode(tok TokenId) bool {
	return tok >= 0 && int(tok) < len(db.TokenIsFloatTypecode) && db.TokenIsFloatTypecode[tok] != 0
}

// EnsureAssertionIndex builds ascending assertion lists keyed by leading constant token
// and precomputes compact StmtMatchInfo metadata for every assertion.
func (db *Database) EnsureAssertionIndex() {
	if db.assertIndexReady {
		return
	}
	numToks := int(db.NumMathTokens)
	assertByCon := make([][]StmtId, numToks)
	syntaxByCon := make([][]StmtId, numToks)
	matchInfo := make([]StmtMatchInfo, db.NumStatements+1)
	floatTypecodes := make([]byte, numToks)
	maxReqVars := 0
	var assertByVar []StmtId
	var syntaxByVar []StmtId
	mathToks := db.MathTokens
	isCon := func(tok TokenId) bool {
		return tok >= 0 && int(tok) < numToks && mathToks[tok].TokenType == TokCon
	}
	for stmt := StmtId(1); stmt <= db.NumStatements; stmt++ {
		t := db.Statements[stmt].Type
		if t == StmtF {
			if ms := db.MathSpan(stmt); len(ms) > 0 && ms[0] >= 0 && int(ms[0]) < numToks {
				floatTypecodes[ms[0]] = 1
			}
			continue
		}
		if t != StmtA && t != StmtP {
			continue
		}
		ms := db.MathSpan(stmt)
		if len(ms) == 0 {
			continue
		}
		hasEHyp := false
		lacksDummy := db.Statements[stmt].HasVarWithoutHyp
		for _, h := range db.ReqHypSpan(stmt) {
			if h < 1 || h > db.NumStatements {
				lacksDummy = true
				continue
			}
			hs := &db.Statements[h]
			if hs.HasVarWithoutHyp {
				lacksDummy = true
			}
			if hs.Type == StmtE {
				hasEHyp = true
			}
		}
		fCon, sCon, lCon := TokenId(-1), TokenId(-1), TokenId(-1)
		if isCon(ms[0]) {
			fCon = ms[0]
			if len(ms) > 1 && isCon(ms[1]) {
				sCon = ms[1]
			}
		}
		if isCon(ms[len(ms)-1]) {
			lCon = ms[len(ms)-1]
		}
		minLen := len(ms)
		if minLen > 65535 {
			minLen = 65535
		}
		matchInfo[stmt] = StmtMatchInfo{
			ConstMask:     db.MathConstMask(ms),
			FirstCon:      fCon,
			SecondCon:     sCon,
			LastCon:       lCon,
			MinLen:        uint16(minLen),
			LacksDummyMap: lacksDummy,
			HasEHyps:      hasEHyp,
		}
		if rv := len(db.ReqVarSpan(stmt)); rv > maxReqVars {
			maxReqVars = rv
		}
		if fCon >= 0 {
			assertByCon[fCon] = append(assertByCon[fCon], stmt)
			if !hasEHyp {
				syntaxByCon[fCon] = append(syntaxByCon[fCon], stmt)
			}
		} else {
			assertByVar = append(assertByVar, stmt)
			if !hasEHyp {
				syntaxByVar = append(syntaxByVar, stmt)
			}
		}
	}
	db.assertByFirstCon = assertByCon
	db.assertByVarFirst = assertByVar
	db.syntaxByFirstCon = syntaxByCon
	db.syntaxByVarFirst = syntaxByVar
	db.stmtMatchInfo = matchInfo
	db.TokenIsFloatTypecode = floatTypecodes
	db.maxAssertionReqVars = maxReqVars
	db.assertIndexReady = true
}

// AxiomTrace returns the Database's transitive essential-axiom bitset index.
func (db *Database) AxiomTrace() *AxiomTraceIndex { return &db.axiomTrace }

// InvalidateAxiomTraceIndex drops the cached transitive essential-axiom bitset index.
func (db *Database) InvalidateAxiomTraceIndex() { db.axiomTrace.Clear() }

// PrepareAxiomMask prepares/caches the restricted-axiom mask and optional 2-word projection.
func (db *Database) PrepareAxiomMask(allowList, noNewList string) {
	ax := &db.axiomTrace
	if !ax.Ready {
		return
	}
	if ax.MaskValid && ax.MaskAllow == allowList && ax.MaskNoNew == noNewList {
		return
	}
	ax.MaskAllow = allowList
	ax.MaskNoNew = noNewList
	ax.RestrictedMask = make([]uint64, ax.AxWords)
	ax.NzWords = ax.NzWords[:0]
	ax.ProjBits = ax.ProjBits[:0]
	ax.Proj2 = nil
	ax.UseProj2 = false

	pop := 0
	for bit := StmtId(0); bit < ax.NumA; bit++ {
		aStmt := ax.AStmtIds[bit]
		lbl := db.StmtMeta[aStmt].LabelName
		if db.MatchesLabelList(lbl, allowList, '*', '?') && !db.MatchesLabelList(lbl, noNewList, '*', '?') {
			continue
		}
		ax.RestrictedMask[bit>>6] |= uint64(1) << uint(bit&63)
		if pop < 128 {
			ax.ProjBits = append(ax.ProjBits, uint16(bit))
		}
		pop++
	}
	ax.MaskAllZero = (pop == 0)
	for w := 0; w < ax.AxWords; w++ {
		if ax.RestrictedMask[w] != 0 {
			ax.NzWords = append(ax.NzWords, w)
		}
	}
	if pop > 0 && pop <= 128 {
		ax.UseProj2 = true
		numAssert := len(ax.EssRefs)
		ax.Proj2 = make([]uint64, numAssert*2)
		aw := ax.AxWords
		for ai := 0; ai < numAssert; ai++ {
			src := ax.EssAxBits[ai*aw : (ai+1)*aw]
			var p0, p1 uint64
			for pi, b := range ax.ProjBits {
				if (src[b>>6]>>(b&63))&1 != 0 {
					if pi < 64 {
						p0 |= uint64(1) << uint(pi)
					} else {
						p1 |= uint64(1) << uint(pi-64)
					}
				}
			}
			ax.Proj2[ai*2] = p0
			ax.Proj2[ai*2+1] = p1
		}
	}
	ax.MaskValid = true
}

// ComputeProofAxiomBits computes restricted-axiom bits for rawProof (essential steps only).
func (db *Database) ComputeProofAxiomBits(rawProof []StmtId, outWords []uint64, ioCtx *ConsoleIO) ([]uint64, uint64, uint64) {
	ax := &db.axiomTrace
	if cap(outWords) < ax.AxWords {
		outWords = make([]uint64, ax.AxWords)
	} else {
		outWords = outWords[:ax.AxWords]
		clear(outWords)
	}
	var p0, p1 uint64
	if !ax.Ready || ax.MaskAllZero || len(rawProof) == 0 {
		return outWords, 0, 0
	}
	ess := db.GetEssential(rawProof, ioCtx)
	aw := ax.AxWords
	for i, s := range rawProof {
		if ess[i] == 0 || s < 1 || s > db.NumStatements {
			continue
		}
		ai := ax.StmtToAssertIdx[s]
		if ai < 0 {
			continue
		}
		if ax.UseProj2 {
			base := int(ai) * 2
			p0 |= ax.Proj2[base]
			p1 |= ax.Proj2[base+1]
		} else {
			src := ax.EssAxBits[int(ai)*aw : (int(ai)+1)*aw]
			for _, w := range ax.NzWords {
				outWords[w] |= src[w]
			}
		}
	}
	return outWords, p0, p1
}

// CandidateAxiomsOk returns true iff cand uses no restricted axioms absent from target.
func (db *Database) CandidateAxiomsOk(cand StmtId, targetWords []uint64, targetP0, targetP1 uint64) bool {
	ax := &db.axiomTrace
	if !ax.Ready || ax.MaskAllZero {
		return true
	}
	if cand < 1 || cand > db.NumStatements {
		return false
	}
	ai := ax.StmtToAssertIdx[cand]
	if ai < 0 {
		return true
	}
	if ax.UseProj2 {
		base := int(ai) * 2
		return ((ax.Proj2[base] &^ targetP0) | (ax.Proj2[base+1] &^ targetP1)) == 0
	}
	aw := ax.AxWords
	src := ax.EssAxBits[int(ai)*aw : (int(ai)+1)*aw]
	for _, w := range ax.NzWords {
		if src[w]&ax.RestrictedMask[w]&^targetWords[w] != 0 {
			return false
		}
	}
	return true
}

// UpdateAxiomTraceForStmt incrementally updates essAxBits (and essRefs/proj2) for a modified $p proof.
// CandidateMissingAxiomProj2 returns missing restricted axiom proj2 bits (cand & ~target)
// when AxiomTrace uses 2-word projection.
func (db *Database) CandidateMissingAxiomProj2(cand StmtId, targetP0, targetP1 uint64) (uint64, uint64, bool) {
	ax := &db.axiomTrace
	if !ax.Ready || ax.MaskAllZero || !ax.UseProj2 || cand < 1 || cand > db.NumStatements {
		return 0, 0, false
	}
	ai := ax.StmtToAssertIdx[cand]
	if ai < 0 {
		return 0, 0, false
	}
	base := int(ai) * 2
	return ax.Proj2[base] &^ targetP0, ax.Proj2[base+1] &^ targetP1, true
}

// Returns true iff any restricted axiom bit (or any bit when !MaskValid) shrunk (1 -> 0).
func (db *Database) UpdateAxiomTraceForStmt(stmt StmtId, rawProof []StmtId, ioCtx *ConsoleIO) bool {
	shrunk, _, _ := db.UpdateAxiomTraceForStmtRestricted(stmt, rawProof, ioCtx)
	return shrunk
}

// UpdateAxiomTraceForStmtRestricted updates essAxBits/essRefs/proj2 for a modified $p proof
// and reports whether any restricted axiom bit shrunk along with the shrunk proj2 bit masks.
func (db *Database) UpdateAxiomTraceForStmtRestricted(stmt StmtId, rawProof []StmtId, ioCtx *ConsoleIO) (bool, uint64, uint64) {
	ax := &db.axiomTrace
	if !ax.Ready || stmt < 1 || stmt > db.NumStatements || db.Statements[stmt].Type != StmtP {
		return false, 0, 0
	}
	ai := ax.StmtToAssertIdx[stmt]
	if ai < 0 {
		return false, 0, 0
	}
	aw := ax.AxWords
	newBits := make([]uint64, aw)
	var newRefs []StmtId
	if len(rawProof) > 0 {
		ess := db.GetEssential(rawProof, ioCtx)
		for i, u := range rawProof {
			if ess[i] == 0 || u < 1 || u > db.NumStatements {
				continue
			}
			uai := ax.StmtToAssertIdx[u]
			if uai < 0 {
				continue
			}
			newRefs = append(newRefs, u)
			src := ax.EssAxBits[int(uai)*aw : (int(uai)+1)*aw]
			for w := 0; w < aw; w++ {
				newBits[w] |= src[w]
			}
		}
		if len(newRefs) > 1 {
			slices.Sort(newRefs)
			newRefs = slices.Compact(newRefs)
		}
	}
	dst := ax.EssAxBits[int(ai)*aw : (int(ai)+1)*aw]
	changed := false
	anyShrunk := false
	restrictedShrunk := false
	var shrunkP0, shrunkP1 uint64
	for w := 0; w < aw; w++ {
		if dst[w] != newBits[w] {
			changed = true
			dropped := dst[w] &^ newBits[w]
			if dropped != 0 {
				anyShrunk = true
				if ax.MaskValid && !ax.MaskAllZero && !ax.UseProj2 && (dropped&ax.RestrictedMask[w]) != 0 {
					restrictedShrunk = true
				}
			}
			dst[w] = newBits[w]
		}
	}
	ax.EssRefs[ai] = newRefs
	if changed {
		ax.NeedsPropagate = true
		if ax.MaskValid && ax.UseProj2 {
			base := int(ai) * 2
			oldP0, oldP1 := ax.Proj2[base], ax.Proj2[base+1]
			var p0, p1 uint64
			for pi, b := range ax.ProjBits {
				if (dst[b>>6]>>(b&63))&1 != 0 {
					if pi < 64 {
						p0 |= uint64(1) << uint(pi)
					} else {
						p1 |= uint64(1) << uint(pi-64)
					}
				}
			}
			ax.Proj2[base] = p0
			ax.Proj2[base+1] = p1
			sp0 := oldP0 &^ p0
			sp1 := oldP1 &^ p1
			if (sp0 | sp1) != 0 {
				restrictedShrunk = true
				shrunkP0 = sp0
				shrunkP1 = sp1
			}
		}
	}
	if !ax.MaskValid {
		return anyShrunk, 0, 0
	}
	if ax.MaskAllZero {
		return false, 0, 0
	}
	return restrictedShrunk, shrunkP0, shrunkP1
}

// HashStmtBloom sets the deterministic 256-bit Bloom bit for statement ID s.
func HashStmtBloom(s StmtId, bloom *[4]uint64) {
	h := uint64(uint32(s)) * 0x9e3779b97f4a7c15
	bloom[(h>>62)&3] |= uint64(1) << ((h >> 56) & 63)
}

// PropagateAxiomTrace propagates pending incremental axiom-bit changes forward in topological order.
func (db *Database) PropagateAxiomTrace(startStmt StmtId) {
	db.PropagateAxiomTraceTracked(startStmt, nil, nil, nil, nil)
}

// PropagateAxiomTraceTracked propagates pending incremental axiom-bit changes forward in
// topological order and optionally marks statements whose restricted axiom bits shrunk.
func (db *Database) PropagateAxiomTraceTracked(startStmt StmtId, outRestrictedShrunk *[]byte, outShrunkP0, outShrunkP1 *uint64, outShrunkBloom *[4]uint64) {
	ax := &db.axiomTrace
	if !ax.Ready || !ax.NeedsPropagate {
		return
	}
	if startStmt < 1 {
		startStmt = 1
	}
	aw := ax.AxWords
	trackShrunk := outRestrictedShrunk != nil && ax.MaskValid && !ax.MaskAllZero
	var tmpBits []uint64
	if trackShrunk {
		needLen := int(db.NumStatements) + 1
		if len(*outRestrictedShrunk) < needLen {
			grown := make([]byte, needLen)
			copy(grown, *outRestrictedShrunk)
			*outRestrictedShrunk = grown
		}
		tmpBits = make([]uint64, aw)
	}
	for s := startStmt; s <= db.NumStatements; s++ {
		if db.Statements[s].Type != StmtP {
			continue
		}
		ai := ax.StmtToAssertIdx[s]
		if ai < 0 {
			continue
		}
		dst := ax.EssAxBits[int(ai)*aw : (int(ai)+1)*aw]
		if trackShrunk {
			clear(tmpBits)
			for _, u := range ax.EssRefs[ai] {
				uai := ax.StmtToAssertIdx[u]
				if uai < 0 {
					continue
				}
				src := ax.EssAxBits[int(uai)*aw : (int(uai)+1)*aw]
				for w := 0; w < aw; w++ {
					tmpBits[w] |= src[w]
				}
			}
			stmtShrunk := false
			for w := 0; w < aw; w++ {
				if !ax.UseProj2 && ((dst[w]&^tmpBits[w])&ax.RestrictedMask[w]) != 0 {
					stmtShrunk = true
				}
				dst[w] = tmpBits[w]
			}
			if ax.UseProj2 {
				base := int(ai) * 2
				oldP0, oldP1 := ax.Proj2[base], ax.Proj2[base+1]
				var p0, p1 uint64
				for pi, b := range ax.ProjBits {
					if (dst[b>>6]>>(b&63))&1 != 0 {
						if pi < 64 {
							p0 |= uint64(1) << uint(pi)
						} else {
							p1 |= uint64(1) << uint(pi-64)
						}
					}
				}
				ax.Proj2[base] = p0
				ax.Proj2[base+1] = p1
				sp0 := oldP0 &^ p0
				sp1 := oldP1 &^ p1
				if (sp0 | sp1) != 0 {
					stmtShrunk = true
					if outShrunkP0 != nil {
						*outShrunkP0 |= sp0
					}
					if outShrunkP1 != nil {
						*outShrunkP1 |= sp1
					}
				}
			}
			if stmtShrunk {
				(*outRestrictedShrunk)[s] = 1
				if outShrunkBloom != nil {
					HashStmtBloom(s, outShrunkBloom)
				}
			}
		} else {
			clear(dst)
			for _, u := range ax.EssRefs[ai] {
				uai := ax.StmtToAssertIdx[u]
				if uai < 0 {
					continue
				}
				src := ax.EssAxBits[int(uai)*aw : (int(uai)+1)*aw]
				for w := 0; w < aw; w++ {
					dst[w] |= src[w]
				}
			}
			if ax.MaskValid && ax.UseProj2 {
				var p0, p1 uint64
				for pi, b := range ax.ProjBits {
					if (dst[b>>6]>>(b&63))&1 != 0 {
						if pi < 64 {
							p0 |= uint64(1) << uint(pi)
						} else {
							p1 |= uint64(1) << uint(pi-64)
						}
					}
				}
				ax.Proj2[int(ai)*2] = p0
				ax.Proj2[int(ai)*2+1] = p1
			}
		}
	}
	ax.NeedsPropagate = false
}

// EnsureMinimizeCandIndex builds disjoint rarest-(con, depth) assertion buckets once per DB.
func (db *Database) EnsureMinimizeCandIndex(bracketClass []byte, bracketMatchOn bool) {
	db.EnsureAssertionIndex()
	idx := &db.minCandIdx
	if idx.Ready && idx.BracketMatchOn == bracketMatchOn {
		return
	}
	idx.Clear()
	idx.BracketMatchOn = bracketMatchOn
	idx.KeyToBucket = make(map[uint64]uint32, int(db.NumMathTokens)*2+16)

	nToks := int(db.NumMathTokens)
	isVar := db.TokenIsVar
	isVarLen := len(isVar)
	mathToks := db.MathTokens
	isCon := func(tok TokenId) bool {
		if tok < 0 || int(tok) >= nToks {
			return false
		}
		if int(tok) < isVarLen {
			return isVar[tok] == 0
		}
		return mathToks[tok].TokenType == TokCon
	}

	type rawInfo struct {
		stmt           StmtId
		minReplLen     uint16
		conclMask      uint64
		depthConclMask uint64
		eHypMask       uint64
		conclOff       uint32
		conclLen       uint16
		eHypOff        uint32
		eHypLen        uint16
		cKeyOff        uint32
		cKeyLen        uint16
		eKeyOff        uint32
		eKeyLen        uint16
	}

	conFreq := make([]uint32, nToks)
	keyFreq := make(map[uint64]uint32, nToks*4+16)
	var keyPool []uint64
	raws := make([]rawInfo, 0, int(db.NumStatements)/2)
	var depths []uint16
	conSeen := make([]uint32, nToks)
	conGen := uint32(0)
	var tmpKeys []uint64
	consPool := idx.ConsPool
	idx.StmtRunMeta = make([]StmtRunMeta, db.NumStatements+1)
	idx.StmtDepthMask = make([]uint64, db.NumStatements+1)
	runPool := idx.RunPool

	for s := StmtId(1); s <= db.NumStatements; s++ {
		stType := db.Statements[s].Type
		if stType != StmtA && stType != StmtP {
			continue
		}
		mi := &db.stmtMatchInfo[s]
		if mi.MinLen == 0 || mi.LacksDummyMap {
			continue
		}
		reqHyps := db.ReqHypSpan(s)
		ms := db.MathSpan(s)
		depths = ComputeBracketDepths(ms, bracketClass, bracketMatchOn, depths)

		srm := StmtRunMeta{RunOff: uint32(len(runPool))}
		var varRun uint32
		riIdx := 0
		for riIdx < len(ms) {
			if !isCon(ms[riIdx]) {
				varRun++
				srm.TotalVars++
				riIdx++
			} else {
				start := riIdx
				for riIdx < len(ms) && isCon(ms[riIdx]) {
					riIdx++
				}
				rlen := uint32(riIdx - start)
				rdepth := DepthUnknown
				if bracketMatchOn {
					rdepth = depths[start]
				}
				runPool = append(runPool, ConstRun{Offset: uint32(start), Length: rlen, VarsBefore: varRun, Depth: rdepth})
				srm.TotalConsts += rlen
				varRun = 0
			}
		}
		srm.TrailingVars = varRun
		srm.RunLen = uint32(len(runPool)) - srm.RunOff
		srm.Valid = true
		idx.StmtRunMeta[s] = srm

		minRepl := 1 + len(reqHyps)
		if minRepl > 65535 {
			minRepl = 65535
		}
		ri := rawInfo{
			stmt:       s,
			minReplLen: uint16(minRepl),
			conclMask:  mi.ConstMask,
		}

		conGen++
		if conGen == 0 {
			clear(conSeen)
			conGen = 1
		}
		ri.conclOff = uint32(len(consPool))
		tmpKeys = tmpKeys[:0]
		for i, tok := range ms {
			if !isCon(tok) {
				continue
			}
			if conSeen[tok] != conGen {
				conSeen[tok] = conGen
				consPool = append(consPool, tok)
				conFreq[tok]++
			}
			d := depths[i]
			if d != DepthUnknown {
				if bracketMatchOn {
					ri.depthConclMask |= HashConDepthBit(tok, d)
				}
				tmpKeys = append(tmpKeys, PackConDepthKey(tok, d))
			}
		}
		idx.StmtDepthMask[s] = ri.depthConclMask
		cLen := len(consPool) - int(ri.conclOff)
		if cLen > 65535 {
			cLen = 65535
		}
		ri.conclLen = uint16(cLen)
		if len(tmpKeys) > 1 {
			slices.Sort(tmpKeys)
			tmpKeys = slices.Compact(tmpKeys)
		}
		ckLen := len(tmpKeys)
		if ckLen > 65535 {
			ckLen = 65535
		}
		ri.cKeyOff = uint32(len(keyPool))
		ri.cKeyLen = uint16(ckLen)
		keyPool = append(keyPool, tmpKeys[:ckLen]...)
		for i := 0; i < ckLen; i++ {
			keyFreq[tmpKeys[i]]++
		}

		conGen++
		if conGen == 0 {
			clear(conSeen)
			conGen = 1
		}
		ri.eHypOff = uint32(len(consPool))
		tmpKeys = tmpKeys[:0]
		for _, h := range reqHyps {
			if db.Statements[h].Type != StmtE {
				continue
			}
			hms := db.MathSpan(h)
			depths = ComputeBracketDepths(hms, bracketClass, bracketMatchOn, depths)
			for i, tok := range hms {
				if !isCon(tok) {
					continue
				}
				if conSeen[tok] != conGen {
					conSeen[tok] = conGen
					consPool = append(consPool, tok)
					ri.eHypMask |= uint64(1) << (uint64(tok) & 63)
				}
				d := depths[i]
				if d != DepthUnknown {
					tmpKeys = append(tmpKeys, PackConDepthKey(tok, d))
				}
			}
		}
		eLen := len(consPool) - int(ri.eHypOff)
		if eLen > 65535 {
			eLen = 65535
		}
		ri.eHypLen = uint16(eLen)
		if len(tmpKeys) > 1 {
			slices.Sort(tmpKeys)
			tmpKeys = slices.Compact(tmpKeys)
		}
		ekLen := len(tmpKeys)
		if ekLen > 65535 {
			ekLen = 65535
		}
		ri.eKeyOff = uint32(len(keyPool))
		ri.eKeyLen = uint16(ekLen)
		keyPool = append(keyPool, tmpKeys[:ekLen]...)
		for i := 0; i < ekLen; i++ {
			keyFreq[tmpKeys[i]]++
		}
		raws = append(raws, ri)
	}
	idx.ConsPool = consPool
	idx.RunPool = runPool

	for _, ri := range raws {
		hasBest := false
		var bestKey uint64
		bestFreq := ^uint32(0)
		var bestFromE byte

		for i := 0; i < int(ri.cKeyLen); i++ {
			key := keyPool[int(ri.cKeyOff)+i]
			f := keyFreq[key]
			if !hasBest || f < bestFreq {
				hasBest = true
				bestKey = key
				bestFreq = f
				bestFromE = 0
			}
		}
		for i := 0; i < int(ri.eKeyLen); i++ {
			key := keyPool[int(ri.eKeyOff)+i]
			f := keyFreq[key]
			if !hasBest || f < bestFreq {
				hasBest = true
				bestKey = key
				bestFreq = f
				bestFromE = 1
			}
		}

		bestTok := TokenId(-1)
		if hasBest {
			bestTok = TokenId(bestKey >> 16)
		}
		rareCon2 := TokenId(-1)
		rc2Freq := ^uint32(0)
		for i := 0; i < int(ri.conclLen); i++ {
			tok := consPool[int(ri.conclOff)+i]
			if bestFromE == 0 && tok == bestTok {
				continue
			}
			if f := conFreq[tok]; f < rc2Freq {
				rc2Freq = f
				rareCon2 = tok
			}
		}
		rareECon := TokenId(-1)
		reFreq := ^uint32(0)
		for i := 0; i < int(ri.eHypLen); i++ {
			tok := consPool[int(ri.eHypOff)+i]
			if bestFromE == 1 && tok == bestTok {
				continue
			}
			if f := conFreq[tok]; f < reFreq {
				reFreq = f
				rareECon = tok
			}
		}

		entry := CandEntry{
			ConclMask:      ri.conclMask,
			DepthConclMask: ri.depthConclMask,
			EHypMask:       ri.eHypMask,
			Stmt:           ri.stmt,
			RareCon2:       rareCon2,
			RareECon:       rareECon,
			ConclConsOff:   ri.conclOff,
			EHypConsOff:    ri.eHypOff,
			ConclConsLen:   ri.conclLen,
			EHypConsLen:    ri.eHypLen,
			MinReplLen:     ri.minReplLen,
			KeyFromEHyp:    bestFromE,
		}
		if !hasBest {
			idx.Fallback = append(idx.Fallback, entry)
		} else {
			bid, ok := idx.KeyToBucket[bestKey]
			if !ok {
				bid = uint32(len(idx.Buckets))
				idx.KeyToBucket[bestKey] = bid
				idx.Buckets = append(idx.Buckets, nil)
			}
			idx.Buckets[bid] = append(idx.Buckets[bid], entry)
		}
	}
	idx.Ready = true
}

// InvalidateUsageIndex drops the show-usage reference cache.
// Call it when a stored proof changes; Clear does this too.
func (db *Database) InvalidateUsageIndex() {
	db.usageDirect = nil
	db.usageIndexReady = false
}

// ResetMarkupCache invalidates cached discouragement flags.
func (db *Database) ResetMarkupCache() {
	db.markupCacheInit = false
	db.commentSearched = nil
	db.proofDiscouraged = nil
	db.usageDiscouraged = nil
}

// MathConstMask computes a 64-bit Bloom bitmask of constant tokens in m.
func (db *Database) MathConstMask(m []TokenId) uint64 {
	var mask uint64
	nToks := int(db.NumMathTokens)
	toks := db.MathTokens
	for _, tok := range m {
		if tok >= 0 && int(tok) < nToks && toks[tok].TokenType == TokCon {
			mask |= uint64(1) << (uint64(tok) & 63)
		}
	}
	return mask
}

// Fast slice accessors into contiguous pools.
func (db *Database) MathSpan(stmt StmtId) []TokenId {
	s := &db.Statements[stmt]
	return db.MathPool[s.MathOffset : s.MathOffset+s.MathLen]
}

func (db *Database) ReqHypSpan(stmt StmtId) []StmtId {
	s := &db.Statements[stmt]
	return db.ReqHypPool[s.ReqHypOffset : s.ReqHypOffset+s.ReqHypLen]
}

func (db *Database) ReqVarSpan(stmt StmtId) []TokenId {
	s := &db.Statements[stmt]
	return db.ReqVarPool[s.ReqVarOffset : s.ReqVarOffset+s.ReqVarLen]
}

func (db *Database) ReqDisjASpan(stmt StmtId) []TokenId {
	s := &db.Statements[stmt]
	return db.ReqDisjAPool[s.ReqDisjOffset : s.ReqDisjOffset+s.ReqDisjLen]
}

func (db *Database) ReqDisjBSpan(stmt StmtId) []TokenId {
	s := &db.Statements[stmt]
	return db.ReqDisjBPool[s.ReqDisjOffset : s.ReqDisjOffset+s.ReqDisjLen]
}

func (db *Database) SetMathString(stmt StmtId, tokens []TokenId) {
	if db.assertIndexReady {
		db.InvalidateAssertionIndex()
	}
	s := &db.Statements[stmt]
	s.MathOffset = uint32(len(db.MathPool))
	s.MathLen = uint32(len(tokens))
	db.MathPool = append(db.MathPool, tokens...)
}

func (db *Database) SetReqHypList(stmt StmtId, hyps []StmtId) {
	s := &db.Statements[stmt]
	s.ReqHypOffset = uint32(len(db.ReqHypPool))
	s.ReqHypLen = uint32(len(hyps))
	db.ReqHypPool = append(db.ReqHypPool, hyps...)
}

func (db *Database) SetReqVarList(stmt StmtId, vars []TokenId) {
	s := &db.Statements[stmt]
	s.ReqVarOffset = uint32(len(db.ReqVarPool))
	s.ReqVarLen = uint32(len(vars))
	db.ReqVarPool = append(db.ReqVarPool, vars...)
}

func (db *Database) SetReqDisjVars(stmt StmtId, disjA, disjB []TokenId, disjStmt []StmtId) {
	s := &db.Statements[stmt]
	s.ReqDisjOffset = uint32(len(db.ReqDisjAPool))
	s.ReqDisjLen = uint32(len(disjA))
	db.ReqDisjAPool = append(db.ReqDisjAPool, disjA...)
	db.ReqDisjBPool = append(db.ReqDisjBPool, disjB...)
	db.StmtMeta[stmt].ReqDisjVarsStmt = slices.Clone(disjStmt)
}

func (db *Database) HighestMathToken() TokenId {
	return db.DummyVarBase + db.DummyVars
}

func (db *Database) DeclareDummyVars(numNewVars TokenId) {
	if numNewVars <= 0 {
		return
	}
	needed := int(db.DummyVarBase + db.DummyVars + numNewVars + 1)
	if len(db.MathTokens) < needed {
		grown := make([]MathToken, needed)
		copy(grown, db.MathTokens)
		db.MathTokens = grown
	}
	for i := TokenId(0); i < numNewVars; i++ {
		db.DummyVars++
		idx := db.DummyVarBase + db.DummyVars
		db.MathTokens[idx] = MathToken{
			TokenName:    "$" + FormatInt(int64(db.DummyVars)),
			TokenType:    TokVar,
			Active:       false,
			Scope:        0,
			Tmp:          0,
			Statement:    0,
			EndStatement: db.NumStatements,
		}
	}
}

// LookupLabel returns the StmtId for a $a or $p statement, or -1.
func (db *Database) LookupLabel(label string) StmtId {
	if db.HasDuplicateLabels {
		if id, ok := db.DupAssertionLabelMap[label]; ok {
			return id
		}
	}
	id, ok := db.AllLabelMap[label]
	if !ok {
		return -1
	}
	t := db.Statements[id].Type
	if t == StmtA || t == StmtP {
		return id
	}
	return -1
}

// LookupAnyLabel returns the StmtId for any $a/$p/$e/$f statement, or -1.
func (db *Database) LookupAnyLabel(label string) StmtId {
	if id, ok := db.AllLabelMap[label]; ok {
		return id
	}
	return -1
}

// HasAnyLabel reports whether label exists in AllLabelMap.
func (db *Database) HasAnyLabel(label string) bool {
	_, ok := db.AllLabelMap[label]
	return ok
}

// IsStmtActiveAt reports whether statement h is in scope at target.
func (db *Database) IsStmtActiveAt(h, target StmtId) bool {
	if h < 1 || h >= target {
		return false
	}
	hs := &db.Statements[h]
	if hs.Scope == 0 || hs.BeginScopeStmt == 0 {
		return true
	}
	endScope := db.Statements[hs.BeginScopeStmt].EndScopeStmt
	return endScope == 0 || target < endScope
}

// IsReqHyp reports whether hyp is in stmt's required hypothesis list.
func (db *Database) IsReqHyp(stmt, hyp StmtId) bool {
	return slices.Contains(db.ReqHypSpan(stmt), hyp)
}

// IsOptHyp reports whether hyp is an optional $f hypothesis of stmt.
func (db *Database) IsOptHyp(stmt, hyp StmtId) bool {
	if hyp < 1 || hyp >= stmt {
		return false
	}
	if db.Statements[hyp].Type != StmtF {
		return false
	}
	return db.IsStmtActiveAt(hyp, stmt) && !db.IsReqHyp(stmt, hyp)
}

// GetOptHypList computes the optional $f hypotheses active at stmt.
func (db *Database) GetOptHypList(stmt StmtId) []StmtId {
	if stmt < 1 || stmt > db.NumStatements {
		return nil
	}
	req := db.ReqHypSpan(stmt)
	var out []StmtId
	for _, h := range db.AllFStmts {
		if h >= stmt {
			break
		}
		if !db.IsStmtActiveAt(h, stmt) {
			continue
		}
		if _, found := slices.BinarySearch(req, h); !found {
			out = append(out, h)
		}
	}
	return out
}

// GetOptVarList computes the optional variables active at stmt.
func (db *Database) GetOptVarList(stmt StmtId) []TokenId {
	if stmt < 1 || stmt > db.NumStatements {
		return nil
	}
	req := db.ReqVarSpan(stmt)
	var out []TokenId
	for _, vd := range db.AllVDecls {
		if vd.DeclStmt >= stmt {
			break
		}
		if vd.BeginScopeStmt != 0 {
			endScope := db.Statements[vd.BeginScopeStmt].EndScopeStmt
			if endScope != 0 && stmt >= endScope {
				continue
			}
		}
		if slices.Contains(req, vd.TokenNum) || slices.Contains(out, vd.TokenNum) {
			continue
		}
		out = append(out, vd.TokenNum)
	}
	return out
}

// MatchesLabelList checks testString against a comma-separated pattern list.
func (db *Database) MatchesLabelList(testString, pattern string, wildCard, oneCharWildCard byte) bool {
	if wildCard == '*' && pattern == "*" {
		return true
	}
	if strings.IndexByte(pattern, ',') < 0 {
		return db.MatchesLabel(testString, pattern, wildCard, oneCharWildCard)
	}
	entries := NumEntries(pattern)
	for i := 1; i <= entries; i++ {
		if db.MatchesLabel(testString, Entry(i, pattern), wildCard, oneCharWildCard) {
			return true
		}
	}
	return false
}

// MatchesLabel checks testString against a single Metamath label pattern.
func (db *Database) MatchesLabel(testString, pattern string, wildCard, oneCharWildCard byte) bool {
	if wildCard == '*' {
		if tilde := strings.IndexByte(pattern, '~'); tilde >= 0 {
			var s1, s3 StmtId
			if tilde == 0 {
				s1 = 1
			} else {
				s1 = db.LookupLabel(pattern[:tilde])
			}
			s2 := db.LookupLabel(testString)
			if tilde+1 == len(pattern) {
				s3 = db.NumStatements
			} else {
				s3 = db.LookupLabel(pattern[tilde+1:])
			}
			return s1 >= 1 && s2 >= 1 && s3 >= 1 && s1 <= s2 && s2 <= s3
		}
		if len(pattern) > 0 && pattern[0] == '#' {
			s1 := StmtId(Val(pattern[1:]))
			if s1 < 1 || s1 > db.NumStatements {
				return false
			}
			return db.StmtMeta[s1].LabelName == testString
		}
		if len(pattern) > 0 && pattern[0] == '@' {
			s1 := db.LookupLabel(testString)
			if s1 < 1 {
				return false
			}
			pink := int32(Val(pattern[1:]))
			return db.StmtMeta[s1].PinkNumber == pink
		}
		if pattern == "=" {
			return db.ProveStatement == db.LookupLabel(testString)
		}
		if pattern == "%" {
			s1 := db.LookupLabel(testString)
			if s1 > 0 && db.Statements[s1].Type == StmtP {
				return db.StmtMeta[s1].ProofSection.Changed
			}
			return false
		}
	}
	return WildcardMatch(testString, pattern, wildCard, oneCharWildCard)
}

// CvtMToString renders a MathString as space-separated token names.
func (db *Database) CvtMToString(s []TokenId) string {
	if len(s) == 0 {
		return ""
	}
	total := len(s) - 1
	for _, tok := range s {
		if tok >= 0 && int(tok) < len(db.MathTokens) {
			total += len(db.MathTokens[tok].TokenName)
		}
	}
	var sb strings.Builder
	sb.Grow(total)
	for i, tok := range s {
		if i > 0 {
			sb.WriteByte(' ')
		}
		if tok >= 0 && int(tok) < len(db.MathTokens) {
			sb.WriteString(db.MathTokens[tok].TokenName)
		}
	}
	return sb.String()
}

// CvtRToString renders an RPN proof string with optional explicit target labels.
func (db *Database) CvtRToString(proof []StmtId, explicitTargets bool, statemNum StmtId, ioCtx *ConsoleIO) string {
	plen := len(proof)
	var targetHyps []StmtId
	if explicitTargets {
		if statemNum <= 0 {
			ioCtx.Bug(1388)
		}
		targetHyps = db.GetTargetHyp(proof, statemNum, ioCtx)
	}

	var localLabelSet map[StmtId]struct{}
	for _, stmt := range proof {
		if stmt <= -1000 {
			if localLabelSet == nil {
				localLabelSet = make(map[StmtId]struct{})
			}
			localLabelSet[-1000-stmt] = struct{}{}
		}
	}

	localLabelNames := make([]int, plen)
	nextLocNum := 1
	var sb strings.Builder
	sb.Grow(plen * 8)

	for step, stmt := range proof {
		if step > 0 {
			sb.WriteByte(' ')
		}
		if explicitTargets && step < len(targetHyps) {
			tgt := targetHyps[step]
			if tgt <= 0 {
				ioCtx.Bug(1390)
			}
			sb.WriteString(db.StmtMeta[tgt].LabelName)
			sb.WriteByte('=')
		}
		if stmt < 0 {
			if stmt <= -1000 {
				ref := -1000 - stmt
				if ref >= 0 && int(ref) < plen && localLabelNames[ref] > 0 {
					sb.WriteString(FormatInt(int64(localLabelNames[ref])))
				} else {
					sb.WriteByte('?')
				}
			} else {
				sb.WriteByte(byte(-stmt))
			}
		} else {
			if localLabelSet != nil {
				if _, ok := localLabelSet[StmtId(step)]; ok {
					num := nextLocNum
					nextLocNum++
					localLabelNames[step] = num
					sb.WriteString(FormatInt(int64(num)))
					sb.WriteByte(':')
				}
			}
			if stmt >= 1 && stmt <= db.NumStatements {
				sb.WriteString(db.StmtMeta[stmt].LabelName)
			} else {
				sb.WriteByte('?')
			}
		}
	}
	return sb.String()
}

// ExtractVars returns unique variable tokens in m in appearance order.
func (db *Database) ExtractVars(m []TokenId) []TokenId {
	var vars []TokenId
	for _, tok := range m {
		if tok >= 0 && int(tok) < len(db.MathTokens) && db.MathTokens[tok].TokenType == TokVar {
			if !slices.Contains(vars, tok) {
				vars = append(vars, tok)
			}
		}
	}
	return vars
}

// SetUnion returns the ordered union of token slices a and b.
func (db *Database) SetUnion(a, b []TokenId) []TokenId {
	out := slices.Clone(a)
	for _, x := range b {
		if !slices.Contains(out, x) {
			out = append(out, x)
		}
	}
	return out
}

// SetIntersection returns the ordered intersection of token slices a and b.
func (db *Database) SetIntersection(a, b []TokenId) []TokenId {
	var out []TokenId
	for _, x := range a {
		if slices.Contains(b, x) && !slices.Contains(out, x) {
			out = append(out, x)
		}
	}
	return out
}

// SetMinus returns the ordered set difference a \ b.
func (db *Database) SetMinus(a, b []TokenId) []TokenId {
	var out []TokenId
	for _, x := range a {
		if !slices.Contains(b, x) && !slices.Contains(out, x) {
			out = append(out, x)
		}
	}
	return out
}

// GetSubproofLen returns the length of the RPN subproof ending at step.
func (db *Database) GetSubproofLen(proof []StmtId, step int, ioCtx *ConsoleIO) int {
	if step < 0 || step >= len(proof) {
		ioCtx.Bug(1329)
	}
	remaining := 1
	cur := step
	for remaining > 0 {
		if cur < 0 {
			ioCtx.Bug(1329)
			return step + 1
		}
		stmt := proof[cur]
		if stmt > 0 {
			s := &db.Statements[stmt]
			if s.Type == StmtA || s.Type == StmtP {
				remaining += int(s.ReqHypLen)
			}
		}
		remaining--
		cur--
	}
	return step - cur
}

func (db *Database) fillIndentation(proof []StmtId, start, length, level int, out []int, ioCtx *ConsoleIO) {
	if length == 0 {
		return
	}
	endIdx := start + length - 1
	stmt := proof[endIdx]
	out[endIdx] = level
	if stmt < 0 {
		if length != 1 {
			ioCtx.Bug(1330)
		}
		return
	}
	s := &db.Statements[stmt]
	if s.Type == StmtF || s.Type == StmtE {
		if length != 1 {
			ioCtx.Bug(1331)
		}
		return
	}
	if s.Type != StmtA && s.Type != StmtP {
		ioCtx.Bug(1332)
	}
	pos := endIdx - 1
	for i := uint32(0); i < s.ReqHypLen; i++ {
		splen := db.GetSubproofLen(proof, pos, ioCtx)
		db.fillIndentation(proof, pos-splen+1, splen, level+1, out, ioCtx)
		pos -= splen
	}
	if pos != start-1 {
		ioCtx.Bug(333)
	}
}

func (db *Database) fillEssential(proof []StmtId, start, length int, out []byte, ioCtx *ConsoleIO) {
	if length == 0 {
		ioCtx.Bug(1343)
	}
	endIdx := start + length - 1
	stmt := proof[endIdx]
	out[endIdx] = 1
	if stmt < 0 {
		if length != 1 {
			ioCtx.Bug(1334)
		}
		if stmt != ProofUnknown && stmt > -1000 {
			ioCtx.Bug(1335)
		}
		return
	}
	s := &db.Statements[stmt]
	if s.Type == StmtF || s.Type == StmtE {
		if length != 1 {
			ioCtx.Bug(1336)
		}
		return
	}
	if s.Type != StmtA && s.Type != StmtP {
		ioCtx.Bug(1337)
	}
	hyps := db.ReqHypSpan(stmt)
	pos := endIdx - 1
	for i := 0; i < len(hyps); i++ {
		splen := db.GetSubproofLen(proof, pos, ioCtx)
		hypStmt := hyps[len(hyps)-i-1]
		if db.Statements[hypStmt].Type == StmtE {
			db.fillEssential(proof, pos-splen+1, splen, out, ioCtx)
		}
		pos -= splen
	}
	if pos != start-1 {
		ioCtx.Bug(1338)
	}
}

func (db *Database) fillTargetHyp(proof []StmtId, start, length int, statemNum StmtId, out []StmtId, ioCtx *ConsoleIO) {
	if length == 0 {
		return
	}
	endIdx := start + length - 1
	stmt := proof[endIdx]
	if statemNum != 0 {
		out[endIdx] = statemNum
	}
	if stmt < 0 {
		if length != 1 {
			ioCtx.Bug(1339)
		}
		if stmt != ProofUnknown {
			ioCtx.Bug(1340)
		}
		return
	}
	s := &db.Statements[stmt]
	if s.Type == StmtF || s.Type == StmtE {
		if length != 1 {
			ioCtx.Bug(1341)
		}
		return
	}
	if s.Type != StmtA && s.Type != StmtP {
		ioCtx.Bug(1342)
	}
	hyps := db.ReqHypSpan(stmt)
	pos := endIdx - 1
	for i := 0; i < len(hyps); i++ {
		splen := db.GetSubproofLen(proof, pos, ioCtx)
		hypStmt := hyps[len(hyps)-i-1]
		if splen > 1 {
			db.fillTargetHyp(proof, pos-splen+1, splen, hypStmt, out, ioCtx)
		} else {
			out[pos] = hypStmt
		}
		pos -= splen
	}
	if pos != start-1 {
		ioCtx.Bug(343)
	}
}

// GetIndentation returns per-step nesting depths for proof.
func (db *Database) GetIndentation(proof []StmtId, startingLevel int, ioCtx *ConsoleIO) []int {
	out := make([]int, len(proof))
	if len(proof) > 0 {
		db.fillIndentation(proof, 0, len(proof), startingLevel, out, ioCtx)
	}
	return out
}

// GetEssential marks steps belonging to essential subproofs with 1.
func (db *Database) GetEssential(proof []StmtId, ioCtx *ConsoleIO) []byte {
	out := make([]byte, len(proof))
	if len(proof) > 0 {
		db.fillEssential(proof, 0, len(proof), out, ioCtx)
	}
	return out
}

// GetTargetHyp returns the target hypothesis/statement ID for each step in proof.
func (db *Database) GetTargetHyp(proof []StmtId, statemNum StmtId, ioCtx *ConsoleIO) []StmtId {
	out := make([]StmtId, len(proof))
	if len(proof) > 0 {
		db.fillTargetHyp(proof, 0, len(proof), statemNum, out, ioCtx)
	}
	return out
}

// GetSourceIndentation returns leading space count on the line declaring statemNum.
func (db *Database) GetSourceIndentation(statemNum StmtId) int {
	sec := db.StmtMeta[statemNum].LabelSection.View(db.SourceBuf)
	if len(sec) == 0 {
		return 0
	}
	idx := len(sec)
	for idx > 0 && sec[idx-1] != '\n' {
		idx--
	}
	indent := 0
	for idx < len(sec) && sec[idx] == ' ' {
		indent++
		idx++
	}
	return indent
}

// GetDescription returns the trimmed comment immediately preceding statemNum.
func (db *Database) GetDescription(statemNum StmtId) string {
	sec := db.StmtMeta[statemNum].LabelSection.View(db.SourceBuf)
	p1 := Rinstr(sec, "$(")
	p2 := Rinstr(sec, "$)")
	if p1 == 0 || p2 == 0 || p2 < p1 {
		return ""
	}
	return Edit(Seg(sec, p1+2, p2-1), EditDiscardLeadingBlanks|EditDiscardTrailingBlanks)
}

// GetDescriptionAndLabel returns the description comment plus label section for stmt.
func (db *Database) GetDescriptionAndLabel(stmt StmtId) string {
	sec := db.StmtMeta[stmt].LabelSection.View(db.SourceBuf)
	p1 := Rinstr(sec, "$(")
	p2 := Rinstr(sec, "$)")
	if p1 == 0 || p2 == 0 || p2 < p1 {
		return sec
	}
	start := p1 - 1
	for start > 0 && (sec[start-1] == ' ' || sec[start-1] == '\n') {
		start--
	}
	res := sec[start:]
	if strings.Contains(res, "\n-.-.") ||
		strings.Contains(res, "\n=-=-") ||
		strings.Contains(res, "\n#*#*") ||
		strings.Contains(res, "\n####") ||
		strings.Contains(res, "$[") ||
		strings.Contains(res, "$j") {
		if closePos := Rinstr(res, "$)"); closePos > 0 {
			res = Right(res, closePos+2)
		}
	}
	return res
}

// GetMarkupFlag returns cached proof/usage discouragement flags for statemNum.
func (db *Database) GetMarkupFlag(statemNum StmtId, mode byte) bool {
	if mode == MarkupReset {
		db.ResetMarkupCache()
		return false
	}
	if !db.markupCacheInit {
		db.markupCacheInit = true
		if db.ProofDiscouragedMarkup == "" {
			db.ProofDiscouragedMarkup = ProofDiscouragedMarkup
		}
		if db.UsageDiscouragedMarkup == "" {
			db.UsageDiscouragedMarkup = UsageDiscouragedMarkup
		}
		sz := int(db.NumStatements) + 1
		db.commentSearched = make([]byte, sz)
		db.proofDiscouraged = make([]byte, sz)
		db.usageDiscouraged = make([]byte, sz)
	}
	if statemNum < 1 || statemNum > db.NumStatements {
		return false
	}
	if db.commentSearched[statemNum] == 0 {
		t := db.Statements[statemNum].Type
		if t == StmtA || t == StmtP {
			if db.ProofDiscouragedMarkup == ProofDiscouragedMarkup &&
				db.UsageDiscouragedMarkup == UsageDiscouragedMarkup &&
				!strings.Contains(db.StmtMeta[statemNum].LabelSection.View(db.SourceBuf), "discouraged") {
				// Fast zero-alloc skip: neither standard markup tag can match.
			} else {
				descr := db.GetDescription(statemNum)
				descr = Edit(descr, EditDiscardCtrl|EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks)
				if strings.Contains(descr, db.ProofDiscouragedMarkup) {
					db.proofDiscouraged[statemNum] = 1
				}
				if strings.Contains(descr, db.UsageDiscouragedMarkup) {
					db.usageDiscouraged[statemNum] = 1
				}
			}
		}
		db.commentSearched[statemNum] = 1
	}
	if mode == MarkupProofDiscouraged {
		return db.proofDiscouraged[statemNum] != 0
	}
	if mode == MarkupUsageDiscouraged {
		return db.usageDiscouraged[statemNum] != 0
	}
	return false
}

// GetProofDate extracts trailing $( [date1] $) $( [date2] $) tags after stmtNum.
func (db *Database) GetProofDate(stmtNum StmtId) (date1, date2 string) {
	if stmtNum < 0 || stmtNum > db.NumStatements {
		return "", ""
	}
	nextSec := db.StmtMeta[stmtNum+1].LabelSection.View(db.SourceBuf)
	compact := Edit(nextSec, EditDiscardAllBlanks)
	p1 := Instr(1, compact, "$([")
	p2 := 0
	if p1 > 0 {
		p2 = Instr(p1, compact, "]$)")
	}
	if p1 > 0 && p2 > 0 {
		date1 = Seg(compact, p1+3, p2-1)
		p3 := Instr(p2, compact, "$([")
		p4 := 0
		if p3 > 0 {
			p4 = Instr(p3, compact, "]$)")
		}
		if p3 > 0 && p4 > 0 {
			date2 = Seg(compact, p3+3, p4-1)
		}
	}
	return date1, date2
}

// GetContrib extracts and validates Contributed/Revised/Proof shortened metadata.
// EnsureMarkupCache pre-allocates markup flag slices so parallel workers can write disjoint slots.
func (db *Database) EnsureMarkupCache() {
	if !db.markupCacheInit {
		db.markupCacheInit = true
		if db.ProofDiscouragedMarkup == "" {
			db.ProofDiscouragedMarkup = ProofDiscouragedMarkup
		}
		if db.UsageDiscouragedMarkup == "" {
			db.UsageDiscouragedMarkup = UsageDiscouragedMarkup
		}
		sz := int(db.NumStatements) + 1
		db.commentSearched = make([]byte, sz)
		db.proofDiscouraged = make([]byte, sz)
		db.usageDiscouraged = make([]byte, sz)
	}
}

// EnsureContribCache pre-allocates contrib cache slices so parallel workers can write disjoint slots.
func (db *Database) EnsureContribCache() {
	if !db.contribCacheInit {
		db.contribCacheInit = true
		sz := int(db.NumStatements) + 1
		db.contribList = make([]string, sz)
		db.contribDateList = make([]string, sz)
		db.reviserList = make([]string, sz)
		db.reviseDateList = make([]string, sz)
		db.shortenerList = make([]string, sz)
		db.shortenDateList = make([]string, sz)
		db.mostRecentDateList = make([]string, sz)
		db.contribErrList = make([]byte, sz)
	}
}

// CheckContribFast is a thread-safe fast path for VerifyMarkup (disjoint [stmtNum] slots only;
// does not touch contribNorm/contribNormStmt). Returns ok=true when statement has no contrib warnings.
func (db *Database) CheckContribFast(stmtNum StmtId, descrRaw string, dateCheck bool) (mostRecent string, defContrib, defReviser, ok bool) {
	const (
		contribMatch = "(Contributed by "
		reviseMatch  = "(Revised by "
		shortenMatch = "(Proof shortened by "
	)
	descr := descrRaw
	if strings.IndexByte(descr, '\n') >= 0 {
		b := []byte(descr)
		for i := range b {
			if b[i] == '\n' {
				b[i] = ' '
			}
		}
		descr = string(b)
	}
	descr = Edit(descr, EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks)

	extractField := func(tag string, last bool) (who, dt string, tagPos int, bad bool) {
		if last {
			tagPos = Rinstr(descr, tag)
		} else {
			tagPos = Instr(1, descr, tag)
		}
		if tagPos == 0 {
			return "", "", 0, false
		}
		comma := Instr(tagPos+len(tag), descr, ",")
		closeP := Instr(tagPos+len(tag), descr, ".)")
		if comma == 0 || closeP == 0 || comma > closeP {
			return "", "", tagPos, true
		}
		who = strings.Clone(Edit(Seg(descr, tagPos+len(tag), comma-1), EditDiscardLeadingBlanks|EditDiscardTrailingBlanks))
		dt = strings.Clone(Edit(Seg(descr, comma+1, closeP-1), EditDiscardLeadingBlanks|EditDiscardTrailingBlanks))
		return who, dt, tagPos, false
	}

	cWho, cDate, cStart, cErr := extractField(contribMatch, false)
	rWho, rDate, rStart, rErr := extractField(reviseMatch, true)
	sWho, sDate, sStart, sErr := extractField(shortenMatch, true)
	errFlag := cErr || rErr || sErr

	mostRecent = cDate
	if CompareDates(mostRecent, rDate) == -1 {
		mostRecent = rDate
	}
	if CompareDates(mostRecent, sDate) == -1 {
		mostRecent = sDate
	}

	db.contribList[stmtNum] = cWho
	db.contribDateList[stmtNum] = cDate
	db.reviserList[stmtNum] = rWho
	db.reviseDateList[stmtNum] = rDate
	db.shortenerList[stmtNum] = sWho
	db.shortenDateList[stmtNum] = sDate
	db.mostRecentDateList[stmtNum] = mostRecent

	defContrib = cWho == DefaultContributor
	defReviser = rWho == DefaultContributor

	if dateCheck {
		stType := db.Statements[stmtNum].Type
		lbl := db.StmtMeta[stmtNum].LabelName
		if !(stType == StmtA && !strings.HasPrefix(lbl, "df-") && !strings.HasPrefix(lbl, "ax-")) {
			if cStart == 0 {
				errFlag = true
			}
			if !errFlag && Instr(cStart+1, descr, contribMatch) != 0 {
				errFlag = true
			}
			if !errFlag && (strings.IndexByte(cWho, ',') >= 0 ||
				strings.IndexByte(rWho, ',') >= 0 ||
				strings.IndexByte(sWho, ',') >= 0) {
				errFlag = true
			}
			badDate := func(dt string) bool {
				if dt == "" {
					return false
				}
				dd, mmm, yyyy, inv := ParseDate(dt)
				return inv || BuildDate(dd, mmm, yyyy) != dt
			}
			if !errFlag && (badDate(cDate) || badDate(rDate) || badDate(sDate)) {
				errFlag = true
			}
			if !errFlag && cDate != "" &&
				((rDate != "" && CompareDates(cDate, rDate) != -1) ||
					(sDate != "" && CompareDates(cDate, sDate) != -1)) {
				errFlag = true
			}
			if !errFlag && rDate != "" && sDate != "" {
				cmp := CompareDates(rDate, sDate)
				if (rStart < sStart && cmp == 1) || (rStart > sStart && cmp == -1) {
					errFlag = true
				}
			}
		}
	}
	if errFlag {
		db.contribErrList[stmtNum] = 2
	} else {
		db.contribErrList[stmtNum] = 1
	}
	return mostRecent, defContrib, defReviser, !errFlag
}

func (db *Database) GetContrib(stmtNum StmtId, mode byte, ioCtx *ConsoleIO) string {
	const (
		contribMatch = "(Contributed by "
		reviseMatch  = "(Revised by "
		shortenMatch = "(Proof shortened by "
	)
	if mode == GcReset {
		db.contribCacheInit = false
		db.contribList = nil
		db.contribDateList = nil
		db.reviserList = nil
		db.reviseDateList = nil
		db.shortenerList = nil
		db.shortenDateList = nil
		db.mostRecentDateList = nil
		db.contribErrList = nil
		db.contribNormStmt = 0
		db.contribNorm = ""
		return ""
	}
	if !db.contribCacheInit {
		db.contribCacheInit = true
		sz := int(db.NumStatements) + 1
		db.contribList = make([]string, sz)
		db.contribDateList = make([]string, sz)
		db.reviserList = make([]string, sz)
		db.reviseDateList = make([]string, sz)
		db.shortenerList = make([]string, sz)
		db.shortenDateList = make([]string, sz)
		db.mostRecentDateList = make([]string, sz)
		db.contribErrList = make([]byte, sz)
	}
	if stmtNum < 1 || stmtNum > db.NumStatements {
		ioCtx.Bug(1394)
	}
	if mode == GcResetStmt {
		db.contribErrList[stmtNum] = 0
		if db.contribNormStmt == stmtNum {
			db.contribNormStmt = 0
			db.contribNorm = ""
		}
		return ""
	}
	needCheck := mode == GcErrorCheckSilent || mode == GcErrorCheckPrint
	if db.contribErrList[stmtNum] == 0 || needCheck {
		var descr string
		if db.contribNormStmt == stmtNum {
			descr = db.contribNorm
		} else {
			descr = db.GetDescription(stmtNum)
			if strings.IndexByte(descr, '\n') >= 0 {
				b := []byte(descr)
				for i := range b {
					if b[i] == '\n' {
						b[i] = ' '
					}
				}
				descr = string(b)
			}
			descr = Edit(descr, EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks)
			db.contribNorm = descr
			db.contribNormStmt = stmtNum
		}

		extractField := func(tag string, last bool) (who, dt string, tagPos int, bad bool) {
			if last {
				tagPos = Rinstr(descr, tag)
			} else {
				tagPos = Instr(1, descr, tag)
			}
			if tagPos == 0 {
				return "", "", 0, false
			}
			comma := Instr(tagPos+len(tag), descr, ",")
			closeP := Instr(tagPos+len(tag), descr, ".)")
			if comma == 0 || closeP == 0 || comma > closeP {
				return "", "", tagPos, true
			}
			who = strings.Clone(Edit(Seg(descr, tagPos+len(tag), comma-1), EditDiscardLeadingBlanks|EditDiscardTrailingBlanks))
			dt = strings.Clone(Edit(Seg(descr, comma+1, closeP-1), EditDiscardLeadingBlanks|EditDiscardTrailingBlanks))
			return who, dt, tagPos, false
		}

		cWho, cDate, cStart, cErr := extractField(contribMatch, false)
		rWho, rDate, rStart, rErr := extractField(reviseMatch, true)
		sWho, sDate, sStart, sErr := extractField(shortenMatch, true)
		errFlag := cErr || rErr || sErr

		mostRecent := cDate
		if CompareDates(mostRecent, rDate) == -1 {
			mostRecent = rDate
		}
		if CompareDates(mostRecent, sDate) == -1 {
			mostRecent = sDate
		}

		db.contribList[stmtNum] = cWho
		db.contribDateList[stmtNum] = cDate
		db.reviserList[stmtNum] = rWho
		db.reviseDateList[stmtNum] = rDate
		db.shortenerList[stmtNum] = sWho
		db.shortenDateList[stmtNum] = sDate
		db.mostRecentDateList[stmtNum] = mostRecent

		if needCheck {
			stType := db.Statements[stmtNum].Type
			lbl := db.StmtMeta[stmtNum].LabelName
			if !(stType == StmtA && !strings.HasPrefix(lbl, "df-") && !strings.HasPrefix(lbl, "ax-")) {
				stmtNumStr := FormatInt(int64(stmtNum))
				if cStart == 0 {
					errFlag = true
					if mode == GcErrorCheckPrint {
						ioCtx.PrintLongLine("?Warning: There is no \""+
							Edit(contribMatch, EditDiscardLeadingBlanks|EditDiscardTrailingBlanks)+
							"...)\" in the comment above statement "+stmtNumStr+", label \""+lbl+"\".",
							"    ", " ")
					}
				}
				if cStart != 0 && Instr(cStart+1, descr, contribMatch) != 0 {
					errFlag = true
					if mode == GcErrorCheckPrint {
						ioCtx.PrintLongLine("?Warning: There is more than one \""+
							Edit(contribMatch, EditDiscardLeadingBlanks|EditDiscardTrailingBlanks)+
							"...)\" in the comment above statement "+stmtNumStr+", label \""+lbl+"\".",
							"    ", " ")
					}
				}
				checkComma := func(who, label string) {
					if strings.IndexByte(who, ',') >= 0 {
						errFlag = true
						if mode == GcErrorCheckPrint {
							ioCtx.PrintLongLine("?Warning: There is a comma in the "+label+
								" name \""+who+"\" in the comment above statement "+
								stmtNumStr+", label \""+lbl+"\".",
								"    ", " ")
						}
					}
				}
				checkComma(cWho, "contributor")
				checkComma(rWho, "reviser")
				checkComma(sWho, "proof shortener")

				checkDateFmt := func(tag, dt string) {
					if dt == "" {
						return
					}
					dd, mmm, yyyy, inv := ParseDate(dt)
					if inv || BuildDate(dd, mmm, yyyy) != dt {
						errFlag = true
						if mode == GcErrorCheckPrint {
							ioCtx.PrintLongLine("?Warning: There is a formatting error in the \""+
								Edit(tag, EditDiscardLeadingBlanks|EditDiscardTrailingBlanks)+
								"...)\" date \""+dt+"\" in the comment above statement "+
								stmtNumStr+", label \""+lbl+"\".",
								"    ", " ")
						}
					}
				}
				checkDateFmt(contribMatch, cDate)
				checkDateFmt(reviseMatch, rDate)
				checkDateFmt(shortenMatch, sDate)
				if cDate != "" && ((rDate != "" && CompareDates(cDate, rDate) != -1) ||
					(sDate != "" && CompareDates(cDate, sDate) != -1)) {
					errFlag = true
					if mode == GcErrorCheckPrint {
						ioCtx.PrintLongLine("?Warning: The \"(Contributed by...)\" date is not earlier than the "+
							"\"(Revised by...)\" or \"(Proof shortened by...)\" date in the comment above statement "+
							stmtNumStr+", label \""+lbl+"\".",
							"    ", " ")
					}
				}
				if rDate != "" && sDate != "" {
					cmp := CompareDates(rDate, sDate)
					if (rStart < sStart && cmp == 1) || (rStart > sStart && cmp == -1) {
						errFlag = true
						if mode == GcErrorCheckPrint {
							ioCtx.PrintLongLine("?Warning: The \"(Revised by...)\" and \"(Proof shortened by...)\" dates are in the "+
								"wrong order in the comment above statement "+stmtNumStr+", label \""+lbl+"\".",
								"    ", " ")
						}
					}
				}
			}
			if errFlag {
				db.contribErrList[stmtNum] = 2
				return "F"
			}
			db.contribErrList[stmtNum] = 1
			return "P"
		}
		if errFlag {
			db.contribErrList[stmtNum] = 2
		} else {
			db.contribErrList[stmtNum] = 1
		}
	}

	switch mode {
	case GcContributor:
		return db.contribList[stmtNum]
	case GcContribDate:
		return db.contribDateList[stmtNum]
	case GcReviser:
		return db.reviserList[stmtNum]
	case GcReviseDate:
		return db.reviseDateList[stmtNum]
	case GcShortener:
		return db.shortenerList[stmtNum]
	case GcShortenDate:
		return db.shortenDateList[stmtNum]
	case GcMostRecentDate:
		return db.mostRecentDateList[stmtNum]
	case GcErrorCheckSilent, GcErrorCheckPrint:
		if db.contribErrList[stmtNum] == 2 {
			return "F"
		}
		return "P"
	default:
		return ""
	}
}

// knapsack01Into solves the 0/1 knapsack problem reusing caller-supplied dp/keep/included buffers.
func knapsack01Into(items int, size, worth []int, maxSize int, dp []int, keep []byte, included []bool) (int, []int, []byte, []bool) {
	if cap(included) < items {
		included = make([]bool, items)
	} else {
		included = included[:items]
		clear(included)
	}
	if items <= 0 || maxSize <= 0 {
		return 0, dp, keep, included
	}

	activeCount := 0
	sumSz := 0
	sumWorth := 0
	for i := 0; i < items; i++ {
		if worth[i] > 0 && size[i] >= 0 && size[i] <= maxSize {
			activeCount++
			sumSz += size[i]
			sumWorth += worth[i]
		}
	}
	if activeCount == 0 {
		return 0, dp, keep, included
	}
	if sumSz <= maxSize {
		for i := 0; i < items; i++ {
			if worth[i] > 0 && size[i] >= 0 && size[i] <= maxSize {
				included[i] = true
			}
		}
		return sumWorth, dp, keep, included
	}

	wLen := maxSize + 1
	if cap(dp) < wLen {
		dp = make([]int, wLen)
	} else {
		dp = dp[:wLen]
		clear(dp)
	}
	totalKeep := activeCount * wLen
	if cap(keep) < totalKeep {
		keep = make([]byte, totalKeep)
	} else {
		keep = keep[:totalKeep]
		clear(keep)
	}

	activeIdx := make([]int, 0, activeCount)
	rowIdx := 0
	for i := 0; i < items; i++ {
		if !(worth[i] > 0 && size[i] >= 0 && size[i] <= maxSize) {
			continue
		}
		activeIdx = append(activeIdx, i)
		sz := size[i]
		val := worth[i]
		kbase := rowIdx * wLen
		for w := maxSize; w >= sz; w-- {
			cand := dp[w-sz] + val
			if cand > dp[w] {
				dp[w] = cand
				keep[kbase+w] = 1
			}
		}
		rowIdx++
	}

	w := maxSize
	for ai := activeCount - 1; ai >= 0; ai-- {
		if keep[ai*wLen+w] != 0 {
			orig := activeIdx[ai]
			included[orig] = true
			w -= size[orig]
		}
	}
	return dp[maxSize], dp, keep, included
}

// Knapsack01 solves the 0/1 knapsack problem matching mmdata.c / database.cpp.
func Knapsack01(items int, size, worth []int, maxSize int) (bestValue int, included []bool) {
	bestValue, _, _, included = knapsack01Into(items, size, worth, maxSize, nil, nil, nil)
	return bestValue, included
}

// ElementIn returns the 1-based position of element in g starting at 1-based start, or 0.
func ElementIn[T comparable](start int, g []T, element T) int {
	if start < 1 {
		start = 1
	}
	for i := start - 1; i < len(g); i++ {
		if g[i] == element {
			return i + 1
		}
	}
	return 0
}
