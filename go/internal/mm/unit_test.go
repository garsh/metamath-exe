package mm

import (
	"math"
	"slices"
	"strings"
	"testing"
)

func TestFatalUnsignedToString(t *testing.T) {
	if got := fatalUnsignedToString(0); got != "0" {
		t.Fatalf("got %q, want 0", got)
	}
	if got := fatalUnsignedToString(123); got != "123" {
		t.Fatalf("got %q, want 123", got)
	}
	if got := fatalUnsignedToString(math.MaxUint32); got != "4294967295" {
		t.Fatalf("got %q, want 4294967295", got)
	}
}

func TestFatalInit(t *testing.T) {
	fatalCorruptBufferForTest()
	FatalInit()
	if !fatalVerifyInitForTest() {
		t.Fatal("fatalVerifyInitForTest failed")
	}
}

func TestFatalOverflowAndPush(t *testing.T) {
	FatalInit()
	if !FatalIsEmpty() || FatalIsOverflow() {
		t.Fatal("expected empty non-overflow buffer")
	}
	if !FatalPush("%s", "") || !FatalIsEmpty() {
		t.Fatal("push empty string failed")
	}
	if !FatalPush("abc") || FatalBufferText() != "abc" || FatalIsEmpty() || FatalLastChar() != 'c' {
		t.Fatalf("unexpected buffer state: %q", FatalBufferText())
	}
	if !FatalPush("x%sy%uz%%", "--", uint32(123)) || FatalBufferText() != "abcx--y123z%" {
		t.Fatalf("unexpected buffer text: %q", FatalBufferText())
	}
	fatalLimitFreeBufferForTest(2)
	if FatalPush("abc") || FatalBufferText() != "$ab$" || !FatalIsOverflow() {
		t.Fatalf("overflow behavior failed: %q", FatalBufferText())
	}
}

func TestFatalFinishAndEllipsis(t *testing.T) {
	FatalInit()
	FatalFinishMessage()
	if FatalBufferText() != "" {
		t.Fatalf("expected empty, got %q", FatalBufferText())
	}
	if !FatalPush("aaa") {
		t.Fatal("push failed")
	}
	FatalFinishMessage()
	if FatalBufferText() != "aaa\n" {
		t.Fatalf("got %q", FatalBufferText())
	}
	FatalFinishMessage()
	if FatalBufferText() != "aaa\n" {
		t.Fatalf("got %q", FatalBufferText())
	}
	FatalInit()
	for !FatalIsOverflow() {
		FatalPush("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
	}
	if !strings.HasSuffix(FatalBufferText(), "aaa"+FatalEllipsis) {
		t.Fatalf("expected ellipsis suffix, got %q", FatalBufferText()[len(FatalBufferText())-10:])
	}
}

func TestFatalComposeAt(t *testing.T) {
	FatalComposeAt("test.c", 1000, "%s failed!", "program")
	FatalFinishMessage()
	if got := FatalBufferText(); got != "At test.c:1000\nprogram failed!\n" {
		t.Fatalf("got %q", got)
	}
	FatalComposeAt("x.c", 0, "test %u failed!", uint32(5))
	FatalFinishMessage()
	if got := FatalBufferText(); got != "In file x.c:\ntest 5 failed!\n" {
		t.Fatalf("got %q", got)
	}
	FatalComposeAt("", 123, "%s", "need help!\n")
	FatalFinishMessage()
	if got := FatalBufferText(); got != "In line 123:\nneed help!\n" {
		t.Fatalf("got %q", got)
	}
	FatalComposeAt("", 0, "plain")
	FatalFinishMessage()
	if got := FatalBufferText(); got != "plain\n" {
		t.Fatalf("got %q", got)
	}
}

func TestStrUtilBasic(t *testing.T) {
	if Left("abcdef", 3) != "abc" || Right("abcdef", 3) != "cdef" ||
		Mid("abcdef", 2, 3) != "bcd" || Seg("abcdef", 2, 4) != "bcd" {
		t.Fatal("slice helpers failed")
	}
	if Instr(1, "ababa", "ba") != 2 || Rinstr("ababa", "ba") != 4 {
		t.Fatal("instr/rinstr failed")
	}
	if Edit("  a   b\tc  ", EditDiscardLeadingBlanks|EditDiscardTrailingBlanks|EditReduceBlanks) != "a b c" {
		t.Fatal("edit reduce failed")
	}
	if Edit("a b c", EditDiscardLeadingBlanks|EditDiscardTrailingBlanks|EditReduceBlanks) != "a b c" {
		t.Fatal("edit reduce unchanged failed")
	}
	if Edit("ABC", EditUpperCase) != "ABC" || Edit("AbC", EditUpperCase) != "ABC" {
		t.Fatal("edit upper unchanged failed")
	}
	if Edit("ab\x00CD", EditUpperCase) != "AB" {
		t.Fatal("edit upper nul failed")
	}
	if Edit("abc[x]", EditUpperCase|EditBracketsToParens) != "ABC(X)" {
		t.Fatal("edit upper/brackets failed")
	}
	if Edit("\t\t\t\t", EditUntab) != strings.Repeat(" ", 32) {
		t.Fatal("edit untab failed")
	}
	parityTabs := strings.Repeat("\211", 100)
	if got := len(Edit(parityTabs, EditClearParity|EditUntab)); got != 800 {
		t.Fatalf("parity untab len=%d, want 800", got)
	}
	if got := Edit("ab\tc\n\td", EditUntab); got != "ab      c\n        d" {
		t.Fatalf("multiline untab got %q", got)
	}
	if got := Edit("a       b", EditTab); got != "a\tb" {
		t.Fatalf("tab got %q", got)
	}
	if FormatNum(7.0) != "7" || FormatNum(5.02) != "5.02" {
		t.Fatal("FormatNum failed")
	}
	if v := Val("6.77"); v <= 6.769 || v >= 6.771 {
		t.Fatalf("Val(6.77)=%v", v)
	}
	if Entry(2, "a,b,c") != "b" || NumEntries("a,b,c") != 3 || NumEntries("") != 0 ||
		LookupEntry("b", "a,b,c") != 2 || EntryPosition(2, "a,b,c") != 3 {
		t.Fatal("list helpers failed")
	}
}

func TestStrUtilWildcardAndDates(t *testing.T) {
	if !WildcardMatch("ax-mp", "ax-*", '*', '?') ||
		!WildcardMatch("ax-mp", "ax-??", '*', '?') ||
		WildcardMatch("ax-mp", "ax-?", '*', '?') ||
		!WildcardMatch("abc", "*b*", '*', '?') ||
		WildcardMatch("ac", "*b*", '*', '?') ||
		!WildcardMatch("foo", "*", '*', '?') ||
		!WildcardMatch("", "*", '*', '?') {
		t.Fatal("WildcardMatch failed")
	}
	d, m, y, inv := ParseDate("7-Aug-2021")
	if inv || d != 7 || m != 8 || y != 2021 {
		t.Fatalf("ParseDate failed: %d %d %d %v", d, m, y, inv)
	}
	if got := BuildDate(d, m, y); got != "7-Aug-2021" {
		t.Fatalf("BuildDate=%q", got)
	}
	if CompareDates("", "1-Jan-2000") != -1 ||
		CompareDates("1-Jan-2000", "2-Jan-2000") != -1 ||
		CompareDates("1-Feb-2000", "1-Jan-2000") != 1 ||
		CompareDates("5-May-2020", "5-May-2020") != 0 {
		t.Fatal("CompareDates failed")
	}
}

func TestCompressRoundtrip(t *testing.T) {
	db := NewDatabase()
	ioCtx := NewConsoleIO()
	parser := NewParser(db, ioCtx)
	db.SourceBuf = "$c |- ( -> ) wff $. $v p q $. " +
		"wp $f wff p $. wq $f wff q $. " +
		"wi $a wff ( p -> q ) $. " +
		"th $p wff ( ( p -> q ) -> ( p -> q ) ) $= wp wq wi wp wq wi wi $. \n"
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	minSubstZero := false
	parser.ParseStatements(&minSubstZero)
	th := db.LookupLabel("th")
	if th <= 0 {
		t.Fatal("th not found")
	}
	if parser.ParseProof(th) != 0 {
		t.Fatal("ParseProof failed")
	}
	orig := slices.Clone(db.WrkProof.ProofString)
	squished := SquishProof(db, orig, ioCtx)
	if len(squished) == 0 {
		t.Fatal("squished empty")
	}
	unsquished := UnsquishProof(db, squished, ioCtx)
	if !slices.Equal(unsquished, orig) {
		t.Fatalf("roundtrip mismatch: %v != %v", unsquished, orig)
	}
	comp := CompressProof(db, squished, th, false, ioCtx)
	if len(comp) == 0 || comp[0] != '(' {
		t.Fatalf("bad compressed proof: %q", comp)
	}
}

func TestUnifierBasic(t *testing.T) {
	db := NewDatabase()
	ioCtx := NewConsoleIO()
	parser := NewParser(db, ioCtx)
	db.SourceBuf = "$c |- ( -> ) wff $. $v p q $. " +
		"wp $f wff p $. wq $f wff q $. " +
		"wi $a wff ( p -> q ) $. " +
		"id $p wff ( p -> p ) $= wp wp wi $. \n"
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	minSubstZero := false
	parser.ParseStatements(&minSubstZero)
	unifier := NewUnifier(db, ioCtx)
	unifier.MinSubstLen = 1
	db.DeclareDummyVars(2)
	wff := db.MathTokenFirst["wff"]
	lp := db.MathTokenFirst["("]
	arrow := db.MathTokenFirst["->"]
	rp := db.MathTokenFirst[")"]
	q := db.MathTokenFirst["q"]
	d1 := db.NumMathTokens + 1
	d2 := db.NumMathTokens + 2
	schemeA := MathString{wff, lp, d1, arrow, d2, rp}
	schemeB := MathString{wff, lp, q, arrow, q, rp}
	var st UnifyState
	if rc := unifier.UniqueUnif(schemeA, schemeB, &st); rc != 1 {
		t.Fatalf("UniqueUnif rc=%d, want 1", rc)
	}
	if !slices.Equal(st.UnifiedScheme, schemeB) {
		t.Fatalf("unified=%v, want %v", st.UnifiedScheme, schemeB)
	}
}

func TestAssertionIndexAndProveFloatMemo(t *testing.T) {
	db := NewDatabase()
	ioCtx := NewConsoleIO()
	parser := NewParser(db, ioCtx)
	verifier := NewVerifier(db, parser, ioCtx)
	unifier := NewUnifier(db, ioCtx)
	pa := NewProofAssistant(db, parser, verifier, unifier, ioCtx)

	db.SourceBuf = "$c |- ( -> ) wff $. $v p q $. " +
		"wp $f wff p $. wq $f wff q $. " +
		"wi $a wff ( p -> q ) $. " +
		"ax-1 $a |- ( p -> ( q -> p ) ) $. " +
		"th $p |- ( p -> ( p -> p ) ) $= wp wp ax-1 $. \n"
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	minSubstZero := false
	parser.ParseStatements(&minSubstZero)

	db.EnsureAssertionIndex()
	wff := db.MathTokenFirst["wff"]
	vd := db.MathTokenFirst["|-"]
	wi := db.LookupLabel("wi")
	ax1 := db.LookupLabel("ax-1")
	th := db.LookupLabel("th")
	if !slices.Equal(db.syntaxByFirstCon[wff], []StmtId{wi}) {
		t.Fatalf("syntaxByFirstCon[wff]=%v, want [%d]", db.syntaxByFirstCon[wff], wi)
	}
	if !slices.Equal(db.assertByFirstCon[vd], []StmtId{ax1, th}) {
		t.Fatalf("assertByFirstCon[|-]=%v, want [%d %d]", db.assertByFirstCon[vd], ax1, th)
	}

	target := MathString{wff, db.MathTokenFirst["("], db.MathTokenFirst["p"], db.MathTokenFirst["->"], db.MathTokenFirst["p"], db.MathTokenFirst[")"]}
	pa.SetProveFloatMemo(true, th)
	pf1 := pa.ProveFloating(target, th, 0, 0, false, 2, true)
	if len(pf1) == 0 || pf1[len(pf1)-1] != wi {
		t.Fatalf("first ProveFloating=%v, want ending with wi(%d)", pf1, wi)
	}
	pf2 := pa.ProveFloating(target, th, 0, 0, false, 2, true)
	if !slices.Equal(pf1, pf2) {
		t.Fatalf("memoized ProveFloating=%v != %v", pf2, pf1)
	}
	// Mutating returned slice must not corrupt memo cache.
	pf2[0] = -1
	pf3 := pa.ProveFloating(target, th, 0, 0, false, 2, true)
	if !slices.Equal(pf1, pf3) {
		t.Fatalf("corrupted memo cache: %v != %v", pf3, pf1)
	}
}

func TestParallelMinimizeWorkerParity(t *testing.T) {
	db := NewDatabase()
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	parser := NewParser(db, ioCtx)
	verifier := NewVerifier(db, parser, ioCtx)
	unifier := NewUnifier(db, ioCtx)
	pa := NewProofAssistant(db, parser, verifier, unifier, ioCtx)

	db.SourceBuf = "$c |- ( -> ) wff $. $v p q $. " +
		"wp $f wff p $. wq $f wff q $. " +
		"wi $a wff ( p -> q ) $. " +
		"ax-1 $a |- ( p -> ( q -> p ) ) $. " +
		"lem $p wff ( p -> p ) $= wp wp wi $. " +
		"th0 $p |- ( p -> ( p -> p ) ) $= wp wp ax-1 $. " +
		"th1 $p |- ( p -> ( p -> p ) ) $= wp wp ax-1 $. " +
		"th2 $p |- ( p -> ( ( p -> p ) -> p ) ) $= wp wp wp wi ax-1 $. \n"
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	minSubstZero := false
	parser.ParseStatements(&minSubstZero)
	db.EnsureAssertionIndex()
	unifier.ensureConstAndBracketCaches()
	unifier.ensureBracketClass()
	if TokenId(db.maxAssertionReqVars)+pa.PipDummyVars > db.DummyVars {
		pa.DeclareDummyVars(TokenId(db.maxAssertionReqVars) + pa.PipDummyVars - db.DummyVars)
	}
	unifier.ensureBracketClass()

	goal := db.LookupLabel("th2")
	db.ProveStatement = goal
	if parser.ParseProof(goal) != 0 {
		t.Fatal("ParseProof failed")
	}
	pa.InitProofStruct(db.WrkProof.ProofString, goal)
	pa.ensurePipIndex()

	cands := []StmtId{db.LookupLabel("ax-1"), db.LookupLabel("lem"), db.LookupLabel("th0"), db.LookupLabel("th1")}
	workers := make([]*ProofAssistant, len(cands))
	for i := range workers {
		workers[i] = NewMinimizeWorker(pa)
	}
	done := make(chan bool, len(cands))
	for i, c := range cands {
		go func(worker *ProofAssistant, cand StmtId) {
			done <- worker.ScreenCandidate(cand, goal)
		}(workers[i], c)
	}
	for range cands {
		<-done
	}
	w1 := workers[0]
	// Run sequential sanity check on same candidates.
	for _, c := range cands {
		got := w1.ScreenCandidate(c, goal)
		want := pa.MinimizeProof(c, goal, false)
		if got != want {
			t.Fatalf("cand %d: ScreenCandidate=%v, MinimizeProof=%v", c, got, want)
		}
		if want {
			break
		}
	}
}

func TestConstRunSubsequenceFilter(t *testing.T) {
	db := NewDatabase()
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	parser := NewParser(db, ioCtx)
	verifier := NewVerifier(db, parser, ioCtx)
	unifier := NewUnifier(db, ioCtx)
	pa := NewProofAssistant(db, parser, verifier, unifier, ioCtx)

	db.SourceBuf = "$c |- ( -> <-> ) wff $. $v p q r $. " +
		"wp $f wff p $. wq $f wff q $. wr $f wff r $. " +
		"wi $a wff ( p -> q ) $. wb $a wff ( p <-> q ) $. " +
		"pat1 $a |- ( p -> ( q <-> r ) ) $. " +
		"tgt1 $a |- ( ( p <-> q ) -> r ) $. " +
		"pat2 $a |- ( ( p -> q ) -> r ) $. " +
		"tgt2 $a |- ( p -> ( q -> r ) ) $. " +
		"pat3 $a |- p -> q $. " +
		"tgt3 $a |- -> q $. " +
		"dum1 $p |- ( p -> ( q <-> r ) ) $= ? $. \n"
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	minSubstZero := false
	parser.ParseStatements(&minSubstZero)
	db.EnsureAssertionIndex()

	var skel constRunSkeleton
	// 1. Constant-order mismatch with identical constant set & counts.
	p1 := db.MathSpan(db.LookupLabel("pat1"))
	t1 := db.MathSpan(db.LookupLabel("tgt1"))
	buildConstRuns(db, p1, &skel)
	if !matchConstRuns(p1, &skel, p1, 1) {
		t.Fatal("expected pat1 to match itself")
	}
	if matchConstRuns(p1, &skel, t1, 1) {
		t.Fatal("expected constant-order mismatch to be rejected")
	}

	// 2. Adjacent constant-run mismatch.
	p2 := db.MathSpan(db.LookupLabel("pat2"))
	t2 := db.MathSpan(db.LookupLabel("tgt2"))
	buildConstRuns(db, p2, &skel)
	if !matchConstRuns(p2, &skel, p2, 1) {
		t.Fatal("expected pat2 to match itself")
	}
	if matchConstRuns(p2, &skel, t2, 1) {
		t.Fatal("expected adjacent constant-run mismatch to be rejected")
	}

	// 3. minSubstLen == 0 vs minSubstLen == 1 gap behavior.
	p3 := db.MathSpan(db.LookupLabel("pat3"))
	t3 := db.MathSpan(db.LookupLabel("tgt3"))
	buildConstRuns(db, p3, &skel)
	if !matchConstRuns(p3, &skel, t3, 0) {
		t.Fatal("expected gap=0 to allow empty variable substitution")
	}
	if matchConstRuns(p3, &skel, t3, 1) {
		t.Fatal("expected gap=1 to reject empty variable substitution")
	}

	// 4. Dummy-variable target bypass.
	pa.PipDummyVars = 3
	pa.DeclareDummyVars(6)
	unifier.ensureConstAndBracketCaches()
	unifier.ensureBracketClass()
	goal := db.LookupLabel("dum1")
	db.ProveStatement = goal
	pat1ID := db.LookupLabel("pat1")
	wpID := db.AllLabelMap["wp"]
	wqID := db.AllLabelMap["wq"]
	wrID := db.AllLabelMap["wr"]
	pf := ProofString{wpID, wqID, wrID, pat1ID}
	pa.InitProofStruct(pf, goal)
	d1 := db.DummyVarBase + 1
	d2 := db.DummyVarBase + 2
	d3 := db.DummyVarBase + 3
	ts := db.MathTokenFirst["|-"]
	lp := db.MathTokenFirst["("]
	rp := db.MathTokenFirst[")"]
	imp := db.MathTokenFirst["->"]
	bic := db.MathTokenFirst["<->"]
	pa.Pip.Target[3] = MathString{ts, lp, d1, imp, lp, d2, bic, d3, rp, rp}
	pa.InvalidatePipIndex()
	pa.ensurePipIndex()
	if !pa.pipIdx.stepHasDummy[3] {
		t.Fatal("expected stepHasDummy[3] to be true")
	}
	if pa.CheckStmtMatch(pat1ID, 3) == 0 {
		t.Fatalf("expected CheckStmtMatch to match dummy target (io=%q)", ioCtx.PrintString.String())
	}
	if pa.MinimizeProof(pat1ID, goal, false) {
		t.Fatal("expected no shorter replacement for same-length subproof")
	}
}

func TestParallelVerifyProofsParity(t *testing.T) {
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	db := NewDatabase()
	parser := NewParser(db, ioCtx)
	ver := NewVerifier(db, parser, ioCtx)
	cli := NewCommandLine(db, ioCtx)
	cmds := NewCommands(db, parser, ver, cli, ioCtx)

	var sb strings.Builder
	sb.WriteString("$c |- wff $. $v p $. wp $f wff p $. ax $a |- p $.\n")
	for i := 1; i <= 70; i++ {
		switch i {
		case 35:
			sb.WriteString("inc35 $p |- p $= ( ) ? $.\n")
		case 50:
			sb.WriteString("bad50 $p |- p $= ( ) A $.\n")
		default:
			sb.WriteString("th" + FormatInt(int64(i)) + " $p |- p $= ( ax ) AB $.\n")
		}
	}
	db.SourceBuf = sb.String()
	minZero := false
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	parser.ParseStatements(&minZero)
	ioCtx.PrintString.Reset()
	cmds.VerifyProofs("*", true)
	out := ioCtx.PrintString.String()
	if !strings.Contains(out, "inc35") {
		t.Fatalf("expected incomplete warning for inc35, got: %s", out)
	}
	if !strings.Contains(out, "does not match") {
		t.Fatalf("expected mismatch error for bad50, got: %s", out)
	}
}

func TestFastInitProofStructParity(t *testing.T) {
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	db := NewDatabase()
	parser := NewParser(db, ioCtx)
	ver := NewVerifier(db, parser, ioCtx)
	unifier := NewUnifier(db, ioCtx)
	paSlow := NewProofAssistant(db, parser, ver, unifier, ioCtx)
	paFast := NewProofAssistant(db, parser, ver, unifier, ioCtx)

	db.SourceBuf = "$c |- ( ) -> wff $. $v p q r $. " +
		"wp $f wff p $. wq $f wff q $. wr $f wff r $. " +
		"wi $a wff ( p -> q ) $. " +
		"ax1 $a |- ( p -> ( q -> p ) ) $. " +
		"ax2 $a |- ( ( p -> ( q -> r ) ) -> ( ( p -> q ) -> ( p -> r ) ) ) $. " +
		"${ mp.1 $e |- p $. mp.2 $e |- ( p -> q ) $. mp $a |- q $. $} " +
		"thm $p |- ( p -> p ) $= " +
		"wp wp wp wi wi " +
		"wp wp wi " +
		"wp wp ax1 " +
		"wp wp wp wi wp wi wi " +
		"wp wp wp wi wi wp wp wi wi " +
		"wp wp wp wi ax1 " +
		"wp wp wp wi wp ax2 mp " +
		"mp $.\n"
	minZero := false
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	parser.ParseStatements(&minZero)

	thm := db.LookupLabel("thm")
	if thm <= 0 {
		t.Fatal("thm not found")
	}
	if pr := parser.ParseProof(thm); pr != 0 {
		t.Fatalf("ParseProof failed (%d): %s", pr, ioCtx.PrintString.String())
	}
	pf := slices.Clone(db.WrkProof.ProofString)

	paSlow.InitProofStruct(pf, thm)
	if !paFast.InitProofStructFast(pf, thm) {
		t.Fatal("expected InitProofStructFast to take fast path")
	}
	if !slices.Equal(paSlow.Pip.Proof, paFast.Pip.Proof) {
		t.Fatal("proof mismatch")
	}
	if len(paSlow.Pip.Source) != len(paFast.Pip.Source) {
		t.Fatal("source len mismatch")
	}
	for i := range paSlow.Pip.Source {
		if !slices.Equal(paSlow.Pip.Source[i], paFast.Pip.Source[i]) {
			t.Fatalf("source[%d] mismatch", i)
		}
		if !slices.Equal(paSlow.Pip.Target[i], paFast.Pip.Target[i]) {
			t.Fatalf("target[%d] mismatch", i)
		}
	}
	if paFast.PipDummyVars != 0 {
		t.Fatalf("expected 0 dummy vars, got %d", paFast.PipDummyVars)
	}

	// Incomplete proof must fall back cleanly.
	paFast.Pip.Clear()
	if paFast.InitProofStructFast(ProofString{ProofUnknown}, thm) {
		t.Fatal("expected incomplete proof to fall back")
	}
	if len(paFast.Pip.Proof) != 1 || paFast.Pip.Proof[0] != ProofUnknown {
		t.Fatal("unexpected fallback proof")
	}
}

func TestAxiomTraceAndDisjointCheck(t *testing.T) {
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	db := NewDatabase()
	parser := NewParser(db, ioCtx)
	ver := NewVerifier(db, parser, ioCtx)
	cli := NewCommandLine(db, ioCtx)
	cmds := NewCommands(db, parser, ver, cli, ioCtx)

	db.SourceBuf = "$c |- wff $. $v p q $. " +
		"wp $f wff p $. wq $f wff q $. " +
		"syn_bad $a wff p $. " +
		"ax1 $a |- p $. " +
		"ax2 $a |- p $. " +
		"${ $d p q $. axdv $a |- p q $. $} " +
		"p_uses_ax1 $p |- p $= wp ax1 $. " +
		"p_uses_ax2 $p |- p $= wp ax2 $. " +
		"p_uses_synbad $p |- p $= wp syn_bad ax1 $. " +
		"p_trans $p |- p $= wp p_uses_synbad $. " +
		"${ $d p q $. p_dv_ok $p |- p q $= wp wq axdv $. $} " +
		"p_dv_bad $p |- p p $= wp wp axdv $.\n"
	minZero := false
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	parser.ParseStatements(&minZero)

	if !cmds.EnsureAxiomTraceIndex() {
		t.Fatal("EnsureAxiomTraceIndex failed")
	}
	db.PrepareAxiomMask("*", "ax*")

	p1 := db.LookupLabel("p_uses_ax1")
	p2 := db.LookupLabel("p_uses_ax2")
	ps := db.LookupLabel("p_uses_synbad")
	pt := db.LookupLabel("p_trans")
	pDvOk := db.LookupLabel("p_dv_ok")
	pDvBad := db.LookupLabel("p_dv_bad")

	if parser.ParseProof(p1) != 0 {
		t.Fatal("ParseProof p1 failed")
	}
	p1Pf := slices.Clone(db.WrkProof.ProofString)
	tw, tp0, tp1 := db.ComputeProofAxiomBits(p1Pf, nil, ioCtx)
	if !db.CandidateAxiomsOk(p1, tw, tp0, tp1) {
		t.Fatal("expected p1 ok")
	}
	if db.CandidateAxiomsOk(p2, tw, tp0, tp1) {
		t.Fatal("expected p2 rejected")
	}
	if !db.CandidateAxiomsOk(ps, tw, tp0, tp1) {
		t.Fatal("expected ps ok")
	}

	usesForbid, ok := cmds.BuildForbidVector("syn_bad")
	if !ok || usesForbid[ps] == 0 || usesForbid[pt] == 0 || usesForbid[p1] != 0 {
		t.Fatalf("unexpected usesForbid: ok=%v ps=%d pt=%d p1=%d", ok, usesForbid[ps], usesForbid[pt], usesForbid[p1])
	}

	if !db.UpdateAxiomTraceForStmt(p2, p1Pf, ioCtx) {
		t.Fatal("expected axiom shrink on p2")
	}
	db.PropagateAxiomTrace(p2)
	if !db.CandidateAxiomsOk(p2, tw, tp0, tp1) {
		t.Fatal("expected p2 ok after shrink")
	}

	if parser.ParseProof(pDvOk) != 0 {
		t.Fatal("ParseProof pDvOk failed")
	}
	if ver.CheckDisjointVars(pDvOk, db.WrkProof.ProofString) != DisjointOk {
		t.Fatal("expected pDvOk Ok")
	}
	if parser.ParseProof(pDvBad) != 0 {
		t.Fatal("ParseProof pDvBad failed")
	}
	if ver.CheckDisjointVars(pDvBad, db.WrkProof.ProofString) != DisjointFail {
		t.Fatal("expected pDvBad Fail")
	}
}

func TestMinimizeCandIndexDepthAndFallback(t *testing.T) {
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	db := NewDatabase()
	parser := NewParser(db, ioCtx)
	unifier := NewUnifier(db, ioCtx)

	db.SourceBuf = "$c |- ( ) -> /\\ wff $. $v p q r $. " +
		"wp $f wff p $. wq $f wff q $. wr $f wff r $. " +
		"wi $a wff ( p -> q ) $. " +
		"wa $a wff ( p /\\ q ) $. " +
		"c1 $a |- ( p /\\ q ) $. " +
		"c2 $a |- ( ( p /\\ q ) -> r ) $. " +
		"${ eh.1 $e |- ( p /\\ q ) $. c3 $a |- r $. $}\n"
	minZero := false
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	parser.ParseStatements(&minZero)

	unifier.ensureConstAndBracketCaches()
	unifier.ensureBracketClass()
	if !unifier.BracketMatchOn() {
		t.Fatal("expected bracket matching ON")
	}
	db.EnsureMinimizeCandIndex(unifier.BracketClass(), unifier.BracketMatchOn())

	tokAnd := db.MathTokenFirst["/\\"]
	c1 := db.LookupLabel("c1")
	c2 := db.LookupLabel("c2")
	d1 := ComputeBracketDepths(db.MathSpan(c1), unifier.BracketClass(), true, nil)
	d2 := ComputeBracketDepths(db.MathSpan(c2), unifier.BracketClass(), true, nil)
	depthC1, depthC2 := DepthUnknown, DepthUnknown
	for i, tok := range db.MathSpan(c1) {
		if tok == tokAnd {
			depthC1 = d1[i]
		}
	}
	for i, tok := range db.MathSpan(c2) {
		if tok == tokAnd {
			depthC2 = d2[i]
		}
	}
	if depthC1 != 1 || depthC2 != 2 {
		t.Fatalf("expected depths (1,2), got (%d,%d)", depthC1, depthC2)
	}
	if !db.MinCandIdx().Ready || len(db.MinCandIdx().Buckets) == 0 {
		t.Fatal("expected non-empty MinimizeCandIndex")
	}

	// Unbalanced bracket disables bracketMatchOn and collapses all depths to 0.
	db.Clear()
	unifier.ResetDatabaseCache()
	db.SourceBuf = "$c |- ( ) wff $. $v p $. wp $f wff p $. bad_br $a wff ( p $. ax $a |- ( p $.\n"
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	parser.ParseStatements(&minZero)
	unifier.ensureConstAndBracketCaches()
	unifier.ensureBracketClass()
	if unifier.BracketMatchOn() {
		t.Fatal("expected bracket matching OFF")
	}
	db.EnsureMinimizeCandIndex(unifier.BracketClass(), unifier.BracketMatchOn())
	dOff := ComputeBracketDepths(db.MathSpan(db.LookupLabel("ax")), unifier.BracketClass(), false, nil)
	for _, d := range dOff {
		if d != 0 {
			t.Fatalf("expected depth 0 when bracketMatchOn=false, got %d", d)
		}
	}
}

func TestDepthRunsAndSingleVarUnify(t *testing.T) {
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	db := NewDatabase()
	parser := NewParser(db, ioCtx)
	unifier := NewUnifier(db, ioCtx)

	db.SourceBuf = "$c |- ( ) -> /\\ wff $. $v p q r $. " +
		"wp $f wff p $. wq $f wff q $. wr $f wff r $. " +
		"wi $a wff ( p -> q ) $. " +
		"wa $a wff ( p /\\ q ) $. " +
		"pat $a |- ( p /\\ q ) $. " +
		"t_ok $a |- ( ( p -> q ) /\\ r ) $. " +
		"t_bad $a |- ( ( p /\\ q ) -> r ) $.\n"
	minZero := false
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	parser.ParseStatements(&minZero)

	unifier.ensureConstAndBracketCaches()
	unifier.ensureBracketClass()
	db.EnsureMinimizeCandIndex(unifier.BracketClass(), true)

	mci := db.MinCandIdx()
	pat := db.LookupLabel("pat")
	tOk := db.LookupLabel("t_ok")
	tBad := db.LookupLabel("t_bad")
	rm := mci.StmtRunMeta[pat]
	if !rm.Valid {
		t.Fatal("expected valid StmtRunMeta")
	}
	dOk := ComputeBracketDepths(db.MathSpan(tOk), unifier.BracketClass(), true, nil)
	dBad := ComputeBracketDepths(db.MathSpan(tBad), unifier.BracketClass(), true, nil)
	runs := mci.RunPool[rm.RunOff : rm.RunOff+rm.RunLen]
	if !matchConstRunsRaw(db.MathSpan(pat), runs, rm.TrailingVars, rm.TotalVars, rm.TotalConsts, db.MathSpan(tOk), dOk, 1) {
		t.Fatal("expected matching depth to pass")
	}
	if matchConstRunsRaw(db.MathSpan(pat), runs, rm.TrailingVars, rm.TotalVars, rm.TotalConsts, db.MathSpan(tBad), dBad, 1) {
		t.Fatal("expected mismatched depth to fail")
	}
	if !matchConstRunsRaw(db.MathSpan(pat), runs, rm.TrailingVars, rm.TotalVars, rm.TotalConsts, db.MathSpan(tBad), nil, 1) {
		t.Fatal("expected empty targetDepths to ignore depth")
	}

	db.DeclareDummyVars(2)
	d1 := db.DummyVarBase + 1
	ts := db.MathTokenFirst["|-"]
	lp := db.MathTokenFirst["("]
	rp := db.MathTokenFirst[")"]
	imp := db.MathTokenFirst["->"]
	vp := db.MathTokenFirst["p"]
	vq := db.MathTokenFirst["q"]
	vr := db.MathTokenFirst["r"]

	schA := MathString{ts, lp, d1, imp, vr, rp}
	schB := MathString{ts, lp, lp, vp, imp, vq, rp, imp, vr, rp}
	var st UnifyState
	if unifier.UnifyH(schA, schB, &st, false) != 1 {
		t.Fatal("expected singleVarExact match")
	}
	if !st.SingleVarExact || st.StackTop != 0 || st.StackUnkVarStart[0] != 2 || st.StackUnkVarLen[0] != 5 {
		t.Fatalf("unexpected singleVarExact state: exact=%v top=%d start=%v len=%v", st.SingleVarExact, st.StackTop, st.StackUnkVarStart, st.StackUnkVarLen)
	}
	if unifier.UnifyH(schA, schB, &st, true) != 0 {
		t.Fatal("expected reEntry on singleVarExact to return 0")
	}
	if unifier.UnifyH(schA, MathString{ts, lp, vp, imp, vq, rp}, &st, false) != 0 {
		t.Fatal("expected suffix mismatch to fail")
	}
	if unifier.UnifyH(schA, MathString{ts, lp, lp, vp, imp, vr, rp}, &st, false) != 0 {
		t.Fatal("expected unbalanced bracket slice to fail")
	}
}

func TestMinimizeAllCliAndWorkerGuards(t *testing.T) {
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	db := NewDatabase()
	parser := NewParser(db, ioCtx)
	verifier := NewVerifier(db, parser, ioCtx)
	unifier := NewUnifier(db, ioCtx)
	pa := NewProofAssistant(db, parser, verifier, unifier, ioCtx)
	cli := NewCommandLine(db, ioCtx)

	db.SourceBuf = "$c |- wff $. $v p q $. " +
		"wp $f wff p $. wq $f wff q $. " +
		"ax_ok $a |- p $. " +
		"ax_bad $a |- q $. " +
		"t1 $p |- p $= wp ax_ok $. " +
		"t2 $p |- q $= wq ax_bad $. " +
		"t3 $p |- p $= wp t1 $.\n"
	minZero := false
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	parser.ParseStatements(&minZero)
	db.SourceHasBeenRead = true

	cli.PfasMode = false
	cli.ToolsMode = false
	cli.ParseCommandLine("MINIMIZE_ALL * /WITH t* /START t1 /END t3 /ALLOW * /NO_NEW ax_* /FORBID t2 /INCLUDE_MATHBOXES /OVERRIDE /DRY_RUN /BRIEF /VERBOSE /TIME /JOBS 4")
	if !cli.ProcessCommandLine() {
		t.Fatal("ProcessCommandLine failed for MINIMIZE_ALL")
	}
	if !cli.CmdMatches("MINIMIZE_ALL") || cli.FullArg[1] != "*" {
		t.Fatalf("unexpected command parse: %v", cli.FullArg)
	}
	if p := cli.SwitchPos("WITH"); p == 0 || cli.FullArg[p+1] != "t*" {
		t.Fatalf("unexpected /WITH: %v", cli.FullArg)
	}
	if p := cli.SwitchPos("START"); p == 0 || cli.FullArg[p+1] != "t1" {
		t.Fatalf("unexpected /START: %v", cli.FullArg)
	}
	if p := cli.SwitchPos("END"); p == 0 || cli.FullArg[p+1] != "t3" {
		t.Fatalf("unexpected /END: %v", cli.FullArg)
	}
	if p := cli.SwitchPos("JOBS"); p == 0 || cli.FullArg[p+1] != "4" {
		t.Fatalf("unexpected /JOBS: %v", cli.FullArg)
	}
	if cli.SwitchPos("DRY_RUN") == 0 || cli.SwitchPos("BRIEF") == 0 || cli.SwitchPos("OVERRIDE") == 0 || cli.SwitchPos("INCLUDE_MATHBOXES") == 0 {
		t.Fatal("expected boolean switches to be present")
	}

	db.ProveStatement = db.LookupLabel("t1")
	t2 := db.LookupLabel("t2")
	if pa.ActiveProveStmt() != db.ProveStatement {
		t.Fatal("expected ActiveProveStmt to match db.ProveStatement")
	}
	pa.SetProveStmtOverride(t2)
	if pa.ActiveProveStmt() != t2 {
		t.Fatal("expected ActiveProveStmt override")
	}
	pa.SetProveStmtOverride(0)
	if pa.ActiveProveStmt() != db.ProveStatement {
		t.Fatal("expected ActiveProveStmt reset")
	}

	savedDummyVars := db.DummyVars
	pa.SetForbidDummyAlloc(true)
	pa.PipDummyVars = db.DummyVars
	pa.Pip.Proof = ProofString{t2}
	pa.Pip.Source = []MathString{nil}
	pa.Pip.Target = []MathString{nil}
	pa.Pip.User = []MathString{nil}
	if pa.TakeWorkerNeedsFallback() {
		t.Fatal("unexpected fallback before initStep")
	}
	pa.InitStep(0)
	if db.DummyVars != savedDummyVars {
		t.Fatal("forbidDummyAlloc failed to prevent DeclareDummyVars")
	}
	if !pa.TakeWorkerNeedsFallback() {
		t.Fatal("expected workerNeedsFallback to be set")
	}
	if pa.TakeWorkerNeedsFallback() {
		t.Fatal("expected workerNeedsFallback to clear after take")
	}
	pa.SetForbidDummyAlloc(false)
}

func TestUnifyTimeoutClearsStackPos(t *testing.T) {
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	db := NewDatabase()
	parser := NewParser(db, ioCtx)
	unifier := NewUnifier(db, ioCtx)

	db.SourceBuf = "$c |- wff $. $v p q r s $. " +
		"wp $f wff p $. wq $f wff q $. wr $f wff r $. ws $f wff s $. " +
		"ax $a |- p q r s $.\n"
	minZero := false
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	parser.ParseStatements(&minZero)
	db.DeclareDummyVars(2)

	ts := db.MathTokenFirst["|-"]
	vp := db.MathTokenFirst["p"]
	vq := db.MathTokenFirst["q"]
	vr := db.MathTokenFirst["r"]
	vs := db.MathTokenFirst["s"]
	d1 := db.DummyVarBase + 1
	d2 := db.DummyVarBase + 2

	schA := MathString{ts, d1, d2}
	schB := MathString{ts, vp, vq, vr, vs}
	schBShort := MathString{ts, vp, vq}
	var st UnifyState
	unifier.UserMaxUnifTrials = 1
	unifier.UnifTrialCount = 1
	if r := unifier.Unify(schA, schB, &st, false); r != 2 {
		t.Fatalf("expected timeout (2), got %d", r)
	}
	unifier.UserMaxUnifTrials = 100000
	unifier.UnifTrialCount = 0
	if r := unifier.Unify(schA, schBShort, &st, false); r != 1 {
		t.Fatalf("expected match (1) after timeout, got %d", r)
	}
	if st.StackTop != 1 {
		t.Fatalf("expected StackTop 1, got %d", st.StackTop)
	}
}

func TestSquishProofHashCons(t *testing.T) {
	ioCtx := NewConsoleIO()
	ioCtx.OutputToString = true
	db := NewDatabase()
	parser := NewParser(db, ioCtx)
	db.SourceBuf = "$c |- wff ( -> ) $. $v p q $. " +
		"wp $f wff p $. wq $f wff q $. " +
		"wi $a wff ( p -> q ) $. " +
		"ax0 $a |- ( p -> p ) $. " +
		"${ mk.1 $e wff p $. mk.2 $e wff q $. mk $a |- ( p -> q ) $. $}\n"
	minZero := false
	if !parser.ReadRawSource() {
		t.Fatal("ReadRawSource failed")
	}
	parser.ParseKeywords()
	parser.ParseLabels()
	parser.ParseMathDecl()
	parser.ParseStatements(&minZero)

	wp := db.LookupLabel("wp")
	wq := db.LookupLabel("wq")
	wi := db.LookupLabel("wi")
	ax0 := db.LookupLabel("ax0")
	mk := db.LookupLabel("mk")

	cases := []ProofString{
		{wp, wq, wp, wq, wp, wq, wi, wp, wq, wi, mk, wp, wq, wp, wq, wi, wp, wq, wi, mk, mk},
		{ax0, ax0, ProofUnknown, wp, wq, wi, wp, wq, wi},
		{wp, wq, wp, wq, wi, wp, wq, wi, wp, wq, wi, mk, wp, wq, wp, wq, wi, wp, wq, wi, mk},
	}
	for ci, p := range cases {
		fast := SquishProof(db, p, ioCtx)
		slow := squishProofSlow(db, p, ioCtx)
		if !slices.Equal(fast, slow) {
			t.Fatalf("case %d mismatch: fast=%v slow=%v", ci, fast, slow)
		}
		rt := UnsquishProof(db, fast, ioCtx)
		if !slices.Equal(rt, p) {
			t.Fatalf("case %d round-trip mismatch: got=%v want=%v", ci, rt, p)
		}
	}
	// Underflow malformed RPN falls back cleanly.
	if got := SquishProof(db, ProofString{wi}, ioCtx); len(got) != 1 || got[0] != wi {
		t.Fatalf("unexpected underflow result: %v", got)
	}
}
