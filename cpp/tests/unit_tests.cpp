#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <vector>

#include "cli.hpp"
#include "commands.hpp"
#include "compress.hpp"
#include "database.hpp"
#include "fatal.hpp"
#include "io.hpp"
#include "parser.hpp"
#include "proof_asst.hpp"
#include "str_util.hpp"
#include "unifier.hpp"
#include "verifier.hpp"

using namespace mm;

namespace {

int g_failures = 0;

#define CHECK(expr)                                                           \
  do {                                                                        \
    if (!(expr)) {                                                            \
      std::printf("\n%s:%d: %s: assertion %s failed\n", __FILE__, __LINE__,   \
                  __func__, #expr);                                           \
      return false;                                                           \
    }                                                                         \
  } while (0)

void runTest(bool (*fn)(), const char* name) {
  std::printf("running %s... ", name);
  if (fn()) {
    std::printf("ok\n");
  } else {
    std::printf("FAILED\n");
    ++g_failures;
  }
}

bool test_fatal_unsignedToString() {
  CHECK(std::strcmp(FatalError::unsignedToStringForTest(0), "0") == 0);
  CHECK(std::strcmp(FatalError::unsignedToStringForTest(123), "123") == 0);
  CHECK(std::strtoul(FatalError::unsignedToStringForTest(~0u), nullptr, 10) == ~0u);
  return true;
}

bool test_fatal_init() {
  FatalError::corruptBufferForTest();
  FatalError::init();
  CHECK(FatalError::verifyInitForTest());
  return true;
}

bool test_fatal_overflow_and_push() {
  FatalError::init();
  CHECK(FatalError::isEmpty());
  CHECK(!FatalError::isOverflow());
  CHECK(FatalError::push("%s", ""));
  CHECK(FatalError::isEmpty());
  CHECK(FatalError::push(nullptr));
  CHECK(FatalError::push("abc"));
  CHECK(std::strcmp(FatalError::bufferText(), "abc") == 0);
  CHECK(!FatalError::isEmpty());
  CHECK(FatalError::lastChar() == 'c');
  CHECK(FatalError::push("x%sy%uz%%", "--", 123u));
  CHECK(std::strcmp(FatalError::bufferText(), "abcx--y123z%") == 0);

  FatalError::limitFreeBufferForTest(2);
  CHECK(!FatalError::push("abc"));
  CHECK(std::strcmp(FatalError::bufferText(), "$ab$") == 0);
  CHECK(FatalError::isOverflow());
  CHECK(!FatalError::push(nullptr));
  return true;
}

bool test_fatal_finish_and_ellipsis() {
  FatalError::init();
  FatalError::finishMessage();
  CHECK(std::strcmp(FatalError::bufferText(), "") == 0);

  CHECK(FatalError::push("aaa"));
  FatalError::finishMessage();
  CHECK(std::strcmp(FatalError::bufferText(), "aaa\n") == 0);
  FatalError::finishMessage();
  CHECK(std::strcmp(FatalError::bufferText(), "aaa\n") == 0);

  FatalError::init();
  while (!FatalError::isOverflow()) {
    FatalError::push("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
  }
  CHECK(std::strcmp(FatalError::bufferText() + kFatalMaxMsgSize - 3,
                    "aaa" MM_FATAL_ELLIPSIS) == 0);
  return true;
}

bool test_fatal_composeAt() {
  FatalError::composeAt("test.c", 1000, "%s failed!", "program");
  FatalError::finishMessage();
  CHECK(std::strcmp(FatalError::bufferText(), "At test.c:1000\nprogram failed!\n") == 0);

  FatalError::composeAt("x.c", 0, "test %u failed!", 5u);
  FatalError::finishMessage();
  CHECK(std::strcmp(FatalError::bufferText(), "In file x.c:\ntest 5 failed!\n") == 0);

  FatalError::composeAt(nullptr, 123, "%s", "need help!\n");
  FatalError::finishMessage();
  CHECK(std::strcmp(FatalError::bufferText(), "In line 123:\nneed help!\n") == 0);

  FatalError::composeAt(nullptr, 0, "plain");
  FatalError::finishMessage();
  CHECK(std::strcmp(FatalError::bufferText(), "plain\n") == 0);
  return true;
}

bool test_str_util_basic() {
  CHECK(left("abcdef", 3) == "abc");
  CHECK(right("abcdef", 3) == "cdef");
  CHECK(mid("abcdef", 2, 3) == "bcd");
  CHECK(seg("abcdef", 2, 4) == "bcd");
  CHECK(instr(1, "ababa", "ba") == 2);
  CHECK(rinstr("ababa", "ba") == 4);
  CHECK(edit("  a   b\tc  ", EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks | EditFlags::kReduceBlanks) == "a b c");
  CHECK(edit("a b c", EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks | EditFlags::kReduceBlanks) == "a b c");
  CHECK(edit("ABC", EditFlags::kUpperCase) == "ABC");
  CHECK(edit("AbC", EditFlags::kUpperCase) == "ABC");
  CHECK(edit(std::string("ab\0CD", 5), EditFlags::kUpperCase) == "AB");
  CHECK(edit("abc[x]", EditFlags::kUpperCase | EditFlags::kBracketsToParens) == "ABC(X)");
  CHECK(edit("\t\t\t\t", EditFlags::kUntab) == std::string(32, ' '));
  // Parity-cleared tab ('\211' & 0x7f == '\t') must untab cleanly without overflow.
  std::string parityTabs(100, '\211');
  CHECK(edit(parityTabs, EditFlags::kClearParity | EditFlags::kUntab).size() == 800);
  // Multi-line untab resets column after '\n'.
  CHECK(edit("ab\tc\n\td", EditFlags::kUntab) == "ab      c\n        d");
  // Tabbing short lines leaves them clean.
  CHECK(edit("a       b", EditFlags::kTab) == "a\tb");
  CHECK(formatNum(7.0) == "7");
  CHECK(formatNum(5.02) == "5.02");
  CHECK(val("6.77") > 6.769 && val("6.77") < 6.771);
  CHECK(entry(2, "a,b,c") == "b");
  CHECK(numEntries("a,b,c") == 3);
  CHECK(numEntries("") == 0);
  CHECK(lookupEntry("b", "a,b,c") == 2);
  CHECK(entryPosition(2, "a,b,c") == 3);
  return true;
}

bool test_str_util_wildcard_and_dates() {
  CHECK(wildcardMatch("ax-mp", "ax-*"));
  CHECK(wildcardMatch("ax-mp", "ax-??"));
  CHECK(!wildcardMatch("ax-mp", "ax-?"));
  CHECK(wildcardMatch("abc", "*b*"));
  CHECK(!wildcardMatch("ac", "*b*"));
  CHECK(wildcardMatch("foo", "*"));
  CHECK(wildcardMatch("", "*"));

  long d = 0, m = 0, y = 0;
  CHECK(!parseDate("7-Aug-2021", d, m, y));
  CHECK(d == 7 && m == 8 && y == 2021);
  CHECK(buildDate(d, m, y) == "7-Aug-2021");
  CHECK(compareDates("", "1-Jan-2000") == -1);
  CHECK(compareDates("1-Jan-2000", "2-Jan-2000") == -1);
  CHECK(compareDates("1-Feb-2000", "1-Jan-2000") == 1);
  CHECK(compareDates("5-May-2020", "5-May-2020") == 0);
  return true;
}

bool test_compress_roundtrip() {
  Database db;
  ConsoleIO io;
  Parser parser(db, io);
  db.sourceBuf =
      "$c |- ( -> ) wff $. $v p q $. "
      "wp $f wff p $. wq $f wff q $. "
      "wi $a wff ( p -> q ) $. "
      "th $p wff ( ( p -> q ) -> ( p -> q ) ) $= wp wq wi wp wq wi wi $. \n";
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  bool minSubstZero = false;
  parser.parseStatements(minSubstZero);
  const StmtId th = db.lookupLabel("th");
  CHECK(th > 0);
  CHECK(parser.parseProof(th) == 0);
  const ProofString orig = db.wrkProof.proofString;
  const ProofString squished = squishProof(db, orig, io);
  CHECK(!squished.empty());
  const ProofString unsquished = unsquishProof(db, squished, io);
  CHECK(unsquished == orig);
  const std::string comp = compressProof(db, squished, th, false, io);
  CHECK(!comp.empty() && comp[0] == '(');
  return true;
}

bool test_unifier_basic() {
  Database db;
  ConsoleIO io;
  Parser parser(db, io);
  db.sourceBuf =
      "$c |- ( -> ) wff $. $v p q $. "
      "wp $f wff p $. wq $f wff q $. "
      "wi $a wff ( p -> q ) $. "
      "id $p wff ( p -> p ) $= wp wp wi $. \n";
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  bool minSubstZero = false;
  parser.parseStatements(minSubstZero);
  Unifier unifier(db, io);
  unifier.minSubstLen = 1;
  db.declareDummyVars(2);
  const TokenId wff = db.mathTokenFirst["wff"];
  const TokenId lp = db.mathTokenFirst["("];
  const TokenId arrow = db.mathTokenFirst["->"];
  const TokenId rp = db.mathTokenFirst[")"];
  const TokenId q = db.mathTokenFirst["q"];
  const TokenId d1 = db.numMathTokens + 1;
  const TokenId d2 = db.numMathTokens + 2;
  const MathString schemeA = {wff, lp, d1, arrow, d2, rp};
  const MathString schemeB = {wff, lp, q, arrow, q, rp};
  UnifyState st;
  const char rc = unifier.uniqueUnif(schemeA, schemeB, st);
  CHECK(rc == 1);
  CHECK(st.unifiedScheme == schemeB);
  return true;
}

bool test_assert_index_and_memo() {
  Database db;
  ConsoleIO io;
  Parser parser(db, io);
  Verifier verifier(db, parser, io);
  Unifier unifier(db, io);
  ProofAssistant pa(db, parser, verifier, unifier, io);

  db.sourceBuf =
      "$c |- ( -> ) wff $. $v p q $. "
      "wp $f wff p $. wq $f wff q $. "
      "wi $a wff ( p -> q ) $. "
      "ax-1 $a |- ( p -> ( q -> p ) ) $. "
      "th $p |- ( p -> ( p -> p ) ) $= wp wp ax-1 $. \n";
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  bool minSubstZero = false;
  parser.parseStatements(minSubstZero);

  db.ensureAssertionIndex();
  const TokenId wff = db.mathTokenFirst["wff"];
  const TokenId vd = db.mathTokenFirst["|-"];
  const StmtId wi = db.lookupLabel("wi");
  const StmtId ax1 = db.lookupLabel("ax-1");
  const StmtId th = db.lookupLabel("th");
  CHECK(db.syntaxByFirstCon()[static_cast<std::size_t>(wff)] == std::vector<StmtId>({wi}));
  CHECK(db.assertByFirstCon()[static_cast<std::size_t>(vd)] == std::vector<StmtId>({ax1, th}));

  const MathString target = {wff, db.mathTokenFirst["("], db.mathTokenFirst["p"],
                             db.mathTokenFirst["->"], db.mathTokenFirst["p"],
                             db.mathTokenFirst[")"]};
  pa.setProveFloatMemo(true, th);
  const ProofString pf1 = pa.proveFloating(target, th, 0, 0, false, 2, true);
  CHECK(!pf1.empty() && pf1.back() == wi);
  ProofString pf2 = pa.proveFloating(target, th, 0, 0, false, 2, true);
  CHECK(pf1 == pf2);
  pf2[0] = -1;
  const ProofString pf3 = pa.proveFloating(target, th, 0, 0, false, 2, true);
  CHECK(pf1 == pf3);
  return true;
}

bool test_parallel_minimize_worker_parity() {
  Database db;
  ConsoleIO io;
  io.outputToString = true;
  Parser parser(db, io);
  Verifier verifier(db, parser, io);
  Unifier unifier(db, io);
  ProofAssistant pa(db, parser, verifier, unifier, io);

  db.sourceBuf =
      "$c |- ( -> ) wff $. $v p q $. "
      "wp $f wff p $. wq $f wff q $. "
      "wi $a wff ( p -> q ) $. "
      "ax-1 $a |- ( p -> ( q -> p ) ) $. "
      "lem $p wff ( p -> p ) $= wp wp wi $. "
      "th0 $p |- ( p -> ( p -> p ) ) $= wp wp ax-1 $. "
      "th1 $p |- ( p -> ( p -> p ) ) $= wp wp ax-1 $. "
      "th2 $p |- ( p -> ( ( p -> p ) -> p ) ) $= wp wp wp wi ax-1 $. \n";
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  bool minSubstZero = false;
  parser.parseStatements(minSubstZero);

  db.ensureAssertionIndex();
  const long needDummies = db.maxAssertionReqVars() + pa.pipDummyVars;
  if (needDummies > db.dummyVars) {
    pa.declareDummyVars(static_cast<TokenId>(needDummies - db.dummyVars));
  }
  unifier.ensureConstAndBracketCaches();
  unifier.ensureBracketClass();

  const StmtId goal = db.lookupLabel("th2");
  db.proveStatement = goal;
  CHECK(parser.parseProof(goal) == 0);
  pa.initProofStruct(db.wrkProof.proofString, goal);
  pa.ensurePipIndex();

  const std::vector<StmtId> cands = {
      db.lookupLabel("ax-1"), db.lookupLabel("lem"),
      db.lookupLabel("th0"), db.lookupLabel("th1")};
  std::vector<std::unique_ptr<MinimizeWorker>> workers;
  workers.reserve(cands.size());
  for (std::size_t i = 0; i < cands.size(); ++i) {
    workers.push_back(pa.makeMinimizeWorker());
  }
  std::vector<bool> results(cands.size(), false);
  std::vector<std::thread> threads;
  for (std::size_t i = 0; i < cands.size(); ++i) {
    threads.emplace_back([&, i]() {
      results[i] = workers[i]->screenCandidate(cands[i], goal);
    });
  }
  for (std::thread& th : threads) th.join();

  for (std::size_t i = 0; i < cands.size(); ++i) {
    const bool want = pa.minimizeProof(cands[i], goal, false);
    CHECK(results[i] == want);
    if (want) break;
  }
  return true;
}

bool test_parallel_verify_proofs_parity() {
  ConsoleIO io;
  io.outputToString = true;
  Database db;
  Parser parser(db, io);
  Verifier ver(db, parser, io);
  CommandLine cli(db, io);
  Commands cmds(db, parser, ver, cli, io);

  std::string src =
      "$c |- wff $. $v p $. wp $f wff p $. ax $a |- p $.\n";
  for (int i = 1; i <= 70; ++i) {
    if (i == 35) {
      src += "inc" + std::to_string(i) + " $p |- p $= ( ) ? $.\n";
    } else if (i == 50) {
      src += "bad" + std::to_string(i) + " $p |- p $= ( ) A $.\n";
    } else {
      src += "th" + std::to_string(i) + " $p |- p $= ( ax ) AB $.\n";
    }
  }
  db.sourceBuf = src;
  bool minZero = false;
  if (!parser.readRawSource()) return false;
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minZero);
  io.printString.clear();
  cmds.verifyProofs("*", true);
  if (io.printString.find("inc35") == std::string::npos) return false;
  if (io.printString.find("does not match") == std::string::npos) return false;
  return true;
}

bool test_const_run_subsequence_filter() {
  ConsoleIO io;
  io.outputToString = true;
  Database db;
  Parser parser(db, io);
  Verifier ver(db, parser, io);
  Unifier unifier(db, io);
  ProofAssistant pa(db, parser, ver, unifier, io);

  db.sourceBuf =
      "$c |- ( -> <-> ) wff $. $v p q r $. "
      "wp $f wff p $. wq $f wff q $. wr $f wff r $. "
      "wi $a wff ( p -> q ) $. wb $a wff ( p <-> q ) $. "
      "pat1 $a |- ( p -> ( q <-> r ) ) $. "
      "tgt1 $a |- ( ( p <-> q ) -> r ) $. "
      "pat2 $a |- ( ( p -> q ) -> r ) $. "
      "tgt2 $a |- ( p -> ( q -> r ) ) $. "
      "pat3 $a |- p -> q $. "
      "tgt3 $a |- -> q $. "
      "dum1 $p |- ( p -> ( q <-> r ) ) $= ? $. \n";
  bool minSubstZero = false;
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minSubstZero);
  db.ensureAssertionIndex();

  // 1. Constant-order mismatch with identical constant set & counts.
  ConstRunSkeleton skel;
  const auto p1 = db.mathSpan(db.lookupLabel("pat1"));
  const auto t1 = db.mathSpan(db.lookupLabel("tgt1"));
  buildConstRuns(db, p1, skel);
  CHECK(matchConstRuns(p1, skel, p1, 1));
  CHECK(!matchConstRuns(p1, skel, t1, 1));

  // 2. Adjacent constant-run mismatch.
  const auto p2 = db.mathSpan(db.lookupLabel("pat2"));
  const auto t2 = db.mathSpan(db.lookupLabel("tgt2"));
  buildConstRuns(db, p2, skel);
  CHECK(matchConstRuns(p2, skel, p2, 1));
  CHECK(!matchConstRuns(p2, skel, t2, 1));

  // 3. minSubstLen == 0 vs minSubstLen == 1 gap behavior.
  const auto p3 = db.mathSpan(db.lookupLabel("pat3"));
  const auto t3 = db.mathSpan(db.lookupLabel("tgt3"));
  buildConstRuns(db, p3, skel);
  CHECK(matchConstRuns(p3, skel, t3, 0));
  CHECK(!matchConstRuns(p3, skel, t3, 1));

  // 4. Dummy-variable target bypass via checkStmtMatch / minimizeProof.
  pa.pipDummyVars = 3;
  pa.declareDummyVars(6);
  unifier.ensureConstAndBracketCaches();
  unifier.ensureBracketClass();
  const StmtId goal = db.lookupLabel("dum1");
  db.proveStatement = goal;
  const StmtId pat1Id = db.lookupLabel("pat1");
  const StmtId wpId = db.allLabelMap.find("wp")->second;
  const StmtId wqId = db.allLabelMap.find("wq")->second;
  const StmtId wrId = db.allLabelMap.find("wr")->second;
  ProofString pf = {wpId, wqId, wrId, pat1Id};
  pa.initProofStruct(pf, goal);
  const TokenId d1 = db.dummyVarBase + 1;
  const TokenId d2 = db.dummyVarBase + 2;
  const TokenId d3 = db.dummyVarBase + 3;
  const TokenId ts = db.mathTokenFirst.find("|-")->second;
  const TokenId lp = db.mathTokenFirst.find("(")->second;
  const TokenId rp = db.mathTokenFirst.find(")")->second;
  const TokenId imp = db.mathTokenFirst.find("->")->second;
  const TokenId bic = db.mathTokenFirst.find("<->")->second;
  pa.pip.target[3] = {ts, lp, d1, imp, lp, d2, bic, d3, rp, rp};
  pa.invalidatePipIndex();
  pa.ensurePipIndex();
  CHECK(pa.pipIdxSnapshot()->stepHasDummy[3] == 1);
  CHECK(pa.checkStmtMatch(pat1Id, 3) != 0);
  // Also confirm a non-dummy target of the wrong order is rejected by matchConstRuns
  // while the dummy target bypasses the non-dummy filter path without error.
  CHECK(!pa.minimizeProof(pat1Id, goal, false));
  return true;
}

bool test_fast_init_proof_struct_parity() {
  ConsoleIO io;
  io.outputToString = true;
  Database db;
  Parser parser(db, io);
  Verifier ver(db, parser, io);
  Unifier unifier(db, io);
  ProofAssistant paSlow(db, parser, ver, unifier, io);
  ProofAssistant paFast(db, parser, ver, unifier, io);

  db.sourceBuf =
      "$c |- ( ) -> wff $. $v p q r $. "
      "wp $f wff p $. wq $f wff q $. wr $f wff r $. "
      "wi $a wff ( p -> q ) $. "
      "ax1 $a |- ( p -> ( q -> p ) ) $. "
      "ax2 $a |- ( ( p -> ( q -> r ) ) -> ( ( p -> q ) -> ( p -> r ) ) ) $. "
      "${ mp.1 $e |- p $. mp.2 $e |- ( p -> q ) $. mp $a |- q $. $} "
      "thm $p |- ( p -> p ) $= "
      "wp wp wp wi wi "
      "wp wp wi "
      "wp wp ax1 "
      "wp wp wp wi wp wi wi "
      "wp wp wp wi wi wp wp wi wi "
      "wp wp wp wi ax1 "
      "wp wp wp wi wp ax2 mp "
      "mp $.\n";
  bool minSubstZero = false;
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minSubstZero);

  const StmtId thm = db.lookupLabel("thm");
  CHECK(thm > 0);
  const char pr = parser.parseProof(thm);
  if (pr != 0) std::printf("  parseProof=%d io=%s\n", static_cast<int>(pr), io.printString.c_str());
  CHECK(pr == 0);
  ProofString pf = db.wrkProof.proofString;

  paSlow.initProofStruct(pf, thm);
  CHECK(paFast.initProofStructFast(pf, thm));
  CHECK(paSlow.pip.proof == paFast.pip.proof);
  CHECK(paSlow.pip.source == paFast.pip.source);
  CHECK(paSlow.pip.target == paFast.pip.target);
  CHECK(paSlow.pip.user == paFast.pip.user);
  CHECK(paFast.pipDummyVars == 0);

  // Incomplete proof must fall back cleanly and return false.
  paFast.pip.clear();
  ProofString incPf = {kProofUnknown};
  CHECK(!paFast.initProofStructFast(incPf, thm));
  CHECK(paFast.pip.proof.size() == 1 && paFast.pip.proof[0] == kProofUnknown);
  return true;
}

bool test_axiom_trace_and_disjoint_check() {
  ConsoleIO io;
  io.outputToString = true;
  Database db;
  Parser parser(db, io);
  Verifier ver(db, parser, io);
  CommandLine cli(db, io);
  Commands cmds(db, parser, ver, cli, io);

  db.sourceBuf =
      "$c |- wff $. $v p q $. "
      "wp $f wff p $. wq $f wff q $. "
      "syn_bad $a wff p $. "
      "ax1 $a |- p $. "
      "ax2 $a |- p $. "
      "${ $d p q $. axdv $a |- p q $. $} "
      "p_uses_ax1 $p |- p $= wp ax1 $. "
      "p_uses_ax2 $p |- p $= wp ax2 $. "
      "p_uses_synbad $p |- p $= wp syn_bad ax1 $. "
      "p_trans $p |- p $= wp p_uses_synbad $. "
      "${ $d p q $. p_dv_ok $p |- p q $= wp wq axdv $. $} "
      "p_dv_bad $p |- p p $= wp wp axdv $.\n";
  bool minSubstZero = false;
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minSubstZero);

  CHECK(cmds.ensureAxiomTraceIndex());
  db.prepareAxiomMask("*", "ax*");

  const StmtId p1 = db.lookupLabel("p_uses_ax1");
  const StmtId p2 = db.lookupLabel("p_uses_ax2");
  const StmtId ps = db.lookupLabel("p_uses_synbad");
  const StmtId pt = db.lookupLabel("p_trans");
  const StmtId pDvOk = db.lookupLabel("p_dv_ok");
  const StmtId pDvBad = db.lookupLabel("p_dv_bad");

  // p1 uses ax1 (not ax2), so p2 must be rejected against p1's axioms.
  CHECK(parser.parseProof(p1) == 0);
  ProofString p1Pf = db.wrkProof.proofString;
  std::vector<uint64_t> tw;
  uint64_t tp0 = 0, tp1 = 0;
  db.computeProofAxiomBits(p1Pf, tw, tp0, tp1, io);
  CHECK(db.candidateAxiomsOk(p1, tw, tp0, tp1));
  CHECK(!db.candidateAxiomsOk(p2, tw, tp0, tp1));
  // syn_bad is non-essential in p_uses_synbad, and allowList="*" allows syn_bad anyway.
  CHECK(db.candidateAxiomsOk(ps, tw, tp0, tp1));

  // /FORBID must catch syn_bad used only in floating step (and transitively in p_trans).
  std::vector<uint8_t> usesForbid;
  CHECK(cmds.buildForbidVector("syn_bad", usesForbid));
  CHECK(usesForbid[static_cast<std::size_t>(ps)] == 1);
  CHECK(usesForbid[static_cast<std::size_t>(pt)] == 1);
  CHECK(usesForbid[static_cast<std::size_t>(p1)] == 0);

  // Check incremental update shrinking p2's proof from ax2 -> ax1.
  CHECK(db.updateAxiomTraceForStmt(p2, p1Pf, io));
  db.propagateAxiomTrace(p2);
  CHECK(db.candidateAxiomsOk(p2, tw, tp0, tp1));

  // Disjoint variable check: valid vs violating proof.
  CHECK(parser.parseProof(pDvOk) == 0);
  CHECK(ver.checkDisjointVars(pDvOk, db.wrkProof.proofString) == Verifier::DisjointCheck::Ok);
  CHECK(parser.parseProof(pDvBad) == 0);
  CHECK(ver.checkDisjointVars(pDvBad, db.wrkProof.proofString) == Verifier::DisjointCheck::Fail);
  return true;
}

bool test_minimize_cand_index_depth_and_fallback() {
  ConsoleIO io;
  io.outputToString = true;
  Database db;
  Parser parser(db, io);
  Unifier unifier(db, io);

  // 1. Bracket-matching ON: same constant "/\" at depth 1 vs depth 2 must hash to distinct buckets.
  db.sourceBuf =
      "$c |- ( ) -> /\\ wff $. $v p q r $. "
      "wp $f wff p $. wq $f wff q $. wr $f wff r $. "
      "wi $a wff ( p -> q ) $. "
      "wa $a wff ( p /\\ q ) $. "
      "c1 $a |- ( p /\\ q ) $. "
      "c2 $a |- ( ( p /\\ q ) -> r ) $. "
      "${ eh.1 $e |- ( p /\\ q ) $. c3 $a |- r $. $}\n";
  bool minSubstZero = false;
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minSubstZero);

  unifier.ensureConstAndBracketCaches();
  unifier.ensureBracketClass();
  CHECK(unifier.bracketMatchOn());
  db.ensureMinimizeCandIndex(unifier.bracketClassRef(), unifier.bracketMatchOn());

  const TokenId tokAnd = db.mathTokenFirst["/\\"];
  std::vector<uint16_t> d1, d2;
  const StmtId c1 = db.lookupLabel("c1");
  const StmtId c2 = db.lookupLabel("c2");
  Database::computeBracketDepths(db.mathSpan(c1), unifier.bracketClassRef(), true, d1);
  Database::computeBracketDepths(db.mathSpan(c2), unifier.bracketClassRef(), true, d2);
  uint16_t depthC1 = Database::kDepthUnknown, depthC2 = Database::kDepthUnknown;
  for (std::size_t i = 0; i < db.mathSpan(c1).size(); ++i) {
    if (db.mathSpan(c1)[i] == tokAnd) depthC1 = d1[i];
  }
  for (std::size_t i = 0; i < db.mathSpan(c2).size(); ++i) {
    if (db.mathSpan(c2)[i] == tokAnd) depthC2 = d2[i];
  }
  CHECK(depthC1 == 1);
  CHECK(depthC2 == 2);
  CHECK(Database::packConDepthKey(tokAnd, depthC1) != Database::packConDepthKey(tokAnd, depthC2));
  CHECK(db.minimizeCandIndex().ready);
  CHECK(!db.minimizeCandIndex().buckets.empty());

  // 2. Bracket-matching OFF (unbalanced bracket in $a): depths collapse to 0.
  db.clear();
  unifier.resetDatabaseCache();
  db.sourceBuf =
      "$c |- ( ) wff $. $v p $. "
      "wp $f wff p $. "
      "bad_br $a wff ( p $. "
      "ax $a |- ( p $.\n";
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minSubstZero);
  unifier.ensureConstAndBracketCaches();
  unifier.ensureBracketClass();
  CHECK(!unifier.bracketMatchOn());
  db.ensureMinimizeCandIndex(unifier.bracketClassRef(), unifier.bracketMatchOn());
  std::vector<uint16_t> dOff;
  Database::computeBracketDepths(db.mathSpan(db.lookupLabel("ax")),
                                 unifier.bracketClassRef(), false, dOff);
  for (uint16_t d : dOff) CHECK(d == 0);
  return true;
}

bool test_depth_runs_and_single_var_unify() {
  ConsoleIO io;
  io.outputToString = true;
  Database db;
  Parser parser(db, io);
  Unifier unifier(db, io);

  db.sourceBuf =
      "$c |- ( ) -> /\\ wff $. $v p q r $. "
      "wp $f wff p $. wq $f wff q $. wr $f wff r $. "
      "wi $a wff ( p -> q ) $. "
      "wa $a wff ( p /\\ q ) $. "
      "pat $a |- ( p /\\ q ) $. "
      "t_ok $a |- ( ( p -> q ) /\\ r ) $. "
      "t_bad $a |- ( ( p /\\ q ) -> r ) $.\n";
  bool minSubstZero = false;
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minSubstZero);

  unifier.ensureConstAndBracketCaches();
  unifier.ensureBracketClass();
  db.ensureMinimizeCandIndex(unifier.bracketClassRef(), true);

  const auto& mci = db.minimizeCandIndex();
  const StmtId pat = db.lookupLabel("pat");
  const StmtId tOk = db.lookupLabel("t_ok");
  const StmtId tBad = db.lookupLabel("t_bad");
  const auto& rm = mci.stmtRunMeta[static_cast<std::size_t>(pat)];
  CHECK(rm.valid == 1);

  std::vector<uint16_t> dOk, dBad;
  Database::computeBracketDepths(db.mathSpan(tOk), unifier.bracketClassRef(), true, dOk);
  Database::computeBracketDepths(db.mathSpan(tBad), unifier.bracketClassRef(), true, dBad);
  CHECK(matchConstRunsRaw(db.mathSpan(pat), mci.runPool.data() + rm.runOff, rm.runLen,
                          rm.trailingVars, rm.totalVars, rm.totalConsts,
                          db.mathSpan(tOk), dOk, 1));
  CHECK(!matchConstRunsRaw(db.mathSpan(pat), mci.runPool.data() + rm.runOff, rm.runLen,
                           rm.trailingVars, rm.totalVars, rm.totalConsts,
                           db.mathSpan(tBad), dBad, 1));
  // Empty targetDepths ignores depth (!bracketMatchOn).
  CHECK(matchConstRunsRaw(db.mathSpan(pat), mci.runPool.data() + rm.runOff, rm.runLen,
                          rm.trailingVars, rm.totalVars, rm.totalConsts,
                          db.mathSpan(tBad), {}, 1));

  // Single-var exact unifyH fast path: |- ( $1 -> r ) vs |- ( ( p -> q ) -> r )
  db.declareDummyVars(2);
  const TokenId d1 = db.dummyVarBase + 1;
  const TokenId ts = db.mathTokenFirst["|-"];
  const TokenId lp = db.mathTokenFirst["("];
  const TokenId rp = db.mathTokenFirst[")"];
  const TokenId imp = db.mathTokenFirst["->"];
  const TokenId vp = db.mathTokenFirst["p"];
  const TokenId vq = db.mathTokenFirst["q"];
  const TokenId vr = db.mathTokenFirst["r"];

  MathString schA = {ts, lp, d1, imp, vr, rp};
  MathString schB = {ts, lp, lp, vp, imp, vq, rp, imp, vr, rp};
  UnifyState st;
  CHECK(unifier.unifyH(schA, schB, st, false) == 1);
  CHECK(st.singleVarExact);
  CHECK(st.stackTop == 0 && st.stackUnkVarStart[0] == 2 && st.stackUnkVarLen[0] == 5);
  CHECK(unifier.unifyH(schA, schB, st, true) == 0);

  // Suffix mismatch must reject.
  MathString schBadSuf = {ts, lp, vp, imp, vq, rp};
  CHECK(unifier.unifyH(schA, schBadSuf, st, false) == 0);
  // Unbalanced bracket inside variable slice must reject.
  MathString schBadBr = {ts, lp, lp, vp, imp, vr, rp};
  CHECK(unifier.unifyH(schA, schBadBr, st, false) == 0);
  return true;
}

bool test_minimize_all_cli_and_worker_guards() {
  ConsoleIO io;
  io.outputToString = true;
  Database db;
  Parser parser(db, io);
  Verifier ver(db, parser, io);
  Unifier unifier(db, io);
  ProofAssistant pa(db, parser, ver, unifier, io);
  CommandLine cli(db, io);

  db.sourceBuf =
      "$c |- wff $. $v p q $. "
      "wp $f wff p $. wq $f wff q $. "
      "ax_ok $a |- p $. "
      "ax_bad $a |- q $. "
      "t1 $p |- p $= wp ax_ok $. "
      "t2 $p |- q $= wq ax_bad $. "
      "t3 $p |- p $= wp t1 $.\n";
  bool minSubstZero = false;
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minSubstZero);
  db.sourceHasBeenRead = true;

  // CLI parsing of MINIMIZE_ALL and its switches.
  cli.pfasMode = false;
  cli.toolsMode = false;
  cli.parseCommandLine("MINIMIZE_ALL * /WITH t* /START t1 /END t3 /ALLOW * /NO_NEW ax_* /FORBID t2 /INCLUDE_MATHBOXES /OVERRIDE /DRY_RUN /BRIEF /VERBOSE /TIME /JOBS 4");
  CHECK(cli.processCommandLine());
  CHECK(cli.cmdMatches("MINIMIZE_ALL"));
  CHECK(cli.fullArg[1] == "*");
  CHECK(cli.switchPos("WITH") != 0 && cli.fullArg[static_cast<std::size_t>(cli.switchPos("WITH") + 1)] == "t*");
  CHECK(cli.switchPos("START") != 0 && cli.fullArg[static_cast<std::size_t>(cli.switchPos("START") + 1)] == "t1");
  CHECK(cli.switchPos("END") != 0 && cli.fullArg[static_cast<std::size_t>(cli.switchPos("END") + 1)] == "t3");
  CHECK(cli.switchPos("JOBS") != 0 && cli.fullArg[static_cast<std::size_t>(cli.switchPos("JOBS") + 1)] == "4");
  CHECK(cli.switchPos("DRY_RUN") != 0);
  CHECK(cli.switchPos("BRIEF") != 0);
  CHECK(cli.switchPos("OVERRIDE") != 0);
  CHECK(cli.switchPos("INCLUDE_MATHBOXES") != 0);

  // proveStmtOverride_ overrides db_.proveStatement cleanly.
  db.proveStatement = db.lookupLabel("t1");
  const StmtId t2 = db.lookupLabel("t2");
  CHECK(pa.activeProveStmt() == db.proveStatement);
  pa.setProveStmtOverride(t2);
  CHECK(pa.activeProveStmt() == t2);
  pa.setProveStmtOverride(0);
  CHECK(pa.activeProveStmt() == db.proveStatement);

  // forbidDummyAlloc_ prevents mutating db_.mathTokens / db_.dummyVars via initStep.
  const TokenId savedDummyVars = db.dummyVars;
  pa.setForbidDummyAlloc(true);
  pa.pipDummyVars = db.dummyVars;
  pa.pip.proof = {t2};
  pa.pip.source.resize(1);
  pa.pip.target.resize(1);
  pa.pip.user.resize(1);
  CHECK(!pa.takeWorkerNeedsFallback());
  pa.initStep(0);
  CHECK(db.dummyVars == savedDummyVars);
  CHECK(pa.takeWorkerNeedsFallback());
  CHECK(!pa.takeWorkerNeedsFallback());
  pa.setForbidDummyAlloc(false);
  return true;
}

bool test_unify_timeout_clears_stackpos() {
  ConsoleIO io;
  io.outputToString = true;
  Database db;
  Parser parser(db, io);
  Unifier unifier(db, io);

  db.sourceBuf =
      "$c |- wff $. $v p q r s $. "
      "wp $f wff p $. wq $f wff q $. wr $f wff r $. ws $f wff s $. "
      "ax $a |- p q r s $.\n";
  bool minSubstZero = false;
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minSubstZero);
  db.declareDummyVars(2);

  const TokenId ts = db.mathTokenFirst["|-"];
  const TokenId vp = db.mathTokenFirst["p"];
  const TokenId vq = db.mathTokenFirst["q"];
  const TokenId vr = db.mathTokenFirst["r"];
  const TokenId vs = db.mathTokenFirst["s"];
  const TokenId d1 = db.dummyVarBase + 1;
  const TokenId d2 = db.dummyVarBase + 2;

  MathString schA = {ts, d1, d2};
  MathString schB = {ts, vp, vq, vr, vs};
  MathString schBShort = {ts, vp, vq};
  UnifyState st;
  // Force timeout mid-search while d1/d2 are on the unification stack.
  unifier.userMaxUnifTrials = 1;
  unifier.unifTrialCount = 1;
  CHECK(unifier.unify(schA, schB, st, false) == 2);
  // Subsequent unify reusing d1/d2 must succeed cleanly (no stale stackPos_ / BUG 1904).
  unifier.userMaxUnifTrials = 100000;
  unifier.unifTrialCount = 0;
  CHECK(unifier.unify(schA, schBShort, st, false) == 1);
  CHECK(st.stackTop == 1);
  return true;
}

bool test_squish_proof_hash_cons() {
  ConsoleIO io;
  io.outputToString = true;
  Database db;
  Parser parser(db, io);
  db.sourceBuf =
      "$c |- wff ( -> ) $. $v p q $. "
      "wp $f wff p $. wq $f wff q $. "
      "wi $a wff ( p -> q ) $. "
      "ax0 $a |- ( p -> p ) $. "
      "${ mk.1 $e wff p $. mk.2 $e wff q $. mk $a |- ( p -> q ) $. $}\n";
  bool minZero = false;
  CHECK(parser.readRawSource());
  parser.parseKeywords();
  parser.parseLabels();
  parser.parseMathDecl();
  parser.parseStatements(minZero);

  const StmtId wp = db.lookupLabel("wp");
  const StmtId wq = db.lookupLabel("wq");
  const StmtId wi = db.lookupLabel("wi");
  const StmtId ax0 = db.lookupLabel("ax0");
  const StmtId mk = db.lookupLabel("mk");

  // Nested repeated subproofs (mk takes 4 req hyps: wp, wq, mk.1, mk.2):
  // wi takes 2 req hyps (wp, wq), so (wp wq wi) is a 3-step subproof.
  // First inner copy is at [4,5,6], repeated at [7,8,9] -> -1006.
  // Outer m1 ends at outPos=8; repeated in outer mk -> -1008.
  ProofString p = {wp, wq, wp, wq, wp, wq, wi, wp, wq, wi, mk, wp, wq, wp, wq, wi, wp, wq, wi, mk, mk};
  ProofString sq = squishProof(db, p, io);
  ProofString expected = {wp, wq, wp, wq, wp, wq, wi, -1006, mk, -1008, mk};
  CHECK(sq == expected);
  CHECK(unsquishProof(db, sq, io) == p);

  // 0-hyp assertions must never be squished; unknown steps stay intact.
  ProofString p2 = {ax0, ax0, kProofUnknown, wp, wq, wi, wp, wq, wi};
  ProofString sq2 = squishProof(db, p2, io);
  ProofString expected2 = {ax0, ax0, kProofUnknown, wp, wq, wi, -1005};
  CHECK(sq2 == expected2);
  CHECK(unsquishProof(db, sq2, io) == p2);

  // Malformed RPN (underflow) falls back cleanly to slow path without crashing.
  ProofString bad = {wi};
  ProofString sqBad = squishProof(db, bad, io);
  CHECK(sqBad.size() == 1 && sqBad[0] == wi);
  return true;
}

}  // namespace

int main() {
  runTest(test_fatal_unsignedToString, "fatal::unsignedToString");
  runTest(test_fatal_init, "fatal::init");
  runTest(test_fatal_overflow_and_push, "fatal::overflow_and_push");
  runTest(test_fatal_finish_and_ellipsis, "fatal::finish_and_ellipsis");
  runTest(test_fatal_composeAt, "fatal::composeAt");
  runTest(test_str_util_basic, "str_util::basic");
  runTest(test_str_util_wildcard_and_dates, "str_util::wildcard_and_dates");
  runTest(test_compress_roundtrip, "compress::roundtrip");
  runTest(test_unifier_basic, "unifier::basic");
  runTest(test_assert_index_and_memo, "pa::assert_index_and_memo");
  runTest(test_parallel_minimize_worker_parity, "pa::parallel_minimize_worker_parity");
  runTest(test_parallel_verify_proofs_parity, "verify::parallel_verify_proofs_parity");
  runTest(test_const_run_subsequence_filter, "pa::const_run_subsequence_filter");
  runTest(test_fast_init_proof_struct_parity, "pa::fast_init_proof_struct_parity");
  runTest(test_axiom_trace_and_disjoint_check, "pa::axiom_trace_and_disjoint_check");
  runTest(test_minimize_cand_index_depth_and_fallback, "pa::minimize_cand_index_depth_and_fallback");
  runTest(test_depth_runs_and_single_var_unify, "pa::depth_runs_and_single_var_unify");
  runTest(test_minimize_all_cli_and_worker_guards, "pa::minimize_all_cli_and_worker_guards");
  runTest(test_unify_timeout_clears_stackpos, "unifier::timeout_clears_stackpos");
  runTest(test_squish_proof_hash_cons, "compress::squish_proof_hash_cons");

  if (g_failures > 0) {
    std::printf("\n%d test(s) failed.\n", g_failures);
    return EXIT_FAILURE;
  }
  std::printf("\nAll C++ unit tests passed.\n");
  return EXIT_SUCCESS;
}
