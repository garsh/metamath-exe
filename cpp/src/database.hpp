#pragma once

#include <cstddef>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "flat_hash_map.hpp"
#include "io.hpp"
#include "str_util.hpp"

namespace mm {

using TokenId = int32_t;
using StmtId = int32_t;
using MathString = std::vector<TokenId>;
using ProofString = std::vector<StmtId>;

// Precomputed contiguous constant-run skeleton entry (shared with ProofAssistant).
struct ConstRun {
  uint32_t offset = 0;
  uint32_t len = 0;
  uint32_t varsBefore = 0;
  uint16_t depth = 0xFFFF;  // 0xFFFF = unconstrained (!bracketMatchOn or depth overflow)
};

// Token types matching enum mTokenType in src/mmdata.h
constexpr char kTokVar = 0;
constexpr char kTokCon = 1;

// Statement type characters matching src/mmdata.h
constexpr char kStmtLb = '{';       // ${
constexpr char kStmtRb = '}';       // $}
constexpr char kStmtV = 'v';        // $v
constexpr char kStmtC = 'c';        // $c
constexpr char kStmtA = 'a';        // $a
constexpr char kStmtD = 'd';        // $d
constexpr char kStmtE = 'e';        // $e
constexpr char kStmtF = 'f';        // $f
constexpr char kStmtP = 'p';        // $p
constexpr char kStmtEq = '=';       // $=
constexpr char kStmtSc = '.';       // $.
constexpr char kStmtIllegal = '?';  // anything else

// Markup constants matching src/mmdata.h
constexpr std::string_view kProofDiscouragedMarkup = "(Proof modification is discouraged.)";
constexpr std::string_view kUsageDiscouragedMarkup = "(New usage is discouraged.)";
constexpr std::string_view kDefaultContributor = "?who?";

constexpr char kMarkupReset = 0;
constexpr char kMarkupProofDiscouraged = 1;
constexpr char kMarkupUsageDiscouraged = 2;

// Modes for getContrib()
constexpr char kGcReset = 0;
constexpr char kGcContributor = 1;
constexpr char kGcContribDate = 2;
constexpr char kGcReviser = 3;
constexpr char kGcReviseDate = 4;
constexpr char kGcShortener = 5;
constexpr char kGcShortenDate = 6;
constexpr char kGcMostRecentDate = 7;
constexpr char kGcErrorCheckSilent = 8;
constexpr char kGcErrorCheckPrint = 9;
constexpr char kGcResetStmt = 10;

// Section heading decorations (matching src/mmwtex.h)
constexpr std::string_view kHugeDecoration = "####";
constexpr std::string_view kBigDecoration = "#*#*";
constexpr std::string_view kSmallDecoration = "=-=-";
constexpr std::string_view kTinyDecoration = "-.-.";

// Special negative ProofString sentinel for unknown step '?'
constexpr StmtId kProofUnknown = -static_cast<StmtId>('?');

// A slice of a statement's source text: zero-copy into Database::sourceBuf
// unless mutated (e.g., by SAVE PROOF or WRITE SOURCE /REWRAP).
struct SectionSlice {
  std::size_t offset = 0;
  std::size_t length = 0;
  bool changed = false;
  std::string owned;

  std::string_view view(std::string_view sourceBuf) const noexcept {
    if (changed) return owned;
    if (length == 0 || offset > sourceBuf.size()) return {};
    const std::size_t avail = sourceBuf.size() - offset;
    return sourceBuf.substr(offset, length < avail ? length : avail);
  }

  void setOwned(std::string s) {
    owned = std::move(s);
    length = owned.size();
    changed = true;
  }

  void clear() {
    offset = 0;
    length = 0;
    changed = false;
    owned.clear();
    owned.shrink_to_fit();
  }
};

// Hot statement data (1-indexed in Database::statements).
// Designed to fit within a single 64-byte cache line for fast verification & traversal.
struct Statement {
  uint32_t mathOffset = 0;
  uint32_t mathLen = 0;
  uint32_t reqHypOffset = 0;
  uint32_t reqHypLen = 0;
  uint32_t reqVarOffset = 0;
  uint32_t reqVarLen = 0;
  uint32_t reqDisjOffset = 0;
  uint32_t reqDisjLen = 0;
  StmtId beginScopeStmt = 0;
  StmtId endScopeStmt = 0;
  int32_t scope = 0;
  char type = kStmtIllegal;
  bool uniqueLabel = false;
  bool hasVarWithoutHyp = false;
  bool canFastVerify = false;  // All reqVars bound by 2-token $f hyps and !hasVarWithoutHyp
  // For fast verification: maps each reqVar (ordered by reqVarList) -> index in reqHypList?
  // Computed in-place via reqHypList when $f hyps are present.
  uint32_t numReqFHyps = 0;    // Count of $f hyps in reqHypList
};

// Cold statement metadata (1-indexed in Database::stmtMeta).
// Touched only for diagnostics, writing, HTML/markup, and optional-hyp lookups.
struct StatementMeta {
  int64_t lineNum = 0;
  std::string fileName;
  std::string labelName;
  std::size_t statementOffset = 0;
  SectionSlice labelSection;
  SectionSlice mathSection;
  SectionSlice proofSection;
  std::vector<TokenId> optDisjVarsA;
  std::vector<TokenId> optDisjVarsB;
  std::vector<StmtId> optDisjVarsStmt;
  std::vector<StmtId> reqDisjVarsStmt;
  int32_t pinkNumber = 0;
  StmtId headerStartStmt = 0;
};

struct MathToken {
  std::string tokenName;
  char tokenType = kTokCon;
  bool active = false;
  int32_t scope = 0;
  int32_t tmp = 0;
  StmtId statement = 0;
  StmtId endStatement = 0;
};

struct IncludeCall {
  std::string sourceFn;
  std::string includedFn;
  int64_t currentOffset = 0;
  int64_t currentLine = 0;
  bool pushOrPop = false;  // false = included file, true = continuation of parent
  std::string currentIncludeSource;
  int64_t currentIncludeLength = 0;
};

struct TokenSpan {
  std::size_t offset = 0;
  std::size_t length = 0;
  bool isChangedSection = false;
  std::string_view literal;  // used only for synthetic "?" fallback
};

// Working proof buffer (reused across all proofs without manual reallocs).
struct WorkingProof {
  std::size_t numTokens = 0;
  std::size_t numSteps = 0;
  std::size_t rpnStackPtr = 0;
  std::size_t errorCount = 0;
  char errorSeverity = 0;  // 0=OK, 1=unknown('?'), 2=error, 3=severe, 4=not $p

  // Source token spans for diagnostics (relative to proof section or sourceBuf).
  std::vector<TokenSpan> tokenSpans;
  std::vector<TokenSpan> stepSpans;
  std::vector<TokenSpan> labelSpans;  // reused across compressed proofs
  std::vector<bool> localLabelFlag;

  // Proof step array (stmtId > 0, or kProofUnknown, or -(step + 1000) for local label ref).
  ProofString proofString;
  // RPN stack holding step indices.
  std::vector<std::size_t> rpnStack;
  // Active hypothesis + local label lookup table for the current proof.
  FlatHashMap<std::string, StmtId> hypAndLocMap;
  // Local labels declared so far (for duplicate checking).
  std::vector<std::string> localLabels;
  // Compressed proof label map.
  std::vector<StmtId> compressedPfLabelMap;
  // Math string pointers/slices assigned during verifyProof (used by SHOW PROOF/STEP).
  std::vector<MathString> stepMathStrings;
  // Tracks which stepMathStrings entries are aliases to Statement or earlier steps.
  // If mathStringAlias[step] == 0: owned in stepMathStrings[step].
  // If mathStringAlias[step] > 0: points to g_Statement[val].mathString.
  // If mathStringAlias[step] < 0: points to stepMathStrings[-(val + 1)].
  std::vector<StmtId> mathStringAlias;

  void clearForProof() {
    numTokens = 0;
    numSteps = 0;
    rpnStackPtr = 0;
    errorCount = 0;
    errorSeverity = 0;
    tokenSpans.clear();
    stepSpans.clear();
    labelSpans.clear();
    localLabelFlag.clear();
    proofString.clear();
    rpnStack.clear();
    hypAndLocMap.clear();
    localLabels.clear();
    compressedPfLabelMap.clear();
  }

  void cleanMathStrings() {
    stepMathStrings.clear();
    mathStringAlias.clear();
  }

  void releaseAll() {
    clearForProof();
    cleanMathStrings();
    tokenSpans.shrink_to_fit();
    stepSpans.shrink_to_fit();
    labelSpans.shrink_to_fit();
    localLabelFlag.shrink_to_fit();
    proofString.shrink_to_fit();
    rpnStack.shrink_to_fit();
    compressedPfLabelMap.shrink_to_fit();
    stepMathStrings.shrink_to_fit();
    mathStringAlias.shrink_to_fit();
  }
};

// Central RAII container owning all Metamath database state (replaces mmdata.c globals).
class Database {
 public:
  Database() { clear(); }

  void clear();

  // Fast span accessors into contiguous pools.
  std::span<const TokenId> mathSpan(StmtId stmt) const noexcept {
    const Statement& s = statements[static_cast<std::size_t>(stmt)];
    return {mathPool.data() + s.mathOffset, s.mathLen};
  }
  std::span<const StmtId> reqHypSpan(StmtId stmt) const noexcept {
    const Statement& s = statements[static_cast<std::size_t>(stmt)];
    return {reqHypPool.data() + s.reqHypOffset, s.reqHypLen};
  }
  std::span<const TokenId> reqVarSpan(StmtId stmt) const noexcept {
    const Statement& s = statements[static_cast<std::size_t>(stmt)];
    return {reqVarPool.data() + s.reqVarOffset, s.reqVarLen};
  }
  std::span<const TokenId> reqDisjASpan(StmtId stmt) const noexcept {
    const Statement& s = statements[static_cast<std::size_t>(stmt)];
    return {reqDisjAPool.data() + s.reqDisjOffset, s.reqDisjLen};
  }
  std::span<const TokenId> reqDisjBSpan(StmtId stmt) const noexcept {
    const Statement& s = statements[static_cast<std::size_t>(stmt)];
    return {reqDisjBPool.data() + s.reqDisjOffset, s.reqDisjLen};
  }

  // O(1) label lookups (replaces qsort/bsearch).
  StmtId lookupLabel(std::string_view label) const noexcept;     // $a or $p only, else -1
  StmtId lookupAnyLabel(std::string_view label) const noexcept;  // $a/$p/$e/$f, else -1
  bool hasAnyLabel(std::string_view label) const noexcept;

  // Lazy optional hypothesis / variable queries (avoids eager O(N^2) lists per $p).
  bool isStmtActiveAt(StmtId h, StmtId target) const noexcept {
    if (h < 1 || h >= target) return false;
    const Statement& hs = statements[static_cast<std::size_t>(h)];
    if (hs.scope == 0 || hs.beginScopeStmt == 0) return true;
    const StmtId endScope = statements[static_cast<std::size_t>(hs.beginScopeStmt)].endScopeStmt;
    return endScope == 0 || target < endScope;
  }
  bool isReqHyp(StmtId stmt, StmtId hyp) const noexcept {
    const auto req = reqHypSpan(stmt);
    return std::find(req.begin(), req.end(), hyp) != req.end();
  }
  std::vector<StmtId> getOptHypList(StmtId stmt) const;
  std::vector<TokenId> getOptVarList(StmtId stmt) const;
  bool isOptHyp(StmtId stmt, StmtId hyp) const noexcept {
    if (hyp < 1 || hyp >= stmt) return false;
    if (statements[static_cast<std::size_t>(hyp)].type != kStmtF) return false;
    return isStmtActiveAt(hyp, stmt) && !isReqHyp(stmt, hyp);
  }

  // Label matching supporting Metamath's special characters: ~, #, @, =, %, *, ?.
  bool matchesLabel(std::string_view testString, std::string_view pattern,
                    char wildCard = '*', char oneCharWildCard = '?') const;
  bool matchesLabelList(std::string_view testString, std::string_view pattern,
                        char wildCard = '*', char oneCharWildCard = '?') const;

  // Proof & math string conversion/analysis utilities (from mmdata.c).
  std::string cvtMToString(std::span<const TokenId> s) const;
  std::string cvtRToString(std::span<const StmtId> proof, bool explicitTargets,
                           StmtId statemNum, ConsoleIO& io) const;
  std::vector<TokenId> extractVars(std::span<const TokenId> m) const;
  std::vector<TokenId> setUnion(std::span<const TokenId> a, std::span<const TokenId> b) const;
  std::vector<TokenId> setIntersection(std::span<const TokenId> a, std::span<const TokenId> b) const;
  std::vector<TokenId> setMinus(std::span<const TokenId> a, std::span<const TokenId> b) const;
  long getSubproofLen(std::span<const StmtId> proof, long step, ConsoleIO& io) const;
  std::vector<long> getIndentation(std::span<const StmtId> proof, long startingLevel, ConsoleIO& io) const;
  std::vector<char> getEssential(std::span<const StmtId> proof, ConsoleIO& io) const;
  std::vector<StmtId> getTargetHyp(std::span<const StmtId> proof, StmtId statemNum, ConsoleIO& io) const;

  // Statement comment/markup helpers (from mmdata.c).
  long getSourceIndentation(StmtId statemNum) const;
  std::string getDescription(StmtId statemNum) const;
  std::string getDescriptionAndLabel(StmtId statemNum) const;
  bool getMarkupFlag(StmtId statemNum, char mode);
  void ensureMarkupCache();
  void ensureContribCache();
  // Thread-safe fast path for verifyMarkup (disjoint [stmtNum] slot only; does not touch contribNorm_).
  // Returns true if statement has no contrib warnings; sets outDefaultContrib/outDefaultReviser/outMostRecent.
  bool checkContribFast(StmtId stmtNum, std::string_view descr, bool dateCheck,
                        std::string& outMostRecent, bool& outDefaultContrib,
                        bool& outDefaultReviser);
  void resetMarkupCache();
  std::string getContrib(StmtId stmtNum, char mode, ConsoleIO& io);
  void getProofDate(StmtId stmtNum, std::string& date1, std::string& date2) const;

// Compact pointer-free precomputed matching metadata per statement.
struct StmtMatchInfo {
  uint64_t constMask = 0;
  TokenId firstCon = -1;   // -1 if not a constant
  TokenId secondCon = -1;  // -1 if not both firstCon and token[1] constants
  TokenId lastCon = -1;    // -1 if not a constant
  uint16_t minLen = 0;
  bool lacksDummyMap = false;
  bool hasEHyps = false;
};

  // Assertion index & compact StmtMatchInfo cache for Proof Assistant lookups.
  void invalidateAssertionIndex();
  void ensureAssertionIndex();
  bool assertIndexReady() const noexcept { return assertIndexReady_; }
  const std::vector<std::vector<StmtId>>& assertByFirstCon() const noexcept { return assertByFirstCon_; }
  const std::vector<StmtId>& assertByVarFirst() const noexcept { return assertByVarFirst_; }
  const std::vector<std::vector<StmtId>>& syntaxByFirstCon() const noexcept { return syntaxByFirstCon_; }
  const std::vector<StmtId>& syntaxByVarFirst() const noexcept { return syntaxByVarFirst_; }
  const std::vector<StmtMatchInfo>& stmtMatchInfo() const noexcept { return stmtMatchInfo_; }
  long maxAssertionReqVars() const noexcept { return maxAssertionReqVars_; }
  bool isFloatTypecode(TokenId tok) const noexcept {
    return tok >= 0 && static_cast<std::size_t>(tok) < tokenIsFloatTypecode.size() &&
           tokenIsFloatTypecode[static_cast<std::size_t>(tok)] != 0;
  }
  uint64_t mathConstMask(std::span<const TokenId> m) const noexcept;

  // show-usage reference cache. Drop it when a stored proof changes.
  void invalidateUsageIndex() {
    usageDirect_.clear();
    usageIndexReady_ = false;
  }
  bool hasUsageIndex() const noexcept { return usageIndexReady_; }
  const std::vector<std::vector<StmtId>>& usageDirect() const noexcept { return usageDirect_; }
  void adoptUsageIndex(std::vector<std::vector<StmtId>> users) {
    usageDirect_ = std::move(users);
    usageIndexReady_ = true;
  }

  // Precomputed transitive essential-axiom bitsets per assertion ($a/$p).
  struct AxiomTraceIndex {
    bool ready = false;
    bool needsPropagate = false;
    StmtId numA = 0;
    std::size_t axWords = 0;
    std::vector<StmtId> aStmtIds;           // [bit] -> $a StmtId
    std::vector<int32_t> stmtToAxBit;       // [stmt] -> bit index or -1
    std::vector<int32_t> stmtToAssertIdx;   // [stmt] -> dense idx [0..numAssert) or -1
    std::vector<uint64_t> essAxBits;        // [assertIdx * axWords + w]
    std::vector<std::vector<StmtId>> essRefs; // [assertIdx] -> dedup essential $a/$p refs (for propagate)

    // Cached restricted-axiom projection for (allowList, noNewList).
    bool maskValid = false;
    std::string maskAllow;
    std::string maskNoNew;
    bool maskAllZero = false;
    std::vector<uint64_t> restrictedMask;   // [axWords]
    std::vector<std::size_t> nzWords;       // word indices where restrictedMask[w] != 0
    bool useProj2 = false;                  // true when popcount(restrictedMask) <= 128
    std::vector<uint16_t> projBits;         // bit indices (<= 128)
    std::vector<uint64_t> proj2;            // [assertIdx * 2 + 0..1]

    void clear() {
      ready = false;
      needsPropagate = false;
      numA = 0;
      axWords = 0;
      aStmtIds.clear();
      stmtToAxBit.clear();
      stmtToAssertIdx.clear();
      essAxBits.clear();
      essRefs.clear();
      invalidateMask();
    }
    void invalidateMask() {
      maskValid = false;
      maskAllow.clear();
      maskNoNew.clear();
      maskAllZero = false;
      restrictedMask.clear();
      nzWords.clear();
      useProj2 = false;
      projBits.clear();
      proj2.clear();
    }
  };

  AxiomTraceIndex& axiomTraceIndex() noexcept { return axiomTrace_; }
  const AxiomTraceIndex& axiomTraceIndex() const noexcept { return axiomTrace_; }
  void invalidateAxiomTraceIndex() { axiomTrace_.clear(); }
  // Prepares/caches restricted-axiom bitmask and optional 2-word projection.
  void prepareAxiomMask(std::string_view allowList, std::string_view noNewList);
  // Computes restricted-axiom bits for a raw proof (essential steps only) into outWords.
  // When axiomTrace_.useProj2 is true, writes into outP0, outP1.
  void computeProofAxiomBits(std::span<const StmtId> rawProof,
                             std::vector<uint64_t>& outWords,
                             uint64_t& outP0, uint64_t& outP1,
                             ConsoleIO& io) const;
  // Returns true iff assertion cand uses NO restricted axioms absent from target.
  bool candidateAxiomsOk(StmtId cand, std::span<const uint64_t> targetWords,
                         uint64_t targetP0, uint64_t targetP1) const noexcept;
  // When axiomTrace_.useProj2 is true, writes missing restricted axiom bits
  // (cand & ~target) into outM0, outM1 and returns true; otherwise returns false.
  bool candidateMissingAxiomProj2(StmtId cand, uint64_t targetP0, uint64_t targetP1,
                                  uint64_t& outM0, uint64_t& outM1) const noexcept;
  // Incrementally updates essAxBits (and essRefs / proj2) for a modified $p proof.
  // Returns true iff any restricted axiom bit (or any bit when !maskValid) went 1 -> 0.
  bool updateAxiomTraceForStmt(StmtId stmt, std::span<const StmtId> rawProof, ConsoleIO& io,
                               uint64_t* outShrunkP0 = nullptr,
                               uint64_t* outShrunkP1 = nullptr);
  static inline void hashStmtBloom(StmtId s, uint64_t bloom[4]) noexcept {
    const uint64_t h = static_cast<uint64_t>(static_cast<uint32_t>(s)) * 0x9e3779b97f4a7c15ULL;
    bloom[(h >> 62) & 3U] |= uint64_t{1} << ((h >> 56) & 63U);
  }
  // Propagates any pending incremental changes forward in topological order.
  // If outRestrictedShrunk is non-null, marks statements whose restricted axiom bits shrunk
  // (and sets their bit in outShrunkBloom when non-null).
  void propagateAxiomTrace(StmtId startStmt = 1,
                           std::vector<uint8_t>* outRestrictedShrunk = nullptr,
                           uint64_t* outShrunkP0 = nullptr,
                           uint64_t* outShrunkP1 = nullptr,
                           uint64_t* outShrunkBloom = nullptr);

  // Bracket-depth helper constants and utilities (mirroring Unifier bracket opcodes 1..10).
  static constexpr uint16_t kDepthUnknown = 0xFFFF;
  static inline uint64_t packConDepthKey(TokenId tok, uint16_t depth) noexcept {
    return (static_cast<uint64_t>(static_cast<uint32_t>(tok)) << 16) |
           static_cast<uint64_t>(depth);
  }
  static inline uint64_t hashConDepthBit(TokenId tok, uint16_t depth) noexcept {
    const uint64_t h = (static_cast<uint64_t>(static_cast<uint32_t>(tok)) * 2654435761ULL) ^
                       (static_cast<uint64_t>(depth) * 40503ULL);
    return uint64_t{1} << (h & 63U);
  }
  static void computeBracketDepths(std::span<const TokenId> ms,
                                   const std::vector<uint8_t>& bracketClass,
                                   bool bracketMatchOn,
                                   std::vector<uint16_t>& outDepths);

  // Disjoint rarest-(con, depth) bucket index for wildcard MINIMIZE_WITH / MINIMIZE_ALL.
  struct CandEntry {
    uint64_t conclMask = 0;
    uint64_t depthConclMask = 0;
    uint64_t eHypMask = 0;
    StmtId stmt = 0;
    TokenId rareCon2 = -1;
    TokenId rareECon = -1;
    uint32_t conclConsOff = 0;
    uint32_t eHypConsOff = 0;
    uint16_t conclConsLen = 0;
    uint16_t eHypConsLen = 0;
    uint16_t minReplLen = 0;
    uint8_t keyFromEHyp = 0;
  };
  struct StmtRunMeta {
    uint32_t runOff = 0;
    uint32_t runLen = 0;
    uint32_t trailingVars = 0;
    uint32_t totalVars = 0;
    uint32_t totalConsts = 0;
    uint8_t valid = 0;
  };
  struct MinimizeCandIndex {
    bool ready = false;
    bool bracketMatchOn = false;
    FlatHashMap<uint64_t, uint32_t> keyToBucket;
    std::vector<std::vector<CandEntry>> buckets;
    std::vector<CandEntry> fallback;
    std::vector<TokenId> consPool;
    // Per-assertion precomputed depth-aware ConstRunSkeleton.
    std::vector<ConstRun> runPool;
    std::vector<StmtRunMeta> stmtRunMeta;
    std::vector<uint64_t> stmtDepthMask;
    void clear() {
      ready = false;
      bracketMatchOn = false;
      keyToBucket.clear();
      buckets.clear();
      fallback.clear();
      consPool.clear();
      runPool.clear();
      stmtRunMeta.clear();
      stmtDepthMask.clear();
    }
  };
  void ensureMinimizeCandIndex(const std::vector<uint8_t>& bracketClass, bool bracketMatchOn);
  const MinimizeCandIndex& minimizeCandIndex() const noexcept { return minCandIdx_; }

  // Core helper to append a slice into Database pools.
  void setMathString(StmtId stmt, std::span<const TokenId> tokens);
  void setReqHypList(StmtId stmt, std::span<const StmtId> hyps);
  void setReqVarList(StmtId stmt, std::span<const TokenId> vars);
  void setReqDisjVars(StmtId stmt, std::span<const TokenId> disjA,
                      std::span<const TokenId> disjB,
                      std::span<const StmtId> disjStmt);

  // Proof Assistant dummy variable management helper (shared with parser/unifier).
  TokenId highestMathToken() const noexcept { return dummyVarBase + dummyVars; }
  void declareDummyVars(TokenId numNewVars);

  // Database state.
  std::string sourceBuf;
  std::vector<Statement> statements;      // 1-indexed; [0] = "(N/A)", [numStatements+1] = EOF dummy
  std::vector<StatementMeta> stmtMeta;    // parallel 1-indexed cold metadata
  StmtId numStatements = 0;

  // Contiguous flat pools backing Statement spans.
  std::vector<TokenId> mathPool;
  std::vector<StmtId> reqHypPool;
  std::vector<TokenId> reqVarPool;
  std::vector<TokenId> reqDisjAPool;
  std::vector<TokenId> reqDisjBPool;

  // Math tokens (0-indexed).
  std::vector<MathToken> mathTokens;
  std::vector<uint8_t> tokenIsVar;  // Dense 1-byte L1-resident cache (1 = kTokVar, 0 = kTokCon)
  std::vector<uint8_t> tokenIsFloatTypecode;  // 1 if token appears as leading typecode of any $f
  TokenId numMathTokens = 0;   // Declared symbols ($c and $v); "$|$" boundary sits at [numMathTokens]
  TokenId dummyVarBase = 0;    // Index of "$|$" directly below PA dummy variables
  TokenId dummyVars = 0;       // Count of PA dummy variables declared

  // Fast transparent lookup maps.
  // When !hasDuplicateLabels (all valid DBs), lookupLabel checks allLabelMap + type.
  // dupAssertionLabelMap is populated only if duplicate labels exist.
  bool hasDuplicateLabels = false;
  FlatHashMap<std::string, StmtId> dupAssertionLabelMap;
  FlatHashMap<std::string, StmtId> allLabelMap;
  // Compact global declaration lists powering lazy getOptHypList / getOptVarList.
  struct VarDeclEntry {
    TokenId tokenNum = 0;
    StmtId declStmt = 0;
    StmtId beginScopeStmt = 0;
  };
  std::vector<StmtId> allFStmts;
  std::vector<VarDeclEntry> allVDecls;
  // Maps tokenName -> list of TokenIds (usually 1 element, multiple if shadowed across scopes).
  // Single-token fast path: store first TokenId in mathTokenFirst, overflow in mathTokenMulti.
  FlatHashMap<std::string, TokenId> mathTokenFirst;
  std::unordered_map<TokenId, std::vector<TokenId>> mathTokenMulti;
  std::size_t maxSymbolLen = 0;
  std::vector<uint8_t> symbolLenExists;

  // Include tracking.
  std::vector<IncludeCall> includeCalls;

  // Proof parsing working buffer.
  WorkingProof wrkProof;

  // Session/database settings mirrored here for label matching & discouragement checks.
  StmtId proveStatement = 0;
  std::string contributorName;
  std::string proofDiscouragedMarkup;
  std::string usageDiscouragedMarkup;
  bool globalDiscouragement = true;
  int32_t currentScope = 0;
  bool sourceHasBeenRead = false;
  bool sourceChanged = false;
  bool hasEmptySubst = false;  // updated when "$a wff $." sets minSubstLen = 0

 private:
  // Markup cache
  bool markupCacheInit_ = false;
  std::vector<uint8_t> commentSearched_;
  std::vector<uint8_t> proofDiscouraged_;
  std::vector<uint8_t> usageDiscouraged_;

  // Contrib cache
  bool contribCacheInit_ = false;
  std::vector<std::string> contribList_;
  std::vector<std::string> contribDateList_;
  std::vector<std::string> reviserList_;
  std::vector<std::string> reviseDateList_;
  std::vector<std::string> shortenerList_;
  std::vector<std::string> shortenDateList_;
  std::vector<std::string> mostRecentDateList_;
  std::vector<uint8_t> contribErrList_;
  // Last normalized contribution description, so a second getContrib on the
  // same statement does not rebuild it.
  StmtId contribNormStmt_ = 0;
  std::string contribNorm_;

  // usageDirect_[stmt] lists later $p statements whose proof directly
  // references stmt, in ascending order. Built once per read database.
  std::vector<std::vector<StmtId>> usageDirect_;
  bool usageIndexReady_ = false;

  // Leading-constant assertion/syntax index and StmtMatchInfo table.
  bool assertIndexReady_ = false;
  std::vector<std::vector<StmtId>> assertByFirstCon_;
  std::vector<StmtId> assertByVarFirst_;
  std::vector<std::vector<StmtId>> syntaxByFirstCon_;
  std::vector<StmtId> syntaxByVarFirst_;
  std::vector<StmtMatchInfo> stmtMatchInfo_;
  long maxAssertionReqVars_ = 0;

  // Transitive essential-axiom bitset index (built lazily by Commands::ensureAxiomTraceIndex).
  AxiomTraceIndex axiomTrace_;

  // Disjoint rarest-(con, depth) candidate index for wildcard minimization.
  MinimizeCandIndex minCandIdx_;
};

// Free helper functions from mmdata.c (matching/knapsack).
long knapsack01(long items, const long* size, const long* worth, long maxSize,
                std::vector<char>& itemIncluded);
long knapsack01Into(long items, const long* size, const long* worth, long maxSize,
                    std::vector<char>& itemIncluded,
                    std::vector<long>& dpBuf, std::vector<uint8_t>& keepBuf);

// Check whether a sequence contains element starting at 0-based index (returns 1-based pos or 0).
template <typename T>
inline long elementIn(long start, std::span<const T> g, T element) noexcept {
  if (start < 1) start = 1;
  for (std::size_t i = static_cast<std::size_t>(start - 1); i < g.size(); ++i) {
    if (g[i] == element) return static_cast<long>(i) + 1;
  }
  return 0;
}

}  // namespace mm
