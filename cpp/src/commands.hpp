#pragma once

#include <cstdio>
#include <functional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "cli.hpp"
#include "database.hpp"
#include "io.hpp"
#include "parser.hpp"
#include "verifier.hpp"

namespace mm {

// HTML color & markup action constants matching src/mmwtex.h
namespace html_const {
constexpr std::string_view kGreenTitleColor = "\"#006633\"";
constexpr std::string_view kMintBackgroundColor = "\"#EEFFFA\"";
constexpr std::string_view kPinkNumberColor = "\"#FA8072\"";
constexpr std::string_view kPurplishBiblioColor = "\"#FAEEFF\"";
constexpr std::string_view kSandboxColor = "\"#FFFFD9\"";

constexpr long kErrorsOnly = 1;
constexpr long kProcessSymbols = 2;
constexpr long kProcessLabels = 4;
constexpr long kAddColoredLabelNumber = 8;
constexpr long kProcessBibRefs = 16;
constexpr long kProcessUnderscores = 32;
constexpr long kConvertToHtml = 64;
constexpr long kMetamathComment = 128;
constexpr long kProcessEverything = kProcessSymbols + kProcessLabels +
                                    kAddColoredLabelNumber + kProcessBibRefs +
                                    kProcessUnderscores + kConvertToHtml +
                                    kMetamathComment;
}  // namespace html_const

// Snapshot of ProofInProgress arrays needed by typeProof().
struct PipView {
  std::span<const StmtId> proof;
  std::span<const MathString> source;
  std::span<const MathString> target;
  std::span<const MathString> user;
};

// Optional callbacks connecting Commands to TexHtmlRenderer and ProofAssistant.
struct CommandHooks {
  // Tex/HTML state accessors & operations
  std::function<bool()> getHtmlFlag;
  std::function<void(bool)> setHtmlFlag;
  std::function<bool()> getAltHtmlFlag;
  std::function<void(bool)> setAltHtmlFlag;
  std::function<bool()> getOldTexFlag;
  std::function<void(bool)> setOldTexFlag;
  std::function<bool()> getTexDefsRead;
  std::function<std::FILE*()> getTexFilePtr;
  std::function<void(std::FILE*)> setTexFilePtr;
  std::function<std::string_view()> getHtmlHome;
  std::function<std::string_view()> getHtmlVarColor;
  std::function<std::string_view()> getHtmlFont;
  std::function<std::string_view()> getHtmlCss;
  std::function<StmtId()> getExtHtmlStmt;
  std::function<std::string_view()> getExtHtmlTitle;

  std::function<void()> eraseTexDefs;
  std::function<char(bool errorsOnly, bool gifCheck)> readTexDefs;
  std::function<std::string(StmtId stmt)> pinkHtml;
  std::function<std::string(std::string_view token, StmtId stmt)> tokenToTex;
  std::function<char(std::string_view comment, bool htmlCenterFlag,
                     long actionBits, bool fileCheck)>
      printTexComment;
  std::function<bool(std::string_view comment)> fastCheckTexComment;
  std::function<void(std::span<const TokenId> math, std::string_view startPrefix,
                     std::string_view contPrefix, StmtId hypStmt, long indentLevel)>
      printTexLongMath;
  std::function<std::string(StmtId stmt)> getTexOrHtmlHypAndAssertion;
  std::function<std::string(std::span<const TokenId> math, StmtId stmt)> getTexLongMath;
  std::function<char(StmtId stmt, std::string& hugeHdr, std::string& bigHdr,
                     std::string& smallHdr, std::string& tinyHdr,
                     std::string& hugeHdrComment, std::string& bigHdrComment,
                     std::string& smallHdrComment, std::string& tinyHdrComment,
                     bool fineResolution, bool fullComment)>
      getSectionHeadings;
  std::function<char(const std::string& bibFileName, std::string_view labelMatch,
                     bool errorsOnly, bool fileCheck)>
      writeBibliography;

  // Mathbox info
  std::function<void()> assignMathboxInfo;
  std::function<void()> resetMathboxInfo;
  std::function<std::string(StmtId stmt)> getMathboxUser;
  std::function<long(StmtId stmt)> getMathboxNum;
  std::function<StmtId()> getMathboxStmt;
  std::function<long()> getMathboxCount;
  std::function<StmtId(long idx)> getMathboxStart;
  std::function<StmtId(long idx)> getMathboxEnd;

  // Proof Assistant hooks (used by HTML syntax breakdowns & typeProof(pipFlag=true))
  std::function<ProofString(std::span<const TokenId> mString, StmtId statemNum,
                            long maxEDepth, long step, bool noDistinct,
                            int overrideFlag, bool mathboxFlag)>
      proveFloating;
  std::function<PipView()> getPipView;
  std::function<void()> onEraseSource;
};

// Arbitrary-precision non-negative decimal integer helpers (used by countSteps).
std::string bigAdd(std::string_view bignum1, std::string_view bignum2);
std::string bigSub(std::string_view bignum1, std::string_view bignum2);

// User commands modernized from src/mmcmds.c and helper handlers from src/metamath.c.
class Commands {
 public:
  Commands(Database& db, Parser& parser, Verifier& verifier,
           CommandLine& cli, ConsoleIO& io)
      : db_(db), parser_(parser), verifier_(verifier), cli_(cli), io_(io) {}

  CommandHooks hooks;

  // Statement & proof display
  void typeStatement(StmtId showStmt, bool briefFlag, bool commentOnlyFlag,
                     bool texFlag, bool htmlFlag);
  std::string htmlDummyVars(StmtId showStmt);
  std::string htmlAllowedSubst(StmtId showStmt);
  void typeProof(StmtId statemNum, bool pipFlag, long startStep, long endStep,
                 long endIndent, bool essentialFlag, bool renumberFlag,
                 bool unknownFlag, bool notUnifiedFlag, bool reverseFlag,
                 bool noIndentFlag, long splitColumn, bool skipRepeatedSteps,
                 bool texFlag, bool htmlFlag);
  void showDetailStep(StmtId statemNum, long detailStep);
  void proofStmtSumm(StmtId statemNum, bool essentialFlag, bool texFlag);

  // Proof tracing & usage
  // Returns 1 if any match printed/found, 0 if none, -1 if aborted on quit.
  char traceProof(StmtId statemNum, bool essentialFlag, bool axiomFlag,
                  std::string_view matchList, std::string_view traceToList,
                  bool testOnlyFlag, bool abortOnQuit);
  void traceProofWork(StmtId statemNum, bool essentialFlag,
                      std::string_view traceToList,
                      std::vector<uint8_t>& statementUsedFlags,
                      std::vector<StmtId>& unprovedList,
                      std::span<const StmtId> rootProofOverride = {});
  // Builds (or propagates if stale) the cached transitive essential-axiom bitset table on Database.
  // Returns false only if database has duplicate labels.
  bool ensureAxiomTraceIndex();
  // Builds outUsesForbid[1..numStatements] where 1 means stmt is $a/$p and transitively uses
  // (essential OR floating steps) any statement matching forbidList (or matches forbidList itself).
  bool buildForbidVector(std::string_view forbidList, std::vector<uint8_t>& outUsesForbid);
  void traceProofTree(StmtId statemNum, bool essentialFlag, long endIndent);
  struct CountStepsCache {
    bool initialized = false;
    bool essentialFlag = false;
    std::vector<uint8_t> computed;
    std::vector<long> proofLen;
    std::vector<long> dist;
    std::vector<StmtId> maxPath;
    std::vector<uint8_t> hasUnknown;
    std::vector<uint32_t> reqHypSub;
    std::vector<double> count;
    std::vector<std::vector<uint32_t>> bigCount;  // base 1e9 limbs, LSB first
    std::vector<std::vector<std::pair<StmtId, uint32_t>>> directP;
    std::vector<uint32_t> seenGen;
    std::vector<uint32_t> subUsage;
    uint32_t gen = 0;
    std::vector<StmtId> visitedSubs;
    std::vector<StmtId> bfsQueue;
  };
  double countSteps(StmtId statemNum, bool essentialFlag);
  double countStepsCached(StmtId statemNum, bool essentialFlag, CountStepsCache& cache);
  // Returns vector sized numStatements+1: [0] = 1 if any use, [stmt] = 1 if stmt uses statemNum.
  std::vector<uint8_t> traceUsage(StmtId statemNum, bool recursiveFlag,
                                  StmtId cutoffStmt);
  // Parse each proof once and record direct statement references.
  void ensureUsageIndex();

  // Source reading/writing/erasing
  void writeSource(char reformatFlag, bool splitFlag, bool noVersioningFlag,
                   bool keepSplitsFlag, std::string_view extractLabelList);
  void writeExtractedSource(std::string_view extractLabelList,
                            const std::string& fullOutputFn,
                            bool noVersioningFlag);
  void fixUndefinedLabels(const std::vector<uint8_t>& extractNeeded,
                          std::string& buf);
  void eraseSource();

  // Verification & markup
  void verifyProofs(std::string_view labelMatch, bool verifyFlag);
  void verifyMarkup(std::string_view labelMatch, bool dateCheck,
                    bool topDateCheck, bool fileCheck, bool underscoreCheck,
                    bool mathboxCheck, bool verboseMode);
  void processMarkup(const std::string& inputFileName,
                     const std::string& outputFileName,
                     bool processCss, long actionBits);
  void showDiscouraged();

  // Step & label helpers
  long getStepNum(std::string_view relStep, std::span<const StmtId> pfInProgress,
                  bool allFlag);
  std::vector<long> getRelStepNums(std::span<const StmtId> pfInProgress);
  StmtId getStatementNum(std::string_view stmtName, StmtId startStmt,
                         StmtId maxStmt, bool aAllowed, bool pAllowed,
                         bool eAllowed, bool fAllowed, bool efOnlyForMaxStmt,
                         bool uniqueFlag);

  // MIDI output
  void outputMidi(long plen, std::span<const long> indentationLevels,
                  std::span<const char> logicalFlags,
                  std::string_view midiParameter,
                  std::string_view statementLabel);

  // Query/display helpers moved from metamath.c
  void showLabels(std::string_view labelMatch, bool includeAll, bool linearFlag);
  void showSource(std::string_view labelMatch);
  void searchStatements(std::string_view labelMatch, std::string_view matchStr,
                        bool includeAll, bool joinFlag, bool commentsFlag);
  void fileSearch(const std::string& fileName, std::string_view searchStr,
                  long fromLine, long toLine, long searchWindow);
  void moreFile(const std::string& fileName);
  void showElapsedTime();

  // Public MIDI state (mirrors g_midiFlag / g_midiParam).
  bool midiFlag = false;
  std::string midiParam;
  // Saved "used by" HTML string between typeStatement() and typeProof().
  std::string printStringForUsedBy;

 private:
  std::vector<uint8_t> traceUsageIndexed(StmtId statemNum, bool recursiveFlag,
                                         StmtId cutoffStmt) const;

  void traceProofTreeRec(StmtId statemNum, bool essentialFlag, long endIndent,
                         long recursDepth, std::vector<StmtId>& stmtFoundList,
                         long& indentShift);

  struct CountStepsState {
    std::vector<double> stmtCount;
    std::vector<std::string> stmtBigCount;
    std::vector<double> stmtNodeCount;
    std::vector<long> stmtDist;
    std::vector<StmtId> stmtMaxPath;
    std::vector<double> stmtAveDist;
    std::vector<long> stmtProofLen;
    std::vector<long> stmtUsage;
    bool unprovedFlag = false;
  };
  double countStepsRec(StmtId statemNum, bool essentialFlag,
                       CountStepsState& st, int depth);

  Database& db_;
  Parser& parser_;
  Verifier& verifier_;
  CommandLine& cli_;
  ConsoleIO& io_;
  TokenId wffTokenCache_ = -1;
};

}  // namespace mm
