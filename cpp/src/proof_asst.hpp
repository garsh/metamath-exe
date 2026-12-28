#pragma once

#include <cstdint>
#include <deque>
#include <functional>
#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "database.hpp"
#include "flat_hash_map.hpp"
#include "io.hpp"
#include "parser.hpp"
#include "unifier.hpp"
#include "verifier.hpp"

namespace mm {

// Structure holding a proof in progress for the Proof Assistant (from src/mmpfas.h).
struct ProofInProgress {
  ProofString proof;
  std::vector<MathString> target;
  std::vector<MathString> source;
  std::vector<MathString> user;

  void clear() {
    proof.clear();
    target.clear();
    source.clear();
    user.clear();
  }
};

// Entry stored on the Proof Assistant undo/redo stack.
struct UndoEntry {
  ProofInProgress pip;
  std::string info;
  TokenId pipDummyVars = 0;
};

// Actions for ProofAssistant::processUndoStack() (matching PUS_* in src/mmpfas.h).
enum class UndoAction {
  Init,
  Push,
  Undo,
  Redo,
  NewSize,
  GetSize,
  GetStatus,
};

// Immutable per-proof snapshot index shared read-only across minimize workers.
struct PipIndex {
  bool bracketMatchOn = false;
  FlatHashMap<uint64_t, std::vector<long>> targetSteps;
  std::vector<uint8_t> stepHasDummy;
  std::vector<long> stepSublen;
  std::vector<int32_t> stepUniqueId;
  std::vector<int32_t> uniqueRepStep;
  std::vector<TokenId> uniqueFirstCon;
  std::vector<TokenId> uniqueSecondCon;
  std::vector<TokenId> uniqueLastCon;
  std::vector<uint64_t> uniqueConstMask;
  std::vector<uint64_t> uniqueDepthMask;
  std::vector<uint16_t> uniqueTokDepthPool;
  std::vector<uint32_t> uniqueTokDepthOff;
  std::vector<std::vector<long>> stepsByFirstCon;
  std::vector<long> stepsByVarFirst;
  // Inverted constant index over non-dummy steps (ascending step order).
  std::vector<std::vector<int32_t>> stepsByCon;
  std::vector<int32_t> maxSublenByCon;
  std::vector<int32_t> dummySteps;
  std::vector<long> prevSameTarget;
  // Touched bucket tracking for O(touched) reuse across rebuilds.
  std::vector<TokenId> usedFirstCons;
  std::vector<TokenId> usedCons;
};

struct MinimizeWorker;

struct ConstRunSkeleton {
  std::vector<ConstRun> runs;
  uint32_t trailingVars = 0;
  uint32_t totalVars = 0;
  uint32_t totalConsts = 0;
};

void buildConstRuns(const Database& db, std::span<const TokenId> pat, ConstRunSkeleton& out);
bool matchConstRuns(std::span<const TokenId> pat, const ConstRunSkeleton& skel,
                    std::span<const TokenId> target, long minSubstLen) noexcept;
bool matchConstRunsRaw(std::span<const TokenId> pat, const ConstRun* runs, std::size_t numRuns,
                       uint32_t trailingVars, uint32_t totalVars, uint32_t totalConsts,
                       std::span<const TokenId> target, std::span<const uint16_t> targetDepths,
                       long minSubstLen) noexcept;

// Metamath Proof Assistant (modernized from src/mmpfas.h and src/mmpfas.c).
class ProofAssistant {
 public:
  ProofAssistant(Database& db, Parser& parser, Verifier& verifier,
                 Unifier& unifier, ConsoleIO& io);

  // Interactively select statement assignments that match step (0-based).
  // maxEssential == -1 means no limit on essential hypotheses.
  void interactiveMatch(long step, long maxEssential);

  // Assign a statement to an unknown proof step.
  void assignStatement(StmtId statemNum, long step);

  // Find proof of formula using replaceStatement() across all earlier assertions.
  // Returns empty ProofString if no proof is found.
  ProofString proveByReplacement(StmtId prfStmt,
                                 long prfStep,
                                 bool noDistinct,
                                 bool dummyVarFlag,
                                 bool searchMethod,
                                 long improveDepth,
                                 int overrideFlag,
                                 bool mathboxFlag);

  // Try to replace prfStep (or find a proof for it) using replStatemNum.
  // Returns empty ProofString if replacement is not possible.
  ProofString replaceStatement(StmtId replStatemNum,
                               long prfStep,
                               StmtId provStmtNum,
                               bool subProofFlag,
                               bool noDistinct,
                               bool searchMethod,
                               long improveDepth,
                               int overrideFlag,
                               bool mathboxFlag);

  // Returns a string of 'Y'/'N' per step identifying independent known subproof steps.
  std::string getIndepKnownSteps(StmtId proofStmt, long refStep) const;

  // Returns a string of 'K'/'U' per step identifying complete vs incomplete subproofs.
  std::string getKnownSubProofs() const;

  // Replace an unknown step with subProof, retaining .target and .user at the end of subProof.
  void addSubProof(std::span<const StmtId> subProof, long step);

  // Eliminate all occurrences of sourceStmtNum in rawTargetProof by expanding its proof.
  ProofString expandProof(std::span<const StmtId> rawTargetProof, StmtId sourceStmtNum);

  // Replace the subproof ending at step with an unknown step, retaining .target and .user.
  void deleteSubProof(long step);

  // Check whether statemNum matches pip.target[step] (and pip.user[step] if set).
  // Returns: 0 = no match, 1 = match, 2 = unification timeout.
  char checkStmtMatch(StmtId statemNum, long step);

  // Check whether a user-specified math string matches pip.target[step] (and pip.source[step]).
  // Returns: 0 = no match, 1 = match, 2 = unification timeout.
  char checkMStringMatch(std::span<const TokenId> mString, long step);

  // Find proof of formula or simple theorem (no new vars in $e's).
  // overrideFlag: 0 = respect usage locks, 1 = override with warning, 2 = override silently.
  ProofString proveFloating(std::span<const TokenId> mString,
                            StmtId statemNum,
                            long maxEDepth,
                            long step,
                            bool noDistinct,
                            int overrideFlag,
                            bool mathboxFlag);

  // Quick pre-filter checking whether trialStmt can possibly unify with mString.
  // Returns 0 if impossible, 1 if potentially unifiable.
  char quickMatchFilter(StmtId trialStmt,
                        std::span<const TokenId> mString,
                        bool dummyVarFlag) const;

  // Pre-computed first replacement returned by MinimizeWorker::screenCandidate.
  struct MinimizeHit {
    bool valid = false;
    long step = -1;
    long sublen = 0;
    ProofString newSub;
    void clear() { valid = false; step = -1; sublen = 0; newSub.clear(); }
  };

  struct MinimizeEdit {
    long step = -1;
    long lo = 0;
    ProofString newSub;
  };

  // Shorten proof by replacing subproofs using repStatemNum.
  // Returns true when the in-progress proof was modified.
  bool minimizeProof(StmtId repStatemNum, StmtId prvStatemNum, bool allowGrowthFlag,
                     MinimizeHit* firstHit = nullptr);
  bool minimizeProofWithBatch(StmtId repStatemNum, StmtId prvStatemNum,
                              std::vector<MinimizeEdit>& initialBatch);
  bool findMinimizeStep(StmtId repStatemNum, StmtId prvStatemNum, bool allowGrowthFlag,
                        long& outStep, long& outSublen, ProofString& outNewSub);
  bool findMinimizeBatch(StmtId repStatemNum, StmtId prvStatemNum,
                         std::vector<MinimizeEdit>& outEdits);

  // Proof-in-progress index and syntax-only ProveFloating memoization controls.
  void invalidatePipIndex();
  void ensurePipIndex();
  void releaseLargeScratch();
  std::shared_ptr<const PipIndex> pipIdxSnapshot() const noexcept {
    return pipIndexValid_ ? pipIdx_ : nullptr;
  }
  void restorePipIndexSnapshot(std::shared_ptr<const PipIndex> snap) noexcept {
    pipIdx_ = std::move(snap);
    pipIndexValid_ = (pipIdx_ != nullptr);
  }
  void setProveFloatMemo(bool enabled, StmtId stmt);
  void setForbidDummyAlloc(bool v) noexcept { forbidDummyAlloc_ = v; }
  void setProveStmtOverride(StmtId s) noexcept { proveStmtOverride_ = s; }
  StmtId activeProveStmt() const noexcept {
    return proveStmtOverride_ != 0 ? proveStmtOverride_ : db_.proveStatement;
  }
  bool takeWorkerNeedsFallback() noexcept {
    const bool r = workerNeedsFallback_;
    workerNeedsFallback_ = false;
    return r;
  }

  // Read-only speculative check (used by MinimizeWorker threads).
  bool screenCandidate(StmtId repStatemNum, StmtId prvStatemNum, MinimizeHit* outHit = nullptr);
  std::unique_ptr<MinimizeWorker> makeMinimizeWorker() const;

  // Initialize pip.source[step] and pip.target of its hypotheses using new dummy variables.
  void initStep(long step);

  // Scan pip.proof for completely known subproofs and populate .target/.source.
  void assignKnownSubProofs();

  // Populate pip.target and pip.source for a completely known subproof slice.
  void assignKnownSteps(long startStep, long sbProofLen);

  // Interactively unify a single step.
  // messageFlag: 0 = print step #, 1 = warn if already unified, 2 = silent if unified.
  void interactiveUnifyStep(long step, char messageFlag);

  // Interactively select among possible unifications.
  // Returns: 0 = impossible, 1 = selected (in state), 2 = timeout, 3 = none selected.
  char interactiveUnify(std::span<const TokenId> schemeA,
                        std::span<const TokenId> schemeB,
                        UnifyState& state);

  // Automatically unify all steps with a unique unification.
  void autoUnify(bool congrats);

  // Apply substitutions from state to all steps in pip.
  void makeSubstAll(const UnifyState& state);

  // Replace dummy variable $dummyVar with mString throughout pip.
  void replaceDummyVar(TokenId dummyVar, std::span<const TokenId> mString);

  // Get subproof length ending at endStep (0-based).
  long subproofLen(std::span<const StmtId> proof, long endStep) const;

  // Returns: 0 = no dummy vars, 1 = isolated dummy vars, 2 = shared dummy vars.
  char checkDummyVarIsolation(long testStep) const;

  // Find the parent step index (0-based) for which startStep is a hypothesis.
  long getParentStep(long startStep) const;

  // Append numNewVars dummy variables ("$nnn") to db_.mathTokens.
  void declareDummyVars(TokenId numNewVars);

  // Initialize a ProofInProgress from proof and proveStmt.
  void initProofStruct(ProofInProgress& proofStruct,
                       std::span<const StmtId> proof,
                       StmtId proveStmt);
  void initProofStruct(std::span<const StmtId> proof, StmtId proveStmt);
  // Fast path: uses Verifier::verifyRawProofFast when complete & clean, else falls back.
  bool initProofStructFast(std::span<const StmtId> proof, StmtId proveStmt);

  // Handle PUSH/UNDO/REDO/NEW_SIZE/GET_SIZE/GET_STATUS commands.
  long processUndoStack(ProofInProgress& proofStruct,
                        UndoAction action,
                        std::string_view info = {},
                        long newStackSize = 0);
  long processUndoStack(UndoAction action,
                        std::string_view info = {},
                        long newStackSize = 0);

  // Reset Proof Assistant state and undo stack.
  void resetAll();

  // Public Proof Assistant state (matching mmpfas.h globals).
  ProofInProgress pip;
  std::deque<UndoEntry> undoStack;
  long undoPos = -1;
  long maxUndoStackSize = 20;
  bool proofChangedFlag = false;
  TokenId pipDummyVars = 0;
  long userMaxProveFloat = 50000;

  // Optional callbacks to check mathbox visibility without depending on tex_html.hpp.
  // inDiffMathboxesFn(candidateStmt, targetStmt): true if candidateStmt is in another mathbox
  // that should be hidden when /INCLUDE_MATHBOXES is not specified.
  std::function<bool(StmtId, StmtId)> inDiffMathboxesFn;
  std::function<std::string(StmtId)> getMathboxUserFn;

 private:
  friend struct MinimizeWorker;

  struct PfMemoEntry {
    MathString key;
    ProofString proof;
    bool found = false;
  };

  enum class UidState : uint8_t {
    NoMatch = 0,
    Sol0Exhausted = 1,
    Sol0HasMore = 2,
    Sol0Timeout = 3,
    Sol0ImpExhausted = 4,
    Sol0ImpHasMore = 5,
  };

  struct Sol0Hyp {
    MathString subst;
    uint64_t constMask = 0;
    uint32_t prefLen = 0;
    uint32_t sufLen = 0;
    const std::vector<long>* groundBucket = nullptr;
    long minStep = 0;
    long maxStep = -1;
    const std::vector<int32_t>* ngBucket = nullptr;
    int32_t matchProvReqIdx = -1;
    bool dummyVarFlag = false;
    bool hasNgBucket = false;
  };

  struct Sol0Entry {
    std::vector<Sol0Hyp> hyps;
    bool impossible = false;
  };

  const ProofInProgress& activePip() const noexcept { return pipView_ ? *pipView_ : pip; }
  bool findMinimizeStepCore(StmtId repStatemNum, StmtId prvStatemNum, bool allowGrowthFlag,
                            long& outStep, long& outSublen, ProofString& outNewSub,
                            std::vector<MinimizeEdit>* outBatch);
  void applyMinimizeBatch(std::vector<MinimizeEdit>& edits);
  bool tryMinimizeSolution(StmtId repStatemNum, long prfStep, long sublen, StmtId prvStatemNum,
                           long schReqHyps, long schEHyps, const UnifyState& stateVector,
                           const Sol0Entry* cachedSol0, ProofString& outNewSub);
  void populateSol0(StmtId repStatemNum, StmtId prvStatemNum, long schReqHyps, long schEHyps,
                    const UnifyState& stateVector, Sol0Entry& entry);
  char quickMatchWithMeta(const Database::StmtMatchInfo& info, StmtId trialStmt,
                          std::span<const TokenId> mString,
                          TokenId mFirst, TokenId mSecond, TokenId mLast,
                          uint64_t mMask) const;
  bool lacksDummyVarMapping(StmtId stmtNum) const noexcept;
  void mapReqVarsToDummyVars(StmtId stmtNum, long numVars);
  void applyDummyMap(MathString& tokens) const;

  Database& db_;
  Parser& parser_;
  Verifier& verifier_;
  Unifier& unifier_;
  ConsoleIO& io_;

  bool undoOverflowed_ = false;
  bool undoAborted_ = false;

  // Recursion state for proveFloating (replaces static locals in src/mmpfas.c).
  long pfDepth_ = 0;
  long pfTrials_ = 0;
  bool pfMaxDepthExceeded_ = false;
  bool pfSawMathbox_ = false;

  // Generation-stamped scratch markers to avoid O(|mathTokens|) clears and DB mutation.
  mutable std::vector<uint32_t> qmfMark_;
  mutable uint32_t qmfGen_ = 1;
  std::vector<uint32_t> newVarMark_;
  uint32_t newVarGen_ = 1;

  // Reused by checkStmtMatch for dummy-variable remaps.
  MathString schemeBuf_;

  // Per-PA dummy variable map (avoids mutating db_.mathTokens[v].tmp).
  std::vector<TokenId> varDummyMap_;

  // Cached proof-in-progress lookup index and syntax-only ProveFloating memo.
  std::shared_ptr<const PipIndex> pipIdx_;
  std::shared_ptr<PipIndex> pipIdxPool_;
  bool pipIndexValid_ = false;
  std::vector<long> pipStack_;
  std::unordered_map<uint64_t, std::vector<int32_t>> pipUniqueMap_;
  std::vector<long> pipLastStepForUid_;
  std::vector<uint32_t> pipConSeen_;
  uint32_t pipConGen_ = 0;
  std::vector<uint16_t> pipDepthBuf_;
  std::vector<uint32_t> stmtMatchStamp_;
  std::vector<uint8_t> stmtMatchVal_;
  std::vector<int32_t> stmtMatchSolIdx_;
  std::vector<Sol0Entry> sol0Pool_;
  std::size_t sol0PoolLen_ = 0;
  ConstRunSkeleton minConstRuns_;
  uint32_t stmtMatchGen_ = 1;
  bool pfMemoEnabled_ = false;
  StmtId pfMemoStmt_ = 0;
  FlatHashMap<uint64_t, std::vector<PfMemoEntry>> pfMemo_;
  StmtId pfOptHypsStmt_ = -1;
  std::vector<StmtId> pfOptHyps_;

  struct HypProofRef {
    enum class Kind : uint8_t { Empty = 0, SingleStmt, SubproofSpan, OwnedFloat };
    Kind kind = Kind::Empty;
    StmtId single = 0;
    std::size_t start = 0;
    std::size_t len = 0;
    void clear() noexcept { kind = Kind::Empty; single = 0; start = 0; len = 0; }
    std::size_t size(const ProofString& owned) const noexcept {
      switch (kind) {
        case Kind::Empty: return 0;
        case Kind::SingleStmt: return 1;
        case Kind::SubproofSpan: return len;
        case Kind::OwnedFloat: return owned.size();
      }
      return 0;
    }
  };

  // Reusable scratch buffers for non-recursive replaceStatement / checkStmtMatch / proveFloating.
  MathString rsScheme_;
  std::vector<MathString> rsHypList_;
  std::vector<long> rsHypSortMap_;
  std::vector<ProofString> rsHypProofs_;
  std::vector<HypProofRef> rsHypProofRefs_;
  std::vector<UnifyState> rsHypState_;
  std::vector<uint8_t> rsHypReEntry_;
  std::vector<long> rsHypStep_;
  std::vector<MathString> rsHypSubst_;
  MathString rsHypSubstTmp_;
  std::vector<uint8_t> rsHasFloat_;
  std::vector<uint8_t> rsTryLater_;
  UnifyState rsState_;
  UnifyState checkState_;
  std::deque<UnifyState> pfStates_;
  struct PfFrame {
    MathString scheme;
    std::vector<MathString> hypList;
    std::vector<long> hypOrdMap;
    std::vector<ProofString> hypProofList;
    MathString subst;
  };
  std::deque<PfFrame> pfFrames_;

  // Worker-only isolation fields for parallel screenCandidate / MINIMIZE_ALL.
  const ProofInProgress* pipView_ = nullptr;
  bool isMinimizeWorker_ = false;
  bool forbidDummyAlloc_ = false;
  bool workerNeedsFallback_ = false;
  StmtId proveStmtOverride_ = 0;
  bool lastTryReachedF_ = false;
  bool lastTryHitTimeout_ = false;
};

// Isolated worker owning quiet ConsoleIO, worker Unifier, and worker ProofAssistant.
struct MinimizeWorker {
  ConsoleIO io;
  Unifier unifier;
  ProofAssistant pa;

  explicit MinimizeWorker(const ProofAssistant& parent);
  void syncFrom(const ProofAssistant& parent);
  bool screenCandidate(StmtId repStatemNum, StmtId prvStatemNum,
                       ProofAssistant::MinimizeHit* outHit = nullptr) {
    return pa.screenCandidate(repStatemNum, prvStatemNum, outHit);
  }
};

}  // namespace mm
