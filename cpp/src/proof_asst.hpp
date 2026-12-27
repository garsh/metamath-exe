#pragma once

#include <deque>
#include <functional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "database.hpp"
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

  // Shorten proof by replacing subproofs using repStatemNum.
  // Returns true when the in-progress proof was modified.
  bool minimizeProof(StmtId repStatemNum, StmtId prvStatemNum, bool allowGrowthFlag);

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

  // Generation-stamped scratch markers to avoid O(|mathTokens|) clears and DB mutation.
  mutable std::vector<uint32_t> qmfMark_;
  mutable uint32_t qmfGen_ = 1;
  std::vector<uint32_t> newVarMark_;
  uint32_t newVarGen_ = 1;

  // Reused by checkStmtMatch for dummy-variable remaps.
  MathString schemeBuf_;
};

}  // namespace mm
