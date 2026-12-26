#pragma once

#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "database.hpp"
#include "io.hpp"
#include "parser.hpp"

namespace mm {

// Info captured for SHOW PROOF /DETAILED_STEP (replaces struct getStep_struct).
struct GetStepInfo {
  long stepNum = 0;  // 1-based step #, 0 = disabled
  StmtId sourceStmt = 0;
  StmtId targetStmt = 0;
  long targetParentStep = 0;
  StmtId targetParentStmt = 0;
  std::vector<long> sourceHyps;
  std::vector<TokenId> sourceSubstVars;
  std::vector<MathString> sourceSubstVals;
  std::vector<TokenId> targetSubstVars;
  std::vector<MathString> targetSubstVals;

  void clear() {
    stepNum = 0;
    sourceStmt = 0;
    targetStmt = 0;
    targetParentStep = 0;
    targetParentStmt = 0;
    sourceHyps.clear();
    sourceSubstVars.clear();
    sourceSubstVals.clear();
    targetSubstVars.clear();
    targetSubstVals.clear();
  }
};

// Zero-allocation fast-path proof verifier with exact backtracking assignVar fallback.
class Verifier {
 public:
  Verifier(Database& db, Parser& parser, ConsoleIO& io)
      : db_(db), parser_(parser), io_(io) {}

  // Verifies the proof currently loaded in db_.wrkProof for statemNum.
  // Returns: 0 = OK, 1 = incomplete ('?'), 2 = error, 3 = severe error, 4 = not $p.
  char verifyProof(StmtId statemNum, bool populateStepMathStrings = false);

  // Materializes step math strings into db_.wrkProof.stepMathStrings (used by SHOW PROOF).
  void cleanWrkProof();

  GetStepInfo getStep;

 private:
  struct SliceRef {
    uint32_t offset = 0;
    uint32_t length = 0;
    bool inMathPool = false;  // true -> db_.mathPool, false -> tokenArena_
    bool valid = false;       // false -> empty/unknown '?'
  };

  inline const TokenId* slicePtr(SliceRef ref) const noexcept {
    if (!ref.valid || ref.length == 0) return nullptr;
    return ref.inMathPool ? (db_.mathPool.data() + ref.offset)
                          : (tokenArena_.data() + ref.offset);
  }

  // Ensures fast lookup vectors are sized for db_.mathTokens.
  void ensureScratchSize();
  // Builds fast $d pair lookup cache for the theorem being verified.
  void buildTheoremDisjCache(StmtId theoremStmt);
  // Returns true iff (a, b) is guaranteed disjoint by the theorem being verified.
  bool theoremAllowsDisjoint(TokenId a, TokenId b) const noexcept;

  // Zero-allocation direct $f-binding verifier fast path.
  // Returns true if step succeeded and pushed its conclusion into outSlice.
  // Returns false if fallback to assignVar() is needed.
  bool tryFastAssignVar(StmtId substScheme, std::span<const SliceRef> hypInstances,
                        SliceRef& outSlice);

  // Exact backtracking matcher (modernized from mmveri.c assignVar()).
  MathString assignVar(std::span<const TokenId> bigSubstSchemeAss,
                       std::span<const TokenId> bigSubstInstAss,
                       StmtId substScheme, StmtId statementNum,
                       std::size_t step, bool unkHypFlag);

  void reportStepError(std::size_t step, StmtId statemNum, std::string_view errMsg);

  Database& db_;
  Parser& parser_;
  ConsoleIO& io_;

  // Reusable per-proof scratch memory (zero heap allocations across set.mm!).
  std::vector<TokenId> tokenArena_;
  std::vector<SliceRef> stepSlices_;
  std::vector<SliceRef> varSubst_;
  std::vector<uint32_t> varMark_;
  std::vector<uint32_t> aVars_;
  uint32_t markGen_ = 1;

  // Reusable theorem $d cache (sorted packed uint64 pairs (min, max)).
  StmtId cachedDisjStmt_ = -1;
  std::vector<uint64_t> theoremDisjPairs_;
  std::vector<SliceRef> hypInstBuf_;

  // Scratch buffers for assignVar() fallback.
  MathString bigSchemeBuf_;
  MathString bigInstBuf_;
};

}  // namespace mm
