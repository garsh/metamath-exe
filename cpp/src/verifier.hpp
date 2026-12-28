#pragma once

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <span>
#include <vector>

#include "database.hpp"
#include "io.hpp"
#include "parser.hpp"

namespace mm {

struct ProofInProgress;

// Uninitialized contiguous POD buffer to avoid std::vector::resize zero-fill
// immediately before memcpy in Verifier::tryFastAssignVar.
template <typename T>
class PodBuffer {
 public:
  PodBuffer() = default;
  ~PodBuffer() { std::free(data_); }
  PodBuffer(const PodBuffer&) = delete;
  PodBuffer& operator=(const PodBuffer&) = delete;
  PodBuffer(PodBuffer&& o) noexcept : data_(o.data_), size_(o.size_), cap_(o.cap_) {
    o.data_ = nullptr;
    o.size_ = 0;
    o.cap_ = 0;
  }
  PodBuffer& operator=(PodBuffer&& o) noexcept {
    if (this != &o) {
      std::free(data_);
      data_ = o.data_;
      size_ = o.size_;
      cap_ = o.cap_;
      o.data_ = nullptr;
      o.size_ = 0;
      o.cap_ = 0;
    }
    return *this;
  }

  T* data() noexcept { return data_; }
  const T* data() const noexcept { return data_; }
  std::size_t size() const noexcept { return size_; }
  std::size_t capacity() const noexcept { return cap_; }
  void clear() noexcept { size_ = 0; }
  void release() noexcept {
    std::free(data_);
    data_ = nullptr;
    size_ = 0;
    cap_ = 0;
  }

  void reserve(std::size_t need) {
    if (need <= cap_) return;
    std::size_t newCap = cap_ ? cap_ * 2 : 256;
    if (newCap < need) newCap = need;
    T* p = static_cast<T*>(std::realloc(data_, newCap * sizeof(T)));
    if (!p) std::abort();
    data_ = p;
    cap_ = newCap;
  }

  void push_back(T v) {
    if (size_ == cap_) reserve(size_ + 1);
    data_[size_++] = v;
  }

  void appendRaw(const T* src, std::size_t n) {
    if (n == 0) return;
    reserve(size_ + n);
    std::memcpy(data_ + size_, src, n * sizeof(T));
    size_ += n;
  }

  void appendSelf(std::size_t off, std::size_t n) {
    if (n == 0) return;
    reserve(size_ + n);
    std::memcpy(data_ + size_, data_ + off, n * sizeof(T));
    size_ += n;
  }

  void pushBackNoCheck(T v) noexcept { data_[size_++] = v; }
  void appendRawNoCheck(const T* src, std::size_t n) noexcept {
    if (n == 0) return;
    std::memcpy(data_ + size_, src, n * sizeof(T));
    size_ += n;
  }
  void appendSelfNoCheck(std::size_t off, std::size_t n) noexcept {
    if (n == 0) return;
    std::memcpy(data_ + size_, data_ + off, n * sizeof(T));
    size_ += n;
  }

 private:
  T* data_ = nullptr;
  std::size_t size_ = 0;
  std::size_t cap_ = 0;
};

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

  // Thread-safe fast-path verifier for clean proofs loaded into caller-owned wp.
  // Returns true iff verified cleanly without needing assignVar fallback or diagnostics.
  bool verifyProofFast(StmtId statemNum, const WorkingProof& wp);

  // Thread-safe fast-path verifier over an unsquished raw proof (all StmtId >= 1).
  // If outPip != nullptr and verification succeeds, populates outPip's proof, source,
  // target, and empty user arrays directly without re-unifying in ProofAssistant.
  bool verifyRawProofFast(StmtId statemNum, std::span<const StmtId> rawProof,
                          ProofInProgress* outPip = nullptr);

  enum class DisjointCheck : uint8_t { Ok = 0, Fail = 1, NeedsFallback = 2 };
  // Pure read-only in-memory $d / proof check (zero compression, zero DB mutation).
  DisjointCheck checkDisjointVars(StmtId proveStmt, std::span<const StmtId> rawProof);

  // Materializes step math strings into db_.wrkProof.stepMathStrings (used by SHOW PROOF).
  void cleanWrkProof();

  // Releases oversized arena/stack buffers after processing very large proofs.
  void releaseLargeScratch() {
    if (tokenArena_.capacity() > 4U * 1024U * 1024U) {
      tokenArena_.release();
    }
    if (stepSlices_.capacity() > 8192U) {
      std::vector<SliceRef>().swap(stepSlices_);
      std::vector<SliceRef>().swap(rpnSliceStack_);
    }
  }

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
  PodBuffer<TokenId> tokenArena_;
  std::vector<SliceRef> stepSlices_;
  std::vector<SliceRef> rpnSliceStack_;
  std::vector<SliceRef> varSubst_;
  std::vector<uint32_t> varMark_;
  std::vector<uint32_t> aVars_;
  uint32_t markGen_ = 1;

  // Reusable theorem $d cache (bitmatrix for <= 64 distinct $d vars, else sorted pairs).
  StmtId cachedDisjStmt_ = -1;
  bool useDisjBitmatrix_ = false;
  uint64_t disjMask_[64]{};
  std::vector<int8_t> disjVarSlot_;
  std::vector<TokenId> disjVarList_;
  std::vector<uint64_t> theoremDisjPairs_;
  std::vector<SliceRef> hypInstBuf_;

  // Scratch buffers for assignVar() fallback.
  MathString bigSchemeBuf_;
  MathString bigInstBuf_;
};

}  // namespace mm
