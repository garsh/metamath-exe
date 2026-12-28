#pragma once

#include <cstddef>
#include <span>
#include <vector>

#include "database.hpp"
#include "io.hpp"

namespace mm {

struct HentyEntry {
  std::vector<TokenId> vars;
  std::vector<long> varStart;
  std::vector<long> varLen;
  MathString substList;
};

// Strongly typed unification state replacing untyped pntrString stateVector[16].
struct UnifyState {
  std::vector<TokenId> unkVars;
  long schemeAUnkVarsLen = 0;
  bool aHasUnk = false;
  bool bHasUnk = false;
  long stackTop = -1;

  std::vector<TokenId> stackUnkVar;
  std::vector<long> stackUnkVarStart;
  std::vector<long> stackUnkVarLen;

  // Flattened nUnk x nUnk save matrices (row st starts at st * saveStride).
  std::vector<long> stackSaveUnkVarStart;
  std::vector<long> stackSaveUnkVarLen;
  std::size_t saveStride = 0;
  std::vector<MathString> stackSaveSchemeA;
  std::vector<MathString> stackSaveSchemeB;

  MathString unifiedScheme;

  // Used by oneDirUnif
  std::vector<long> oneDirSavedStart;
  std::vector<long> oneDirSavedLen;

  // Used by unifyH (Henty filter)
  std::vector<HentyEntry> hentyEntries;
  bool hentyFirstPending = false;

  bool active = false;
  bool singleVarExact = false;

  void clear() {
    unkVars.clear();
    schemeAUnkVarsLen = 0;
    aHasUnk = false;
    bHasUnk = false;
    stackTop = -1;
    stackUnkVar.clear();
    stackUnkVarStart.clear();
    stackUnkVarLen.clear();
    stackSaveUnkVarStart.clear();
    stackSaveUnkVarLen.clear();
    saveStride = 0;
    stackSaveSchemeA.clear();
    stackSaveSchemeB.clear();
    unifiedScheme.clear();
    oneDirSavedStart.clear();
    oneDirSavedLen.clear();
    hentyEntries.clear();
    hentyFirstPending = false;
    active = false;
    singleVarExact = false;
  }
};

// Unification engine for Proof Assistant (modernized from src/mmunif.c/h).
class Unifier {
 public:
  Unifier(Database& db, ConsoleIO& io) : db_(db), io_(io) {}
  // Build a worker unifier copying read-only caches from parent with isolated scratch buffers.
  Unifier(const Unifier& parent, ConsoleIO& io);
  void syncReadOnlyCachesFrom(const Unifier& parent);

  void resetDatabaseCache();
  void ensureConstAndBracketCaches();
  void ensureBracketClass();
  bool bracketMatchOn() const noexcept { return bracketMatchOn_; }
  const std::vector<uint8_t>& bracketClassRef() const noexcept {
    return sharedBracketClass_ ? *sharedBracketClass_ : bracketClass_;
  }

  // Substitutes bindings from state into trialScheme.
  MathString makeSubstUnif(bool& newVarFlag, std::span<const TokenId> trialScheme,
                           const UnifyState& state) const;
  void makeSubstUnifInto(bool& newVarFlag, std::span<const TokenId> trialScheme,
                         const UnifyState& state, MathString& out) const;

  // Returns: 0 = no unification, 1 = unified, 2 = timed out.
  char unify(std::span<const TokenId> schemeA, std::span<const TokenId> schemeB,
             UnifyState& state, bool reEntry);

  char oneDirUnif(std::span<const TokenId> schemeA, std::span<const TokenId> schemeB,
                  UnifyState& state, bool reEntry);

  // Returns: 0 = none, 1 = unique (state valid), 2 = timeout, 3 = multiple.
  char uniqueUnif(std::span<const TokenId> schemeA, std::span<const TokenId> schemeB,
                  UnifyState& state);

  char unifyH(std::span<const TokenId> schemeA, std::span<const TokenId> schemeB,
              UnifyState& state, bool reEntry);

  void printSubst(const UnifyState& state) const;

  // User-settable / runtime state (formerly globals in mmunif.h).
  long minSubstLen = 1;
  long userMaxUnifTrials = 100000;
  long unifTrialCount = 0;
  long unifTimeouts = 0;
  bool hentyFilter = true;

 private:
  bool hasBracketMismatch(std::span<const TokenId> m);
  // Returns 0=OK, 1=unclosed open bracket, 2=negative (unmatched close) bracket.
  int hasBracketMismatch3(std::span<const TokenId> m);
  void applySubstUnif(MathString& target, const MathString& substitution,
                      TokenId substToken, long delta, UnifyState& state,
                      bool adjustP, std::size_t& p);
  void hentyNormalize(const UnifyState& state, HentyEntry& out) const;
  bool hentyMatch(const UnifyState& state, const HentyEntry& entry) const noexcept;

  const std::vector<uint8_t>& firstConstRef() const noexcept {
    return sharedFirstConst_ ? *sharedFirstConst_ : firstConst_;
  }
  const std::vector<uint8_t>& lastConstRef() const noexcept {
    return sharedLastConst_ ? *sharedLastConst_ : lastConst_;
  }
  const std::vector<uint8_t>& oneConstRef() const noexcept {
    return sharedOneConst_ ? *sharedOneConst_ : oneConst_;
  }

  Database& db_;
  ConsoleIO& io_;

  bool constCacheInit_ = false;
  std::vector<uint8_t> firstConst_;
  std::vector<uint8_t> lastConst_;
  std::vector<uint8_t> oneConst_;
  const std::vector<uint8_t>* sharedFirstConst_ = nullptr;
  const std::vector<uint8_t>* sharedLastConst_ = nullptr;
  const std::vector<uint8_t>* sharedOneConst_ = nullptr;

  bool bracketMatchInit_ = false;
  bool bracketMatchOn_ = true;

  // Reusable scratch buffers to avoid per-call heap allocations.
  std::vector<int32_t> stackPos_;
  mutable std::vector<long> tokSlot_;
  MathString schABuf_;
  MathString schBBuf_;
  MathString substBuf_;
  MathString tmpBuf_;

  // bracketClass_[token] is a small opcode for the bracket-matching heuristic.
  // Rebuilt when the math-token table grows (dummy variables).
  std::vector<uint8_t> bracketClass_;
  const std::vector<uint8_t>* sharedBracketClass_ = nullptr;
  std::vector<uint32_t> unkMark_;
  uint32_t unkMarkGen_ = 1;
};

}  // namespace mm
