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
  long stackTop = -1;

  std::vector<TokenId> stackUnkVar;
  std::vector<long> stackUnkVarStart;
  std::vector<long> stackUnkVarLen;

  std::vector<std::vector<long>> stackSaveUnkVarStart;
  std::vector<std::vector<long>> stackSaveUnkVarLen;
  std::vector<MathString> stackSaveSchemeA;
  std::vector<MathString> stackSaveSchemeB;

  MathString unifiedScheme;

  // Used by oneDirUnif
  std::vector<long> oneDirSavedStart;
  std::vector<long> oneDirSavedLen;

  // Used by unifyH (Henty filter)
  std::vector<HentyEntry> hentyEntries;

  bool active = false;

  void clear() {
    unkVars.clear();
    schemeAUnkVarsLen = 0;
    stackTop = -1;
    stackUnkVar.clear();
    stackUnkVarStart.clear();
    stackUnkVarLen.clear();
    stackSaveUnkVarStart.clear();
    stackSaveUnkVarLen.clear();
    stackSaveSchemeA.clear();
    stackSaveSchemeB.clear();
    unifiedScheme.clear();
    oneDirSavedStart.clear();
    oneDirSavedLen.clear();
    hentyEntries.clear();
    active = false;
  }
};

// Unification engine for Proof Assistant (modernized from src/mmunif.c/h).
class Unifier {
 public:
  Unifier(Database& db, ConsoleIO& io) : db_(db), io_(io) {}

  void resetDatabaseCache();

  // Substitutes bindings from state into trialScheme.
  MathString makeSubstUnif(bool& newVarFlag, std::span<const TokenId> trialScheme,
                           const UnifyState& state) const;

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
  void ensureConstAndBracketCaches();
  void ensureBracketClass();
  bool hasBracketMismatch(std::span<const TokenId> m);
  void hentyNormalize(const UnifyState& state, HentyEntry& out) const;
  bool hentyMatch(const UnifyState& state, const HentyEntry& entry) const noexcept;

  Database& db_;
  ConsoleIO& io_;

  bool constCacheInit_ = false;
  std::vector<uint8_t> firstConst_;
  std::vector<uint8_t> lastConst_;
  std::vector<uint8_t> oneConst_;

  bool bracketMatchInit_ = false;
  bool bracketMatchOn_ = true;

  // bracketClass_[token] is a small opcode for the bracket-matching heuristic.
  // Rebuilt when the math-token table grows (dummy variables).
  std::vector<uint8_t> bracketClass_;
  std::vector<uint32_t> unkMark_;
  uint32_t unkMarkGen_ = 1;
};

}  // namespace mm
