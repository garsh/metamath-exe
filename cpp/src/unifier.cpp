#include "unifier.hpp"

#include <algorithm>
#include <cstring>

namespace mm {

void Unifier::resetDatabaseCache() {
  constCacheInit_ = false;
  firstConst_.clear();
  lastConst_.clear();
  oneConst_.clear();
  bracketMatchInit_ = false;
  bracketMatchOn_ = true;
  bracketClass_.clear();
  unkMark_.clear();
  unkMarkGen_ = 1;
}

namespace {

constexpr uint8_t kBrOpenParen = 1;
constexpr uint8_t kBrCloseParen = 2;
constexpr uint8_t kBrOpenBrace = 3;
constexpr uint8_t kBrCloseBrace = 4;
constexpr uint8_t kBrOpenBracket = 5;
constexpr uint8_t kBrCloseBracket = 6;
constexpr uint8_t kBrOpenAngle = 7;
constexpr uint8_t kBrCloseAngle = 8;
constexpr uint8_t kBrOpenUnder = 9;
constexpr uint8_t kBrCloseUnder = 10;

uint8_t bracketClassOf(std::string_view name) noexcept {
  if (name.size() == 1) {
    switch (name[0]) {
      case '(': return kBrOpenParen;
      case ')': return kBrCloseParen;
      case '{': return kBrOpenBrace;
      case '}': return kBrCloseBrace;
      case '[': return kBrOpenBracket;
      case ']': return kBrCloseBracket;
      default: return 0;
    }
  }
  if (name.size() == 2) {
    if (name[0] == '<' && name[1] == '.') return kBrOpenAngle;
    if (name[0] == '>' && name[1] == '.') return kBrCloseAngle;
    if (name[0] == '[' && name[1] == '_') return kBrOpenUnder;
    if (name[0] == ']' && name[1] == '_') return kBrCloseUnder;
  }
  return 0;
}

}  // namespace

void Unifier::ensureBracketClass() {
  const auto& toks = db_.mathTokens;
  // Names are immutable once assigned, so a table of this length stays valid.
  if (!bracketClass_.empty() && bracketClass_.size() == toks.size()) return;
  bracketClass_.resize(toks.size());
  for (std::size_t i = 0; i < toks.size(); ++i) {
    bracketClass_[i] = bracketClassOf(toks[i].tokenName);
  }
}

bool Unifier::hasBracketMismatch(std::span<const TokenId> m) {
  ensureBracketClass();
  const auto& cls = bracketClass_;
  long pCount = 0, bCount = 0, kCount = 0, tCount = 0, uCount = 0;
  bool pBad = false, bBad = false, kBad = false, tBad = false, uBad = false;
  for (TokenId tok : m) {
    if (tok < 0 || static_cast<std::size_t>(tok) >= cls.size()) continue;
    switch (cls[static_cast<std::size_t>(tok)]) {
      case kBrOpenParen: ++pCount; break;
      case kBrCloseParen: if (--pCount < 0) pBad = true; break;
      case kBrOpenBrace: ++bCount; break;
      case kBrCloseBrace: if (--bCount < 0) bBad = true; break;
      case kBrOpenBracket: ++kCount; break;
      case kBrCloseBracket: if (--kCount < 0) kBad = true; break;
      case kBrOpenAngle: ++tCount; break;
      case kBrCloseAngle: if (--tCount < 0) tBad = true; break;
      case kBrOpenUnder: ++uCount; break;
      case kBrCloseUnder: if (--uCount < 0) uBad = true; break;
      default: break;
    }
  }
  return pBad || pCount != 0 || bBad || bCount != 0 || kBad || kCount != 0 ||
         tBad || tCount != 0 || uBad || uCount != 0;
}

void Unifier::ensureConstAndBracketCaches() {
  if (!constCacheInit_) {
    constCacheInit_ = true;
    const std::size_t n = static_cast<std::size_t>(db_.numMathTokens);
    firstConst_.assign(n, 0);
    lastConst_.assign(n, 0);
    oneConst_.assign(n, 0);
    for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
      if (db_.statements[static_cast<std::size_t>(stmt)].type != kStmtA) continue;
      const auto ms = db_.mathSpan(stmt);
      if (ms.size() < 2) continue;
      if (static_cast<std::size_t>(ms[1]) < n &&
          db_.mathTokens[static_cast<std::size_t>(ms[1])].tokenType == kTokCon) {
        firstConst_[static_cast<std::size_t>(ms[1])] = 1;
        if (ms.size() == 2) oneConst_[static_cast<std::size_t>(ms[1])] = 1;
      }
      const TokenId last = ms.back();
      if (static_cast<std::size_t>(last) < n &&
          db_.mathTokens[static_cast<std::size_t>(last)].tokenType == kTokCon) {
        lastConst_[static_cast<std::size_t>(last)] = 1;
      }
    }
  }
  if (!bracketMatchInit_) {
    bracketMatchInit_ = true;
    bracketMatchOn_ = true;
    for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
      if (db_.statements[static_cast<std::size_t>(stmt)].type != kStmtA) continue;
      if (hasBracketMismatch(db_.mathSpan(stmt))) {
        io_.printLongLine(
            "The bracket matching unification heuristic was turned off for this database "
            "because of a bracket mismatch in statement \"" +
                db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName + "\".",
            "    ", " ");
        bracketMatchOn_ = false;
        break;
      }
    }
  }
}

MathString Unifier::makeSubstUnif(bool& newVarFlag, std::span<const TokenId> trialScheme,
                                  const UnifyState& state) const {
  const long stackTop = state.stackTop;
  const TokenId unkThreshold = db_.numMathTokens;
  newVarFlag = false;

  std::vector<long> tokSlot(db_.mathTokens.size(), -1);
  for (long i = 0; i <= stackTop; ++i) {
    tokSlot[static_cast<std::size_t>(state.stackUnkVar[static_cast<std::size_t>(i)])] = i;
  }

  MathString result;
  result.reserve(trialScheme.size() + 8);
  for (TokenId tok : trialScheme) {
    if (tok < 0 || static_cast<std::size_t>(tok) >= db_.mathTokens.size()) continue;
    if (db_.mathTokens[static_cast<std::size_t>(tok)].tokenType == kTokCon ||
        tok <= unkThreshold) {
      result.push_back(tok);
    } else {
      const long slot = tokSlot[static_cast<std::size_t>(tok)];
      if (slot != -1) {
        const std::size_t start = static_cast<std::size_t>(state.stackUnkVarStart[static_cast<std::size_t>(slot)]);
        const std::size_t len = static_cast<std::size_t>(state.stackUnkVarLen[static_cast<std::size_t>(slot)]);
        result.insert(result.end(),
                      state.unifiedScheme.begin() + static_cast<std::ptrdiff_t>(start),
                      state.unifiedScheme.begin() + static_cast<std::ptrdiff_t>(start + len));
      } else {
        newVarFlag = true;
        result.push_back(tok);
      }
    }
  }
  return result;
}

char Unifier::unify(std::span<const TokenId> schemeA, std::span<const TokenId> schemeB,
                    UnifyState& state, bool reEntry) {
  if (schemeA.empty() || schemeB.empty()) {
    io_.bug(1901);
    return 0;
  }

  const TokenId sep = db_.numMathTokens;

  // Fast early exit on mismatched leading/trailing constants.
  if (db_.mathTokens[static_cast<std::size_t>(schemeA.front())].tokenType == kTokCon &&
      db_.mathTokens[static_cast<std::size_t>(schemeB.front())].tokenType == kTokCon &&
      schemeA.front() != schemeB.front()) {
    return 0;
  }
  if (db_.mathTokens[static_cast<std::size_t>(schemeA.back())].tokenType == kTokCon &&
      db_.mathTokens[static_cast<std::size_t>(schemeB.back())].tokenType == kTokCon &&
      schemeA.back() != schemeB.back()) {
    return 0;
  }

  ensureConstAndBracketCaches();

  MathString schA;
  MathString schB;
  MathString substitution;
  std::size_t p = 0;
  bool timeoutAbort = false;

  // Fast O(1) lookup from TokenId -> stack position (-1 if not stacked).
  std::vector<int32_t> stackPos(db_.mathTokens.size(), -1);

  if (!reEntry) {
    state.clear();
    state.unkVars.reserve(schemeA.size() + schemeB.size());
    // First-seen order must match the previous linear scan.
    const std::size_t nToks = db_.mathTokens.size();
    if (unkMark_.size() < nToks) {
      unkMark_.assign(nToks, 0);
      unkMarkGen_ = 1;
    }
    if (++unkMarkGen_ == 0) {
      std::fill(unkMark_.begin(), unkMark_.end(), 0);
      unkMarkGen_ = 1;
    }
    const uint32_t gen = unkMarkGen_;
    auto addUnk = [&](TokenId t) {
      if (t > sep && static_cast<std::size_t>(t) < unkMark_.size() &&
          unkMark_[static_cast<std::size_t>(t)] != gen) {
        unkMark_[static_cast<std::size_t>(t)] = gen;
        state.unkVars.push_back(t);
      }
    };
    for (TokenId t : schemeA) addUnk(t);
    state.schemeAUnkVarsLen = static_cast<long>(state.unkVars.size());
    for (TokenId t : schemeB) addUnk(t);

    const std::size_t nUnk = state.unkVars.size();
    state.stackTop = -1;
    state.stackUnkVar.assign(nUnk, 0);
    state.stackUnkVarStart.assign(nUnk, 0);
    state.stackUnkVarLen.assign(nUnk, 0);
    state.stackSaveUnkVarStart.assign(nUnk, std::vector<long>(nUnk, 0));
    state.stackSaveUnkVarLen.assign(nUnk, std::vector<long>(nUnk, 0));
    state.stackSaveSchemeA.resize(nUnk);
    state.stackSaveSchemeB.resize(nUnk);

    schA.assign(schemeA.begin(), schemeA.end());
    schA.push_back(sep);
    schB.assign(schemeB.begin(), schemeB.end());
    schB.push_back(sep);
  } else {
    for (long i = 0; i <= state.stackTop; ++i) {
      stackPos[static_cast<std::size_t>(state.stackUnkVar[static_cast<std::size_t>(i)])] = static_cast<int32_t>(i);
    }
    goto backtrack;
  }

reEntry1:
  reEntry = false;

scan:
  while (p + 1 < schA.size() && p + 1 < schB.size() && schA[p] == schB[p]) {
    ++p;
  }

  if (p >= schA.size() || p >= schB.size()) {
    goto backtrack;
  }

  if (schA[p] == sep || schB[p] == sep) {
    if (schA[p] != schB[p]) {
      if (schA[p] <= sep && schB[p] <= sep) {
        goto backtrack;
      }
    } else if (p + 1 == schA.size()) {
      // Done!
      state.unifiedScheme.assign(schA.begin(), schA.end() - 1);
      state.active = true;
      return 1;
    }
  }

  {
    const bool aUnk = (schA[p] > sep);
    const bool bUnk = (schB[p] > sep);
    bool useA = false;
    if (aUnk && bUnk) {
      useA = (stackPos[static_cast<std::size_t>(schB[p])] == -1);
    } else if (aUnk) {
      useA = true;
    } else if (bUnk) {
      useA = false;
    } else {
      goto backtrack;
    }

    const MathString& srcSch = useA ? schA : schB;
    const MathString& otherSch = useA ? schB : schA;
    const TokenId substToken = srcSch[p];
    const bool schemeAFlag = useA;

    if (stackPos[static_cast<std::size_t>(substToken)] == -1) {
      ++state.stackTop;
      const std::size_t st = static_cast<std::size_t>(state.stackTop);
      state.stackUnkVar[st] = substToken;
      stackPos[static_cast<std::size_t>(substToken)] = static_cast<int32_t>(st);
      state.stackUnkVarStart[st] = static_cast<long>(p);
      state.stackUnkVarLen[st] = minSubstLen;
      for (std::size_t i = 0; i <= st; ++i) {
        state.stackSaveUnkVarStart[st][i] = state.stackUnkVarStart[i];
        state.stackSaveUnkVarLen[st][i] = state.stackUnkVarLen[i];
      }
      state.stackSaveSchemeA[st] = schA;
      state.stackSaveSchemeB[st] = schB;
    }

    const std::size_t st = static_cast<std::size_t>(state.stackTop);
    if (substToken != state.stackUnkVar[st]) {
      io_.bug(schemeAFlag ? 1904 : 1903);
      goto abort;
    }

    const std::size_t len = static_cast<std::size_t>(state.stackUnkVarLen[st]);
    if (p + len > otherSch.size()) {
      stackPos[static_cast<std::size_t>(state.stackUnkVar[st])] = -1;
      --state.stackTop;
      goto backtrack;
    }
    substitution.assign(otherSch.begin() + static_cast<std::ptrdiff_t>(p),
                        otherSch.begin() + static_cast<std::ptrdiff_t>(p + len));

    // Occurs check
    if (std::find(substitution.begin(), substitution.end(), substToken) != substitution.end()) {
      goto backtrack;
    }
    // End-of-scheme separator check
    if (!substitution.empty() && substitution[0] == sep) {
      stackPos[static_cast<std::size_t>(state.stackUnkVar[st])] = -1;
      --state.stackTop;
      goto backtrack;
    }
    // Bracket matching heuristic
    if (bracketMatchOn_ && !substitution.empty() && hasBracketMismatch(substitution)) {
      goto backtrack;
    }
    // Quick constant feasibility filter (only when empty substitutions disabled)
    if (!substitution.empty() && minSubstLen > 0) {
      const TokenId f = substitution.front();
      const TokenId l = substitution.back();
      if (f >= 0 && static_cast<std::size_t>(f) < firstConst_.size() &&
          db_.mathTokens[static_cast<std::size_t>(f)].tokenType == kTokCon) {
        if (!firstConst_[static_cast<std::size_t>(f)] ||
            (substitution.size() == 1 && !oneConst_[static_cast<std::size_t>(f)])) {
          goto backtrack;
        }
      }
      if (l >= 0 && static_cast<std::size_t>(l) < lastConst_.size() &&
          db_.mathTokens[static_cast<std::size_t>(l)].tokenType == kTokCon) {
        if (!lastConst_[static_cast<std::size_t>(l)]) {
          goto backtrack;
        }
      }
    }

    // Substitute substToken -> substitution in schA and schB
    const long delta = static_cast<long>(substitution.size()) - 1;
    auto applySubst = [&](MathString& target, bool adjustP) {
      std::size_t outSize = target.size();
      std::size_t count = 0;
      for (TokenId t : target) {
        if (t == substToken) ++count;
      }
      if (count == 0) return;
      MathString next;
      next.reserve(outSize + static_cast<std::size_t>(static_cast<long>(count) * delta));
      long curP = static_cast<long>(p);
      for (TokenId t : target) {
        if (t == substToken) {
          const long k0 = static_cast<long>(next.size());
          if (adjustP && k0 <= curP) {
            if (k0 < curP) {
              for (long i = 0; i <= state.stackTop; ++i) {
                const std::size_t ui = static_cast<std::size_t>(i);
                if (k0 < state.stackUnkVarStart[ui]) {
                  state.stackUnkVarStart[ui] += delta;
                } else if (k0 < state.stackUnkVarStart[ui] + state.stackUnkVarLen[ui]) {
                  state.stackUnkVarLen[ui] += delta;
                }
              }
            }
            curP += delta;
          }
          next.insert(next.end(), substitution.begin(), substitution.end());
        } else {
          next.push_back(t);
        }
      }
      if (adjustP) p = static_cast<std::size_t>(curP);
      target = std::move(next);
    };

    applySubst(schA, schemeAFlag);
    applySubst(schB, !schemeAFlag);
    ++p;
    goto scan;
  }

backtrack:
  if (state.stackTop < 0) goto abort;
  if (unifTrialCount > 0) {
    ++unifTrialCount;
    if (unifTrialCount > userMaxUnifTrials) {
      ++unifTimeouts;
      timeoutAbort = true;
      goto abort;
    }
  }
  {
    const std::size_t st = static_cast<std::size_t>(state.stackTop);
    ++state.stackSaveUnkVarLen[st][st];
    state.stackUnkVarStart = state.stackSaveUnkVarStart[st];
    schA = state.stackSaveSchemeA[st];
    schB = state.stackSaveSchemeB[st];
    p = static_cast<std::size_t>(state.stackUnkVarStart[st]);
  }

switchVarToB:
  {
    const std::size_t st = static_cast<std::size_t>(state.stackTop);
    state.stackUnkVarLen = state.stackSaveUnkVarLen[st];
    const long vlen = state.stackUnkVarLen[st];
    const long checkIdx = static_cast<long>(p) - 1 + vlen;

    if (p < schA.size() && state.stackUnkVar[st] == schA[p]) {
      if (checkIdx >= 0 && (static_cast<std::size_t>(checkIdx) >= schB.size() ||
                            schB[static_cast<std::size_t>(checkIdx)] == sep)) {
        stackPos[static_cast<std::size_t>(state.stackUnkVar[st])] = -1;
        if (p < schB.size() && schB[p] > sep) {
          if (stackPos[static_cast<std::size_t>(schB[p])] != -1) io_.bug(1905);
          state.stackUnkVar[st] = schB[p];
          stackPos[static_cast<std::size_t>(schB[p])] = static_cast<int32_t>(st);
          state.stackUnkVarLen[st] = minSubstLen;
          state.stackSaveUnkVarLen[st][st] = minSubstLen;
          goto switchVarToB;
        }
        --state.stackTop;
        goto backtrack;
      }
    } else {
      if (checkIdx >= 0 && (static_cast<std::size_t>(checkIdx) >= schA.size() ||
                            schA[static_cast<std::size_t>(checkIdx)] == sep)) {
        stackPos[static_cast<std::size_t>(state.stackUnkVar[st])] = -1;
        --state.stackTop;
        goto backtrack;
      }
    }
  }
  if (reEntry) goto reEntry1;
  goto scan;

abort:
  state.clear();
  return timeoutAbort ? 2 : 0;
}

char Unifier::oneDirUnif(std::span<const TokenId> schemeA, std::span<const TokenId> schemeB,
                         UnifyState& state, bool reEntry) {
  if (!reEntry) {
    const char r = unify(schemeA, schemeB, state, false);
    if (r == 1) {
      state.oneDirSavedStart = state.stackUnkVarStart;
      state.oneDirSavedLen = state.stackUnkVarLen;
    }
    return r;
  }
  while (true) {
    const char r = unify(schemeA, schemeB, state, true);
    if (r != 1) return r;
    for (long i = 0; i < state.schemeAUnkVarsLen; ++i) {
      const std::size_t ui = static_cast<std::size_t>(i);
      if (state.stackUnkVarStart[ui] != state.oneDirSavedStart[ui] ||
          state.stackUnkVarLen[ui] != state.oneDirSavedLen[ui]) {
        state.oneDirSavedStart = state.stackUnkVarStart;
        state.oneDirSavedLen = state.stackUnkVarLen;
        return 1;
      }
    }
  }
}

void Unifier::hentyNormalize(const UnifyState& state, HentyEntry& out) const {
  const std::size_t vars = static_cast<std::size_t>(state.stackTop + 1);
  out.vars.assign(state.stackUnkVar.begin(), state.stackUnkVar.begin() + static_cast<std::ptrdiff_t>(vars));
  out.varStart.assign(state.stackUnkVarStart.begin(), state.stackUnkVarStart.begin() + static_cast<std::ptrdiff_t>(vars));
  out.varLen.assign(state.stackUnkVarLen.begin(), state.stackUnkVarLen.begin() + static_cast<std::ptrdiff_t>(vars));
  MathString raw = state.unifiedScheme;

  const TokenId sep = db_.numMathTokens;
  for (std::size_t i = 0; i < vars; ++i) {
    if (out.varLen[i] == 1) {
      const std::size_t s = static_cast<std::size_t>(out.varStart[i]);
      const TokenId var2 = raw[s];
      if (var2 > sep && out.vars[i] > var2) {
        const TokenId var1 = out.vars[i];
        out.vars[i] = var2;
        if (raw[s] == var2) raw[s] = var1;
      }
    }
  }

  // Sort triples by vars ascending
  std::vector<std::size_t> order(vars);
  for (std::size_t i = 0; i < vars; ++i) order[i] = i;
  std::sort(order.begin(), order.end(), [&](std::size_t a, std::size_t b) {
    return out.vars[a] < out.vars[b];
  });

  HentyEntry sorted;
  sorted.vars.reserve(vars);
  sorted.varStart.reserve(vars);
  sorted.varLen.reserve(vars);
  long pos = 0;
  for (std::size_t idx : order) {
    sorted.vars.push_back(out.vars[idx]);
    sorted.varStart.push_back(pos);
    sorted.varLen.push_back(out.varLen[idx]);
    const std::size_t st = static_cast<std::size_t>(out.varStart[idx]);
    const std::size_t ln = static_cast<std::size_t>(out.varLen[idx]);
    sorted.substList.insert(sorted.substList.end(),
                            raw.begin() + static_cast<std::ptrdiff_t>(st),
                            raw.begin() + static_cast<std::ptrdiff_t>(st + ln));
    pos += out.varLen[idx];
  }
  out = std::move(sorted);
}

bool Unifier::hentyMatch(const UnifyState& state, const HentyEntry& entry) const noexcept {
  for (const auto& e : state.hentyEntries) {
    if (e.vars == entry.vars && e.varStart == entry.varStart && e.substList == entry.substList) {
      return true;
    }
  }
  return false;
}

char Unifier::unifyH(std::span<const TokenId> schemeA, std::span<const TokenId> schemeB,
                     UnifyState& state, bool reEntry) {
  if (!hentyFilter) return unify(schemeA, schemeB, state, reEntry);

  if (!reEntry) {
    const char r = unify(schemeA, schemeB, state, false);
    if (r == 1) {
      HentyEntry e;
      hentyNormalize(state, e);
      state.hentyEntries.push_back(std::move(e));
    }
    return r;
  }

  while (true) {
    const char r = unify(schemeA, schemeB, state, true);
    if (r != 1) return r;
    HentyEntry e;
    hentyNormalize(state, e);
    if (!hentyMatch(state, e)) {
      state.hentyEntries.push_back(std::move(e));
      return 1;
    }
  }
}

char Unifier::uniqueUnif(std::span<const TokenId> schemeA, std::span<const TokenId> schemeB,
                         UnifyState& state) {
  const char r1 = unifyH(schemeA, schemeB, state, false);
  if (r1 != 1) return r1;

  UnifyState saved = state;
  const char r2 = unifyH(schemeA, schemeB, state, true);
  if (r2 == 0) {
    state = std::move(saved);
    return 1;
  }
  state.clear();
  if (r2 == 2) return 2;
  return 3;
}

void Unifier::printSubst(const UnifyState& state) const {
  for (long d = 0; d <= state.stackTop; ++d) {
    const std::size_t ud = static_cast<std::size_t>(d);
    const std::size_t st = static_cast<std::size_t>(state.stackUnkVarStart[ud]);
    const std::size_t ln = static_cast<std::size_t>(state.stackUnkVarLen[ud]);
    io_.printLongLine(
        " Variable '" + db_.mathTokens[static_cast<std::size_t>(state.stackUnkVar[ud])].tokenName +
            "' was replaced with '" +
            db_.cvtMToString(std::span<const TokenId>(state.unifiedScheme.data() + st, ln)) + "'.",
        "    ", " ");
  }
}

}  // namespace mm
