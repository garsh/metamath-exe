#include "unifier.hpp"

#include <algorithm>
#include <cstring>

namespace mm {

Unifier::Unifier(const Unifier& parent, ConsoleIO& io)
    : db_(parent.db_),
      io_(io) {
  syncReadOnlyCachesFrom(parent);
}

void Unifier::syncReadOnlyCachesFrom(const Unifier& parent) {
  minSubstLen = parent.minSubstLen;
  userMaxUnifTrials = parent.userMaxUnifTrials;
  hentyFilter = parent.hentyFilter;
  constCacheInit_ = parent.constCacheInit_;
  sharedFirstConst_ = &parent.firstConstRef();
  sharedLastConst_ = &parent.lastConstRef();
  sharedOneConst_ = &parent.oneConstRef();
  bracketMatchInit_ = parent.bracketMatchInit_;
  bracketMatchOn_ = parent.bracketMatchOn_;
  sharedBracketClass_ = &parent.bracketClassRef();
}

void Unifier::resetDatabaseCache() {
  constCacheInit_ = false;
  firstConst_.clear();
  lastConst_.clear();
  oneConst_.clear();
  sharedFirstConst_ = nullptr;
  sharedLastConst_ = nullptr;
  sharedOneConst_ = nullptr;
  bracketMatchInit_ = false;
  bracketMatchOn_ = true;
  bracketClass_.clear();
  sharedBracketClass_ = nullptr;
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

int Unifier::hasBracketMismatch3(std::span<const TokenId> m) {
  if (!sharedBracketClass_ && bracketClass_.size() < db_.mathTokens.size()) {
    ensureBracketClass();
  }
  const auto& cls = bracketClassRef();
  const std::size_t clsSize = cls.size();
  if (m.size() == 1) {
    const TokenId tok = m[0];
    if (tok >= 0 && static_cast<std::size_t>(tok) < clsSize) {
      const uint8_t c = cls[static_cast<std::size_t>(tok)];
      if (c != 0) {
        return (c & 1u) ? 1 : 2;  // odd = open (unclosed), even = close (negative)
      }
    }
    return 0;
  }
  long pCount = 0, bCount = 0, kCount = 0, tCount = 0, uCount = 0;
  for (TokenId tok : m) {
    if (tok < 0 || static_cast<std::size_t>(tok) >= clsSize) continue;
    const uint8_t c = cls[static_cast<std::size_t>(tok)];
    if (c == 0) continue;
    switch (c) {
      case kBrOpenParen: ++pCount; break;
      case kBrCloseParen: if (--pCount < 0) return 2; break;
      case kBrOpenBrace: ++bCount; break;
      case kBrCloseBrace: if (--bCount < 0) return 2; break;
      case kBrOpenBracket: ++kCount; break;
      case kBrCloseBracket: if (--kCount < 0) return 2; break;
      case kBrOpenAngle: ++tCount; break;
      case kBrCloseAngle: if (--tCount < 0) return 2; break;
      case kBrOpenUnder: ++uCount; break;
      case kBrCloseUnder: if (--uCount < 0) return 2; break;
      default: break;
    }
  }
  return (pCount != 0 || bCount != 0 || kCount != 0 || tCount != 0 || uCount != 0) ? 1 : 0;
}

bool Unifier::hasBracketMismatch(std::span<const TokenId> m) {
  return hasBracketMismatch3(m) != 0;
}

void Unifier::applySubstUnif(MathString& target, const MathString& substitution,
                             TokenId substToken, long delta, UnifyState& state,
                             bool adjustP, std::size_t& p) {
  std::size_t count = 0;
  for (TokenId t : target) {
    if (t == substToken) ++count;
  }
  if (count == 0) return;

  tmpBuf_.clear();
  const std::size_t need = static_cast<std::size_t>(
      static_cast<long>(target.size()) + static_cast<long>(count) * delta);
  if (tmpBuf_.capacity() < need) tmpBuf_.reserve(need);

  long curP = static_cast<long>(p);
  const long stackTop = state.stackTop;
  for (TokenId t : target) {
    if (t == substToken) {
      if (adjustP) {
        const long k0 = static_cast<long>(tmpBuf_.size());
        if (k0 <= curP) {
          if (k0 < curP) {
            for (long i = 0; i <= stackTop; ++i) {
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
      }
      tmpBuf_.insert(tmpBuf_.end(), substitution.begin(), substitution.end());
    } else {
      tmpBuf_.push_back(t);
    }
  }
  if (adjustP) p = static_cast<std::size_t>(curP);
  target.swap(tmpBuf_);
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

void Unifier::makeSubstUnifInto(bool& newVarFlag, std::span<const TokenId> trialScheme,
                                const UnifyState& state, MathString& result) const {
  newVarFlag = false;
  const std::size_t nToks = db_.mathTokens.size();
  const TokenId unkThreshold = db_.numMathTokens;
  const long stackTop = state.stackTop;
  if (stackTop < 0) {
    if (result.data() != trialScheme.data() || result.size() != trialScheme.size()) {
      result.assign(trialScheme.begin(), trialScheme.end());
    }
    for (TokenId tok : result) {
      if (tok >= 0 && static_cast<std::size_t>(tok) < nToks &&
          db_.mathTokens[static_cast<std::size_t>(tok)].tokenType != kTokCon &&
          tok > unkThreshold) {
        newVarFlag = true;
        break;
      }
    }
    return;
  }

  if (tokSlot_.size() < nToks) {
    tokSlot_.assign(nToks, -1);
  }
  for (long i = 0; i <= stackTop; ++i) {
    tokSlot_[static_cast<std::size_t>(state.stackUnkVar[static_cast<std::size_t>(i)])] = i;
  }

  result.clear();
  result.reserve(trialScheme.size() + 8);
  for (TokenId tok : trialScheme) {
    if (tok < 0 || static_cast<std::size_t>(tok) >= nToks) continue;
    if (db_.mathTokens[static_cast<std::size_t>(tok)].tokenType == kTokCon ||
        tok <= unkThreshold) {
      result.push_back(tok);
    } else {
      const long slot = tokSlot_[static_cast<std::size_t>(tok)];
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
  for (long i = 0; i <= stackTop; ++i) {
    tokSlot_[static_cast<std::size_t>(state.stackUnkVar[static_cast<std::size_t>(i)])] = -1;
  }
}

MathString Unifier::makeSubstUnif(bool& newVarFlag, std::span<const TokenId> trialScheme,
                                  const UnifyState& state) const {
  MathString result;
  makeSubstUnifInto(newVarFlag, trialScheme, state, result);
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

  const std::size_t nToks = db_.mathTokens.size();
  ensureConstAndBracketCaches();
  if (bracketMatchOn_ && !sharedBracketClass_ && bracketClass_.size() < nToks) {
    ensureBracketClass();
  }

  // Exact 1-dummy-var fast path (zero backtracking, zero scratch scheme copies).
  if (reEntry && state.singleVarExact) {
    state.clear();
    return 0;
  }
  if (!reEntry) {
    std::size_t varPos = 0;
    long varCount = 0;
    bool hasSep = false;
    const std::size_t aLen = schemeA.size();
    for (std::size_t i = 0; i < aLen; ++i) {
      const TokenId tok = schemeA[i];
      if (tok == sep) {
        hasSep = true;
        break;
      }
      if (tok > sep) {
        varPos = i;
        ++varCount;
        if (varCount > 1) break;
      }
    }
    if (!hasSep && varCount == 1) {
      const std::size_t bLen = schemeB.size();
      const std::size_t prefLen = varPos;
      const std::size_t sufLen = aLen - varPos - 1;
      const std::size_t minGap = (minSubstLen > 0) ? static_cast<std::size_t>(minSubstLen) : 0;
      if (bLen < prefLen + sufLen + minGap) return 0;
      bool bHasSpecial = false;
      for (TokenId tok : schemeB) {
        if (tok >= sep) {
          bHasSpecial = true;
          break;
        }
      }
      if (!bHasSpecial) {
        if (prefLen > 0 &&
            std::memcmp(schemeA.data(), schemeB.data(), prefLen * sizeof(TokenId)) != 0) {
          return 0;
        }
        if (sufLen > 0 &&
            std::memcmp(schemeA.data() + varPos + 1,
                        schemeB.data() + (bLen - sufLen),
                        sufLen * sizeof(TokenId)) != 0) {
          return 0;
        }
        const std::size_t candLen = bLen - prefLen - sufLen;
        const std::span<const TokenId> cand = schemeB.subspan(prefLen, candLen);
        if (!cand.empty() && minSubstLen > 0) {
          const auto& fc = firstConstRef();
          const auto& lc = lastConstRef();
          const auto& oc = oneConstRef();
          const TokenId f = cand.front();
          if (f >= 0 && static_cast<std::size_t>(f) < fc.size() &&
              db_.mathTokens[static_cast<std::size_t>(f)].tokenType == kTokCon) {
            if (!fc[static_cast<std::size_t>(f)]) return 0;
            if (candLen == 1 && !oc[static_cast<std::size_t>(f)]) return 0;
          }
          const TokenId l = cand.back();
          if (l >= 0 && static_cast<std::size_t>(l) < lc.size() &&
              db_.mathTokens[static_cast<std::size_t>(l)].tokenType == kTokCon) {
            if (!lc[static_cast<std::size_t>(l)]) return 0;
          }
        }
        if (bracketMatchOn_ && !cand.empty() && hasBracketMismatch3(cand) != 0) {
          return 0;
        }
        const TokenId unkVar = schemeA[varPos];
        state.clear();
        state.active = true;
        state.aHasUnk = true;
        state.bHasUnk = false;
        state.singleVarExact = true;
        state.schemeAUnkVarsLen = 1;
        state.unkVars.push_back(unkVar);
        state.stackTop = 0;
        state.stackUnkVar.assign(1, unkVar);
        state.stackUnkVarStart.assign(1, static_cast<long>(prefLen));
        state.stackUnkVarLen.assign(1, static_cast<long>(candLen));
        state.unifiedScheme.assign(schemeB.begin(), schemeB.end());
        return 1;
      }
    }
  }

  MathString& schA = schABuf_;
  MathString& schB = schBBuf_;
  MathString& substitution = substBuf_;
  schA.clear();
  schB.clear();
  substitution.clear();
  std::size_t p = 0;
  bool timeoutAbort = false;

  // Fast O(1) lookup from TokenId -> stack position (-1 if not stacked).
  if (stackPos_.size() < nToks) {
    stackPos_.assign(nToks, -1);
  }
  auto& stackPos = stackPos_;
  struct StackPosGuard {
    std::vector<int32_t>& sp;
    UnifyState& st;
    ~StackPosGuard() {
      for (long i = 0; i <= st.stackTop; ++i) {
        sp[static_cast<std::size_t>(st.stackUnkVar[static_cast<std::size_t>(i)])] = -1;
      }
    }
  } stackPosGuard{stackPos, state};

  if (!reEntry) {
    state.clear();
    state.unkVars.reserve(std::min<std::size_t>(schemeA.size() + schemeB.size(), 32));
    // First-seen order must match the previous linear scan.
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
    state.aHasUnk = (state.schemeAUnkVarsLen > 0);
    state.bHasUnk = (static_cast<long>(nUnk) > state.schemeAUnkVarsLen);
    state.stackTop = -1;
    state.stackUnkVar.resize(nUnk);
    state.stackUnkVarStart.resize(nUnk);
    state.stackUnkVarLen.resize(nUnk);
    state.saveStride = nUnk;
    const std::size_t matNeed = nUnk * nUnk;
    state.stackSaveUnkVarStart.resize(matNeed);
    state.stackSaveUnkVarLen.resize(matNeed);
    if (state.aHasUnk) state.stackSaveSchemeA.resize(nUnk);
    if (state.bHasUnk) state.stackSaveSchemeB.resize(nUnk);

    schA.assign(schemeA.begin(), schemeA.end());
    schA.push_back(sep);
    schB.assign(schemeB.begin(), schemeB.end());
    schB.push_back(sep);
  } else {
    for (long i = 0; i <= state.stackTop; ++i) {
      stackPos[static_cast<std::size_t>(state.stackUnkVar[static_cast<std::size_t>(i)])] = static_cast<int32_t>(i);
    }
    if (!state.aHasUnk) {
      schA.assign(schemeA.begin(), schemeA.end());
      schA.push_back(sep);
    }
    if (!state.bHasUnk) {
      schB.assign(schemeB.begin(), schemeB.end());
      schB.push_back(sep);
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
      const std::size_t row = st * state.saveStride;
      std::copy_n(state.stackUnkVarStart.data(), st + 1, state.stackSaveUnkVarStart.data() + row);
      std::copy_n(state.stackUnkVarLen.data(), st + 1, state.stackSaveUnkVarLen.data() + row);
      if (state.aHasUnk) state.stackSaveSchemeA[st] = schA;
      if (state.bHasUnk) state.stackSaveSchemeB[st] = schB;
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
    const std::span<const TokenId> cand(otherSch.data() + p, len);

    // End-of-scheme separator check (zero-copy, fatal pop)
    if (!cand.empty() && cand[0] == sep) {
      stackPos[static_cast<std::size_t>(state.stackUnkVar[st])] = -1;
      --state.stackTop;
      goto backtrack;
    }
    // Quick constant feasibility filter (zero-copy; fatal pop on impossible first constant)
    if (!cand.empty() && minSubstLen > 0) {
      const auto& fc = firstConstRef();
      const auto& lc = lastConstRef();
      const auto& oc = oneConstRef();
      const TokenId f = cand.front();
      if (f >= 0 && static_cast<std::size_t>(f) < fc.size() &&
          db_.mathTokens[static_cast<std::size_t>(f)].tokenType == kTokCon) {
        if (!fc[static_cast<std::size_t>(f)]) {
          // Leading token never changes as len grows -> exhaust variable immediately.
          stackPos[static_cast<std::size_t>(state.stackUnkVar[st])] = -1;
          --state.stackTop;
          goto backtrack;
        }
        if (cand.size() == 1 && !oc[static_cast<std::size_t>(f)]) {
          goto backtrack;
        }
      }
      const TokenId l = cand.back();
      if (l >= 0 && static_cast<std::size_t>(l) < lc.size() &&
          db_.mathTokens[static_cast<std::size_t>(l)].tokenType == kTokCon) {
        if (!lc[static_cast<std::size_t>(l)]) {
          goto backtrack;
        }
      }
    }
    // Bracket matching heuristic (zero-copy; fatal pop on negative depth)
    if (bracketMatchOn_ && !cand.empty()) {
      const int bm = hasBracketMismatch3(cand);
      if (bm == 2) {
        stackPos[static_cast<std::size_t>(state.stackUnkVar[st])] = -1;
        --state.stackTop;
        goto backtrack;
      }
      if (bm != 0) goto backtrack;
    }
    // Occurs check (zero-copy)
    if (std::find(cand.begin(), cand.end(), substToken) != cand.end()) {
      goto backtrack;
    }

    substitution.assign(cand.begin(), cand.end());

    // Substitute substToken -> substitution in schA and schB
    const long delta = static_cast<long>(substitution.size()) - 1;
    if (state.aHasUnk) applySubstUnif(schA, substitution, substToken, delta, state, schemeAFlag, p);
    if (state.bHasUnk) applySubstUnif(schB, substitution, substToken, delta, state, !schemeAFlag, p);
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
    const std::size_t row = st * state.saveStride;
    ++state.stackSaveUnkVarLen[row + st];
    std::copy_n(state.stackSaveUnkVarStart.data() + row, st + 1, state.stackUnkVarStart.data());
    if (state.aHasUnk) schA = state.stackSaveSchemeA[st];
    if (state.bHasUnk) schB = state.stackSaveSchemeB[st];
    p = static_cast<std::size_t>(state.stackUnkVarStart[st]);
  }

switchVarToB:
  {
    const std::size_t st = static_cast<std::size_t>(state.stackTop);
    const std::size_t row = st * state.saveStride;
    std::copy_n(state.stackSaveUnkVarLen.data() + row, st + 1, state.stackUnkVarLen.data());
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
          state.stackSaveUnkVarLen[row + st] = minSubstLen;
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
  for (long i = 0; i <= state.stackTop; ++i) {
    stackPos[static_cast<std::size_t>(state.stackUnkVar[static_cast<std::size_t>(i)])] = -1;
  }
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
    if (r == 1 && state.aHasUnk && state.bHasUnk) {
      // Defer Henty normalization until a second solution is actually requested.
      state.hentyFirstPending = true;
    }
    return r;
  }

  // One-sided unification cannot swap two unknown vars > sep, so Henty is a no-op.
  if (!(state.aHasUnk && state.bHasUnk)) {
    return unify(schemeA, schemeB, state, true);
  }

  if (state.hentyFirstPending) {
    state.hentyFirstPending = false;
    HentyEntry first;
    hentyNormalize(state, first);
    state.hentyEntries.push_back(std::move(first));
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
