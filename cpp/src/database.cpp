#include "database.hpp"

#include <algorithm>
#include <cctype>
#include <unordered_set>

#include "fatal.hpp"

namespace mm {

void Database::clear() {
  sourceBuf.clear();
  sourceBuf.shrink_to_fit();

  statements.clear();
  statements.emplace_back();  // index 0
  stmtMeta.clear();
  stmtMeta.emplace_back();
  stmtMeta[0].labelName = "(N/A)";
  numStatements = 0;

  mathPool.clear();
  reqHypPool.clear();
  reqVarPool.clear();
  reqDisjAPool.clear();
  reqDisjBPool.clear();

  mathTokens.clear();
  tokenIsVar.clear();
  tokenIsFloatTypecode.clear();
  numMathTokens = 0;
  dummyVarBase = 0;
  dummyVars = 0;

  hasDuplicateLabels = false;
  dupAssertionLabelMap.clear();
  allLabelMap.clear();
  allFStmts.clear();
  allVDecls.clear();
  mathTokenFirst.clear();
  mathTokenMulti.clear();
  maxSymbolLen = 0;
  symbolLenExists.clear();

  includeCalls.clear();
  wrkProof.releaseAll();

  proveStatement = 0;
  currentScope = 0;
  sourceHasBeenRead = false;
  sourceChanged = false;
  hasEmptySubst = false;

  resetMarkupCache();
  contribCacheInit_ = false;
  contribList_.clear();
  contribDateList_.clear();
  reviserList_.clear();
  reviseDateList_.clear();
  shortenerList_.clear();
  shortenDateList_.clear();
  mostRecentDateList_.clear();
  contribErrList_.clear();
  contribNormStmt_ = 0;
  contribNorm_.clear();
  invalidateUsageIndex();
  invalidateAssertionIndex();
  invalidateAxiomTraceIndex();
}

void Database::invalidateAssertionIndex() {
  assertIndexReady_ = false;
  assertByFirstCon_.clear();
  assertByVarFirst_.clear();
  syntaxByFirstCon_.clear();
  syntaxByVarFirst_.clear();
  stmtMatchInfo_.clear();
  tokenIsFloatTypecode.clear();
  maxAssertionReqVars_ = 0;
  minCandIdx_.clear();
}

uint64_t Database::mathConstMask(std::span<const TokenId> m) const noexcept {
  uint64_t mask = 0;
  const std::size_t nToks = static_cast<std::size_t>(numMathTokens);
  for (TokenId tok : m) {
    if (tok >= 0 && static_cast<std::size_t>(tok) < nToks &&
        mathTokens[static_cast<std::size_t>(tok)].tokenType == kTokCon) {
      mask |= uint64_t{1} << (static_cast<uint64_t>(tok) & 63U);
    }
  }
  return mask;
}

void Database::ensureAssertionIndex() {
  if (assertIndexReady_) return;
  const std::size_t numToks = static_cast<std::size_t>(numMathTokens);
  assertByFirstCon_.assign(numToks, {});
  syntaxByFirstCon_.assign(numToks, {});
  assertByVarFirst_.clear();
  syntaxByVarFirst_.clear();
  stmtMatchInfo_.assign(static_cast<std::size_t>(numStatements) + 1, StmtMatchInfo{});
  tokenIsFloatTypecode.assign(numToks, 0);
  long maxReqVars = 0;

  auto isCon = [&](TokenId tok) noexcept {
    return tok >= 0 && static_cast<std::size_t>(tok) < numToks &&
           mathTokens[static_cast<std::size_t>(tok)].tokenType == kTokCon;
  };

  for (StmtId stmt = 1; stmt <= numStatements; ++stmt) {
    const std::size_t uStmt = static_cast<std::size_t>(stmt);
    const char t = statements[uStmt].type;
    if (t == kStmtF) {
      const auto ms = mathSpan(stmt);
      if (!ms.empty() && ms[0] >= 0 && static_cast<std::size_t>(ms[0]) < numToks) {
        tokenIsFloatTypecode[static_cast<std::size_t>(ms[0])] = 1;
      }
      continue;
    }
    if (t != kStmtA && t != kStmtP) continue;
    const auto ms = mathSpan(stmt);
    if (ms.empty()) continue;

    bool hasEHyp = false;
    bool lacksDummy = statements[uStmt].hasVarWithoutHyp;
    for (StmtId h : reqHypSpan(stmt)) {
      if (h < 1 || h > numStatements) {
        lacksDummy = true;
        continue;
      }
      const Statement& hs = statements[static_cast<std::size_t>(h)];
      if (hs.hasVarWithoutHyp) lacksDummy = true;
      if (hs.type == kStmtE) hasEHyp = true;
    }

    TokenId fCon = -1, sCon = -1, lCon = -1;
    if (isCon(ms.front())) {
      fCon = ms.front();
      if (ms.size() > 1 && isCon(ms[1])) sCon = ms[1];
    }
    if (isCon(ms.back())) lCon = ms.back();

    const uint16_t minLen = static_cast<uint16_t>(std::min<std::size_t>(ms.size(), 65535));
    stmtMatchInfo_[uStmt] = StmtMatchInfo{
        .constMask = mathConstMask(ms),
        .firstCon = fCon,
        .secondCon = sCon,
        .lastCon = lCon,
        .minLen = minLen,
        .lacksDummyMap = lacksDummy,
        .hasEHyps = hasEHyp,
    };

    const long rv = static_cast<long>(reqVarSpan(stmt).size());
    if (rv > maxReqVars) maxReqVars = rv;

    if (fCon >= 0) {
      assertByFirstCon_[static_cast<std::size_t>(fCon)].push_back(stmt);
      if (!hasEHyp) syntaxByFirstCon_[static_cast<std::size_t>(fCon)].push_back(stmt);
    } else {
      assertByVarFirst_.push_back(stmt);
      if (!hasEHyp) syntaxByVarFirst_.push_back(stmt);
    }
  }
  maxAssertionReqVars_ = maxReqVars;
  assertIndexReady_ = true;
}

void Database::prepareAxiomMask(std::string_view allowList, std::string_view noNewList) {
  auto& ax = axiomTrace_;
  if (!ax.ready) return;
  if (ax.maskValid && ax.maskAllow == allowList && ax.maskNoNew == noNewList) return;
  ax.maskAllow.assign(allowList);
  ax.maskNoNew.assign(noNewList);
  ax.restrictedMask.assign(ax.axWords, 0);
  ax.nzWords.clear();
  ax.projBits.clear();
  ax.proj2.clear();
  ax.useProj2 = false;

  std::size_t pop = 0;
  for (StmtId bit = 0; bit < ax.numA; ++bit) {
    const StmtId aStmt = ax.aStmtIds[static_cast<std::size_t>(bit)];
    const std::string& lbl = stmtMeta[static_cast<std::size_t>(aStmt)].labelName;
    if (matchesLabelList(lbl, allowList) && !matchesLabelList(lbl, noNewList)) {
      continue;
    }
    ax.restrictedMask[static_cast<std::size_t>(bit >> 6)] |=
        (uint64_t{1} << static_cast<unsigned>(bit & 63));
    if (pop < 128) ax.projBits.push_back(static_cast<uint16_t>(bit));
    ++pop;
  }
  ax.maskAllZero = (pop == 0);
  for (std::size_t w = 0; w < ax.axWords; ++w) {
    if (ax.restrictedMask[w] != 0) ax.nzWords.push_back(w);
  }
  if (pop > 0 && pop <= 128) {
    ax.useProj2 = true;
    const std::size_t numAssert = ax.essRefs.size();
    ax.proj2.assign(numAssert * 2, 0);
    for (std::size_t ai = 0; ai < numAssert; ++ai) {
      const uint64_t* src = ax.essAxBits.data() + ai * ax.axWords;
      uint64_t p0 = 0, p1 = 0;
      for (std::size_t pi = 0; pi < pop; ++pi) {
        const uint16_t b = ax.projBits[pi];
        if ((src[b >> 6] >> (b & 63)) & 1ULL) {
          if (pi < 64) p0 |= (uint64_t{1} << pi);
          else p1 |= (uint64_t{1} << (pi - 64));
        }
      }
      ax.proj2[ai * 2] = p0;
      ax.proj2[ai * 2 + 1] = p1;
    }
  }
  ax.maskValid = true;
}

void Database::computeProofAxiomBits(std::span<const StmtId> rawProof,
                                     std::vector<uint64_t>& outWords,
                                     uint64_t& outP0, uint64_t& outP1,
                                     ConsoleIO& io) const {
  const auto& ax = axiomTrace_;
  outP0 = 0;
  outP1 = 0;
  outWords.assign(ax.axWords, 0);
  if (!ax.ready || ax.maskAllZero || rawProof.empty()) return;

  const std::vector<char> ess = getEssential(rawProof, io);
  const std::size_t n = rawProof.size();
  const StmtId numStmts = numStatements;
  for (std::size_t i = 0; i < n; ++i) {
    if (!ess[i]) continue;
    const StmtId s = rawProof[i];
    if (s < 1 || s > numStmts) continue;
    const int32_t ai = ax.stmtToAssertIdx[static_cast<std::size_t>(s)];
    if (ai < 0) continue;
    if (ax.useProj2) {
      const std::size_t base = static_cast<std::size_t>(ai) * 2;
      outP0 |= ax.proj2[base];
      outP1 |= ax.proj2[base + 1];
    } else {
      const uint64_t* src = ax.essAxBits.data() + static_cast<std::size_t>(ai) * ax.axWords;
      for (std::size_t w : ax.nzWords) {
        outWords[w] |= src[w];
      }
    }
  }
}

bool Database::candidateAxiomsOk(StmtId cand, std::span<const uint64_t> targetWords,
                                   uint64_t targetP0, uint64_t targetP1) const noexcept {
  const auto& ax = axiomTrace_;
  if (!ax.ready || ax.maskAllZero) return true;
  if (cand < 1 || cand > numStatements) return false;
  const int32_t ai = ax.stmtToAssertIdx[static_cast<std::size_t>(cand)];
  if (ai < 0) return true;
  if (ax.useProj2) {
    const std::size_t base = static_cast<std::size_t>(ai) * 2;
    return ((ax.proj2[base] & ~targetP0) | (ax.proj2[base + 1] & ~targetP1)) == 0;
  }
  const uint64_t* src = ax.essAxBits.data() + static_cast<std::size_t>(ai) * ax.axWords;
  for (std::size_t w : ax.nzWords) {
    if ((src[w] & ax.restrictedMask[w] & ~targetWords[w]) != 0) return false;
  }
  return true;
}

bool Database::candidateMissingAxiomProj2(StmtId cand, uint64_t targetP0, uint64_t targetP1,
                                          uint64_t& outM0, uint64_t& outM1) const noexcept {
  outM0 = 0;
  outM1 = 0;
  const auto& ax = axiomTrace_;
  if (!ax.ready || ax.maskAllZero || !ax.useProj2) return false;
  if (cand < 1 || cand > numStatements) return false;
  const int32_t ai = ax.stmtToAssertIdx[static_cast<std::size_t>(cand)];
  if (ai < 0) return false;
  const std::size_t base = static_cast<std::size_t>(ai) * 2;
  outM0 = ax.proj2[base] & ~targetP0;
  outM1 = ax.proj2[base + 1] & ~targetP1;
  return true;
}

bool Database::updateAxiomTraceForStmt(StmtId stmt, std::span<const StmtId> rawProof, ConsoleIO& io,
                                       uint64_t* outShrunkP0, uint64_t* outShrunkP1) {
  if (outShrunkP0) *outShrunkP0 = 0;
  if (outShrunkP1) *outShrunkP1 = 0;
  auto& ax = axiomTrace_;
  if (!ax.ready || stmt < 1 || stmt > numStatements) return false;
  if (statements[static_cast<std::size_t>(stmt)].type != kStmtP) return false;
  const int32_t ai = ax.stmtToAssertIdx[static_cast<std::size_t>(stmt)];
  if (ai < 0) return false;

  std::vector<uint64_t> newBits(ax.axWords, 0);
  std::vector<StmtId> newRefs;
  if (!rawProof.empty()) {
    const std::vector<char> ess = getEssential(rawProof, io);
    for (std::size_t i = 0; i < rawProof.size(); ++i) {
      if (!ess[i]) continue;
      const StmtId u = rawProof[i];
      if (u < 1 || u > numStatements) continue;
      const int32_t uai = ax.stmtToAssertIdx[static_cast<std::size_t>(u)];
      if (uai < 0) continue;
      newRefs.push_back(u);
      const uint64_t* src = ax.essAxBits.data() + static_cast<std::size_t>(uai) * ax.axWords;
      for (std::size_t w = 0; w < ax.axWords; ++w) newBits[w] |= src[w];
    }
    std::sort(newRefs.begin(), newRefs.end());
    newRefs.erase(std::unique(newRefs.begin(), newRefs.end()), newRefs.end());
  }

  uint64_t* dst = ax.essAxBits.data() + static_cast<std::size_t>(ai) * ax.axWords;
  bool changed = false;
  bool anyShrunk = false;
  bool restrictedShrunk = false;
  for (std::size_t w = 0; w < ax.axWords; ++w) {
    if (dst[w] != newBits[w]) {
      changed = true;
      const uint64_t dropped = dst[w] & ~newBits[w];
      if (dropped != 0) {
        anyShrunk = true;
        if (ax.maskValid && !ax.maskAllZero && !ax.useProj2 &&
            (dropped & ax.restrictedMask[w]) != 0) {
          restrictedShrunk = true;
        }
      }
      dst[w] = newBits[w];
    }
  }
  ax.essRefs[static_cast<std::size_t>(ai)] = std::move(newRefs);
  if (changed) {
    ax.needsPropagate = true;
    if (ax.maskValid && ax.useProj2) {
      const std::size_t base = static_cast<std::size_t>(ai) * 2;
      const uint64_t oldP0 = ax.proj2[base];
      const uint64_t oldP1 = ax.proj2[base + 1];
      uint64_t p0 = 0, p1 = 0;
      for (std::size_t pi = 0; pi < ax.projBits.size(); ++pi) {
        const uint16_t b = ax.projBits[pi];
        if ((dst[b >> 6] >> (b & 63)) & 1ULL) {
          if (pi < 64) p0 |= (uint64_t{1} << pi);
          else p1 |= (uint64_t{1} << (pi - 64));
        }
      }
      ax.proj2[base] = p0;
      ax.proj2[base + 1] = p1;
      const uint64_t sp0 = oldP0 & ~p0;
      const uint64_t sp1 = oldP1 & ~p1;
      if ((sp0 | sp1) != 0) {
        restrictedShrunk = true;
        if (outShrunkP0) *outShrunkP0 = sp0;
        if (outShrunkP1) *outShrunkP1 = sp1;
      }
    }
  }
  if (!ax.maskValid) return anyShrunk;
  if (ax.maskAllZero) return false;
  return restrictedShrunk;
}

void Database::propagateAxiomTrace(StmtId startStmt,
                                   std::vector<uint8_t>* outRestrictedShrunk,
                                   uint64_t* outShrunkP0,
                                   uint64_t* outShrunkP1,
                                   uint64_t* outShrunkBloom) {
  auto& ax = axiomTrace_;
  if (!ax.ready || !ax.needsPropagate) return;
  if (startStmt < 1) startStmt = 1;
  const std::size_t aw = ax.axWords;
  std::vector<uint64_t> tmpBits;
  const bool trackShrunk = outRestrictedShrunk != nullptr && ax.maskValid && !ax.maskAllZero;
  if (trackShrunk) {
    if (outRestrictedShrunk->size() <= static_cast<std::size_t>(numStatements)) {
      outRestrictedShrunk->resize(static_cast<std::size_t>(numStatements) + 1, 0);
    }
    tmpBits.resize(aw);
  }
  for (StmtId s = startStmt; s <= numStatements; ++s) {
    if (statements[static_cast<std::size_t>(s)].type != kStmtP) continue;
    const int32_t ai = ax.stmtToAssertIdx[static_cast<std::size_t>(s)];
    if (ai < 0) continue;
    uint64_t* dst = ax.essAxBits.data() + static_cast<std::size_t>(ai) * aw;
    if (trackShrunk) {
      std::fill(tmpBits.begin(), tmpBits.end(), 0ULL);
      for (StmtId u : ax.essRefs[static_cast<std::size_t>(ai)]) {
        const int32_t uai = ax.stmtToAssertIdx[static_cast<std::size_t>(u)];
        if (uai < 0) continue;
        const uint64_t* src = ax.essAxBits.data() + static_cast<std::size_t>(uai) * aw;
        for (std::size_t w = 0; w < aw; ++w) tmpBits[w] |= src[w];
      }
      bool stmtShrunk = false;
      for (std::size_t w = 0; w < aw; ++w) {
        if (!ax.useProj2 && ((dst[w] & ~tmpBits[w]) & ax.restrictedMask[w]) != 0) {
          stmtShrunk = true;
        }
        dst[w] = tmpBits[w];
      }
      if (ax.useProj2) {
        const std::size_t base = static_cast<std::size_t>(ai) * 2;
        const uint64_t oldP0 = ax.proj2[base];
        const uint64_t oldP1 = ax.proj2[base + 1];
        uint64_t p0 = 0, p1 = 0;
        for (std::size_t pi = 0; pi < ax.projBits.size(); ++pi) {
          const uint16_t b = ax.projBits[pi];
          if ((dst[b >> 6] >> (b & 63)) & 1ULL) {
            if (pi < 64) p0 |= (uint64_t{1} << pi);
            else p1 |= (uint64_t{1} << (pi - 64));
          }
        }
        ax.proj2[base] = p0;
        ax.proj2[base + 1] = p1;
        const uint64_t sp0 = oldP0 & ~p0;
        const uint64_t sp1 = oldP1 & ~p1;
        if ((sp0 | sp1) != 0) {
          stmtShrunk = true;
          if (outShrunkP0) *outShrunkP0 |= sp0;
          if (outShrunkP1) *outShrunkP1 |= sp1;
        }
      }
      if (stmtShrunk) {
        (*outRestrictedShrunk)[static_cast<std::size_t>(s)] = 1;
        if (outShrunkBloom) hashStmtBloom(s, outShrunkBloom);
      }
    } else {
      std::fill(dst, dst + aw, 0ULL);
      for (StmtId u : ax.essRefs[static_cast<std::size_t>(ai)]) {
        const int32_t uai = ax.stmtToAssertIdx[static_cast<std::size_t>(u)];
        if (uai < 0) continue;
        const uint64_t* src = ax.essAxBits.data() + static_cast<std::size_t>(uai) * aw;
        for (std::size_t w = 0; w < aw; ++w) dst[w] |= src[w];
      }
      if (ax.maskValid && ax.useProj2) {
        uint64_t p0 = 0, p1 = 0;
        for (std::size_t pi = 0; pi < ax.projBits.size(); ++pi) {
          const uint16_t b = ax.projBits[pi];
          if ((dst[b >> 6] >> (b & 63)) & 1ULL) {
            if (pi < 64) p0 |= (uint64_t{1} << pi);
            else p1 |= (uint64_t{1} << (pi - 64));
          }
        }
        ax.proj2[static_cast<std::size_t>(ai) * 2] = p0;
        ax.proj2[static_cast<std::size_t>(ai) * 2 + 1] = p1;
      }
    }
  }
  ax.needsPropagate = false;
}

void Database::computeBracketDepths(std::span<const TokenId> ms,
                                    const std::vector<uint8_t>& bracketClass,
                                    bool bracketMatchOn,
                                    std::vector<uint16_t>& outDepths) {
  const std::size_t n = ms.size();
  outDepths.resize(n);
  if (!bracketMatchOn) {
    std::fill(outDepths.begin(), outDepths.end(), uint16_t{0});
    return;
  }
  const std::size_t bcSz = bracketClass.size();
  int p = 0, b = 0, k = 0, t = 0, u = 0;
  bool bad = false;
  for (std::size_t i = 0; i < n; ++i) {
    if (bad || p < 0 || b < 0 || k < 0 || t < 0 || u < 0 ||
        p >= 15 || b >= 7 || k >= 7 || t >= 7 || u >= 7) {
      outDepths[i] = kDepthUnknown;
    } else {
      outDepths[i] = static_cast<uint16_t>(
          p | (b << 4) | (k << 7) | (t << 10) | (u << 13));
    }
    const TokenId tok = ms[i];
    if (tok < 0 || static_cast<std::size_t>(tok) >= bcSz) continue;
    const uint8_t c = bracketClass[static_cast<std::size_t>(tok)];
    if (c == 0) continue;
    switch (c) {
      case 1: ++p; break;
      case 2: if (--p < 0) bad = true; break;
      case 3: ++b; break;
      case 4: if (--b < 0) bad = true; break;
      case 5: ++k; break;
      case 6: if (--k < 0) bad = true; break;
      case 7: ++t; break;
      case 8: if (--t < 0) bad = true; break;
      case 9: ++u; break;
      case 10: if (--u < 0) bad = true; break;
      default: break;
    }
  }
}

void Database::ensureMinimizeCandIndex(const std::vector<uint8_t>& bracketClass,
                                       bool bracketMatchOn) {
  ensureAssertionIndex();
  if (minCandIdx_.ready && minCandIdx_.bracketMatchOn == bracketMatchOn) return;

  minCandIdx_.clear();
  minCandIdx_.bracketMatchOn = bracketMatchOn;
  const std::size_t nToks = static_cast<std::size_t>(numMathTokens);
  const uint8_t* isVar = tokenIsVar.data();
  const std::size_t isVarSz = tokenIsVar.size();
  auto isCon = [&](TokenId tok) noexcept {
    if (tok < 0 || static_cast<std::size_t>(tok) >= nToks) return false;
    const std::size_t ut = static_cast<std::size_t>(tok);
    return ut < isVarSz ? (isVar[ut] == 0) : (mathTokens[ut].tokenType == kTokCon);
  };

  struct RawInfo {
    StmtId stmt = 0;
    uint16_t minReplLen = 0;
    uint64_t conclMask = 0;
    uint64_t depthConclMask = 0;
    uint64_t eHypMask = 0;
    uint32_t conclOff = 0;
    uint16_t conclLen = 0;
    uint32_t eHypOff = 0;
    uint16_t eHypLen = 0;
    uint32_t cKeyOff = 0;
    uint16_t cKeyLen = 0;
    uint32_t eKeyOff = 0;
    uint16_t eKeyLen = 0;
  };

  std::vector<uint32_t> conFreq(nToks, 0);
  FlatHashMap<uint64_t, uint32_t> keyFreq;
  keyFreq.reserve(nToks * 4 + 16);
  std::vector<uint64_t> keyPool;
  std::vector<RawInfo> raws;
  raws.reserve(static_cast<std::size_t>(numStatements) / 2);

  std::vector<uint16_t> depths;
  std::vector<uint32_t> conSeen(nToks, 0);
  uint32_t conGen = 0;
  std::vector<uint64_t> tmpKeys;
  auto& consPool = minCandIdx_.consPool;
  minCandIdx_.stmtRunMeta.assign(static_cast<std::size_t>(numStatements) + 1, StmtRunMeta{});
  minCandIdx_.stmtDepthMask.assign(static_cast<std::size_t>(numStatements) + 1, 0);
  auto& runPool = minCandIdx_.runPool;

  for (StmtId s = 1; s <= numStatements; ++s) {
    const std::size_t us = static_cast<std::size_t>(s);
    const char stType = statements[us].type;
    if (stType != kStmtA && stType != kStmtP) continue;
    const auto& mi = stmtMatchInfo_[us];
    if (mi.minLen == 0 || mi.lacksDummyMap) continue;

    const auto reqHyps = reqHypSpan(s);
    const auto ms = mathSpan(s);
    computeBracketDepths(ms, bracketClass, bracketMatchOn, depths);

    // Build precomputed depth-aware ConstRunSkeleton for assertion s.
    StmtRunMeta srm;
    srm.runOff = static_cast<uint32_t>(runPool.size());
    uint32_t varRun = 0;
    std::size_t riIdx = 0;
    while (riIdx < ms.size()) {
      if (!isCon(ms[riIdx])) {
        ++varRun;
        ++srm.totalVars;
        ++riIdx;
      } else {
        const std::size_t start = riIdx;
        while (riIdx < ms.size() && isCon(ms[riIdx])) ++riIdx;
        const uint32_t rlen = static_cast<uint32_t>(riIdx - start);
        const uint16_t rdepth = bracketMatchOn ? depths[start] : kDepthUnknown;
        runPool.push_back(ConstRun{static_cast<uint32_t>(start), rlen, varRun, rdepth});
        srm.totalConsts += rlen;
        varRun = 0;
      }
    }
    srm.trailingVars = varRun;
    srm.runLen = static_cast<uint32_t>(runPool.size() - srm.runOff);
    srm.valid = 1;

    RawInfo ri;
    ri.stmt = s;
    ri.minReplLen = static_cast<uint16_t>(std::min<std::size_t>(1 + reqHyps.size(), 65535));
    ri.conclMask = mi.constMask;

    // Conclusion constants & (con, depth) keys.
    if (++conGen == 0) {
      std::fill(conSeen.begin(), conSeen.end(), 0);
      conGen = 1;
    }
    ri.conclOff = static_cast<uint32_t>(consPool.size());
    tmpKeys.clear();
    for (std::size_t i = 0; i < ms.size(); ++i) {
      const TokenId tok = ms[i];
      if (!isCon(tok)) continue;
      const std::size_t ut = static_cast<std::size_t>(tok);
      if (conSeen[ut] != conGen) {
        conSeen[ut] = conGen;
        consPool.push_back(tok);
        ++conFreq[ut];
      }
      const uint16_t d = depths[i];
      if (d != kDepthUnknown) {
        if (bracketMatchOn) ri.depthConclMask |= hashConDepthBit(tok, d);
        tmpKeys.push_back(packConDepthKey(tok, d));
      }
    }
    ri.conclLen = static_cast<uint16_t>(std::min<std::size_t>(consPool.size() - ri.conclOff, 65535));
    if (tmpKeys.size() > 1) {
      std::sort(tmpKeys.begin(), tmpKeys.end());
      tmpKeys.erase(std::unique(tmpKeys.begin(), tmpKeys.end()), tmpKeys.end());
    }
    ri.cKeyOff = static_cast<uint32_t>(keyPool.size());
    ri.cKeyLen = static_cast<uint16_t>(std::min<std::size_t>(tmpKeys.size(), 65535));
    keyPool.insert(keyPool.end(), tmpKeys.begin(), tmpKeys.begin() + ri.cKeyLen);
    minCandIdx_.stmtRunMeta[us] = srm;
    minCandIdx_.stmtDepthMask[us] = ri.depthConclMask;
    for (std::size_t i = 0; i < ri.cKeyLen; ++i) {
      ++keyFreq[tmpKeys[i]];
    }

    // $e hypothesis constants & (con, depth) keys.
    if (++conGen == 0) {
      std::fill(conSeen.begin(), conSeen.end(), 0);
      conGen = 1;
    }
    ri.eHypOff = static_cast<uint32_t>(consPool.size());
    tmpKeys.clear();
    for (StmtId h : reqHyps) {
      if (statements[static_cast<std::size_t>(h)].type != kStmtE) continue;
      const auto hms = mathSpan(h);
      computeBracketDepths(hms, bracketClass, bracketMatchOn, depths);
      for (std::size_t i = 0; i < hms.size(); ++i) {
        const TokenId tok = hms[i];
        if (!isCon(tok)) continue;
        const std::size_t ut = static_cast<std::size_t>(tok);
        if (conSeen[ut] != conGen) {
          conSeen[ut] = conGen;
          consPool.push_back(tok);
          ri.eHypMask |= uint64_t{1} << (static_cast<uint64_t>(tok) & 63U);
        }
        const uint16_t d = depths[i];
        if (d != kDepthUnknown) {
          tmpKeys.push_back(packConDepthKey(tok, d));
        }
      }
    }
    ri.eHypLen = static_cast<uint16_t>(std::min<std::size_t>(consPool.size() - ri.eHypOff, 65535));
    if (tmpKeys.size() > 1) {
      std::sort(tmpKeys.begin(), tmpKeys.end());
      tmpKeys.erase(std::unique(tmpKeys.begin(), tmpKeys.end()), tmpKeys.end());
    }
    ri.eKeyOff = static_cast<uint32_t>(keyPool.size());
    ri.eKeyLen = static_cast<uint16_t>(std::min<std::size_t>(tmpKeys.size(), 65535));
    keyPool.insert(keyPool.end(), tmpKeys.begin(), tmpKeys.begin() + ri.eKeyLen);
    for (std::size_t i = 0; i < ri.eKeyLen; ++i) {
      ++keyFreq[tmpKeys[i]];
    }

    raws.push_back(ri);
  }

  // Assign each assertion to exactly one disjoint bucket keyed by its rarest (con, depth).
  for (const RawInfo& ri : raws) {
    bool hasBest = false;
    uint64_t bestKey = 0;
    uint32_t bestFreq = UINT32_MAX;
    uint8_t bestFromE = 0;

    for (std::size_t i = 0; i < ri.cKeyLen; ++i) {
      const uint64_t key = keyPool[ri.cKeyOff + i];
      const uint32_t f = keyFreq[key];
      if (!hasBest || f < bestFreq) {
        hasBest = true;
        bestKey = key;
        bestFreq = f;
        bestFromE = 0;
      }
    }
    for (std::size_t i = 0; i < ri.eKeyLen; ++i) {
      const uint64_t key = keyPool[ri.eKeyOff + i];
      const uint32_t f = keyFreq[key];
      if (!hasBest || f < bestFreq) {
        hasBest = true;
        bestKey = key;
        bestFreq = f;
        bestFromE = 1;
      }
    }

    const TokenId bestTok = hasBest ? static_cast<TokenId>(bestKey >> 16) : -1;
    TokenId rareCon2 = -1;
    uint32_t rc2Freq = UINT32_MAX;
    for (std::size_t i = 0; i < ri.conclLen; ++i) {
      const TokenId tok = consPool[ri.conclOff + i];
      if (bestFromE == 0 && tok == bestTok) continue;
      const uint32_t f = conFreq[static_cast<std::size_t>(tok)];
      if (f < rc2Freq) {
        rc2Freq = f;
        rareCon2 = tok;
      }
    }
    TokenId rareECon = -1;
    uint32_t reFreq = UINT32_MAX;
    for (std::size_t i = 0; i < ri.eHypLen; ++i) {
      const TokenId tok = consPool[ri.eHypOff + i];
      if (bestFromE == 1 && tok == bestTok) continue;
      const uint32_t f = conFreq[static_cast<std::size_t>(tok)];
      if (f < reFreq) {
        reFreq = f;
        rareECon = tok;
      }
    }

    CandEntry entry;
    entry.conclMask = ri.conclMask;
    entry.depthConclMask = ri.depthConclMask;
    entry.eHypMask = ri.eHypMask;
    entry.stmt = ri.stmt;
    entry.rareCon2 = rareCon2;
    entry.rareECon = rareECon;
    entry.conclConsOff = ri.conclOff;
    entry.eHypConsOff = ri.eHypOff;
    entry.conclConsLen = ri.conclLen;
    entry.eHypConsLen = ri.eHypLen;
    entry.minReplLen = ri.minReplLen;
    entry.keyFromEHyp = bestFromE;

    if (!hasBest) {
      minCandIdx_.fallback.push_back(entry);
    } else {
      auto it = minCandIdx_.keyToBucket.find(bestKey);
      uint32_t bid = 0;
      if (it == minCandIdx_.keyToBucket.end()) {
        bid = static_cast<uint32_t>(minCandIdx_.buckets.size());
        minCandIdx_.keyToBucket.emplace(bestKey, bid);
        minCandIdx_.buckets.emplace_back();
      } else {
        bid = it->second;
      }
      minCandIdx_.buckets[bid].push_back(entry);
    }
  }

  minCandIdx_.ready = true;
}

void Database::resetMarkupCache() {
  markupCacheInit_ = false;
  commentSearched_.clear();
  proofDiscouraged_.clear();
  usageDiscouraged_.clear();
}

void Database::setMathString(StmtId stmt, std::span<const TokenId> tokens) {
  if (assertIndexReady_) invalidateAssertionIndex();
  Statement& s = statements[static_cast<std::size_t>(stmt)];
  s.mathOffset = static_cast<uint32_t>(mathPool.size());
  s.mathLen = static_cast<uint32_t>(tokens.size());
  mathPool.insert(mathPool.end(), tokens.begin(), tokens.end());
}

void Database::setReqHypList(StmtId stmt, std::span<const StmtId> hyps) {
  Statement& s = statements[static_cast<std::size_t>(stmt)];
  s.reqHypOffset = static_cast<uint32_t>(reqHypPool.size());
  s.reqHypLen = static_cast<uint32_t>(hyps.size());
  reqHypPool.insert(reqHypPool.end(), hyps.begin(), hyps.end());
}

void Database::setReqVarList(StmtId stmt, std::span<const TokenId> vars) {
  Statement& s = statements[static_cast<std::size_t>(stmt)];
  s.reqVarOffset = static_cast<uint32_t>(reqVarPool.size());
  s.reqVarLen = static_cast<uint32_t>(vars.size());
  reqVarPool.insert(reqVarPool.end(), vars.begin(), vars.end());
}

void Database::setReqDisjVars(StmtId stmt, std::span<const TokenId> disjA,
                              std::span<const TokenId> disjB,
                              std::span<const StmtId> disjStmt) {
  Statement& s = statements[static_cast<std::size_t>(stmt)];
  s.reqDisjOffset = static_cast<uint32_t>(reqDisjAPool.size());
  s.reqDisjLen = static_cast<uint32_t>(disjA.size());
  reqDisjAPool.insert(reqDisjAPool.end(), disjA.begin(), disjA.end());
  reqDisjBPool.insert(reqDisjBPool.end(), disjB.begin(), disjB.end());
  StatementMeta& m = stmtMeta[static_cast<std::size_t>(stmt)];
  m.reqDisjVarsStmt.assign(disjStmt.begin(), disjStmt.end());
}

void Database::declareDummyVars(TokenId numNewVars) {
  if (numNewVars <= 0) return;
  const std::size_t needed = static_cast<std::size_t>(dummyVarBase + dummyVars + numNewVars + 1);
  if (mathTokens.size() < needed) {
    mathTokens.resize(needed);
  }
  for (TokenId i = 0; i < numNewVars; ++i) {
    ++dummyVars;
    const TokenId idx = dummyVarBase + dummyVars;
    MathToken& tok = mathTokens[static_cast<std::size_t>(idx)];
    tok.tokenName = "$" + std::to_string(dummyVars);
    tok.tokenType = kTokVar;
    tok.active = false;
    tok.scope = 0;
    tok.tmp = 0;
    tok.statement = 0;
    tok.endStatement = numStatements;
  }
}

StmtId Database::lookupLabel(std::string_view label) const noexcept {
  if (hasDuplicateLabels) {
    auto dit = dupAssertionLabelMap.find(label);
    if (dit != dupAssertionLabelMap.end()) return dit->second;
  }
  auto it = allLabelMap.find(label);
  if (it == allLabelMap.end()) return -1;
  const char t = statements[static_cast<std::size_t>(it->second)].type;
  return (t == kStmtA || t == kStmtP) ? it->second : -1;
}

StmtId Database::lookupAnyLabel(std::string_view label) const noexcept {
  auto it = allLabelMap.find(label);
  return it == allLabelMap.end() ? -1 : it->second;
}

bool Database::hasAnyLabel(std::string_view label) const noexcept {
  return allLabelMap.find(label) != allLabelMap.end();
}

std::vector<StmtId> Database::getOptHypList(StmtId stmt) const {
  std::vector<StmtId> out;
  if (stmt < 1 || stmt > numStatements) return out;
  const auto req = reqHypSpan(stmt);
  for (StmtId h : allFStmts) {
    if (h >= stmt) break;
    if (!isStmtActiveAt(h, stmt)) continue;
    if (!std::binary_search(req.begin(), req.end(), h)) {
      out.push_back(h);
    }
  }
  return out;
}

std::vector<TokenId> Database::getOptVarList(StmtId stmt) const {
  std::vector<TokenId> out;
  if (stmt < 1 || stmt > numStatements) return out;
  const auto req = reqVarSpan(stmt);
  for (const auto& vd : allVDecls) {
    if (vd.declStmt >= stmt) break;
    if (vd.beginScopeStmt != 0) {
      const StmtId endScope =
          statements[static_cast<std::size_t>(vd.beginScopeStmt)].endScopeStmt;
      if (endScope != 0 && stmt >= endScope) continue;
    }
    if (std::find(req.begin(), req.end(), vd.tokenNum) != req.end()) continue;
    if (std::find(out.begin(), out.end(), vd.tokenNum) != out.end()) continue;
    out.push_back(vd.tokenNum);
  }
  return out;
}

bool Database::matchesLabelList(std::string_view testString, std::string_view pattern,
                                char wildCard, char oneCharWildCard) const {
  if (wildCard == '*' && pattern == "*") return true;
  if (pattern.find(',') == std::string_view::npos) {
    return matchesLabel(testString, pattern, wildCard, oneCharWildCard);
  }
  const long entries = numEntries(pattern);
  for (long i = 1; i <= entries; ++i) {
    if (matchesLabel(testString, entryView(i, pattern), wildCard, oneCharWildCard)) {
      return true;
    }
  }
  return false;
}

bool Database::matchesLabel(std::string_view testString, std::string_view pattern,
                            char wildCard, char oneCharWildCard) const {
  if (wildCard == '*') {
    const std::size_t tilde = pattern.find('~');
    if (tilde != std::string_view::npos) {
      const StmtId s1 = (tilde == 0) ? 1 : lookupLabel(pattern.substr(0, tilde));
      const StmtId s2 = lookupLabel(testString);
      const StmtId s3 = (tilde + 1 == pattern.size())
                            ? numStatements
                            : lookupLabel(pattern.substr(tilde + 1));
      return s1 >= 1 && s2 >= 1 && s3 >= 1 && s1 <= s2 && s2 <= s3;
    }
    if (!pattern.empty() && pattern[0] == '#') {
      const StmtId s1 = static_cast<StmtId>(val(pattern.substr(1)));
      if (s1 < 1 || s1 > numStatements) return false;
      return stmtMeta[static_cast<std::size_t>(s1)].labelName == testString;
    }
    if (!pattern.empty() && pattern[0] == '@') {
      const StmtId s1 = lookupLabel(testString);
      if (s1 < 1) return false;
      const int32_t pink = static_cast<int32_t>(val(pattern.substr(1)));
      return stmtMeta[static_cast<std::size_t>(s1)].pinkNumber == pink;
    }
    if (pattern == "=") {
      return proveStatement == lookupLabel(testString);
    }
    if (pattern == "%") {
      const StmtId s1 = lookupLabel(testString);
      if (s1 > 0 && statements[static_cast<std::size_t>(s1)].type == kStmtP) {
        return stmtMeta[static_cast<std::size_t>(s1)].proofSection.changed;
      }
      return false;
    }
  }
  return wildcardMatch(testString, pattern, wildCard, oneCharWildCard);
}

std::string Database::cvtMToString(std::span<const TokenId> s) const {
  if (s.empty()) return {};
  std::size_t total = s.size() - 1;  // spaces
  for (TokenId tok : s) {
    if (tok >= 0 && static_cast<std::size_t>(tok) < mathTokens.size()) {
      total += mathTokens[static_cast<std::size_t>(tok)].tokenName.size();
    }
  }
  std::string out;
  out.reserve(total);
  for (std::size_t i = 0; i < s.size(); ++i) {
    if (i > 0) out.push_back(' ');
    const TokenId tok = s[i];
    if (tok >= 0 && static_cast<std::size_t>(tok) < mathTokens.size()) {
      out += mathTokens[static_cast<std::size_t>(tok)].tokenName;
    }
  }
  return out;
}

std::string Database::cvtRToString(std::span<const StmtId> proof, bool explicitTargets,
                                   StmtId statemNum, ConsoleIO& io) const {
  const std::size_t plen = proof.size();
  std::vector<StmtId> targetHyps;
  if (explicitTargets) {
    if (statemNum <= 0) io.bug(1388);
    targetHyps = getTargetHyp(proof, statemNum, io);
  }

  // Collect steps referenced by local labels.
  std::unordered_set<StmtId> localLabelSet;
  for (std::size_t step = 0; step < plen; ++step) {
    const StmtId stmt = proof[step];
    if (stmt <= -1000) {
      localLabelSet.insert(-1000 - stmt);
    }
  }

  std::vector<long> localLabelNames(plen, 0);
  long nextLocNum = 1;
  std::string out;
  out.reserve(plen * 8);

  for (std::size_t step = 0; step < plen; ++step) {
    if (step > 0) out.push_back(' ');
    const StmtId stmt = proof[step];
    if (explicitTargets && step < targetHyps.size()) {
      const StmtId tgt = targetHyps[step];
      if (tgt <= 0) io.bug(1390);
      out += stmtMeta[static_cast<std::size_t>(tgt)].labelName;
      out.push_back('=');
    }
    if (stmt < 0) {
      if (stmt <= -1000) {
        const StmtId ref = -1000 - stmt;
        if (ref >= 0 && static_cast<std::size_t>(ref) < plen &&
            localLabelNames[static_cast<std::size_t>(ref)] > 0) {
          out += std::to_string(localLabelNames[static_cast<std::size_t>(ref)]);
        } else {
          out += "?";
        }
      } else {
        out.push_back(static_cast<char>(-stmt));
      }
    } else {
      if (localLabelSet.count(static_cast<StmtId>(step)) > 0) {
        const long num = nextLocNum++;
        localLabelNames[step] = num;
        out += std::to_string(num);
        out.push_back(':');
      }
      if (stmt >= 1 && stmt <= numStatements) {
        out += stmtMeta[static_cast<std::size_t>(stmt)].labelName;
      } else {
        out.push_back('?');
      }
    }
  }
  return out;
}

std::vector<TokenId> Database::extractVars(std::span<const TokenId> m) const {
  std::vector<TokenId> vars;
  for (TokenId tok : m) {
    if (tok >= 0 && static_cast<std::size_t>(tok) < mathTokens.size() &&
        mathTokens[static_cast<std::size_t>(tok)].tokenType == kTokVar) {
      if (std::find(vars.begin(), vars.end(), tok) == vars.end()) {
        vars.push_back(tok);
      }
    }
  }
  return vars;
}

std::vector<TokenId> Database::setUnion(std::span<const TokenId> a,
                                        std::span<const TokenId> b) const {
  std::vector<TokenId> out(a.begin(), a.end());
  for (TokenId x : b) {
    if (std::find(out.begin(), out.end(), x) == out.end()) {
      out.push_back(x);
    }
  }
  return out;
}

std::vector<TokenId> Database::setIntersection(std::span<const TokenId> a,
                                               std::span<const TokenId> b) const {
  std::vector<TokenId> out;
  for (TokenId x : a) {
    if (std::find(b.begin(), b.end(), x) != b.end() &&
        std::find(out.begin(), out.end(), x) == out.end()) {
      out.push_back(x);
    }
  }
  return out;
}

std::vector<TokenId> Database::setMinus(std::span<const TokenId> a,
                                        std::span<const TokenId> b) const {
  std::vector<TokenId> out;
  for (TokenId x : a) {
    if (std::find(b.begin(), b.end(), x) == b.end() &&
        std::find(out.begin(), out.end(), x) == out.end()) {
      out.push_back(x);
    }
  }
  return out;
}

long Database::getSubproofLen(std::span<const StmtId> proof, long step, ConsoleIO& io) const {
  if (step < 0) io.bug(1329);
  if (static_cast<std::size_t>(step) >= proof.size()) io.bug(1329);
  long remaining = 1;
  long cur = step;
  while (remaining > 0) {
    if (cur < 0) {
      io.bug(1329);
      return step + 1;
    }
    const StmtId stmt = proof[static_cast<std::size_t>(cur)];
    if (stmt > 0) {
      const Statement& s = statements[static_cast<std::size_t>(stmt)];
      if (s.type == kStmtA || s.type == kStmtP) {
        remaining += static_cast<long>(s.reqHypLen);
      }
    }
    --remaining;
    --cur;
  }
  return step - cur;
}

namespace {

void fillIndentation(const Database& db, std::span<const StmtId> proof,
                     std::size_t start, std::size_t len, long level,
                     std::vector<long>& out, ConsoleIO& io) {
  if (len == 0) return;
  const std::size_t endIdx = start + len - 1;
  const StmtId stmt = proof[endIdx];
  out[endIdx] = level;
  if (stmt < 0) {
    if (len != 1) io.bug(1330);
    return;
  }
  const Statement& s = db.statements[static_cast<std::size_t>(stmt)];
  if (s.type == kStmtF || s.type == kStmtE) {
    if (len != 1) io.bug(1331);
    return;
  }
  if (s.type != kStmtA && s.type != kStmtP) io.bug(1332);
  long pos = static_cast<long>(endIdx) - 1;
  for (uint32_t i = 0; i < s.reqHypLen; ++i) {
    const long splen = db.getSubproofLen(proof, pos, io);
    const std::size_t subStart = static_cast<std::size_t>(pos - splen + 1);
    fillIndentation(db, proof, subStart, static_cast<std::size_t>(splen), level + 1, out, io);
    pos -= splen;
  }
  if (pos != static_cast<long>(start) - 1) io.bug(333);
}

void fillEssential(const Database& db, std::span<const StmtId> proof,
                   std::size_t start, std::size_t len,
                   std::vector<char>& out, ConsoleIO& io) {
  if (len == 0) io.bug(1343);
  const std::size_t endIdx = start + len - 1;
  const StmtId stmt = proof[endIdx];
  out[endIdx] = 1;
  if (stmt < 0) {
    if (len != 1) io.bug(1334);
    if (stmt != kProofUnknown && stmt > -1000) io.bug(1335);
    return;
  }
  const Statement& s = db.statements[static_cast<std::size_t>(stmt)];
  if (s.type == kStmtF || s.type == kStmtE) {
    if (len != 1) io.bug(1336);
    return;
  }
  if (s.type != kStmtA && s.type != kStmtP) io.bug(1337);
  const auto hyps = db.reqHypSpan(stmt);
  long pos = static_cast<long>(endIdx) - 1;
  for (std::size_t i = 0; i < hyps.size(); ++i) {
    const long splen = db.getSubproofLen(proof, pos, io);
    const StmtId hypStmt = hyps[hyps.size() - i - 1];
    if (db.statements[static_cast<std::size_t>(hypStmt)].type == kStmtE) {
      const std::size_t subStart = static_cast<std::size_t>(pos - splen + 1);
      fillEssential(db, proof, subStart, static_cast<std::size_t>(splen), out, io);
    }
    pos -= splen;
  }
  if (pos != static_cast<long>(start) - 1) io.bug(1338);
}

void fillTargetHyp(const Database& db, std::span<const StmtId> proof,
                   std::size_t start, std::size_t len, StmtId statemNum,
                   std::vector<StmtId>& out, ConsoleIO& io) {
  if (len == 0) return;
  const std::size_t endIdx = start + len - 1;
  const StmtId stmt = proof[endIdx];
  if (statemNum != 0) out[endIdx] = statemNum;
  if (stmt < 0) {
    if (len != 1) io.bug(1339);
    if (stmt != kProofUnknown) io.bug(1340);
    return;
  }
  const Statement& s = db.statements[static_cast<std::size_t>(stmt)];
  if (s.type == kStmtF || s.type == kStmtE) {
    if (len != 1) io.bug(1341);
    return;
  }
  if (s.type != kStmtA && s.type != kStmtP) io.bug(1342);
  const auto hyps = db.reqHypSpan(stmt);
  long pos = static_cast<long>(endIdx) - 1;
  for (std::size_t i = 0; i < hyps.size(); ++i) {
    const long splen = db.getSubproofLen(proof, pos, io);
    const StmtId hypStmt = hyps[hyps.size() - i - 1];
    if (splen > 1) {
      const std::size_t subStart = static_cast<std::size_t>(pos - splen + 1);
      fillTargetHyp(db, proof, subStart, static_cast<std::size_t>(splen), hypStmt, out, io);
    } else {
      out[static_cast<std::size_t>(pos)] = hypStmt;
    }
    pos -= splen;
  }
  if (pos != static_cast<long>(start) - 1) io.bug(343);
}

}  // namespace

std::vector<long> Database::getIndentation(std::span<const StmtId> proof,
                                           long startingLevel, ConsoleIO& io) const {
  std::vector<long> out(proof.size(), 0);
  if (!proof.empty()) {
    fillIndentation(*this, proof, 0, proof.size(), startingLevel, out, io);
  }
  return out;
}

std::vector<char> Database::getEssential(std::span<const StmtId> proof, ConsoleIO& io) const {
  std::vector<char> out(proof.size(), 0);
  if (!proof.empty()) {
    fillEssential(*this, proof, 0, proof.size(), out, io);
  }
  return out;
}

std::vector<StmtId> Database::getTargetHyp(std::span<const StmtId> proof,
                                           StmtId statemNum, ConsoleIO& io) const {
  std::vector<StmtId> out(proof.size(), 0);
  if (!proof.empty()) {
    fillTargetHyp(*this, proof, 0, proof.size(), statemNum, out, io);
  }
  return out;
}

long Database::getSourceIndentation(StmtId statemNum) const {
  const std::string_view sec = stmtMeta[static_cast<std::size_t>(statemNum)].labelSection.view(sourceBuf);
  if (sec.empty()) return 0;
  std::size_t idx = sec.size();
  while (idx > 0 && sec[idx - 1] != '\n') --idx;
  long indent = 0;
  while (idx < sec.size() && sec[idx] == ' ') {
    ++indent;
    ++idx;
  }
  return indent;
}

std::string Database::getDescription(StmtId statemNum) const {
  const std::string_view sec = stmtMeta[static_cast<std::size_t>(statemNum)].labelSection.view(sourceBuf);
  const long p1 = rinstr(sec, "$(");
  const long p2 = rinstr(sec, "$)");
  if (p1 == 0 || p2 == 0 || p2 < p1) return {};
  return edit(segView(sec, p1 + 2, p2 - 1),
              EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks);
}

std::string Database::getDescriptionAndLabel(StmtId stmt) const {
  const std::string_view sec = stmtMeta[static_cast<std::size_t>(stmt)].labelSection.view(sourceBuf);
  const long p1 = rinstr(sec, "$(");
  const long p2 = rinstr(sec, "$)");
  if (p1 == 0 || p2 == 0 || p2 < p1) return std::string(sec);
  std::size_t start = static_cast<std::size_t>(p1 - 1);
  while (start > 0 && (sec[start - 1] == ' ' || sec[start - 1] == '\n')) --start;
  std::string_view res = sec.substr(start);
  bool drop = false;
  if (res.find("\n-.-.") != std::string_view::npos ||
      res.find("\n=-=-") != std::string_view::npos ||
      res.find("\n#*#*") != std::string_view::npos ||
      res.find("\n####") != std::string_view::npos ||
      res.find("$[") != std::string_view::npos ||
      res.find("$j") != std::string_view::npos) {
    drop = true;
  }
  if (drop) {
    const long closePos = rinstr(res, "$)");
    if (closePos > 0) {
      res = rightView(res, closePos + 2);
    }
  }
  return std::string(res);
}

bool Database::getMarkupFlag(StmtId statemNum, char mode) {
  if (mode == kMarkupReset) {
    resetMarkupCache();
    return false;
  }
  if (!markupCacheInit_) {
    markupCacheInit_ = true;
    if (proofDiscouragedMarkup.empty()) proofDiscouragedMarkup = kProofDiscouragedMarkup;
    if (usageDiscouragedMarkup.empty()) usageDiscouragedMarkup = kUsageDiscouragedMarkup;
    const std::size_t sz = static_cast<std::size_t>(numStatements) + 1;
    commentSearched_.assign(sz, 0);
    proofDiscouraged_.assign(sz, 0);
    usageDiscouraged_.assign(sz, 0);
  }
  if (statemNum < 1 || statemNum > numStatements) return false;
  const std::size_t idx = static_cast<std::size_t>(statemNum);
  if (!commentSearched_[idx]) {
    const char type = statements[idx].type;
    if (type == kStmtA || type == kStmtP) {
      if (proofDiscouragedMarkup == kProofDiscouragedMarkup &&
          usageDiscouragedMarkup == kUsageDiscouragedMarkup &&
          stmtMeta[idx].labelSection.view(sourceBuf).find("discouraged") == std::string_view::npos) {
        proofDiscouraged_[idx] = 0;
        usageDiscouraged_[idx] = 0;
      } else {
        std::string descr = getDescription(statemNum);
        descr = edit(descr, EditFlags::kDiscardCtrl | EditFlags::kDiscardLeadingBlanks |
                                EditFlags::kReduceBlanks | EditFlags::kDiscardTrailingBlanks);
        proofDiscouraged_[idx] = (descr.find(proofDiscouragedMarkup) != std::string::npos) ? 1 : 0;
        usageDiscouraged_[idx] = (descr.find(usageDiscouragedMarkup) != std::string::npos) ? 1 : 0;
      }
    }
    commentSearched_[idx] = 1;
  }
  if (mode == kMarkupProofDiscouraged) return proofDiscouraged_[idx] != 0;
  if (mode == kMarkupUsageDiscouraged) return usageDiscouraged_[idx] != 0;
  return false;
}

void Database::getProofDate(StmtId stmtNum, std::string& date1, std::string& date2) const {
  date1.clear();
  date2.clear();
  if (stmtNum < 0 || stmtNum > numStatements) return;
  const std::string_view nextSec =
      stmtMeta[static_cast<std::size_t>(stmtNum + 1)].labelSection.view(sourceBuf);
  std::string compact = edit(nextSec, EditFlags::kDiscardAllBlanks);
  const long p1 = instr(1, compact, "$([");
  const long p2 = (p1 > 0) ? instr(p1, compact, "]$)") : 0;
  if (p1 > 0 && p2 > 0) {
    date1 = seg(compact, p1 + 3, p2 - 1);
    const long p3 = instr(p2, compact, "$([");
    const long p4 = (p3 > 0) ? instr(p3, compact, "]$)") : 0;
    if (p3 > 0 && p4 > 0) {
      date2 = seg(compact, p3 + 3, p4 - 1);
    }
  }
}

void Database::ensureMarkupCache() {
  if (!markupCacheInit_) {
    markupCacheInit_ = true;
    if (proofDiscouragedMarkup.empty()) proofDiscouragedMarkup = kProofDiscouragedMarkup;
    if (usageDiscouragedMarkup.empty()) usageDiscouragedMarkup = kUsageDiscouragedMarkup;
    const std::size_t sz = static_cast<std::size_t>(numStatements) + 1;
    commentSearched_.assign(sz, 0);
    proofDiscouraged_.assign(sz, 0);
    usageDiscouraged_.assign(sz, 0);
  }
}

void Database::ensureContribCache() {
  if (!contribCacheInit_) {
    contribCacheInit_ = true;
    const std::size_t sz = static_cast<std::size_t>(numStatements) + 1;
    contribList_.assign(sz, "");
    contribDateList_.assign(sz, "");
    reviserList_.assign(sz, "");
    reviseDateList_.assign(sz, "");
    shortenerList_.assign(sz, "");
    shortenDateList_.assign(sz, "");
    mostRecentDateList_.assign(sz, "");
    contribErrList_.assign(sz, 0);
  }
}

bool Database::checkContribFast(StmtId stmtNum, std::string_view descrRaw, bool dateCheck,
                                std::string& outMostRecent, bool& outDefaultContrib,
                                bool& outDefaultReviser) {
  static constexpr std::string_view kContribMatch = "(Contributed by ";
  static constexpr std::string_view kReviseMatch = "(Revised by ";
  static constexpr std::string_view kShortenMatch = "(Proof shortened by ";
  const std::size_t idx = static_cast<std::size_t>(stmtNum);

  std::string descr(descrRaw);
  for (char& c : descr) {
    if (c == '\n') c = ' ';
  }
  descr = edit(descr, EditFlags::kDiscardLeadingBlanks | EditFlags::kReduceBlanks |
                          EditFlags::kDiscardTrailingBlanks);

  auto extractField = [&](std::string_view tag, std::string& who, std::string& dt,
                          long& tagPos, bool last) -> bool {
    who.clear();
    dt.clear();
    tagPos = last ? rinstr(descr, tag) : instr(1, descr, tag);
    if (tagPos == 0) return false;
    const long comma = instr(tagPos + static_cast<long>(tag.size()), descr, ",");
    const long close = instr(tagPos + static_cast<long>(tag.size()), descr, ".)");
    if (comma == 0 || close == 0 || comma > close) {
      return true;  // malformed
    }
    who = edit(segView(descr, tagPos + static_cast<long>(tag.size()), comma - 1),
               EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks);
    dt = edit(segView(descr, comma + 1, close - 1),
              EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks);
    return false;
  };

  long cStart = 0, rStart = 0, sStart = 0;
  std::string cWho, cDate, rWho, rDate, sWho, sDate;
  bool err = false;
  err |= extractField(kContribMatch, cWho, cDate, cStart, false);
  err |= extractField(kReviseMatch, rWho, rDate, rStart, true);
  err |= extractField(kShortenMatch, sWho, sDate, sStart, true);

  std::string mostRecent = cDate;
  if (compareDates(mostRecent, rDate) == -1) mostRecent = rDate;
  if (compareDates(mostRecent, sDate) == -1) mostRecent = sDate;

  contribList_[idx] = cWho;
  contribDateList_[idx] = cDate;
  reviserList_[idx] = rWho;
  reviseDateList_[idx] = rDate;
  shortenerList_[idx] = sWho;
  shortenDateList_[idx] = sDate;
  mostRecentDateList_[idx] = mostRecent;

  outDefaultContrib = (cWho == kDefaultContributor);
  outDefaultReviser = (rWho == kDefaultContributor);
  outMostRecent = std::move(mostRecent);

  if (dateCheck) {
    const char stType = statements[idx].type;
    const std::string& lbl = stmtMeta[idx].labelName;
    if (!(stType == kStmtA && !startsWith(lbl, "df-") && !startsWith(lbl, "ax-"))) {
      if (cStart == 0) err = true;
      if (!err && instr(cStart + 1, descr, kContribMatch) != 0) err = true;
      if (!err && (cWho.find(',') != std::string::npos ||
                   rWho.find(',') != std::string::npos ||
                   sWho.find(',') != std::string::npos)) {
        err = true;
      }
      auto badDate = [](std::string_view dt) {
        if (dt.empty()) return false;
        long dd = 0, mmm = 0, yyyy = 0;
        return parseDate(dt, dd, mmm, yyyy) || buildDate(dd, mmm, yyyy) != dt;
      };
      if (!err && (badDate(cDate) || badDate(rDate) || badDate(sDate))) err = true;
      if (!err && !cDate.empty() &&
          ((!rDate.empty() && compareDates(cDate, rDate) != -1) ||
           (!sDate.empty() && compareDates(cDate, sDate) != -1))) {
        err = true;
      }
      if (!err && !rDate.empty() && !sDate.empty()) {
        const int cmp = compareDates(rDate, sDate);
        if ((rStart < sStart && cmp == 1) || (rStart > sStart && cmp == -1)) err = true;
      }
    }
    contribErrList_[idx] = err ? 2 : 1;
  } else {
    contribErrList_[idx] = err ? 2 : 1;
  }
  return !err;
}

std::string Database::getContrib(StmtId stmtNum, char mode, ConsoleIO& io) {
  static constexpr std::string_view kContribMatch = "(Contributed by ";
  static constexpr std::string_view kReviseMatch = "(Revised by ";
  static constexpr std::string_view kShortenMatch = "(Proof shortened by ";

  if (mode == kGcReset) {
    contribCacheInit_ = false;
    contribList_.clear();
    contribDateList_.clear();
    reviserList_.clear();
    reviseDateList_.clear();
    shortenerList_.clear();
    shortenDateList_.clear();
    mostRecentDateList_.clear();
    contribErrList_.clear();
    contribNormStmt_ = 0;
    contribNorm_.clear();
    return {};
  }

  if (!contribCacheInit_) {
    contribCacheInit_ = true;
    const std::size_t sz = static_cast<std::size_t>(numStatements) + 1;
    contribList_.assign(sz, "");
    contribDateList_.assign(sz, "");
    reviserList_.assign(sz, "");
    reviseDateList_.assign(sz, "");
    shortenerList_.assign(sz, "");
    shortenDateList_.assign(sz, "");
    mostRecentDateList_.assign(sz, "");
    contribErrList_.assign(sz, 0);
  }

  if (stmtNum < 1 || stmtNum > numStatements) io.bug(1394);
  const std::size_t idx = static_cast<std::size_t>(stmtNum);

  if (mode == kGcResetStmt) {
    contribErrList_[idx] = 0;
    if (contribNormStmt_ == stmtNum) {
      contribNormStmt_ = 0;
      contribNorm_.clear();
    }
    return {};
  }

  const bool needCheck = (mode == kGcErrorCheckSilent || mode == kGcErrorCheckPrint);
  if (contribErrList_[idx] == 0 || needCheck) {
    std::string descr;
    if (contribNormStmt_ == stmtNum) {
      descr = contribNorm_;
    } else {
      descr = getDescription(stmtNum);
      // Replace LF with space and collapse spaces
      for (char& c : descr) {
        if (c == '\n') c = ' ';
      }
      descr = edit(descr, EditFlags::kDiscardLeadingBlanks | EditFlags::kReduceBlanks |
                              EditFlags::kDiscardTrailingBlanks);
      contribNorm_ = descr;
      contribNormStmt_ = stmtNum;
    }

    auto extractField = [&](std::string_view tag, std::string& who, std::string& dt,
                            long& tagPos, bool last) -> bool {
      who.clear();
      dt.clear();
      tagPos = last ? rinstr(descr, tag) : instr(1, descr, tag);
      if (tagPos == 0) return false;
      const long comma = instr(tagPos + static_cast<long>(tag.size()), descr, ",");
      const long close = instr(tagPos + static_cast<long>(tag.size()), descr, ".)");
      if (comma == 0 || close == 0 || comma > close) {
        return true;  // malformed
      }
      who = edit(segView(descr, tagPos + static_cast<long>(tag.size()), comma - 1),
                 EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks);
      dt = edit(segView(descr, comma + 1, close - 1),
                EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks);
      return false;
    };

    long cStart = 0, rStart = 0, sStart = 0;
    std::string cWho, cDate, rWho, rDate, sWho, sDate;
    bool err = false;
    err |= extractField(kContribMatch, cWho, cDate, cStart, false);
    err |= extractField(kReviseMatch, rWho, rDate, rStart, true);
    err |= extractField(kShortenMatch, sWho, sDate, sStart, true);

    std::string mostRecent = cDate;
    if (compareDates(mostRecent, rDate) == -1) mostRecent = rDate;
    if (compareDates(mostRecent, sDate) == -1) mostRecent = sDate;

    contribList_[idx] = cWho;
    contribDateList_[idx] = cDate;
    reviserList_[idx] = rWho;
    reviseDateList_[idx] = rDate;
    shortenerList_[idx] = sWho;
    shortenDateList_[idx] = sDate;
    mostRecentDateList_[idx] = mostRecent;

    if (needCheck) {
      const char stType = statements[idx].type;
      const std::string& lbl = stmtMeta[idx].labelName;
      // Skip syntax $a statements (convention matching src/mmdata.c).
      if (!(stType == kStmtA && !startsWith(lbl, "df-") && !startsWith(lbl, "ax-"))) {
        if (cStart == 0) {
          err = true;
          if (mode == kGcErrorCheckPrint) {
            io.printLongLine(
                "?Warning: There is no \"" +
                    edit(kContribMatch,
                         EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks) +
                    "...)\" in the comment above statement " +
                    std::to_string(stmtNum) + ", label \"" + lbl + "\".",
                "    ", " ");
          }
        }
        if (cStart != 0 && instr(cStart + 1, descr, kContribMatch) != 0) {
          err = true;
          if (mode == kGcErrorCheckPrint) {
            io.printLongLine(
                "?Warning: There is more than one \"" +
                    edit(kContribMatch,
                         EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks) +
                    "...)\" in the comment above statement " +
                    std::to_string(stmtNum) + ", label \"" + lbl + "\".",
                "    ", " ");
          }
        }
        auto checkComma = [&](std::string_view who, std::string_view label) {
          if (who.find(',') != std::string_view::npos) {
            err = true;
            if (mode == kGcErrorCheckPrint) {
              io.printLongLine(
                  "?Warning: There is a comma in the " + std::string(label) +
                      " name \"" + std::string(who) + "\" in the comment above statement " +
                      std::to_string(stmtNum) + ", label \"" + lbl + "\".",
                  "    ", " ");
            }
          }
        };
        checkComma(cWho, "contributor");
        checkComma(rWho, "reviser");
        checkComma(sWho, "proof shortener");

        auto checkDateFmt = [&](std::string_view tag, std::string_view dt) {
          if (dt.empty()) return;
          long dd = 0, mmm = 0, yyyy = 0;
          if (parseDate(dt, dd, mmm, yyyy) || buildDate(dd, mmm, yyyy) != dt) {
            err = true;
            if (mode == kGcErrorCheckPrint) {
              io.printLongLine(
                  "?Warning: There is a formatting error in the \"" +
                      edit(tag, EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks) +
                      "...)\" date \"" + std::string(dt) + "\" in the comment above statement " +
                      std::to_string(stmtNum) + ", label \"" + lbl + "\".",
                  "    ", " ");
            }
          }
        };
        checkDateFmt(kContribMatch, cDate);
        checkDateFmt(kReviseMatch, rDate);
        checkDateFmt(kShortenMatch, sDate);
        if (!cDate.empty() &&
            ((!rDate.empty() && compareDates(cDate, rDate) != -1) ||
             (!sDate.empty() && compareDates(cDate, sDate) != -1))) {
          err = true;
          if (mode == kGcErrorCheckPrint) {
            io.printLongLine(
                "?Warning: The \"(Contributed by...)\" date is not earlier than the "
                "\"(Revised by...)\" or \"(Proof shortened by...)\" date in the comment above statement " +
                    std::to_string(stmtNum) + ", label \"" + lbl + "\".",
                "    ", " ");
          }
        }
        if (!rDate.empty() && !sDate.empty()) {
          const int cmp = compareDates(rDate, sDate);
          if ((rStart < sStart && cmp == 1) || (rStart > sStart && cmp == -1)) {
            err = true;
            if (mode == kGcErrorCheckPrint) {
              io.printLongLine(
                  "?Warning: The \"(Revised by...)\" and \"(Proof shortened by...)\" dates are in the "
                  "wrong order in the comment above statement " +
                      std::to_string(stmtNum) + ", label \"" + lbl + "\".",
                  "    ", " ");
            }
          }
        }
      }
      contribErrList_[idx] = err ? 2 : 1;
      return err ? "F" : "P";
    }
    contribErrList_[idx] = err ? 2 : 1;
  }

  switch (mode) {
    case kGcContributor: return contribList_[idx];
    case kGcContribDate: return contribDateList_[idx];
    case kGcReviser: return reviserList_[idx];
    case kGcReviseDate: return reviseDateList_[idx];
    case kGcShortener: return shortenerList_[idx];
    case kGcShortenDate: return shortenDateList_[idx];
    case kGcMostRecentDate: return mostRecentDateList_[idx];
    case kGcErrorCheckSilent:
    case kGcErrorCheckPrint:
      return (contribErrList_[idx] == 2) ? "F" : "P";
    default: return {};
  }
}

long knapsack01Into(long items, const long* size, const long* worth, long maxSize,
                    std::vector<char>& itemIncluded,
                    std::vector<long>& dpBuf, std::vector<uint8_t>& keepBuf) {
  itemIncluded.assign(static_cast<std::size_t>(items), 0);
  if (items <= 0 || maxSize <= 0) return 0;

  // Filter to active items (worth > 0 && 0 <= size <= maxSize).
  std::size_t activeCount = 0;
  long sumSz = 0;
  long sumWorth = 0;
  for (long i = 0; i < items; ++i) {
    if (worth[i] > 0 && size[i] >= 0 && size[i] <= maxSize) {
      ++activeCount;
      sumSz += size[i];
      sumWorth += worth[i];
    }
  }
  if (activeCount == 0) return 0;
  if (sumSz <= maxSize) {
    for (long i = 0; i < items; ++i) {
      if (worth[i] > 0 && size[i] >= 0 && size[i] <= maxSize) {
        itemIncluded[static_cast<std::size_t>(i)] = 1;
      }
    }
    return sumWorth;
  }

  // 1D rolling dp[W] with keep matrix sized only to activeCount * W.
  // Keep tie-breaking identical to mmdata.c knapsack01 (strictly greater '>' while scanning ascending i).
  const std::size_t W = static_cast<std::size_t>(maxSize) + 1;
  dpBuf.assign(W, 0);
  keepBuf.assign(activeCount * W, 0);

  std::vector<long> activeIdx;
  activeIdx.reserve(activeCount);
  std::size_t rowIdx = 0;
  for (long i = 0; i < items; ++i) {
    if (!(worth[i] > 0 && size[i] >= 0 && size[i] <= maxSize)) continue;
    activeIdx.push_back(i);
    const std::size_t sz = static_cast<std::size_t>(size[i]);
    const long val = worth[i];
    uint8_t* krow = keepBuf.data() + rowIdx * W;
    for (std::size_t w = static_cast<std::size_t>(maxSize); w >= sz; --w) {
      const long cand = dpBuf[w - sz] + val;
      if (cand > dpBuf[w]) {
        dpBuf[w] = cand;
        krow[w] = 1;
      }
      if (w == sz) break;
    }
    ++rowIdx;
  }

  std::size_t w = static_cast<std::size_t>(maxSize);
  for (std::size_t ai = activeCount; ai-- > 0;) {
    if (keepBuf[ai * W + w]) {
      const long origIdx = activeIdx[ai];
      itemIncluded[static_cast<std::size_t>(origIdx)] = 1;
      w -= static_cast<std::size_t>(size[origIdx]);
    }
  }
  return dpBuf[static_cast<std::size_t>(maxSize)];
}

long knapsack01(long items, const long* size, const long* worth, long maxSize,
                std::vector<char>& itemIncluded) {
  std::vector<long> dp;
  std::vector<uint8_t> keep;
  return knapsack01Into(items, size, worth, maxSize, itemIncluded, dp, keep);
}

}  // namespace mm
