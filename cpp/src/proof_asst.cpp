#include "proof_asst.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <span>
#include <string>
#include <utility>
#include <vector>

#include "compress.hpp"
#include "str_util.hpp"

namespace mm {

namespace {

constexpr long kMatchLimit = 100;
constexpr long kProveFloatMaxDepth = 40;
constexpr long kMaxGrowthFactor = 2;

inline uint64_t hashMath(std::span<const TokenId> m) noexcept {
  uint64_t h = 14695981039346656037ULL;
  for (TokenId tok : m) {
    h ^= static_cast<uint64_t>(static_cast<uint32_t>(tok));
    h *= 1099511628211ULL;
  }
  return h;
}

inline bool spansEqual(std::span<const TokenId> a, std::span<const TokenId> b) noexcept {
  return a.size() == b.size() && std::equal(a.begin(), a.end(), b.begin());
}

inline bool hasDummyVarToken(std::span<const TokenId> m, TokenId numMathTokens) noexcept {
  for (TokenId tok : m) {
    if (tok > numMathTokens) return true;
  }
  return false;
}

inline void replaceAllToken(MathString& str, TokenId targetTok,
                            std::span<const TokenId> replacement,
                            long& numSubs, bool& stepChanged) {
  std::size_t hits = 0;
  for (TokenId tok : str) {
    if (tok == targetTok) ++hits;
  }
  if (hits == 0) return;

  MathString out;
  out.reserve(str.size() + hits * (replacement.size() > 0 ? replacement.size() - 1 : 0));
  for (TokenId tok : str) {
    if (tok == targetTok) {
      out.insert(out.end(), replacement.begin(), replacement.end());
    } else {
      out.push_back(tok);
    }
  }
  str = std::move(out);
  numSubs += static_cast<long>(hits);
  stepChanged = true;
}

}  // namespace

void buildConstRuns(const Database& db, std::span<const TokenId> pat, ConstRunSkeleton& out) {
  out.runs.clear();
  out.trailingVars = 0;
  out.totalVars = 0;
  out.totalConsts = 0;

  const std::size_t numDecl = static_cast<std::size_t>(db.numMathTokens);
  const bool useIsVar = db.tokenIsVar.size() >= numDecl;
  const uint8_t* isVar = useIsVar ? db.tokenIsVar.data() : nullptr;
  const auto& mathToks = db.mathTokens;
  auto isCon = [&](TokenId tok) noexcept {
    if (tok < 0 || static_cast<std::size_t>(tok) >= numDecl) return false;
    const std::size_t ut = static_cast<std::size_t>(tok);
    return useIsVar ? (isVar[ut] == 0) : (mathToks[ut].tokenType == kTokCon);
  };

  uint32_t varRun = 0;
  const std::size_t n = pat.size();
  std::size_t i = 0;
  while (i < n) {
    if (!isCon(pat[i])) {
      ++varRun;
      ++out.totalVars;
      ++i;
    } else {
      const std::size_t start = i;
      while (i < n && isCon(pat[i])) ++i;
      const uint32_t len = static_cast<uint32_t>(i - start);
      out.runs.push_back(ConstRun{static_cast<uint32_t>(start), len, varRun});
      out.totalConsts += len;
      varRun = 0;
    }
  }
  out.trailingVars = varRun;
}

bool matchConstRunsRaw(std::span<const TokenId> pat, const ConstRun* runs, std::size_t numRuns,
                       uint32_t trailingVars, uint32_t totalVars, uint32_t totalConsts,
                       std::span<const TokenId> target, std::span<const uint16_t> targetDepths,
                       long minSubstLen) noexcept {
  const std::size_t n = target.size();
  if (totalConsts > n) return false;
  const std::size_t minGap = (minSubstLen > 0) ? static_cast<std::size_t>(minSubstLen) : 0;
  if (minGap > 0 && totalVars > 0) {
    if (totalVars > (n - totalConsts) / minGap) return false;
  }
  if (numRuns == 0) return true;

  const TokenId* tData = target.data();
  const TokenId* pData = pat.data();
  const uint16_t* tdData = targetDepths.empty() ? nullptr : targetDepths.data();
  auto eqRun = [&](std::size_t tPos, const ConstRun& r) noexcept {
    if (tdData && r.depth != Database::kDepthUnknown && tdData[tPos] != r.depth) return false;
    const TokenId* a = tData + tPos;
    const TokenId* b = pData + r.offset;
    for (uint32_t k = 0; k < r.len; ++k) {
      if (a[k] != b[k]) return false;
    }
    return true;
  };
  auto findRun = [&](std::size_t pos, std::size_t limit, const ConstRun& r) noexcept -> std::size_t {
    const std::size_t rLen = r.len;
    if (pos + rLen > limit) return n + 1;
    const std::size_t maxStart = limit - rLen;
    const TokenId* b = pData + r.offset;
    const TokenId b0 = b[0];
    const bool checkD = (tdData != nullptr && r.depth != Database::kDepthUnknown);
    const uint16_t rd = r.depth;
    if (rLen == 1) {
      for (std::size_t p = pos; p <= maxStart; ++p) {
        if (tData[p] == b0 && (!checkD || tdData[p] == rd)) return p;
      }
      return n + 1;
    }
    if (rLen == 2) {
      const TokenId b1 = b[1];
      for (std::size_t p = pos; p <= maxStart; ++p) {
        if (tData[p] == b0 && tData[p + 1] == b1 && (!checkD || tdData[p] == rd)) return p;
      }
      return n + 1;
    }
    for (std::size_t p = pos; p <= maxStart; ++p) {
      if (tData[p] != b0) continue;
      if (checkD && tdData[p] != rd) continue;
      bool ok = true;
      for (std::size_t k = 1; k < rLen; ++k) {
        if (tData[p + k] != b[k]) {
          ok = false;
          break;
        }
      }
      if (ok) return p;
    }
    return n + 1;
  };

  if (numRuns == 1) {
    const ConstRun& r0 = runs[0];
    if (r0.varsBefore == 0 && trailingVars == 0) {
      return n == r0.len && eqRun(0, r0);
    }
    if (r0.varsBefore == 0) return eqRun(0, r0);
    if (trailingVars == 0) return eqRun(n - r0.len, r0);
    const std::size_t pos = r0.varsBefore * minGap;
    const std::size_t limit = n - trailingVars * minGap;
    return findRun(pos, limit, r0) <= n;
  }

  std::size_t pos = 0;
  std::size_t firstIdx = 0;
  const ConstRun& first = runs[0];
  if (first.varsBefore == 0) {
    if (!eqRun(0, first)) return false;
    pos = first.len;
    firstIdx = 1;
  } else {
    pos = first.varsBefore * minGap;
  }

  std::size_t limit = n;
  std::size_t endIdx = numRuns;
  const ConstRun& last = runs[numRuns - 1];
  if (trailingVars == 0) {
    if (!eqRun(n - last.len, last)) return false;
    limit = n - last.len - last.varsBefore * minGap;
    endIdx = numRuns - 1;
  } else {
    limit = n - trailingVars * minGap;
  }

  for (std::size_t ri = firstIdx; ri < endIdx; ++ri) {
    const ConstRun& r = runs[ri];
    if (ri > 0) pos += r.varsBefore * minGap;
    const std::size_t hit = findRun(pos, limit, r);
    if (hit > n) return false;
    pos = hit + r.len;
  }
  return true;
}

bool matchConstRuns(std::span<const TokenId> pat, const ConstRunSkeleton& skel,
                    std::span<const TokenId> target, long minSubstLen) noexcept {
  return matchConstRunsRaw(pat, skel.runs.data(), skel.runs.size(),
                           skel.trailingVars, skel.totalVars, skel.totalConsts,
                           target, {}, minSubstLen);
}

ProofAssistant::ProofAssistant(Database& db, Parser& parser, Verifier& verifier,
                               Unifier& unifier, ConsoleIO& io)
    : inDiffMathboxesFn([](StmtId, StmtId) { return false; }),
      getMathboxUserFn([](StmtId) { return std::string{}; }),
      db_(db),
      parser_(parser),
      verifier_(verifier),
      unifier_(unifier),
      io_(io) {}

void ProofAssistant::resetAll() {
  pip.clear();
  undoStack.clear();
  undoPos = -1;
  undoOverflowed_ = false;
  undoAborted_ = false;
  proofChangedFlag = false;
  pipDummyVars = 0;
  pfDepth_ = 0;
  pfTrials_ = 0;
  pfMaxDepthExceeded_ = false;
  qmfMark_.clear();
  qmfGen_ = 1;
  newVarMark_.clear();
  newVarGen_ = 1;
  schemeBuf_.clear();
  varDummyMap_.clear();
  pfMemoEnabled_ = false;
  pfMemoStmt_ = 0;
  invalidatePipIndex();
  pipIdxPool_.reset();
}

void ProofAssistant::invalidatePipIndex() {
  pipIndexValid_ = false;
  pipIdx_.reset();
  if (!pfMemo_.empty()) pfMemo_.clear();
}

void ProofAssistant::releaseLargeScratch() {
  if (pip.source.capacity() > 2048U || pip.proof.capacity() > 2048U) {
    pip = ProofInProgress{};
  }
  if (sol0Pool_.capacity() > 512U) {
    std::vector<Sol0Entry>().swap(sol0Pool_);
    sol0PoolLen_ = 0;
  }
  if (pipIdxPool_ && pipIdxPool_->uniqueTokDepthPool.capacity() > 1024U * 1024U) {
    pipIdxPool_.reset();
  }
}

void ProofAssistant::setProveFloatMemo(bool enabled, StmtId stmt) {
  pfMemoEnabled_ = enabled;
  pfMemoStmt_ = stmt;
  if (!pfMemo_.empty()) pfMemo_.clear();
}

void ProofAssistant::ensurePipIndex() {
  if (pipIndexValid_ && pipIdx_) return;
  const ProofInProgress& ap = activePip();
  const std::size_t plen = ap.proof.size();
  const TokenId numMathToks = db_.numMathTokens;
  const std::size_t nToks = static_cast<std::size_t>(numMathToks);
  const auto& mathToks = db_.mathTokens;
  auto isCon = [&](TokenId tok) noexcept {
    return tok >= 0 && static_cast<std::size_t>(tok) < nToks &&
           mathToks[static_cast<std::size_t>(tok)].tokenType == kTokCon;
  };

  if (!isMinimizeWorker_) {
    unifier_.ensureConstAndBracketCaches();
    unifier_.ensureBracketClass();
  }
  const bool bmOn = unifier_.bracketMatchOn();
  const auto& bcRef = unifier_.bracketClassRef();

  std::shared_ptr<PipIndex> idx;
  if (pipIdxPool_ && pipIdxPool_.use_count() == 1) {
    idx = pipIdxPool_;
    idx->bracketMatchOn = bmOn;
    idx->targetSteps.clear();
    idx->stepHasDummy.assign(plen, 0);
    idx->stepSublen.assign(plen, 1);
    idx->stepUniqueId.assign(plen, -1);
    idx->uniqueRepStep.clear();
    idx->uniqueFirstCon.clear();
    idx->uniqueSecondCon.clear();
    idx->uniqueLastCon.clear();
    idx->uniqueConstMask.clear();
    idx->uniqueDepthMask.clear();
    idx->uniqueTokDepthPool.clear();
    idx->uniqueTokDepthOff.clear();
    if (idx->stepsByFirstCon.size() != nToks) {
      idx->stepsByFirstCon.assign(nToks, {});
    } else {
      for (TokenId tok : idx->usedFirstCons) {
        idx->stepsByFirstCon[static_cast<std::size_t>(tok)].clear();
      }
    }
    idx->usedFirstCons.clear();
    idx->stepsByVarFirst.clear();
    if (idx->stepsByCon.size() != nToks) {
      idx->stepsByCon.assign(nToks, {});
      idx->maxSublenByCon.assign(nToks, 0);
    } else {
      for (TokenId tok : idx->usedCons) {
        idx->stepsByCon[static_cast<std::size_t>(tok)].clear();
        idx->maxSublenByCon[static_cast<std::size_t>(tok)] = 0;
      }
    }
    idx->usedCons.clear();
    idx->dummySteps.clear();
    idx->prevSameTarget.assign(plen, -1);
  } else {
    idx = std::make_shared<PipIndex>();
    idx->bracketMatchOn = bmOn;
    idx->targetSteps.reserve(std::min<std::size_t>(plen, 4096));
    idx->stepHasDummy.assign(plen, 0);
    idx->stepSublen.assign(plen, 1);
    idx->stepUniqueId.assign(plen, -1);
    idx->stepsByFirstCon.assign(nToks, {});
    idx->stepsByCon.assign(nToks, {});
    idx->maxSublenByCon.assign(nToks, 0);
    idx->prevSameTarget.assign(plen, -1);
    pipIdxPool_ = idx;
  }
  idx->uniqueTokDepthOff.push_back(0);

  // Single O(N) forward stack pass for stepSublen.
  auto& stack = pipStack_;
  stack.clear();
  if (stack.capacity() < std::min<std::size_t>(plen, 64)) {
    stack.reserve(std::min<std::size_t>(plen, 64));
  }
  for (std::size_t step = 0; step < plen; ++step) {
    const StmtId stmt = ap.proof[step];
    long sz = 1;
    if (stmt >= 1 && stmt <= db_.numStatements) {
      const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
      if (t != kStmtE && t != kStmtF) {
        std::size_t nh = db_.reqHypSpan(stmt).size();
        if (nh > stack.size()) nh = stack.size();
        for (std::size_t i = 0; i < nh; ++i) {
          sz += stack.back();
          stack.pop_back();
        }
      }
    }
    stack.push_back(sz);
    idx->stepSublen[step] = sz;
  }

  // Forward pass: targetSteps, unique target IDs, prevSameTarget, dummy flags.
  auto& uniqueMap = pipUniqueMap_;
  uniqueMap.clear();
  auto& lastStepForUid = pipLastStepForUid_;
  lastStepForUid.clear();
  for (std::size_t step = 0; step < plen; ++step) {
    const std::span<const TokenId> tgt = ap.target[step];
    if (tgt.empty()) continue;
    const uint64_t h = hashMath(tgt);
    idx->targetSteps[h].push_back(static_cast<long>(step));
    idx->stepHasDummy[step] = hasDummyVarToken(tgt, numMathToks) ? 1 : 0;

    int32_t uid = -1;
    auto uit = uniqueMap.find(h);
    if (uit != uniqueMap.end()) {
      for (int32_t cand : uit->second) {
        const std::size_t repStep =
            static_cast<std::size_t>(idx->uniqueRepStep[static_cast<std::size_t>(cand)]);
        if (spansEqual(tgt, ap.target[repStep])) {
          uid = cand;
          break;
        }
      }
    }
    if (uid < 0) {
      uid = static_cast<int32_t>(idx->uniqueRepStep.size());
      idx->uniqueRepStep.push_back(static_cast<int32_t>(step));
      uniqueMap[h].push_back(uid);
      lastStepForUid.push_back(-1);

      TokenId f = -1, s = -1, l = -1;
      if (isCon(tgt.front())) {
        f = tgt.front();
        if (tgt.size() > 1 && isCon(tgt[1])) s = tgt[1];
      }
      if (isCon(tgt.back())) l = tgt.back();
      idx->uniqueFirstCon.push_back(f);
      idx->uniqueSecondCon.push_back(s);
      idx->uniqueLastCon.push_back(l);
      idx->uniqueConstMask.push_back(db_.mathConstMask(tgt));
      if (bmOn) {
        Database::computeBracketDepths(tgt, bcRef, true, pipDepthBuf_);
        uint64_t dMask = 0;
        const uint8_t* isVarPtr = db_.tokenIsVar.data();
        const std::size_t isVarLen = db_.tokenIsVar.size();
        for (std::size_t ti = 0; ti < tgt.size(); ++ti) {
          const TokenId tok = tgt[ti];
          if (tok < 0 || static_cast<std::size_t>(tok) >= nToks) continue;
          const bool tokVar = static_cast<std::size_t>(tok) < isVarLen
                                  ? (isVarPtr[static_cast<std::size_t>(tok)] != 0)
                                  : (mathToks[static_cast<std::size_t>(tok)].tokenType == kTokVar);
          if (tokVar) continue;
          const uint16_t d = pipDepthBuf_[ti];
          if (d != Database::kDepthUnknown) {
            dMask |= Database::hashConDepthBit(tok, d);
          }
        }
        idx->uniqueDepthMask.push_back(dMask);
        idx->uniqueTokDepthPool.insert(idx->uniqueTokDepthPool.end(),
                                       pipDepthBuf_.begin(), pipDepthBuf_.end());
        idx->uniqueTokDepthOff.push_back(static_cast<uint32_t>(idx->uniqueTokDepthPool.size()));
      }
    }
    idx->stepUniqueId[step] = uid;
    idx->prevSameTarget[step] = lastStepForUid[static_cast<std::size_t>(uid)];
    lastStepForUid[static_cast<std::size_t>(uid)] = static_cast<long>(step);
  }

  // Descending step buckets by leading constant token (excluding dummy-containing steps).
  for (long step = static_cast<long>(plen) - 1; step >= 0; --step) {
    const std::size_t uStep = static_cast<std::size_t>(step);
    if (idx->stepHasDummy[uStep]) continue;
    const int32_t uid = idx->stepUniqueId[uStep];
    if (uid < 0) continue;
    const TokenId f = idx->uniqueFirstCon[static_cast<std::size_t>(uid)];
    if (f >= 0) {
      auto& bucket = idx->stepsByFirstCon[static_cast<std::size_t>(f)];
      if (bucket.empty()) idx->usedFirstCons.push_back(f);
      bucket.push_back(step);
    } else {
      idx->stepsByVarFirst.push_back(step);
    }
  }

  // Inverted constant index (ascending step indices) over non-dummy steps.
  const uint8_t* isVar = db_.tokenIsVar.data();
  const std::size_t isVarSz = db_.tokenIsVar.size();
  if (pipConSeen_.size() < nToks) {
    pipConSeen_.assign(nToks, 0);
    pipConGen_ = 0;
  }
  auto& conSeen = pipConSeen_;
  for (std::size_t step = 0; step < plen; ++step) {
    if (idx->stepHasDummy[step]) {
      idx->dummySteps.push_back(static_cast<int32_t>(step));
      continue;
    }
    const std::span<const TokenId> tgt = ap.target[step];
    if (tgt.empty()) continue;
    const int32_t slen = static_cast<int32_t>(idx->stepSublen[step]);
    if (++pipConGen_ == 0) {
      std::fill(conSeen.begin(), conSeen.end(), 0);
      pipConGen_ = 1;
    }
    const uint32_t conGen = pipConGen_;
    for (TokenId tok : tgt) {
      if (tok < 0 || static_cast<std::size_t>(tok) >= nToks) continue;
      if (static_cast<std::size_t>(tok) < isVarSz ? (isVar[static_cast<std::size_t>(tok)] != 0)
                                                  : (mathToks[static_cast<std::size_t>(tok)].tokenType != kTokCon)) {
        continue;
      }
      const std::size_t ut = static_cast<std::size_t>(tok);
      if (conSeen[ut] == conGen) continue;
      conSeen[ut] = conGen;
      auto& bucket = idx->stepsByCon[ut];
      if (bucket.empty()) idx->usedCons.push_back(tok);
      bucket.push_back(static_cast<int32_t>(step));
      if (slen > idx->maxSublenByCon[ut]) idx->maxSublenByCon[ut] = slen;
    }
  }

  pipIdx_ = idx;
  pipIndexValid_ = true;
}

MinimizeWorker::MinimizeWorker(const ProofAssistant& parent)
    : io(),
      unifier(parent.unifier_, io),
      pa(parent.db_, parent.parser_, parent.verifier_, unifier, io) {
  io.outputToString = true;
  pa.isMinimizeWorker_ = true;
  pa.inDiffMathboxesFn = parent.inDiffMathboxesFn;
  pa.getMathboxUserFn = parent.getMathboxUserFn;
  pa.userMaxProveFloat = parent.userMaxProveFloat;
  syncFrom(parent);
}

void MinimizeWorker::syncFrom(const ProofAssistant& parent) {
  unifier.syncReadOnlyCachesFrom(parent.unifier_);
  pa.pipView_ = &parent.pip;
  pa.pipIdx_ = parent.pipIdx_;
  pa.pipIndexValid_ = parent.pipIndexValid_;
  pa.pipDummyVars = parent.pipDummyVars;
  pa.userMaxProveFloat = parent.userMaxProveFloat;
  pa.pfMemoEnabled_ = parent.pfMemoEnabled_;
  pa.pfMemoStmt_ = parent.pfMemoStmt_;
  if (!pa.pfMemo_.empty()) pa.pfMemo_.clear();
  pa.workerNeedsFallback_ = false;
  io.printString.clear();
}

std::unique_ptr<MinimizeWorker> ProofAssistant::makeMinimizeWorker() const {
  return std::make_unique<MinimizeWorker>(*this);
}

bool ProofAssistant::lacksDummyVarMapping(StmtId stmtNum) const noexcept {
  if (stmtNum < 1 || stmtNum > db_.numStatements) return true;
  const Statement& s = db_.statements[static_cast<std::size_t>(stmtNum)];
  if (s.hasVarWithoutHyp) return true;
  for (StmtId hyp : db_.reqHypSpan(stmtNum)) {
    if (hyp < 1 || hyp > db_.numStatements) return true;
    if (db_.statements[static_cast<std::size_t>(hyp)].hasVarWithoutHyp) return true;
  }
  return false;
}

void ProofAssistant::mapReqVarsToDummyVars(StmtId stmtNum, long numVars) {
  if (numVars + pipDummyVars > db_.dummyVars) {
    if (isMinimizeWorker_ || forbidDummyAlloc_) {
      workerNeedsFallback_ = true;
      return;
    }
    declareDummyVars(numVars + pipDummyVars - db_.dummyVars);
  }
  const std::size_t nToks = db_.mathTokens.size();
  if (varDummyMap_.size() < nToks) {
    varDummyMap_.resize(nToks, 0);
  }
  const auto reqVars = db_.reqVarSpan(stmtNum);
  const long count = std::min<long>(numVars, static_cast<long>(reqVars.size()));
  const TokenId base = db_.dummyVarBase + 1 + pipDummyVars;
  for (long var = 0; var < count; ++var) {
    const TokenId vTok = reqVars[static_cast<std::size_t>(var)];
    if (vTok >= 0 && static_cast<std::size_t>(vTok) < nToks) {
      varDummyMap_[static_cast<std::size_t>(vTok)] = base + static_cast<TokenId>(var);
    }
  }
}

void ProofAssistant::applyDummyMap(MathString& tokens) const {
  const std::size_t nToks = db_.mathTokens.size();
  const std::size_t mapSz = varDummyMap_.size();
  for (TokenId& sym : tokens) {
    if (sym >= 0 && static_cast<std::size_t>(sym) < nToks &&
        db_.mathTokens[static_cast<std::size_t>(sym)].tokenType == kTokVar) {
      sym = static_cast<std::size_t>(sym) < mapSz ? varDummyMap_[static_cast<std::size_t>(sym)] : 0;
    }
  }
}

void ProofAssistant::declareDummyVars(TokenId numNewVars) {
  db_.declareDummyVars(numNewVars);
}

void ProofAssistant::interactiveMatch(long step, long maxEssential) {
  if (step < 0 || static_cast<std::size_t>(step) >= pip.proof.size()) return;
  const std::size_t uStep = static_cast<std::size_t>(step);

  io_.printLongLine(
      "Step " + std::to_string(step + 1) + ":  " + db_.cvtMToString(pip.target[uStep]),
      "  ", " ");
  if (!pip.user[uStep].empty()) {
    io_.printLongLine(
        "Step " + std::to_string(step + 1) + "(user):  " + db_.cvtMToString(pip.user[uStep]),
        "  ", " ");
  }

  const StmtId proveStmt = activeProveStmt();
  std::vector<StmtId> matchList;
  std::vector<StmtId> timeoutList;

  for (StmtId stmt = 1; stmt < proveStmt && stmt <= db_.numStatements; ++stmt) {
    const char type = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (type != kStmtE && type != kStmtF && type != kStmtA && type != kStmtP) continue;

    if (maxEssential != -1) {
      long essHypCount = 0;
      for (StmtId hyp : db_.reqHypSpan(stmt)) {
        if (hyp >= 1 && hyp <= db_.numStatements &&
            db_.statements[static_cast<std::size_t>(hyp)].type == kStmtE) {
          ++essHypCount;
          if (essHypCount > maxEssential) break;
        }
      }
      if (essHypCount > maxEssential) continue;
    }

    const char unifFlag = checkStmtMatch(stmt, step);
    if (unifFlag == 1) {
      matchList.push_back(stmt);
    } else if (unifFlag == 2) {
      timeoutList.push_back(stmt);
    }
  }

  if (matchList.empty() && timeoutList.empty()) {
    io_.print("No statements match step %ld.  The proof has an error.\n", step + 1);
    return;
  }

  if (static_cast<long>(matchList.size()) > kMatchLimit) {
    const std::string prompt = "There are " + std::to_string(matchList.size()) +
                               " matches for step " + std::to_string(step + 1) +
                               ".  View them (Y, N) <N>? ";
    const std::string ans = io_.cmdInput1(prompt);
    if (ans.empty() || (ans[0] != 'Y' && ans[0] != 'y')) {
      return;
    }
  }

  const std::string matchStr = db_.cvtRToString(matchList, false, 0, io_);
  const std::string timeoutStr = db_.cvtRToString(timeoutList, false, 0, io_);

  io_.printLongLine(
      "Step " + std::to_string(step + 1) + " matches statements:  " + matchStr,
      "  ", " ");
  if (!timeoutList.empty()) {
    io_.printLongLine(
        "In addition, there were unification timeouts with the following steps, "
        "which may or may not match:  " +
            timeoutStr,
        "  ", " ");
  }

  StmtId chosenStmt = 0;
  if (matchList.size() == 1 && timeoutList.empty() && maxEssential == -1) {
    chosenStmt = matchList[0];
    io_.print("Step %ld was assigned statement %s since it is the only match.\n",
              step + 1, db_.stmtMeta[static_cast<std::size_t>(chosenStmt)].labelName.c_str());
  } else {
    const std::string choices = " " + matchStr + " " + timeoutStr + " ";
    std::string ans;
    while (true) {
      const std::string prompt = "What statement to select for step " +
                                 std::to_string(step + 1) + " (<return> to bypass)? ";
      ans = io_.cmdInput1(prompt);
      if (ans.empty()) return;

      bool found = false;
      if (instr(1, choices, " " + ans + " ") != 0) {
        for (StmtId st : matchList) {
          if (db_.stmtMeta[static_cast<std::size_t>(st)].labelName == ans) {
            chosenStmt = st;
            found = true;
            break;
          }
        }
        if (!found) {
          for (StmtId st : timeoutList) {
            if (db_.stmtMeta[static_cast<std::size_t>(st)].labelName == ans) {
              chosenStmt = st;
              found = true;
              break;
            }
          }
        }
      }
      if (!found) {
        io_.print("\"%s\" is not one of the choices.  Try again.\n", ans.c_str());
      } else {
        break;
      }
    }
    io_.print("Step %ld was assigned statement %s.\n",
              step + 1, db_.stmtMeta[static_cast<std::size_t>(chosenStmt)].labelName.c_str());
  }

  assignStatement(chosenStmt, step);
  proofChangedFlag = true;
}

void ProofAssistant::assignStatement(StmtId statemNum, long step) {
  if (step < 0 || static_cast<std::size_t>(step) >= pip.proof.size()) return;
  if (statemNum < 1 || statemNum > db_.numStatements) return;
  if (pip.proof[static_cast<std::size_t>(step)] != kProofUnknown) {
    io_.bug(1802);
    return;
  }

  const std::size_t numHyps = db_.reqHypSpan(statemNum).size();
  ProofString hypList(numHyps + 1, kProofUnknown);
  hypList[numHyps] = statemNum;
  addSubProof(hypList, step);
  initStep(step + static_cast<long>(numHyps));
  invalidatePipIndex();
}

ProofString ProofAssistant::proveByReplacement(StmtId prfStmt,
                                               long prfStep,
                                               bool noDistinct,
                                               bool dummyVarFlag,
                                               bool searchMethod,
                                               long improveDepth,
                                               int overrideFlag,
                                               bool mathboxFlag) {
  if (prfStmt < 1 || prfStmt > db_.numStatements) return {};
  if (prfStep < 0 || static_cast<std::size_t>(prfStep) >= pip.target.size()) return {};

  const std::span<const TokenId> prfMath = pip.target[static_cast<std::size_t>(prfStep)];
  if (prfMath.empty()) return {};

  for (StmtId trialStmt = 1; trialStmt < prfStmt; ++trialStmt) {
    if (quickMatchFilter(trialStmt, prfMath, dummyVarFlag) == 0) continue;

    if (overrideFlag == 0 && db_.getMarkupFlag(trialStmt, kMarkupUsageDiscouraged)) {
      continue;
    }

    if (!mathboxFlag && inDiffMathboxesFn && inDiffMathboxesFn(trialStmt, prfStmt)) {
      continue;
    }

    if (noDistinct && !db_.reqDisjASpan(trialStmt).empty()) {
      continue;
    }

    ProofString trialPrf = replaceStatement(trialStmt, prfStep, prfStmt,
                                            false,  // scan whole proof
                                            noDistinct, searchMethod, improveDepth,
                                            overrideFlag, mathboxFlag);
    if (!trialPrf.empty()) {
      if (overrideFlag == 1 && db_.getMarkupFlag(trialStmt, kMarkupUsageDiscouraged)) {
        io_.print(">>> ?Warning: Overriding discouraged usage of statement \"%s\".\n",
                  db_.stmtMeta[static_cast<std::size_t>(trialStmt)].labelName.c_str());
      }
      return trialPrf;
    }
  }
  return {};
}

ProofString ProofAssistant::replaceStatement(StmtId replStatemNum,
                                             long prfStep,
                                             StmtId provStmtNum,
                                             bool subProofFlag,
                                             bool noDistinct,
                                             bool searchMethod,
                                             long improveDepth,
                                             int overrideFlag,
                                             bool mathboxFlag) {
  const ProofInProgress& ap = activePip();
  if (replStatemNum < 1 || replStatemNum > db_.numStatements) return {};
  if (provStmtNum < 1 || provStmtNum > db_.numStatements) return {};
  if (prfStep < 0 || static_cast<std::size_t>(prfStep) >= ap.proof.size()) return {};

  if (overrideFlag == 0 && db_.getMarkupFlag(replStatemNum, kMarkupUsageDiscouraged)) {
    io_.bug(1868);
  }

  const std::span<const TokenId> prfMath = ap.target[static_cast<std::size_t>(prfStep)];
  if (prfMath.empty()) return {};

  long scanUpperBound = 0;
  long scanLowerBound = 0;
  if (subProofFlag) {
    const long subPfLen = ((isMinimizeWorker_ || pipIndexValid_) && pipIdx_ &&
                           static_cast<std::size_t>(prfStep) < pipIdx_->stepSublen.size())
                              ? pipIdx_->stepSublen[static_cast<std::size_t>(prfStep)]
                              : subproofLen(ap.proof, prfStep);
    scanUpperBound = prfStep;
    scanLowerBound = scanUpperBound - subPfLen + 1;
  } else {
    scanUpperBound = static_cast<long>(ap.proof.size()) - 1;
    scanLowerBound = 0;
  }

  const char replType = db_.statements[static_cast<std::size_t>(replStatemNum)].type;
  if (replType != kStmtA && replType != kStmtP) {
    io_.bug(1822);
    return {};
  }

  if (lacksDummyVarMapping(replStatemNum)) return {};

  const auto replReqHyps = db_.reqHypSpan(replStatemNum);
  const long schReqHyps = static_cast<long>(replReqHyps.size());
  const std::size_t uSchReqHyps = static_cast<std::size_t>(schReqHyps);
  const long reqVars = static_cast<long>(db_.reqVarSpan(replStatemNum).size());

  const auto replStmtScheme = db_.mathSpan(replStatemNum);
  rsScheme_.assign(replStmtScheme.begin(), replStmtScheme.end());
  MathString& scheme = rsScheme_;
  mapReqVarsToDummyVars(replStatemNum, reqVars);
  if (workerNeedsFallback_) return {};
  applyDummyMap(scheme);

  if (rsHypList_.size() < uSchReqHyps) {
    rsHypList_.resize(uSchReqHyps);
    rsHypSortMap_.resize(uSchReqHyps);
    rsHypProofs_.resize(uSchReqHyps);
    rsHypProofRefs_.resize(uSchReqHyps);
    rsHypState_.resize(uSchReqHyps);
    rsHypReEntry_.resize(uSchReqHyps);
    rsHypStep_.resize(uSchReqHyps);
    rsHypSubst_.resize(uSchReqHyps);
    rsHasFloat_.resize(uSchReqHyps);
    rsTryLater_.resize(uSchReqHyps);
  }
  auto& hypList = rsHypList_;
  auto& hypSortMap = rsHypSortMap_;
  auto& hypProofList = rsHypProofs_;
  auto& hypProofRefs = rsHypProofRefs_;

  for (long hyp = 0; hyp < schReqHyps; ++hyp) {
    const std::size_t uHyp = static_cast<std::size_t>(hyp);
    const auto hSpan = db_.mathSpan(replReqHyps[uHyp]);
    hypList[uHyp].assign(hSpan.begin(), hSpan.end());
    applyDummyMap(hypList[uHyp]);
    hypSortMap[uHyp] = hyp;
    hypProofRefs[uHyp].clear();
  }

  // Move all $e hypotheses to the front.
  long schEHyps = 0;
  for (long hyp = 0; hyp < schReqHyps; ++hyp) {
    const StmtId hStmt = replReqHyps[static_cast<std::size_t>(hypSortMap[static_cast<std::size_t>(hyp)])];
    if (db_.statements[static_cast<std::size_t>(hStmt)].type == kStmtE) {
      std::swap(hypSortMap[static_cast<std::size_t>(hyp)],
                hypSortMap[static_cast<std::size_t>(schEHyps)]);
      ++schEHyps;
    }
  }

  // Sort $e hypotheses by decreasing length for early rejection.
  for (long hyp = 0; hyp < schEHyps; ++hyp) {
    for (long i = hyp + 1; i < schEHyps; ++i) {
      if (hypList[static_cast<std::size_t>(hypSortMap[static_cast<std::size_t>(i)])].size() >
          hypList[static_cast<std::size_t>(hypSortMap[static_cast<std::size_t>(hyp)])].size()) {
        std::swap(hypSortMap[static_cast<std::size_t>(hyp)],
                  hypSortMap[static_cast<std::size_t>(i)]);
      }
    }
  }

  std::string indepKnownSteps;
  if (!subProofFlag) {
    indepKnownSteps = getIndepKnownSteps(provStmtNum, prfStep);
  }

  enum class HypReEntry : uint8_t {
    Fresh = 1,
    ReEntry = 2,
    FromProveFloat = 3,
  };

  auto& hypStateVectorList = rsHypState_;
  auto& hypReEntryFlagList = rsHypReEntry_;
  auto& hypStepList = rsHypStep_;
  auto& hypMakeSubstList = rsHypSubst_;
  auto& hasFloatingProof = rsHasFloat_;
  auto& tryFloatingProofLater = rsTryLater_;
  for (std::size_t i = 0; i < uSchReqHyps; ++i) {
    hypStateVectorList[i].clear();
    hypReEntryFlagList[i] = static_cast<uint8_t>(HypReEntry::Fresh);
    hypStepList[i] = 0;
    hypMakeSubstList[i].clear();
    hasFloatingProof[i] = 0;
    tryFloatingProofLater[i] = 0;
  }

  UnifyState& stateVector = rsState_;
  stateVector.clear();
  unifier_.unifTrialCount = 1;
  bool reEntryFlag = false;

  const auto provReqHyps = db_.reqHypSpan(provStmtNum);
  const long reqHyps = static_cast<long>(provReqHyps.size());
  const std::size_t nToks = db_.mathTokens.size();
  const TokenId numMathToks = db_.numMathTokens;
  const bool useIndexedHyp = subProofFlag && pipIndexValid_ && pipIdx_ != nullptr;

  while (true) {
    const char tmpFlag = unifier_.unifyH(scheme, prfMath, stateVector, reEntryFlag);
    if (tmpFlag == 0) break;
    if (tmpFlag == 2) {
      io_.print("Unification timed out.  "
                "Larger SET UNIFICATION_TIMEOUT may improve results.\n");
      unifier_.unifTrialCount = 1;
      break;
    }

    reEntryFlag = true;

    bool noHypMatch = false;
    for (long hyp = 0; hyp < schReqHyps; ++hyp) {
      const std::size_t uHyp = static_cast<std::size_t>(hyp);
      const std::size_t mapped = static_cast<std::size_t>(hypSortMap[uHyp]);

      bool dummyVarFlag = false;
      unifier_.makeSubstUnifInto(dummyVarFlag, hypList[mapped], stateVector, hypMakeSubstList[mapped]);

      hasFloatingProof[uHyp] = 0;
      tryFloatingProofLater[uHyp] = 0;

      if (dummyVarFlag) {
        for (long i = 0; i < hyp && i < schEHyps; ++i) {
          const std::size_t uI = static_cast<std::size_t>(i);
          if (hasFloatingProof[uI]) continue;
          const std::size_t mappedI = static_cast<std::size_t>(hypSortMap[uI]);
          if (hypStateVectorList[mappedI].stackTop < 0) continue;
          unifier_.makeSubstUnifInto(dummyVarFlag, hypMakeSubstList[mapped],
                                     hypStateVectorList[mappedI], rsHypSubstTmp_);
          hypMakeSubstList[mapped].swap(rsHypSubstTmp_);
        }
      }

      const char hType = db_.statements[static_cast<std::size_t>(replReqHyps[mapped])].type;
      if (hyp < schEHyps) {
        if (hType != kStmtE) io_.bug(1823);
      } else {
        if (hType != kStmtF) io_.bug(1824);
      }

      bool foundTrialStepMatch = false;
      bool reenterFFlag = false;
      long trialStep = 0;
      if (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::ReEntry)) {
        trialStep = hypStepList[mapped];
        if (hyp >= schEHyps || hasFloatingProof[uHyp]) {
          reenterFFlag = true;
        }
      } else if (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh)) {
        trialStep = scanLowerBound - reqHyps;
      } else if (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::FromProveFloat)) {
        hypReEntryFlagList[mapped] = static_cast<uint8_t>(HypReEntry::Fresh);
        reenterFFlag = true;
        trialStep = scanUpperBound;
      } else {
        io_.bug(1826);
      }

      const MathString& hSubst = hypMakeSubstList[mapped];
      const std::vector<long>* groundBucket = nullptr;
      std::size_t groundBucketPos = 0;
      const bool useGroundBucket =
          useIndexedHyp && !dummyVarFlag &&
          hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh);
      if (useGroundBucket) {
        auto bit = pipIdx_->targetSteps.find(hashMath(hSubst));
        if (bit != pipIdx_->targetSteps.end()) {
          groundBucket = &bit->second;
          groundBucketPos = static_cast<std::size_t>(
              std::lower_bound(groundBucket->begin(), groundBucket->end(), scanLowerBound) -
              groundBucket->begin());
        }
      }

      // Non-ground inverted constant index bucket when no dummy steps exist in proof.
      const std::vector<int32_t>* ngBucket = nullptr;
      std::size_t ngBucketPos = 0;
      uint64_t hSubstMask = 0;
      const bool useNgBucket =
          useIndexedHyp && dummyVarFlag &&
          pipIdx_->dummySteps.empty() &&
          hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh);
      if (useNgBucket) {
        hSubstMask = db_.mathConstMask(hSubst);
        const std::size_t numDecl = static_cast<std::size_t>(db_.numMathTokens);
        const uint8_t* isVar = db_.tokenIsVar.data();
        std::size_t bestSz = SIZE_MAX;
        for (TokenId tok : hSubst) {
          if (tok < 0 || static_cast<std::size_t>(tok) >= numDecl) continue;
          if (isVar[static_cast<std::size_t>(tok)]) continue;
          const auto& b = pipIdx_->stepsByCon[static_cast<std::size_t>(tok)];
          if (b.size() < bestSz) {
            bestSz = b.size();
            ngBucket = &b;
            if (bestSz == 0) break;
          }
        }
        if (ngBucket && !ngBucket->empty()) {
          ngBucketPos = static_cast<std::size_t>(
              std::lower_bound(ngBucket->begin(), ngBucket->end(),
                               static_cast<int32_t>(scanLowerBound)) -
              ngBucket->begin());
        }
      }

      for (; trialStep < scanUpperBound; ++trialStep) {
        if (useGroundBucket &&
            hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh) &&
            trialStep >= scanLowerBound) {
          if (!groundBucket) break;
          while (groundBucketPos < groundBucket->size() &&
                 (*groundBucket)[groundBucketPos] < trialStep) {
            ++groundBucketPos;
          }
          if (groundBucketPos >= groundBucket->size() ||
              (*groundBucket)[groundBucketPos] >= scanUpperBound) {
            break;
          }
          trialStep = (*groundBucket)[groundBucketPos];
          ++groundBucketPos;
        } else if (useNgBucket &&
                   hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh) &&
                   trialStep >= scanLowerBound && ngBucket != nullptr) {
          while (ngBucketPos < ngBucket->size() &&
                 (*ngBucket)[ngBucketPos] < trialStep) {
            ++ngBucketPos;
          }
          if (ngBucketPos >= ngBucket->size() ||
              (*ngBucket)[ngBucketPos] >= scanUpperBound) {
            break;
          }
          trialStep = (*ngBucket)[ngBucketPos];
          ++ngBucketPos;
        }

        std::span<const TokenId> hypTestPtr;
        bool hypOrSubproofFlag = false;
        if (trialStep < scanLowerBound) {
          hypOrSubproofFlag = false;
          const std::size_t rIdx = static_cast<std::size_t>(trialStep - (scanLowerBound - reqHyps));
          hypTestPtr = db_.mathSpan(provReqHyps[rIdx]);
        } else {
          hypOrSubproofFlag = true;
          hypTestPtr = ap.target[static_cast<std::size_t>(trialStep)];
          if (!subProofFlag) {
            const char flag = indepKnownSteps[static_cast<std::size_t>(trialStep)];
            if (flag != 'Y') {
              if (flag != 'N') io_.bug(1836);
              continue;
            }
          }
        }

        if (!dummyVarFlag) {
          if (!spansEqual(hypTestPtr, hSubst)) continue;
        }

        if (!hypTestPtr.empty() && !hSubst.empty()) {
          const TokenId t0 = hypTestPtr[0];
          const TokenId s0 = hSubst[0];
          if (t0 >= 0 && static_cast<std::size_t>(t0) < nToks &&
              s0 >= 0 && static_cast<std::size_t>(s0) < nToks &&
              db_.mathTokens[static_cast<std::size_t>(t0)].tokenType == kTokCon &&
              db_.mathTokens[static_cast<std::size_t>(s0)].tokenType == kTokCon &&
              t0 != s0) {
            continue;
          }
        }

        // Move duplicate-target check BEFORE unifyH for fresh subproof trials!
        if (subProofFlag && useIndexedHyp && trialStep >= scanLowerBound &&
            hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh)) {
          if (pipIdx_->prevSameTarget[static_cast<std::size_t>(trialStep)] >= scanLowerBound) {
            continue;
          }
        }

        // Pre-filter non-ground hypothesis before unifyH.
        if (dummyVarFlag && useNgBucket && trialStep >= scanLowerBound &&
            hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh)) {
          if (unifier_.minSubstLen > 0 && hypTestPtr.size() < hSubst.size()) continue;
          const int32_t uid = pipIdx_->stepUniqueId[static_cast<std::size_t>(trialStep)];
          if (uid >= 0 &&
              (hSubstMask & ~pipIdx_->uniqueConstMask[static_cast<std::size_t>(uid)]) != 0) {
            continue;
          }
        }

        // Ground exact match shortcut: skips unifyH + hentyNormalize when neither side has dummy vars.
        char uFlag = 0;
        const bool isGroundExact =
            !dummyVarFlag &&
            hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh) &&
            (trialStep < scanLowerBound
                 ? !hasDummyVarToken(hypTestPtr, db_.numMathTokens)
                 : !(useIndexedHyp && pipIdx_->stepHasDummy[static_cast<std::size_t>(trialStep)]));
        const bool hypReEntry =
            (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::ReEntry));
        if (isGroundExact) {
          hypStateVectorList[mapped].clear();
          hypStateVectorList[mapped].stackTop = -1;
          hypStateVectorList[mapped].active = true;
          uFlag = 1;
        } else {
          unifier_.unifTrialCount = 1;
          if (hypReEntryFlagList[mapped] != static_cast<uint8_t>(HypReEntry::Fresh) &&
              hypReEntryFlagList[mapped] != static_cast<uint8_t>(HypReEntry::ReEntry)) {
            io_.bug(1851);
          }
          uFlag = unifier_.unifyH(hSubst, hypTestPtr,
                                  hypStateVectorList[mapped], hypReEntry);
        }
        if (uFlag == 0 || uFlag == 2) {
          if (uFlag == 2) {
            lastTryHitTimeout_ = true;
            io_.print("Unification timed out.  "
                      "SET UNIFICATION_TIMEOUT larger for better results.\n");
            unifier_.unifTrialCount = 1;
            hypStateVectorList[mapped].clear();
          }
          if (!dummyVarFlag && hypReEntry) {
            trialStep = scanUpperBound - 1;
          }
          hypReEntryFlagList[mapped] = static_cast<uint8_t>(HypReEntry::Fresh);
          continue;
        }

        if (uFlag != 1) io_.bug(1828);

        // Speedup: skip duplicate earlier hypothesis/subproof math string.
        if (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh)) {
          bool dup = false;
          if (useIndexedHyp && trialStep >= scanLowerBound) {
            if (pipIdx_->prevSameTarget[static_cast<std::size_t>(trialStep)] >= scanLowerBound) {
              dup = true;
            } else {
              for (long rIdx = 0; rIdx < reqHyps; ++rIdx) {
                if (spansEqual(hypTestPtr, db_.mathSpan(provReqHyps[static_cast<std::size_t>(rIdx)]))) {
                  dup = true;
                  break;
                }
              }
            }
          } else {
            for (long i = scanLowerBound - reqHyps; i < trialStep; ++i) {
              std::span<const TokenId> prev;
              if (i < scanLowerBound) {
                const std::size_t rIdx = static_cast<std::size_t>(i - (scanLowerBound - reqHyps));
                prev = db_.mathSpan(provReqHyps[rIdx]);
              } else {
                prev = ap.target[static_cast<std::size_t>(i)];
              }
              if (spansEqual(hypTestPtr, prev)) {
                dup = true;
                break;
              }
            }
          }
          if (dup) {
            hypStateVectorList[mapped].clear();
            continue;
          }
        }

        hypReEntryFlagList[mapped] = static_cast<uint8_t>(HypReEntry::ReEntry);
        hypStepList[mapped] = trialStep;

        if (!hypOrSubproofFlag) {
          const std::size_t rIdx = static_cast<std::size_t>(trialStep - (scanLowerBound - reqHyps));
          hypProofRefs[mapped] = {HypProofRef::Kind::SingleStmt, provReqHyps[rIdx], 0, 1};
        } else {
          const long spLen = (useIndexedHyp &&
                              static_cast<std::size_t>(trialStep) < pipIdx_->stepSublen.size())
                                 ? pipIdx_->stepSublen[static_cast<std::size_t>(trialStep)]
                                 : subproofLen(ap.proof, trialStep);
          const std::size_t spStart = static_cast<std::size_t>(trialStep - spLen + 1);
          const std::size_t spEnd = static_cast<std::size_t>(trialStep + 1);
          hypProofRefs[mapped] = {HypProofRef::Kind::SubproofSpan, 0, spStart, spEnd - spStart};
        }
        foundTrialStepMatch = true;
        break;
      }

      if (!foundTrialStepMatch) {
        const bool hasDummy = hasDummyVarToken(hypMakeSubstList[mapped], numMathToks);
        if ((hyp >= schEHyps || searchMethod) && !reenterFFlag) {
          if (hasDummy) {
            if (hyp < schEHyps) {
              tryFloatingProofLater[uHyp] = 1;
              const bool hypReEntry =
                  (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::ReEntry));
              const char selfUnif = unifier_.unifyH(hypMakeSubstList[mapped],
                                                    hypMakeSubstList[mapped],
                                                    hypStateVectorList[mapped], hypReEntry);
              if (selfUnif != 1) io_.bug(1849);
              foundTrialStepMatch = true;
            }
          } else {
            const long saveTrialCount = unifier_.unifTrialCount;
            ProofString hypProof = proveFloating(hypMakeSubstList[mapped], provStmtNum,
                                                 improveDepth, prfStep, noDistinct,
                                                 overrideFlag, mathboxFlag);
            unifier_.unifTrialCount = saveTrialCount;
            if (!hypProof.empty()) {
              hypProofList[mapped] = std::move(hypProof);
              hypProofRefs[mapped] = {HypProofRef::Kind::OwnedFloat, 0, 0,
                                      hypProofList[mapped].size()};
              foundTrialStepMatch = true;
              hypReEntryFlagList[mapped] = static_cast<uint8_t>(HypReEntry::FromProveFloat);
              hasFloatingProof[uHyp] = 1;
            }
          }
        }
      }

      if (hyp == schEHyps - 1 && foundTrialStepMatch) {
        for (long i = 0; i < schEHyps; ++i) {
          const std::size_t uI = static_cast<std::size_t>(i);
          if (!tryFloatingProofLater[uI]) continue;
          const std::size_t mappedI = static_cast<std::size_t>(hypSortMap[uI]);

          for (long j = i + 1; j < schEHyps; ++j) {
            const std::size_t uJ = static_cast<std::size_t>(j);
            if (hasFloatingProof[uJ]) continue;
            const std::size_t mappedJ = static_cast<std::size_t>(hypSortMap[uJ]);
            bool tmpDummy = false;
            unifier_.makeSubstUnifInto(tmpDummy, hypMakeSubstList[mappedI],
                                       hypStateVectorList[mappedJ], rsHypSubstTmp_);
            hypMakeSubstList[mappedI].swap(rsHypSubstTmp_);
          }

          if (hasDummyVarToken(hypMakeSubstList[mappedI], numMathToks)) {
            foundTrialStepMatch = false;
            hyp = 0;
            break;
          }

          const long saveTrialCount = unifier_.unifTrialCount;
          ProofString hypProof = proveFloating(hypMakeSubstList[mappedI], provStmtNum,
                                               improveDepth, prfStep, noDistinct,
                                               overrideFlag, mathboxFlag);
          unifier_.unifTrialCount = saveTrialCount;
          if (!hypProof.empty()) {
            hypProofList[mappedI] = std::move(hypProof);
            hypProofRefs[mappedI] = {HypProofRef::Kind::OwnedFloat, 0, 0,
                                     hypProofList[mappedI].size()};
            foundTrialStepMatch = true;
            hypReEntryFlagList[mappedI] = static_cast<uint8_t>(HypReEntry::FromProveFloat);
            hasFloatingProof[uI] = 1;
          } else {
            foundTrialStepMatch = false;
            hyp = 0;
            break;
          }
        }
      }

      if (!foundTrialStepMatch) {
        for (long i = hyp - 1; i >= 0; --i) {
          if (!tryFloatingProofLater[static_cast<std::size_t>(i)]) break;
          --hyp;
        }
        if (hyp == 0) {
          noHypMatch = true;
          break;
        }
        hyp -= 2;
      }
    }

    if (noHypMatch) continue;

    // Assemble replacement proof.
    std::size_t totalLen = 1;
    for (long hyp = 0; hyp < schReqHyps; ++hyp) {
      const std::size_t uHyp = static_cast<std::size_t>(hyp);
      const std::size_t sz = hypProofRefs[uHyp].size(hypProofList[uHyp]);
      if (sz == 0) io_.bug(1852);
      totalLen += sz;
    }
    ProofString proof;
    proof.reserve(totalLen);
    for (long hyp = 0; hyp < schReqHyps; ++hyp) {
      const std::size_t uHyp = static_cast<std::size_t>(hyp);
      const HypProofRef& ref = hypProofRefs[uHyp];
      switch (ref.kind) {
        case HypProofRef::Kind::SingleStmt:
          proof.push_back(ref.single);
          break;
        case HypProofRef::Kind::SubproofSpan:
          proof.insert(proof.end(),
                       ap.proof.begin() + static_cast<std::ptrdiff_t>(ref.start),
                       ap.proof.begin() + static_cast<std::ptrdiff_t>(ref.start + ref.len));
          break;
        case HypProofRef::Kind::OwnedFloat: {
          const ProofString& hp = hypProofList[uHyp];
          proof.insert(proof.end(), hp.begin(), hp.end());
          break;
        }
        case HypProofRef::Kind::Empty:
          io_.bug(1852);
          break;
      }
    }
    proof.push_back(replStatemNum);
    return proof;
  }

  return {};
}

std::string ProofAssistant::getIndepKnownSteps(StmtId /*proofStmt*/, long refStep) const {
  const long proofLen = static_cast<long>(pip.proof.size());
  std::string indepSteps(static_cast<std::size_t>(proofLen), 'N');

  for (long prfStep = proofLen - 2; prfStep >= 0; --prfStep) {
    const long wrkSubPfLen = subproofLen(pip.proof, prfStep);
    if (prfStep >= refStep && prfStep - wrkSubPfLen + 1 <= refStep) {
      continue;
    }
    for (long step2 = prfStep - wrkSubPfLen + 1; step2 <= prfStep; ++step2) {
      if (indepSteps[static_cast<std::size_t>(step2)] == 'Y') io_.bug(1832);
      indepSteps[static_cast<std::size_t>(step2)] = 'Y';
    }
    prfStep = prfStep - wrkSubPfLen + 1;
  }

  for (long prfStep = 0; prfStep < proofLen; ++prfStep) {
    const std::size_t uStep = static_cast<std::size_t>(prfStep);
    if (indepSteps[uStep] == 'N') continue;

    const StmtId st = pip.proof[uStep];
    if (st < 0) {
      if (st != kProofUnknown) io_.bug(1833);
    } else if (st >= 1 && st <= db_.numStatements) {
      const char type = db_.statements[static_cast<std::size_t>(st)].type;
      if (type == kStmtE || type == kStmtF) {
        indepSteps[uStep] = 'N';
      } else if (type != kStmtP && type != kStmtA) {
        io_.bug(1834);
      }
    } else {
      indepSteps[uStep] = 'N';
    }

    if (indepSteps[uStep] == 'N') continue;

    const std::span<const TokenId> content = pip.target[uStep];
    if (content.empty()) {
      io_.bug(1835);
      indepSteps[uStep] = 'N';
      continue;
    }
    if (hasDummyVarToken(content, db_.numMathTokens)) {
      indepSteps[uStep] = 'N';
    }
  }

  const std::string knownSubPrf = getKnownSubProofs();
  for (long prfStep = 0; prfStep < proofLen; ++prfStep) {
    const std::size_t uStep = static_cast<std::size_t>(prfStep);
    if (uStep < knownSubPrf.size() && knownSubPrf[uStep] == 'U') {
      indepSteps[uStep] = 'N';
    }
  }

  return indepSteps;
}

std::string ProofAssistant::getKnownSubProofs() const {
  const std::size_t proofLen = pip.proof.size();
  std::string known(proofLen, ' ');
  std::vector<char> stack;
  stack.reserve(proofLen);

  for (std::size_t prfStep = 0; prfStep < proofLen; ++prfStep) {
    const StmtId stmt = pip.proof[prfStep];
    if (stmt < 0) {
      if (stmt != kProofUnknown) io_.bug(1837);
      known[prfStep] = 'U';
      stack.push_back('U');
      continue;
    }
    if (stmt < 1 || stmt > db_.numStatements) {
      io_.bug(1838);
      known[prfStep] = 'U';
      stack.push_back('U');
      continue;
    }
    const char type = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (type == kStmtE || type == kStmtF) {
      known[prfStep] = 'K';
      stack.push_back('K');
      continue;
    }
    if (type != kStmtA && type != kStmtP) {
      io_.bug(1838);
    }
    char status = 'K';
    const std::size_t numHyps = db_.reqHypSpan(stmt).size();
    for (std::size_t hyp = 0; hyp < numHyps; ++hyp) {
      if (stack.empty()) {
        io_.bug(1839);
        status = 'U';
        break;
      }
      if (stack.back() == 'U') status = 'U';
      stack.pop_back();
    }
    known[prfStep] = status;
    stack.push_back(status);
  }
  if (stack.size() != 1) io_.bug(1841);
  return known;
}

void ProofAssistant::addSubProof(std::span<const StmtId> subProof, long step) {
  if (step < 0 || static_cast<std::size_t>(step) >= pip.proof.size()) return;
  if (subProof.empty()) return;
  const std::size_t uStep = static_cast<std::size_t>(step);

  if (pip.proof[uStep] != kProofUnknown) io_.bug(1803);
  if (!pip.source[uStep].empty()) io_.bug(1804);

  const std::ptrdiff_t pos = static_cast<std::ptrdiff_t>(uStep);
  const std::size_t extra = subProof.size() - 1;

  pip.proof[uStep] = subProof.back();
  if (extra > 0) {
    pip.proof.insert(pip.proof.begin() + pos, subProof.begin(),
                     subProof.begin() + static_cast<std::ptrdiff_t>(extra));
    pip.target.insert(pip.target.begin() + pos, extra, MathString{});
    pip.source.insert(pip.source.begin() + pos, extra, MathString{});
    pip.user.insert(pip.user.begin() + pos, extra, MathString{});
  }
  invalidatePipIndex();
}

ProofString ProofAssistant::expandProof(std::span<const StmtId> rawTargetProof,
                                        StmtId sourceStmtNum) {
  ProofString sourceProof = unsquishProof(db_, parser_.getProof(sourceStmtNum, false), io_);
  ProofString origTargetProof = unsquishProof(db_, rawTargetProof, io_);
  ProofString expandedTargetProof = origTargetProof;

  if (sourceStmtNum < 1 || sourceStmtNum > db_.numStatements ||
      db_.statements[static_cast<std::size_t>(sourceStmtNum)].type != kStmtP) {
    io_.bug(1871);
    return expandedTargetProof;
  }

  const auto sourceReqHyps = db_.reqHypSpan(sourceStmtNum);
  const std::size_t sourceHyps = sourceReqHyps.size();
  std::vector<ProofString> hypSubproofs(sourceHyps);
  bool hasDummyVar = false;
  bool hasUnknownStep = false;

  while (true) {
    ProofString targetProof = expandedTargetProof;
    bool foundMatch = false;
    for (long targetStep = static_cast<long>(targetProof.size()) - 1; targetStep >= 0;
         --targetStep) {
      if (targetProof[static_cast<std::size_t>(targetStep)] != sourceStmtNum) continue;
      foundMatch = true;

      const long targetSubpLen = subproofLen(targetProof, targetStep);
      long hypStep = targetStep - 1;
      long totalSubpLen = 0;
      for (long srcHyp = static_cast<long>(sourceHyps) - 1; srcHyp >= 0; --srcHyp) {
        const long spLen = subproofLen(targetProof, hypStep);
        const std::size_t spStart = static_cast<std::size_t>(hypStep + 1 - spLen);
        const std::size_t spEnd = static_cast<std::size_t>(hypStep + 1);
        hypSubproofs[static_cast<std::size_t>(srcHyp)].assign(
            targetProof.begin() + static_cast<std::ptrdiff_t>(spStart),
            targetProof.begin() + static_cast<std::ptrdiff_t>(spEnd));
        hypStep -= spLen;
        totalSubpLen += spLen;
      }
      if (totalSubpLen != targetSubpLen - 1) {
        io_.bug(1872);
        return targetProof;
      }

      ProofString expandedSubproof;
      expandedSubproof.reserve(sourceProof.size() + static_cast<std::size_t>(targetSubpLen));
      for (StmtId srcStmt : sourceProof) {
        if (srcStmt < 0) {
          if (srcStmt == kProofUnknown) {
            hasUnknownStep = true;
          } else {
            io_.bug(1873);
          }
          expandedSubproof.push_back(kProofUnknown);
          continue;
        }
        const char srcStepType = db_.statements[static_cast<std::size_t>(srcStmt)].type;
        if (srcStepType == kStmtE || srcStepType == kStmtF) {
          long srcHypNum = -1;
          for (std::size_t srcHyp = 0; srcHyp < sourceHyps; ++srcHyp) {
            if (sourceReqHyps[srcHyp] == srcStmt) {
              srcHypNum = static_cast<long>(srcHyp);
              break;
            }
          }
          if (srcHypNum >= 0) {
            const ProofString& hp = hypSubproofs[static_cast<std::size_t>(srcHypNum)];
            expandedSubproof.insert(expandedSubproof.end(), hp.begin(), hp.end());
          } else if (srcStepType == kStmtE) {
            io_.bug(1874);
          } else {
            hasDummyVar = true;
            expandedSubproof.push_back(kProofUnknown);
          }
        } else if (srcStepType != kStmtA && srcStepType != kStmtP) {
          io_.bug(1875);
        } else {
          expandedSubproof.push_back(srcStmt);
        }
      }

      const std::size_t eraseStart = static_cast<std::size_t>(targetStep + 1 - targetSubpLen);
      const std::size_t eraseEnd = static_cast<std::size_t>(targetStep + 1);
      expandedTargetProof.clear();
      expandedTargetProof.reserve(targetProof.size() - static_cast<std::size_t>(targetSubpLen) +
                                  expandedSubproof.size());
      expandedTargetProof.insert(expandedTargetProof.end(),
                                 targetProof.begin(),
                                 targetProof.begin() + static_cast<std::ptrdiff_t>(eraseStart));
      expandedTargetProof.insert(expandedTargetProof.end(),
                                 expandedSubproof.begin(), expandedSubproof.end());
      expandedTargetProof.insert(expandedTargetProof.end(),
                                 targetProof.begin() + static_cast<std::ptrdiff_t>(eraseEnd),
                                 targetProof.end());
      break;
    }
    if (!foundMatch) break;
  }

  if (origTargetProof != expandedTargetProof) {
    const std::string& label = db_.stmtMeta[static_cast<std::size_t>(sourceStmtNum)].labelName;
    if (hasDummyVar) {
      io_.printLongLine(
          "******* Note: The expansion of \"" + label +
              "\" has dummy variable(s) that need to be assigned.",
          " ", " ");
    }
    if (hasUnknownStep) {
      io_.printLongLine(
          "******* Note: The expansion of \"" + label +
              "\" has unknown step(s) that need to be assigned.",
          " ", " ");
    }
  }

  return expandedTargetProof;
}

void ProofAssistant::deleteSubProof(long step) {
  // Guard against out-of-range steps (fuzz/cases/delete-step-out-of-range.cmd).
  if (step < 0 || static_cast<std::size_t>(step) >= pip.proof.size()) return;
  const std::size_t uStep = static_cast<std::size_t>(step);
  if (pip.proof[uStep] == kProofUnknown) return;

  const long sbPfLen = subproofLen(pip.proof, step);
  const std::size_t start = static_cast<std::size_t>(step - sbPfLen + 1);

  pip.proof[uStep] = kProofUnknown;
  pip.source[uStep].clear();

  if (start < uStep) {
    const std::ptrdiff_t pStart = static_cast<std::ptrdiff_t>(start);
    const std::ptrdiff_t pEnd = static_cast<std::ptrdiff_t>(uStep);
    pip.proof.erase(pip.proof.begin() + pStart, pip.proof.begin() + pEnd);
    pip.target.erase(pip.target.begin() + pStart, pip.target.begin() + pEnd);
    pip.source.erase(pip.source.begin() + pStart, pip.source.begin() + pEnd);
    pip.user.erase(pip.user.begin() + pStart, pip.user.begin() + pEnd);
  }
  invalidatePipIndex();
}

char ProofAssistant::checkStmtMatch(StmtId statemNum, long step) {
  const ProofInProgress& ap = activePip();
  if (step < 0 || static_cast<std::size_t>(step) >= ap.target.size()) return 0;
  if (statemNum < 1 || statemNum > db_.numStatements) return 0;

  const std::size_t uStep = static_cast<std::size_t>(step);
  const std::span<const TokenId> target = ap.target[uStep];
  if (target.empty()) {
    io_.bug(1807);
    return 0;
  }

  const char type = db_.statements[static_cast<std::size_t>(statemNum)].type;
  const std::span<const TokenId> mString = db_.mathSpan(statemNum);
  if (mString.empty()) return 0;

  UnifyState& stateVector = checkState_;
  char targetFlag = 0;
  char userFlag = 1;

  if (type == kStmtE || type == kStmtF) {
    const StmtId pStmt = activeProveStmt();
    if (pStmt < 1 || pStmt > db_.numStatements) return 0;
    bool isHyp = db_.isReqHyp(pStmt, statemNum) ||
                 db_.isOptHyp(pStmt, statemNum);
    if (!isHyp) return 0;

    unifier_.unifTrialCount = 1;
    targetFlag = unifier_.unify(target, mString, stateVector, false);
    if (!ap.user[uStep].empty()) {
      unifier_.unifTrialCount = 1;
      userFlag = unifier_.unify(ap.user[uStep], mString, stateVector, false);
    }
  } else {
    const std::size_t nToks = db_.mathTokens.size();
    auto isCon = [&](TokenId t) noexcept {
      return t >= 0 && static_cast<std::size_t>(t) < nToks &&
             db_.mathTokens[static_cast<std::size_t>(t)].tokenType == kTokCon;
    };

    bool firstSymbsAreConsts = false;
    const TokenId s0 = mString.front();
    const TokenId t0 = target.front();
    if (isCon(s0) && isCon(t0)) {
      firstSymbsAreConsts = true;
      if (s0 != t0) return 0;
    }

    const TokenId sLast = mString.back();
    const TokenId tLast = target.back();
    if (sLast != tLast && isCon(sLast) && isCon(tLast)) return 0;

    if (target.size() > 1 && mString.size() > 1 && firstSymbsAreConsts) {
      const TokenId s1 = mString[1];
      const TokenId t1 = target[1];
      if (s1 != t1 && isCon(s1) && isCon(t1)) return 0;
    }

    if (lacksDummyVarMapping(statemNum)) return 0;

    if ((type == kStmtA || type == kStmtP) &&
        quickMatchFilter(statemNum, target, false) == 0) {
      return 0;
    }

    schemeBuf_.assign(mString.begin(), mString.end());
    mapReqVarsToDummyVars(statemNum, static_cast<long>(db_.reqVarSpan(statemNum).size()));
    if (workerNeedsFallback_) return 0;
    applyDummyMap(schemeBuf_);

    unifier_.unifTrialCount = 1;
    targetFlag = unifier_.unify(target, schemeBuf_, stateVector, false);
    if (!ap.user[uStep].empty()) {
      unifier_.unifTrialCount = 1;
      userFlag = unifier_.unify(ap.user[uStep], schemeBuf_, stateVector, false);
    }
  }

  if (targetFlag == 0 || userFlag == 0) return 0;
  if (targetFlag == 1 && userFlag == 1) return 1;
  return 2;
}

char ProofAssistant::checkMStringMatch(std::span<const TokenId> mString, long step) {
  if (step < 0 || static_cast<std::size_t>(step) >= pip.target.size()) return 0;
  const std::size_t uStep = static_cast<std::size_t>(step);

  UnifyState stateVector;
  unifier_.unifTrialCount = 1;
  const char targetFlag = unifier_.unifyH(mString, pip.target[uStep], stateVector, false);
  char sourceFlag = 1;
  if (!pip.source[uStep].empty()) {
    unifier_.unifTrialCount = 1;
    sourceFlag = unifier_.unifyH(mString, pip.source[uStep], stateVector, false);
  }

  if (targetFlag == 0 || sourceFlag == 0) return 0;
  if (targetFlag == 1 && sourceFlag == 1) return 1;
  return 2;
}

ProofString ProofAssistant::proveFloating(std::span<const TokenId> mString,
                                          StmtId statemNum,
                                          long maxEDepth,
                                          long step,
                                          bool noDistinct,
                                          int overrideFlag,
                                          bool mathboxFlag) {
  if (mString.empty() || statemNum < 1 || statemNum > db_.numStatements) return {};

  if (pfDepth_ == 0) {
    pfTrials_ = 0;
    pfMaxDepthExceeded_ = false;
    pfSawMathbox_ = false;
  } else {
    ++pfTrials_;
  }
  ++pfDepth_;

  struct DepthGuard {
    long& d;
    ~DepthGuard() { --d; }
  } depthGuard{pfDepth_};

  if (pfTrials_ > userMaxProveFloat) {
    io_.print("Exceeded trial limit at step %ld.  You may increase with SET SEARCH_LIMIT.\n",
              step + 1);
    return {};
  }

  if (pfMaxDepthExceeded_) {
    return {};
  }

  if (pfDepth_ > kProveFloatMaxDepth) {
    io_.printLongLine(
        "?Warning: A possible infinite loop was found in $f hypothesis backtracking "
        "(i.e., depth > " +
            std::to_string(kProveFloatMaxDepth) +
            ").  The last proof attempt was for math string \"" +
            db_.cvtMToString(mString) +
            "\".  Your axiom system may have an error or you may have to "
            "SET EMPTY_SUBSTITUTION ON.",
        " ", " ");
    pfMaxDepthExceeded_ = true;
    return {};
  }

  // Check required and optional hypotheses first.
  for (StmtId h : db_.reqHypSpan(statemNum)) {
    if (spansEqual(mString, db_.mathSpan(h))) {
      return {h};
    }
  }
  if (pfOptHypsStmt_ != statemNum) {
    pfOptHypsStmt_ = statemNum;
    pfOptHyps_ = db_.getOptHypList(statemNum);
  }
  for (StmtId h : pfOptHyps_) {
    if (spansEqual(mString, db_.mathSpan(h))) {
      return {h};
    }
  }

  const bool useMemo = pfMemoEnabled_ && statemNum == pfMemoStmt_ &&
                       maxEDepth == 0 && !noDistinct && overrideFlag == 2;
  uint64_t memoHash = 0;
  if (useMemo) {
    memoHash = hashMath(mString);
    auto mit = pfMemo_.find(memoHash);
    if (mit != pfMemo_.end()) {
      for (const PfMemoEntry& e : mit->second) {
        if (spansEqual(mString, e.key)) {
          return e.found ? e.proof : ProofString{};
        }
      }
    }
  }
  auto storeMemo = [&](ProofString res) -> ProofString {
    if (useMemo && !pfSawMathbox_ && !pfMaxDepthExceeded_ && pfTrials_ <= userMaxProveFloat) {
      pfMemo_[memoHash].push_back(PfMemoEntry{
          .key = MathString(mString.begin(), mString.end()),
          .proof = res,
          .found = !res.empty(),
      });
    }
    return res;
  };

  // Self-scan existing proved steps via hash index (backwards for exact tie-breaking).
  const ProofInProgress& ap = activePip();
  if (!isMinimizeWorker_) ensurePipIndex();
  if (pipIdx_) {
    const uint64_t th = useMemo ? memoHash : hashMath(mString);
    auto tit = pipIdx_->targetSteps.find(th);
    if (tit != pipIdx_->targetSteps.end()) {
      const auto& bucket = tit->second;
      for (std::size_t bi = bucket.size(); bi > 0; --bi) {
        const long selfScanStep = bucket[bi - 1];
        const std::size_t uSelf = static_cast<std::size_t>(selfScanStep);
        if (!spansEqual(mString, ap.target[uSelf])) continue;
        const long spLen = subproofLen(ap.proof, selfScanStep);
        const std::size_t spStart = static_cast<std::size_t>(selfScanStep - spLen + 1);
        const std::size_t spEnd = static_cast<std::size_t>(selfScanStep + 1);
        bool hasUnknown = false;
        for (std::size_t k = spStart; k < spEnd; ++k) {
          if (ap.proof[k] == kProofUnknown) {
            hasUnknown = true;
            break;
          }
        }
        if (hasUnknown) continue;
        return storeMemo(ProofString(ap.proof.begin() + static_cast<std::ptrdiff_t>(spStart),
                                     ap.proof.begin() + static_cast<std::ptrdiff_t>(spEnd)));
      }
    }
  }

  // Indexed descending scan over assertions matching mString[0].
  if (!isMinimizeWorker_) db_.ensureAssertionIndex();
  const auto& matchInfos = db_.stmtMatchInfo();
  const std::size_t nToks = static_cast<std::size_t>(db_.numMathTokens);
  const auto& mathToks = db_.mathTokens;
  auto isBaseCon = [&](TokenId tok) noexcept {
    return tok >= 0 && static_cast<std::size_t>(tok) < nToks &&
           mathToks[static_cast<std::size_t>(tok)].tokenType == kTokCon;
  };
  const std::vector<StmtId>* conList = nullptr;
  const std::vector<StmtId>* varList = nullptr;
  bool useIndex = false;
  const TokenId c0 = mString.front();
  TokenId mFirst = -1, mSecond = -1, mLast = -1;
  if (isBaseCon(c0)) {
    mFirst = c0;
    if (mString.size() > 1 && isBaseCon(mString[1])) mSecond = mString[1];
    useIndex = true;
    if (pfDepth_ > maxEDepth) {
      conList = &db_.syntaxByFirstCon()[static_cast<std::size_t>(c0)];
      varList = &db_.syntaxByVarFirst();
    } else {
      conList = &db_.assertByFirstCon()[static_cast<std::size_t>(c0)];
      varList = &db_.assertByVarFirst();
    }
  }
  if (isBaseCon(mString.back())) mLast = mString.back();
  const uint64_t mMask = db_.mathConstMask(mString);

  long conIdx = -1;
  long varIdx = -1;
  StmtId scanStmt = statemNum - 1;
  if (useIndex) {
    conIdx = static_cast<long>(
                 std::lower_bound(conList->begin(), conList->end(), statemNum) -
                 conList->begin()) -
             1;
    varIdx = static_cast<long>(
                 std::lower_bound(varList->begin(), varList->end(), statemNum) -
                 varList->begin()) -
             1;
  }

  if (pfStates_.size() < static_cast<std::size_t>(pfDepth_)) {
    pfStates_.resize(static_cast<std::size_t>(pfDepth_));
  }
  UnifyState& stateVector = pfStates_[static_cast<std::size_t>(pfDepth_ - 1)];
  stateVector.clear();

  while (true) {
    StmtId stmt = 0;
    if (useIndex) {
      if (varIdx < 0) {
        if (conIdx < 0) break;
        stmt = (*conList)[static_cast<std::size_t>(conIdx--)];
      } else if (conIdx < 0) {
        stmt = (*varList)[static_cast<std::size_t>(varIdx--)];
      } else if ((*conList)[static_cast<std::size_t>(conIdx)] >
                 (*varList)[static_cast<std::size_t>(varIdx)]) {
        stmt = (*conList)[static_cast<std::size_t>(conIdx--)];
      } else {
        stmt = (*varList)[static_cast<std::size_t>(varIdx--)];
      }
    } else {
      if (scanStmt < 1) break;
      stmt = scanStmt--;
    }
    if (quickMatchWithMeta(matchInfos[static_cast<std::size_t>(stmt)], stmt, mString,
                           mFirst, mSecond, mLast, mMask) == 0) {
      continue;
    }

    if (overrideFlag == 0 && db_.getMarkupFlag(stmt, kMarkupUsageDiscouraged)) {
      continue;
    }

    if (!mathboxFlag && inDiffMathboxesFn && inDiffMathboxesFn(stmt, statemNum)) {
      continue;
    }

    if (noDistinct && !db_.reqDisjASpan(stmt).empty()) {
      continue;
    }

    const std::span<const TokenId> stmtMath = db_.mathSpan(stmt);
    const std::span<const StmtId> stmtReqHyps = db_.reqHypSpan(stmt);
    const std::span<const TokenId> stmtReqVars = db_.reqVarSpan(stmt);
    const long schReqHyps = static_cast<long>(stmtReqHyps.size());
    const std::size_t uSchReqHyps = static_cast<std::size_t>(schReqHyps);

    bool skipStmt = false;
    bool firstEHyp = true;
    for (StmtId hypStmt : stmtReqHyps) {
      if (db_.statements[static_cast<std::size_t>(hypStmt)].type != kStmtE) continue;
      if (pfDepth_ > maxEDepth) {
        skipStmt = true;
        break;
      }
      if (firstEHyp) {
        if (newVarMark_.size() < db_.mathTokens.size()) {
          newVarMark_.resize(db_.mathTokens.size(), 0);
        }
        if (++newVarGen_ == 0) {
          std::fill(newVarMark_.begin(), newVarMark_.end(), 0);
          newVarGen_ = 1;
        }
        for (TokenId v : stmtReqVars) {
          if (v >= 0 && static_cast<std::size_t>(v) < newVarMark_.size()) {
            newVarMark_[static_cast<std::size_t>(v)] = newVarGen_;
          }
        }
        for (TokenId sym : stmtMath) {
          if (sym >= 0 && static_cast<std::size_t>(sym) < newVarMark_.size()) {
            newVarMark_[static_cast<std::size_t>(sym)] = 0;
          }
        }
        for (TokenId v : stmtReqVars) {
          if (v >= 0 && static_cast<std::size_t>(v) < newVarMark_.size() &&
              newVarMark_[static_cast<std::size_t>(v)] == newVarGen_) {
            skipStmt = true;
            break;
          }
        }
        if (skipStmt) break;
        firstEHyp = false;
      }
    }
    if (skipStmt) continue;

    if (lacksDummyVarMapping(stmt)) continue;

    if (pfFrames_.size() < static_cast<std::size_t>(pfDepth_)) {
      pfFrames_.resize(static_cast<std::size_t>(pfDepth_));
    }
    PfFrame& frame = pfFrames_[static_cast<std::size_t>(pfDepth_ - 1)];
    MathString& scheme = frame.scheme;
    scheme.assign(stmtMath.begin(), stmtMath.end());
    mapReqVarsToDummyVars(stmt, static_cast<long>(stmtReqVars.size()));
    if (workerNeedsFallback_) return {};
    applyDummyMap(scheme);

    auto& hypList = frame.hypList;
    auto& hypOrdMap = frame.hypOrdMap;
    auto& hypProofList = frame.hypProofList;
    hypList.resize(uSchReqHyps);
    hypOrdMap.resize(uSchReqHyps);
    hypProofList.resize(uSchReqHyps);

    for (long hyp = 0; hyp < schReqHyps; ++hyp) {
      const std::size_t uHyp = static_cast<std::size_t>(hyp);
      const auto hSpan = db_.mathSpan(stmtReqHyps[uHyp]);
      hypList[uHyp].assign(hSpan.begin(), hSpan.end());
      applyDummyMap(hypList[uHyp]);
      hypOrdMap[uHyp] = hyp;
    }

    unifier_.unifTrialCount = 1;
    bool reEntryFlag = false;

    while (true) {
      const char tmpFlag = unifier_.unifyH(scheme, mString, stateVector, reEntryFlag);
      if (tmpFlag == 0) break;
      if (tmpFlag == 2) {
        io_.print("Unification timed out.  "
                  "SET UNIFICATION_TIMEOUT larger for better results.\n");
        unifier_.unifTrialCount = 1;
        break;
      }
      reEntryFlag = true;

      bool breakFlag = false;
      long failedHyp = 0;
      for (long hyp = 0; hyp < schReqHyps; ++hyp) {
        const std::size_t mapped = static_cast<std::size_t>(hypOrdMap[static_cast<std::size_t>(hyp)]);
        bool newVar = false;
        unifier_.makeSubstUnifInto(newVar, hypList[mapped], stateVector, frame.subst);
        if (newVar) {
          io_.bug(1808);
          breakFlag = true;
          failedHyp = hyp;
          break;
        }
        const long saveTrialCount = unifier_.unifTrialCount;
        ProofString hypProof = proveFloating(frame.subst, statemNum, maxEDepth, step,
                                             noDistinct, overrideFlag, mathboxFlag);
        unifier_.unifTrialCount = saveTrialCount;

        if (hypProof.empty()) {
          breakFlag = true;
          failedHyp = hyp;
          break;
        }
        hypProofList[mapped] = std::move(hypProof);
      }

      if (breakFlag) {
        if (pfTrials_ > userMaxProveFloat) {
          return {};
        }
        // Move failing hypothesis to the front of hypOrdMap for faster next trial.
        const long j = hypOrdMap[static_cast<std::size_t>(failedHyp)];
        for (long i = failedHyp; i >= 1; --i) {
          hypOrdMap[static_cast<std::size_t>(i)] = hypOrdMap[static_cast<std::size_t>(i - 1)];
        }
        hypOrdMap[0] = j;
        continue;
      }

      // All hypotheses proved: assemble proof.
      std::size_t totalLen = 1;
      for (const ProofString& hp : hypProofList) totalLen += hp.size();
      ProofString proof;
      proof.reserve(totalLen);
      for (const ProofString& hp : hypProofList) {
        proof.insert(proof.end(), hp.begin(), hp.end());
      }

      if (!isMinimizeWorker_ && db_.getMarkupFlag(stmt, kMarkupUsageDiscouraged)) {
        switch (overrideFlag) {
          case 0: io_.bug(1869); break;
          case 2: break;
          case 1:
            io_.print(">>> ?Warning: Overriding discouraged usage of statement \"%s\".\n",
                      db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName.c_str());
            break;
          default: io_.bug(1870); break;
        }
      }

      if (mathboxFlag && inDiffMathboxesFn && inDiffMathboxesFn(stmt, activeProveStmt())) {
        pfSawMathbox_ = true;
        const std::string mboxUser = getMathboxUserFn ? getMathboxUserFn(stmt) : std::string{};
        io_.printLongLine(
            "Used \"" + db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName +
                "\" from the mathbox for " + mboxUser + ".",
            "  ", " ");
      }

      proof.push_back(stmt);
      return storeMemo(std::move(proof));
    }
  }

  return storeMemo({});
}

char ProofAssistant::quickMatchWithMeta(const Database::StmtMatchInfo& info,
                                        StmtId trialStmt,
                                        std::span<const TokenId> mString,
                                        TokenId mFirst, TokenId mSecond,
                                        TokenId mLast, uint64_t mMask) const {
  if (info.minLen == 0) return 0;
  if (mFirst >= 0 && info.firstCon >= 0 && mFirst != info.firstCon) return 0;
  if (mSecond >= 0 && info.secondCon >= 0 && mSecond != info.secondCon) return 0;
  if (mLast >= 0 && info.lastCon >= 0 && mLast != info.lastCon) return 0;
  if (unifier_.minSubstLen > 0 && mString.size() < static_cast<std::size_t>(info.minLen)) {
    return 0;
  }
  if ((info.constMask & ~mMask) != 0) return 0;

  const std::span<const TokenId> stmtMath = db_.mathSpan(trialStmt);
  const std::size_t nToks = db_.mathTokens.size();
  if (qmfMark_.size() < nToks) {
    qmfMark_.resize(nToks, 0);
  }
  if (++qmfGen_ == 0) {
    std::fill(qmfMark_.begin(), qmfMark_.end(), 0);
    qmfGen_ = 1;
  }
  const uint32_t gen = qmfGen_;
  for (TokenId sym : stmtMath) {
    if (sym >= 0 && static_cast<std::size_t>(sym) < qmfMark_.size()) {
      qmfMark_[static_cast<std::size_t>(sym)] = gen;
    }
  }
  for (TokenId sym : mString) {
    if (sym >= 0 && static_cast<std::size_t>(sym) < qmfMark_.size()) {
      qmfMark_[static_cast<std::size_t>(sym)] = 0;
    }
  }
  for (TokenId sym : stmtMath) {
    if (sym >= 0 && static_cast<std::size_t>(sym) < nToks &&
        db_.mathTokens[static_cast<std::size_t>(sym)].tokenType == kTokCon &&
        qmfMark_[static_cast<std::size_t>(sym)] == gen) {
      return 0;
    }
  }
  return 1;
}

char ProofAssistant::quickMatchFilter(StmtId trialStmt,
                                      std::span<const TokenId> mString,
                                      bool dummyVarFlag) const {
  if (trialStmt < 1 || trialStmt > db_.numStatements || mString.empty()) return 0;
  const char type = db_.statements[static_cast<std::size_t>(trialStmt)].type;
  if (type != kStmtP && type != kStmtA) return 0;

  if (db_.assertIndexReady()) {
    const auto& info = db_.stmtMatchInfo()[static_cast<std::size_t>(trialStmt)];
    if (info.minLen == 0) return 0;
    const std::size_t nToks = static_cast<std::size_t>(db_.numMathTokens);
    const auto& mathToks = db_.mathTokens;
    auto isCon = [&](TokenId t) noexcept {
      return t >= 0 && static_cast<std::size_t>(t) < nToks &&
             mathToks[static_cast<std::size_t>(t)].tokenType == kTokCon;
    };
    TokenId mFirst = -1, mSecond = -1, mLast = -1;
    if (isCon(mString.front())) {
      mFirst = mString.front();
      if (mString.size() > 1 && isCon(mString[1])) mSecond = mString[1];
    }
    if (isCon(mString.back())) mLast = mString.back();
    if (mFirst >= 0 && info.firstCon >= 0 && mFirst != info.firstCon) return 0;
    if (mSecond >= 0 && info.secondCon >= 0 && mSecond != info.secondCon) return 0;
    if (mLast >= 0 && info.lastCon >= 0 && mLast != info.lastCon) return 0;
    if (unifier_.minSubstLen > 0 && mString.size() < static_cast<std::size_t>(info.minLen)) {
      return 0;
    }
    if (!dummyVarFlag) {
      const uint64_t mMask = db_.mathConstMask(mString);
      return quickMatchWithMeta(info, trialStmt, mString, mFirst, mSecond, mLast, mMask);
    }
    return 1;
  }

  const std::span<const TokenId> stmtMath = db_.mathSpan(trialStmt);
  if (stmtMath.empty()) return 0;

  const std::size_t nToks = db_.mathTokens.size();
  auto isCon = [&](TokenId t) noexcept {
    return t >= 0 && static_cast<std::size_t>(t) < nToks &&
           db_.mathTokens[static_cast<std::size_t>(t)].tokenType == kTokCon;
  };

  const TokenId firstSymbol = isCon(mString.front()) ? mString.front() : 0;
  const TokenId secondSymbol =
      (firstSymbol && mString.size() > 1 && isCon(mString[1])) ? mString[1] : 0;
  const TokenId lastSymbol = isCon(mString.back()) ? mString.back() : 0;

  if (firstSymbol && firstSymbol != stmtMath.front() && isCon(stmtMath.front())) return 0;
  if (secondSymbol && stmtMath.size() > 1 && secondSymbol != stmtMath[1] &&
      isCon(stmtMath.front()) && isCon(stmtMath[1])) {
    return 0;
  }
  if (lastSymbol && lastSymbol != stmtMath.back() && isCon(stmtMath.back())) return 0;

  if (!dummyVarFlag) {
    if (qmfMark_.size() < nToks) {
      qmfMark_.resize(nToks, 0);
    }
    if (++qmfGen_ == 0) {
      std::fill(qmfMark_.begin(), qmfMark_.end(), 0);
      qmfGen_ = 1;
    }
    for (TokenId sym : stmtMath) {
      if (sym >= 0 && static_cast<std::size_t>(sym) < qmfMark_.size()) {
        qmfMark_[static_cast<std::size_t>(sym)] = qmfGen_;
      }
    }
    for (TokenId sym : mString) {
      if (sym >= 0 && static_cast<std::size_t>(sym) < qmfMark_.size()) {
        qmfMark_[static_cast<std::size_t>(sym)] = 0;
      }
    }
    for (TokenId sym : stmtMath) {
      if (isCon(sym) && qmfMark_[static_cast<std::size_t>(sym)] == qmfGen_) {
        return 0;
      }
    }
  }

  return 1;
}

void ProofAssistant::populateSol0(StmtId repStatemNum, StmtId prvStatemNum,
                                  long schReqHyps, long schEHyps,
                                  const UnifyState& stateVector, Sol0Entry& entry) {
  const std::size_t uSchReqHyps = static_cast<std::size_t>(schReqHyps);
  if (entry.hyps.size() < uSchReqHyps) entry.hyps.resize(uSchReqHyps);
  entry.impossible = false;

  const auto provReqHyps = db_.reqHypSpan(prvStatemNum);
  const long reqHyps = static_cast<long>(provReqHyps.size());
  const std::size_t numDecl = static_cast<std::size_t>(db_.numMathTokens);
  const uint8_t* isVar = db_.tokenIsVar.data();
  const bool noDummySteps = pipIdx_->dummySteps.empty();
  const bool minSubstPos = unifier_.minSubstLen > 0;
  const auto& mathToks = db_.mathTokens;
  const std::size_t nToks = mathToks.size();
  auto isCon = [&](TokenId t) noexcept {
    return t >= 0 && static_cast<std::size_t>(t) < nToks &&
           mathToks[static_cast<std::size_t>(t)].tokenType == kTokCon;
  };

  for (long hyp = 0; hyp < schReqHyps; ++hyp) {
    const std::size_t uHyp = static_cast<std::size_t>(hyp);
    const std::size_t mapped = static_cast<std::size_t>(rsHypSortMap_[uHyp]);
    Sol0Hyp& s0 = entry.hyps[uHyp];
    s0.constMask = 0;
    s0.prefLen = 0;
    s0.sufLen = 0;
    s0.groundBucket = nullptr;
    s0.minStep = 0;
    s0.maxStep = -1;
    s0.ngBucket = nullptr;
    s0.matchProvReqIdx = -1;
    s0.dummyVarFlag = false;
    s0.hasNgBucket = false;

    bool dummyVarFlag = false;
    unifier_.makeSubstUnifInto(dummyVarFlag, rsHypList_[mapped], stateVector, s0.subst);
    s0.dummyVarFlag = dummyVarFlag;

    if (!dummyVarFlag) {
      for (long rIdx = 0; rIdx < reqHyps; ++rIdx) {
        if (spansEqual(db_.mathSpan(provReqHyps[static_cast<std::size_t>(rIdx)]), s0.subst)) {
          s0.matchProvReqIdx = static_cast<int32_t>(rIdx);
          break;
        }
      }
      auto bit = pipIdx_->targetSteps.find(hashMath(s0.subst));
      if (bit != pipIdx_->targetSteps.end() && !bit->second.empty()) {
        s0.groundBucket = &bit->second;
        s0.minStep = bit->second.front();
        s0.maxStep = bit->second.back();
      }
      if (hyp < schEHyps && s0.matchProvReqIdx < 0 && !s0.groundBucket) {
        entry.impossible = true;
        return;
      }
    } else {
      s0.constMask = db_.mathConstMask(s0.subst);
      {
        const std::size_t sLen = s0.subst.size();
        const TokenId numTok = db_.numMathTokens;
        uint32_t p = 0;
        while (p < sLen && s0.subst[p] < numTok) ++p;
        uint32_t sf = 0;
        while (sf < sLen && s0.subst[sLen - 1 - sf] < numTok) ++sf;
        s0.prefLen = p;
        s0.sufLen = sf;
      }
      if (noDummySteps) {
        std::size_t bestSz = SIZE_MAX;
        for (TokenId tok : s0.subst) {
          if (tok < 0 || static_cast<std::size_t>(tok) >= numDecl) continue;
          if (isVar[static_cast<std::size_t>(tok)]) continue;
          const auto& b = pipIdx_->stepsByCon[static_cast<std::size_t>(tok)];
          if (b.size() < bestSz) {
            bestSz = b.size();
            s0.ngBucket = &b;
            s0.hasNgBucket = true;
            if (bestSz == 0) break;
          }
        }
      }
      if (hyp == 0 && hyp < schEHyps && s0.hasNgBucket && s0.ngBucket->empty()) {
        bool anyReqHyp = false;
        const bool s0FirstCon = !s0.subst.empty() && isCon(s0.subst.front());
        for (long rIdx = 0; rIdx < reqHyps; ++rIdx) {
          const auto hSpan = db_.mathSpan(provReqHyps[static_cast<std::size_t>(rIdx)]);
          if (minSubstPos && hSpan.size() < s0.subst.size()) continue;
          if (s0FirstCon && !hSpan.empty() && isCon(hSpan.front()) &&
              hSpan.front() != s0.subst.front()) {
            continue;
          }
          if ((s0.constMask & ~db_.mathConstMask(hSpan)) != 0) continue;
          anyReqHyp = true;
          break;
        }
        if (!anyReqHyp) {
          entry.impossible = true;
          return;
        }
      }
    }
  }
  (void)repStatemNum;
}

bool ProofAssistant::tryMinimizeSolution(StmtId repStatemNum, long prfStep, long sublen,
                                         StmtId prvStatemNum, long schReqHyps, long schEHyps,
                                         const UnifyState& stateVector,
                                         const Sol0Entry* cachedSol0,
                                         ProofString& outNewSub) {
  outNewSub.clear();
  lastTryReachedF_ = (schReqHyps == 0);
  lastTryHitTimeout_ = false;
  const ProofInProgress& ap = activePip();
  const long scanUpperBound = prfStep;
  const long scanLowerBound = scanUpperBound - sublen + 1;
  const auto replReqHyps = db_.reqHypSpan(repStatemNum);
  const auto provReqHyps = db_.reqHypSpan(prvStatemNum);
  const long reqHyps = static_cast<long>(provReqHyps.size());
  const std::size_t uSchReqHyps = static_cast<std::size_t>(schReqHyps);
  const std::size_t nToks = db_.mathTokens.size();
  const std::size_t numDecl = static_cast<std::size_t>(db_.numMathTokens);
  const TokenId numMathToks = db_.numMathTokens;
  const uint8_t* isVar = db_.tokenIsVar.data();
  const bool noDummySteps = pipIdx_->dummySteps.empty();

  enum class HypReEntry : uint8_t {
    Fresh = 1,
    ReEntry = 2,
    FromProveFloat = 3,
  };

  auto& hypList = rsHypList_;
  auto& hypSortMap = rsHypSortMap_;
  auto& hypProofList = rsHypProofs_;
  auto& hypProofRefs = rsHypProofRefs_;
  auto& hypStateVectorList = rsHypState_;
  auto& hypReEntryFlagList = rsHypReEntry_;
  auto& hypStepList = rsHypStep_;
  auto& hypMakeSubstList = rsHypSubst_;
  auto& hasFloatingProof = rsHasFloat_;

  for (std::size_t i = 0; i < uSchReqHyps; ++i) {
    hypProofRefs[i].clear();
    hypStateVectorList[i].clear();
    hypReEntryFlagList[i] = static_cast<uint8_t>(HypReEntry::Fresh);
    hypStepList[i] = 0;
    hypMakeSubstList[i].clear();
    hasFloatingProof[i] = 0;
  }

  bool noHypMatch = false;
  for (long hyp = 0; hyp < schReqHyps; ++hyp) {
    if (hyp >= schEHyps) lastTryReachedF_ = true;
    const std::size_t uHyp = static_cast<std::size_t>(hyp);
    const std::size_t mapped = static_cast<std::size_t>(hypSortMap[uHyp]);

    bool dummyVarFlag = false;
    const MathString* hSubstPtr = nullptr;
    uint64_t hSubstMask = 0;
    uint32_t hPrefLen = 0;
    uint32_t hSufLen = 0;
    bool hasPrePrefSuf = false;
    const std::vector<long>* groundBucket = nullptr;
    long gMinStep = 0;
    long gMaxStep = -1;
    int32_t gProvReqIdx = -2;  // -2 = unknown (non-cached)
    const std::vector<int32_t>* ngBucket = nullptr;
    bool hasPreNgBucket = false;

    if (cachedSol0) {
      const Sol0Hyp& s0 = cachedSol0->hyps[uHyp];
      dummyVarFlag = s0.dummyVarFlag;
      if (!dummyVarFlag) {
        hSubstPtr = &s0.subst;
        groundBucket = s0.groundBucket;
        gMinStep = s0.minStep;
        gMaxStep = s0.maxStep;
        gProvReqIdx = s0.matchProvReqIdx;
      } else {
        bool anyChain = false;
        if (hyp > 0) {
          for (long i = 0; i < hyp && i < schEHyps; ++i) {
            const std::size_t uI = static_cast<std::size_t>(i);
            if (hasFloatingProof[uI]) continue;
            const std::size_t mappedI = static_cast<std::size_t>(hypSortMap[uI]);
            if (hypStateVectorList[mappedI].stackTop >= 0) {
              anyChain = true;
              break;
            }
          }
        }
        if (!anyChain) {
          hSubstPtr = &s0.subst;
          hSubstMask = s0.constMask;
          hPrefLen = s0.prefLen;
          hSufLen = s0.sufLen;
          hasPrePrefSuf = true;
          ngBucket = s0.ngBucket;
          hasPreNgBucket = s0.hasNgBucket;
        } else {
          hypMakeSubstList[mapped] = s0.subst;
          for (long i = 0; i < hyp && i < schEHyps; ++i) {
            const std::size_t uI = static_cast<std::size_t>(i);
            if (hasFloatingProof[uI]) continue;
            const std::size_t mappedI = static_cast<std::size_t>(hypSortMap[uI]);
            if (hypStateVectorList[mappedI].stackTop < 0) continue;
            unifier_.makeSubstUnifInto(dummyVarFlag, hypMakeSubstList[mapped],
                                       hypStateVectorList[mappedI], rsHypSubstTmp_);
            hypMakeSubstList[mapped].swap(rsHypSubstTmp_);
          }
          hSubstPtr = &hypMakeSubstList[mapped];
        }
      }
    } else {
      unifier_.makeSubstUnifInto(dummyVarFlag, hypList[mapped], stateVector, hypMakeSubstList[mapped]);
      if (dummyVarFlag) {
        for (long i = 0; i < hyp && i < schEHyps; ++i) {
          const std::size_t uI = static_cast<std::size_t>(i);
          if (hasFloatingProof[uI]) continue;
          const std::size_t mappedI = static_cast<std::size_t>(hypSortMap[uI]);
          if (hypStateVectorList[mappedI].stackTop < 0) continue;
          unifier_.makeSubstUnifInto(dummyVarFlag, hypMakeSubstList[mapped],
                                     hypStateVectorList[mappedI], rsHypSubstTmp_);
          hypMakeSubstList[mapped].swap(rsHypSubstTmp_);
        }
      }
      hSubstPtr = &hypMakeSubstList[mapped];
    }

    hasFloatingProof[uHyp] = 0;
    const MathString& hSubst = *hSubstPtr;

    const char hType = db_.statements[static_cast<std::size_t>(replReqHyps[mapped])].type;
    if (hyp < schEHyps) {
      if (hType != kStmtE) io_.bug(1823);
    } else {
      if (hType != kStmtF) io_.bug(1824);
    }

    bool foundTrialStepMatch = false;
    bool reenterFFlag = false;
    long trialStep = 0;
    if (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::ReEntry)) {
      trialStep = hypStepList[mapped];
      if (hyp >= schEHyps || hasFloatingProof[uHyp]) {
        reenterFFlag = true;
      }
    } else if (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh)) {
      trialStep = scanLowerBound - reqHyps;
    } else if (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::FromProveFloat)) {
      hypReEntryFlagList[mapped] = static_cast<uint8_t>(HypReEntry::Fresh);
      reenterFFlag = true;
      trialStep = scanUpperBound;
    } else {
      io_.bug(1826);
    }

    const bool isFresh = (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh));
    const bool useGroundBucket = !dummyVarFlag && isFresh;
    std::size_t groundBucketPos = 0;
    bool groundSkipAll = false;
    if (useGroundBucket) {
      if (gProvReqIdx == -2) {
        auto bit = pipIdx_->targetSteps.find(hashMath(hSubst));
        if (bit != pipIdx_->targetSteps.end() && !bit->second.empty()) {
          groundBucket = &bit->second;
          gMinStep = groundBucket->front();
          gMaxStep = groundBucket->back();
        }
      } else if (gProvReqIdx >= 0) {
        // Jump straight to the exact matching required hypothesis.
        trialStep = scanLowerBound - reqHyps + gProvReqIdx;
      } else {
        // No provReqHyp matches this ground hyp; jump straight to subproof range.
        trialStep = scanLowerBound;
        if (!groundBucket || gMaxStep < scanLowerBound || gMinStep >= scanUpperBound) {
          groundSkipAll = true;
        }
      }
      if (!groundSkipAll && groundBucket) {
        if (gMaxStep < scanLowerBound || gMinStep >= scanUpperBound) {
          groundBucket = nullptr;
        } else {
          groundBucketPos = static_cast<std::size_t>(
              std::lower_bound(groundBucket->begin(), groundBucket->end(), scanLowerBound) -
              groundBucket->begin());
        }
      }
    }

    if (dummyVarFlag && !hasPrePrefSuf &&
        hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh)) {
      const std::size_t sLen = hSubst.size();
      uint32_t p = 0;
      while (p < sLen && hSubst[p] < numMathToks) ++p;
      uint32_t sf = 0;
      while (sf < sLen && hSubst[sLen - 1 - sf] < numMathToks) ++sf;
      hPrefLen = p;
      hSufLen = sf;
    }

    const bool useNgBucket = dummyVarFlag && noDummySteps && isFresh;
    std::size_t ngBucketPos = 0;
    if (useNgBucket) {
      if (!hasPreNgBucket) {
        hSubstMask = db_.mathConstMask(hSubst);
        std::size_t bestSz = SIZE_MAX;
        for (TokenId tok : hSubst) {
          if (tok < 0 || static_cast<std::size_t>(tok) >= numDecl) continue;
          if (isVar[static_cast<std::size_t>(tok)]) continue;
          const auto& b = pipIdx_->stepsByCon[static_cast<std::size_t>(tok)];
          if (b.size() < bestSz) {
            bestSz = b.size();
            ngBucket = &b;
            if (bestSz == 0) break;
          }
        }
      }
      if (ngBucket && !ngBucket->empty()) {
        ngBucketPos = static_cast<std::size_t>(
            std::lower_bound(ngBucket->begin(), ngBucket->end(),
                             static_cast<int32_t>(scanLowerBound)) -
            ngBucket->begin());
      }
    }

    if (!groundSkipAll) {
      for (; trialStep < scanUpperBound; ++trialStep) {
        if (useGroundBucket &&
            hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh) &&
            trialStep >= scanLowerBound) {
          if (!groundBucket) break;
          while (groundBucketPos < groundBucket->size() &&
                 (*groundBucket)[groundBucketPos] < trialStep) {
            ++groundBucketPos;
          }
          if (groundBucketPos >= groundBucket->size() ||
              (*groundBucket)[groundBucketPos] >= scanUpperBound) {
            break;
          }
          trialStep = (*groundBucket)[groundBucketPos];
          ++groundBucketPos;
        } else if (useNgBucket &&
                   hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh) &&
                   trialStep >= scanLowerBound && ngBucket != nullptr) {
          while (ngBucketPos < ngBucket->size() &&
                 (*ngBucket)[ngBucketPos] < trialStep) {
            ++ngBucketPos;
          }
          if (ngBucketPos >= ngBucket->size() ||
              (*ngBucket)[ngBucketPos] >= scanUpperBound) {
            break;
          }
          trialStep = (*ngBucket)[ngBucketPos];
          ++ngBucketPos;
        }

        std::span<const TokenId> hypTestPtr;
        bool hypOrSubproofFlag = false;
        if (trialStep < scanLowerBound) {
          hypOrSubproofFlag = false;
          const std::size_t rIdx = static_cast<std::size_t>(trialStep - (scanLowerBound - reqHyps));
          hypTestPtr = db_.mathSpan(provReqHyps[rIdx]);
        } else {
          hypOrSubproofFlag = true;
          hypTestPtr = ap.target[static_cast<std::size_t>(trialStep)];
        }

        if (!dummyVarFlag) {
          if (!spansEqual(hypTestPtr, hSubst)) continue;
        }

        if (!hypTestPtr.empty() && !hSubst.empty()) {
          const TokenId t0 = hypTestPtr[0];
          const TokenId s0 = hSubst[0];
          if (t0 >= 0 && static_cast<std::size_t>(t0) < nToks &&
              s0 >= 0 && static_cast<std::size_t>(s0) < nToks &&
              db_.mathTokens[static_cast<std::size_t>(t0)].tokenType == kTokCon &&
              db_.mathTokens[static_cast<std::size_t>(s0)].tokenType == kTokCon &&
              t0 != s0) {
            continue;
          }
        }

        if (trialStep >= scanLowerBound &&
            hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh)) {
          if (pipIdx_->prevSameTarget[static_cast<std::size_t>(trialStep)] >= scanLowerBound) {
            continue;
          }
        }

        if (dummyVarFlag && hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh)) {
          const bool targetNoDummy =
              (trialStep < scanLowerBound)
                  ? !hasDummyVarToken(hypTestPtr, numMathToks)
                  : !pipIdx_->stepHasDummy[static_cast<std::size_t>(trialStep)];
          if (targetNoDummy) {
            if (unifier_.minSubstLen > 0 && hypTestPtr.size() < hSubst.size()) continue;
            if (hPrefLen > 0 &&
                (hypTestPtr.size() < hPrefLen ||
                 std::memcmp(hypTestPtr.data(), hSubst.data(),
                             static_cast<std::size_t>(hPrefLen) * sizeof(TokenId)) != 0)) {
              continue;
            }
            if (hSufLen > 0 &&
                (hypTestPtr.size() < hSufLen ||
                 std::memcmp(hypTestPtr.data() + hypTestPtr.size() - hSufLen,
                             hSubst.data() + hSubst.size() - hSufLen,
                             static_cast<std::size_t>(hSufLen) * sizeof(TokenId)) != 0)) {
              continue;
            }
          }
          if (useNgBucket && trialStep >= scanLowerBound) {
            const int32_t uid = pipIdx_->stepUniqueId[static_cast<std::size_t>(trialStep)];
            if (uid >= 0 &&
                (hSubstMask & ~pipIdx_->uniqueConstMask[static_cast<std::size_t>(uid)]) != 0) {
              continue;
            }
          }
        }

        char uFlag = 0;
        const bool isGroundExact =
            !dummyVarFlag &&
            hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh) &&
            (trialStep < scanLowerBound
                 ? !hasDummyVarToken(hypTestPtr, numMathToks)
                 : !pipIdx_->stepHasDummy[static_cast<std::size_t>(trialStep)]);
        const bool hypReEntry =
            (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::ReEntry));
        if (isGroundExact) {
          hypStateVectorList[mapped].clear();
          hypStateVectorList[mapped].stackTop = -1;
          hypStateVectorList[mapped].active = true;
          uFlag = 1;
        } else {
          unifier_.unifTrialCount = 1;
          if (hypReEntryFlagList[mapped] != static_cast<uint8_t>(HypReEntry::Fresh) &&
              hypReEntryFlagList[mapped] != static_cast<uint8_t>(HypReEntry::ReEntry)) {
            io_.bug(1851);
          }
          uFlag = unifier_.unifyH(hSubst, hypTestPtr,
                                  hypStateVectorList[mapped], hypReEntry);
        }
        if (uFlag == 0 || uFlag == 2) {
          if (uFlag == 2) {
            lastTryHitTimeout_ = true;
            io_.print("Unification timed out.  "
                      "SET UNIFICATION_TIMEOUT larger for better results.\n");
            unifier_.unifTrialCount = 1;
            hypStateVectorList[mapped].clear();
          }
          if (!dummyVarFlag && hypReEntry) {
            trialStep = scanUpperBound - 1;
          }
          hypReEntryFlagList[mapped] = static_cast<uint8_t>(HypReEntry::Fresh);
          continue;
        }

        if (uFlag != 1) io_.bug(1828);

        if (hypReEntryFlagList[mapped] == static_cast<uint8_t>(HypReEntry::Fresh)) {
          bool dup = false;
          if (trialStep >= scanLowerBound) {
            if (pipIdx_->prevSameTarget[static_cast<std::size_t>(trialStep)] >= scanLowerBound) {
              dup = true;
            } else if (gProvReqIdx != -1) {
              for (long rIdx = 0; rIdx < reqHyps; ++rIdx) {
                if (spansEqual(hypTestPtr,
                               db_.mathSpan(provReqHyps[static_cast<std::size_t>(rIdx)]))) {
                  dup = true;
                  break;
                }
              }
            }
          } else {
            for (long i = scanLowerBound - reqHyps; i < trialStep; ++i) {
              const std::size_t rIdx = static_cast<std::size_t>(i - (scanLowerBound - reqHyps));
              if (spansEqual(hypTestPtr, db_.mathSpan(provReqHyps[rIdx]))) {
                dup = true;
                break;
              }
            }
          }
          if (dup) {
            hypStateVectorList[mapped].clear();
            continue;
          }
        }

        hypReEntryFlagList[mapped] = static_cast<uint8_t>(HypReEntry::ReEntry);
        hypStepList[mapped] = trialStep;

        if (!hypOrSubproofFlag) {
          const std::size_t rIdx = static_cast<std::size_t>(trialStep - (scanLowerBound - reqHyps));
          hypProofRefs[mapped] = {HypProofRef::Kind::SingleStmt, provReqHyps[rIdx], 0, 1};
        } else {
          const long spLen = (static_cast<std::size_t>(trialStep) < pipIdx_->stepSublen.size())
                                 ? pipIdx_->stepSublen[static_cast<std::size_t>(trialStep)]
                                 : subproofLen(ap.proof, trialStep);
          const std::size_t spStart = static_cast<std::size_t>(trialStep - spLen + 1);
          const std::size_t spEnd = static_cast<std::size_t>(trialStep + 1);
          hypProofRefs[mapped] = {HypProofRef::Kind::SubproofSpan, 0, spStart, spEnd - spStart};
        }
        foundTrialStepMatch = true;
        break;
      }
    }

    if (!foundTrialStepMatch) {
      if (hyp >= schEHyps && !reenterFFlag && !hasDummyVarToken(hSubst, numMathToks)) {
        const long saveTrialCount = unifier_.unifTrialCount;
        ProofString hypProof = proveFloating(hSubst, prvStatemNum,
                                             0, prfStep, false,
                                             2, true);
        unifier_.unifTrialCount = saveTrialCount;
        if (!hypProof.empty()) {
          hypProofList[mapped] = std::move(hypProof);
          hypProofRefs[mapped] = {HypProofRef::Kind::OwnedFloat, 0, 0,
                                  hypProofList[mapped].size()};
          foundTrialStepMatch = true;
          hypReEntryFlagList[mapped] = static_cast<uint8_t>(HypReEntry::FromProveFloat);
          hasFloatingProof[uHyp] = 1;
        }
      }
    }

    if (!foundTrialStepMatch) {
      if (hyp == 0) {
        noHypMatch = true;
        break;
      }
      hyp -= 2;
    }
  }

  if (noHypMatch) return false;

  std::size_t totalLen = 1;
  for (long hyp = 0; hyp < schReqHyps; ++hyp) {
    const std::size_t uHyp = static_cast<std::size_t>(hyp);
    const std::size_t sz = hypProofRefs[uHyp].size(hypProofList[uHyp]);
    if (sz == 0) io_.bug(1852);
    totalLen += sz;
  }
  outNewSub.reserve(totalLen);
  for (long hyp = 0; hyp < schReqHyps; ++hyp) {
    const std::size_t uHyp = static_cast<std::size_t>(hyp);
    const HypProofRef& ref = hypProofRefs[uHyp];
    switch (ref.kind) {
      case HypProofRef::Kind::SingleStmt:
        outNewSub.push_back(ref.single);
        break;
      case HypProofRef::Kind::SubproofSpan:
        outNewSub.insert(outNewSub.end(),
                         ap.proof.begin() + static_cast<std::ptrdiff_t>(ref.start),
                         ap.proof.begin() + static_cast<std::ptrdiff_t>(ref.start + ref.len));
        break;
      case HypProofRef::Kind::OwnedFloat: {
        const ProofString& hp = hypProofList[uHyp];
        outNewSub.insert(outNewSub.end(), hp.begin(), hp.end());
        break;
      }
      case HypProofRef::Kind::Empty:
        io_.bug(1852);
        break;
    }
  }
  outNewSub.push_back(repStatemNum);
  return true;
}

bool ProofAssistant::findMinimizeStep(StmtId repStatemNum, StmtId prvStatemNum,
                                      bool allowGrowthFlag,
                                      long& outStep, long& outSublen,
                                      ProofString& outNewSub) {
  return findMinimizeStepCore(repStatemNum, prvStatemNum, allowGrowthFlag,
                              outStep, outSublen, outNewSub, nullptr);
}

bool ProofAssistant::findMinimizeBatch(StmtId repStatemNum, StmtId prvStatemNum,
                                       std::vector<MinimizeEdit>& outEdits) {
  long dummyStep = -1, dummySublen = 0;
  ProofString dummySub;
  return findMinimizeStepCore(repStatemNum, prvStatemNum, false,
                              dummyStep, dummySublen, dummySub, &outEdits);
}

bool ProofAssistant::findMinimizeStepCore(StmtId repStatemNum, StmtId prvStatemNum,
                                          bool allowGrowthFlag,
                                          long& outStep, long& outSublen,
                                          ProofString& outNewSub,
                                          std::vector<MinimizeEdit>* outBatch) {
  outStep = -1;
  outSublen = 0;
  outNewSub.clear();
  if (outBatch) outBatch->clear();
  if (repStatemNum < 1 || repStatemNum > db_.numStatements) return false;
  if (!isMinimizeWorker_) db_.ensureAssertionIndex();

  const ProofInProgress& ap = activePip();
  const auto& repInfo = db_.stmtMatchInfo()[static_cast<std::size_t>(repStatemNum)];
  if (repInfo.minLen == 0 || repInfo.lacksDummyMap) return false;
  const auto replReqHyps = db_.reqHypSpan(repStatemNum);
  const long schReqHyps = static_cast<long>(replReqHyps.size());
  const std::size_t uSchReqHyps = static_cast<std::size_t>(schReqHyps);
  const long minReplLen = 1 + schReqHyps;
  const TokenId repFirst = repInfo.firstCon;
  const TokenId repSecond = repInfo.secondCon;
  const TokenId repLast = repInfo.lastCon;
  const uint64_t repMask = repInfo.constMask;
  const std::size_t repMinLen = static_cast<std::size_t>(repInfo.minLen);
  const bool minSubstPositive = unifier_.minSubstLen > 0;
  const bool repFirstIsCon = repFirst >= 0;

  const long plen = static_cast<long>(ap.proof.size());
  if (!isMinimizeWorker_) ensurePipIndex();
  const PipIndex& idx = *pipIdx_;
  if (outBatch && (allowGrowthFlag || isMinimizeWorker_ || !idx.dummySteps.empty())) {
    outBatch = nullptr;
  }
  bool canBatch = false;
  struct WatchAnc {
    long step;
    long lo;
  };
  std::vector<WatchAnc> watchAnc;
  long maxAllowedStep = plen - 1;
  if (outBatch) {
    canBatch = true;
    const std::size_t numDecl = static_cast<std::size_t>(db_.numMathTokens);
    const uint8_t* isVar = db_.tokenIsVar.data();
    for (StmtId hStmt : replReqHyps) {
      if (hStmt < 1 || hStmt > db_.numStatements) {
        canBatch = false;
        break;
      }
      if (db_.statements[static_cast<std::size_t>(hStmt)].type != kStmtE) continue;
      const auto hMath = db_.mathSpan(hStmt);
      if (hMath.empty() || hMath[0] < 0 || static_cast<std::size_t>(hMath[0]) >= numDecl ||
          isVar[static_cast<std::size_t>(hMath[0])] != 0 || db_.isFloatTypecode(hMath[0])) {
        canBatch = false;
        break;
      }
    }
  }
  auto popWatchAnc = [&](long curStep) {
    while (!watchAnc.empty() && curStep < watchAnc.back().lo) {
      watchAnc.pop_back();
    }
  };
  auto pushWatchAnc = [&](long curStep, long curSublen) {
    popWatchAnc(curStep);
    if (watchAnc.empty() || watchAnc.back().step != curStep) {
      watchAnc.push_back({curStep, curStep - curSublen + 1});
    }
  };
  const std::size_t numUnique = idx.uniqueRepStep.size();
  if (stmtMatchStamp_.size() < numUnique) {
    stmtMatchStamp_.resize(numUnique, 0);
    stmtMatchVal_.resize(numUnique, 0);
    stmtMatchSolIdx_.resize(numUnique, -1);
  }
  if (++stmtMatchGen_ == 0) {
    std::fill(stmtMatchStamp_.begin(), stmtMatchStamp_.end(), 0);
    stmtMatchGen_ = 1;
  }
  const uint32_t gen = stmtMatchGen_;
  sol0PoolLen_ = 0;

  bool theoremPrepared = false;
  long schEHyps = 0;
  auto ensurePrepared = [&]() -> bool {
    if (theoremPrepared) return true;
    const long reqVars = static_cast<long>(db_.reqVarSpan(repStatemNum).size());
    const auto replStmtScheme = db_.mathSpan(repStatemNum);
    rsScheme_.assign(replStmtScheme.begin(), replStmtScheme.end());
    mapReqVarsToDummyVars(repStatemNum, reqVars);
    if (workerNeedsFallback_) return false;
    applyDummyMap(rsScheme_);

    if (rsHypList_.size() < uSchReqHyps) {
      rsHypList_.resize(uSchReqHyps);
      rsHypSortMap_.resize(uSchReqHyps);
      rsHypProofs_.resize(uSchReqHyps);
      rsHypProofRefs_.resize(uSchReqHyps);
      rsHypState_.resize(uSchReqHyps);
      rsHypReEntry_.resize(uSchReqHyps);
      rsHypStep_.resize(uSchReqHyps);
      rsHypSubst_.resize(uSchReqHyps);
      rsHasFloat_.resize(uSchReqHyps);
      rsTryLater_.resize(uSchReqHyps);
    }
    for (long hyp = 0; hyp < schReqHyps; ++hyp) {
      const std::size_t uHyp = static_cast<std::size_t>(hyp);
      const auto hSpan = db_.mathSpan(replReqHyps[uHyp]);
      rsHypList_[uHyp].assign(hSpan.begin(), hSpan.end());
      applyDummyMap(rsHypList_[uHyp]);
      rsHypSortMap_[uHyp] = hyp;
    }
    schEHyps = 0;
    for (long hyp = 0; hyp < schReqHyps; ++hyp) {
      const StmtId hStmt =
          replReqHyps[static_cast<std::size_t>(rsHypSortMap_[static_cast<std::size_t>(hyp)])];
      if (db_.statements[static_cast<std::size_t>(hStmt)].type == kStmtE) {
        std::swap(rsHypSortMap_[static_cast<std::size_t>(hyp)],
                  rsHypSortMap_[static_cast<std::size_t>(schEHyps)]);
        ++schEHyps;
      }
    }
    for (long hyp = 0; hyp < schEHyps; ++hyp) {
      for (long i = hyp + 1; i < schEHyps; ++i) {
        if (rsHypList_[static_cast<std::size_t>(rsHypSortMap_[static_cast<std::size_t>(i)])].size() >
            rsHypList_[static_cast<std::size_t>(rsHypSortMap_[static_cast<std::size_t>(hyp)])].size()) {
          std::swap(rsHypSortMap_[static_cast<std::size_t>(hyp)],
                    rsHypSortMap_[static_cast<std::size_t>(i)]);
        }
      }
    }
    theoremPrepared = true;
    return true;
  };

  const auto repSpan = db_.mathSpan(repStatemNum);
  const auto& mci = db_.minimizeCandIndex();
  const bool havePreRun = mci.ready &&
                          static_cast<std::size_t>(repStatemNum) < mci.stmtRunMeta.size() &&
                          mci.stmtRunMeta[static_cast<std::size_t>(repStatemNum)].valid != 0;
  const Database::StmtRunMeta* repRunMeta =
      havePreRun ? &mci.stmtRunMeta[static_cast<std::size_t>(repStatemNum)] : nullptr;
  const bool useDepth = idx.bracketMatchOn && havePreRun && mci.bracketMatchOn;
  const uint64_t repDepthMask =
      useDepth ? mci.stmtDepthMask[static_cast<std::size_t>(repStatemNum)] : 0;
  bool constRunsBuilt = havePreRun;

  const std::vector<int32_t>* rareConSteps = nullptr;
  if (!repInfo.lacksDummyMap) {
    const std::size_t numDecl = static_cast<std::size_t>(db_.numMathTokens);
    const uint8_t* isVar = db_.tokenIsVar.data();
    std::size_t bestSz = SIZE_MAX;
    for (TokenId tok : repSpan) {
      if (tok < 0 || static_cast<std::size_t>(tok) >= numDecl) continue;
      if (isVar[static_cast<std::size_t>(tok)]) continue;
      const std::size_t ut = static_cast<std::size_t>(tok);
      const int32_t maxSl = idx.maxSublenByCon[ut];
      if (maxSl == 0 || (!allowGrowthFlag && maxSl <= minReplLen)) {
        return false;
      }
      const auto& bucket = idx.stepsByCon[ut];
      if (bucket.size() < bestSz) {
        bestSz = bucket.size();
        rareConSteps = &bucket;
      }
    }
  }

  const std::vector<long>* conSteps = nullptr;
  const std::vector<long>* varSteps = nullptr;
  std::size_t rareIdx = rareConSteps ? rareConSteps->size() : 0;
  if (!rareConSteps && repFirstIsCon) {
    conSteps = &idx.stepsByFirstCon[static_cast<std::size_t>(repFirst)];
    varSteps = &idx.stepsByVarFirst;
  }
  std::size_t ci = 0, vi = 0;
  long scanStep = plen - 1;

  enum class AcceptRes : uint8_t { Reject, StopNow, ContinueBatch };
  auto acceptProof = [&](long step, long sublen, ProofString& cand,
                         bool& stepReachedF) -> AcceptRes {
    if (workerNeedsFallback_ || (isMinimizeWorker_ && !io_.printString.empty())) {
      if (outBatch) {
        outBatch->clear();
      } else {
        outStep = step;
        outSublen = sublen;
        outNewSub.clear();
      }
      return AcceptRes::StopNow;
    }
    if (!cand.empty() && elementIn(1, std::span<const StmtId>(cand), kProofUnknown) == 0 &&
        (sublen > static_cast<long>(cand.size()) || allowGrowthFlag)) {
      if (outBatch) {
        const long lo = step - sublen + 1;
        outBatch->push_back(MinimizeEdit{step, lo, std::move(cand)});
        popWatchAnc(step);
        if (!canBatch || !watchAnc.empty()) {
          return AcceptRes::StopNow;
        }
        maxAllowedStep = lo - 1;
        return AcceptRes::ContinueBatch;
      }
      outStep = step;
      outSublen = sublen;
      outNewSub = std::move(cand);
      return AcceptRes::StopNow;
    }
    if (outBatch && (lastTryReachedF_ || !cand.empty())) {
      stepReachedF = true;
    }
    return AcceptRes::Reject;
  };

  while (true) {
    long step = -1;
    if (rareConSteps) {
      if (rareIdx == 0) break;
      step = (*rareConSteps)[--rareIdx];
    } else if (repFirstIsCon) {
      if (vi >= varSteps->size()) {
        if (ci >= conSteps->size()) break;
        step = (*conSteps)[ci++];
      } else if (ci >= conSteps->size()) {
        step = (*varSteps)[vi++];
      } else if ((*conSteps)[ci] > (*varSteps)[vi]) {
        step = (*conSteps)[ci++];
      } else {
        step = (*varSteps)[vi++];
      }
    } else {
      if (scanStep < 0) break;
      step = scanStep--;
      if (idx.stepHasDummy[static_cast<std::size_t>(step)]) continue;
    }

    if (outBatch) {
      if (step > maxAllowedStep) continue;
      popWatchAnc(step);
    }

    const std::size_t uStep = static_cast<std::size_t>(step);
    const long sublen = idx.stepSublen[uStep];
    if (!allowGrowthFlag && sublen <= minReplLen) continue;
    if (allowGrowthFlag && ap.proof[uStep] == repStatemNum) continue;

    const int32_t uid = idx.stepUniqueId[uStep];
    if (!idx.stepHasDummy[uStep] && uid >= 0 && ap.user[uStep].empty()) {
      const std::size_t uUid = static_cast<std::size_t>(uid);
      const std::span<const TokenId> target =
          ap.target[static_cast<std::size_t>(idx.uniqueRepStep[uUid])];
      ProofString newSubProof;

      if (stmtMatchStamp_[uUid] != gen) {
        const TokenId uf = idx.uniqueFirstCon[uUid];
        const TokenId us = idx.uniqueSecondCon[uUid];
        const TokenId ul = idx.uniqueLastCon[uUid];
        const uint64_t uMask = idx.uniqueConstMask[uUid];
        if ((uf >= 0 && repFirst >= 0 && uf != repFirst) ||
            (us >= 0 && repSecond >= 0 && us != repSecond) ||
            (ul >= 0 && repLast >= 0 && ul != repLast) ||
            (minSubstPositive && target.size() < repMinLen) ||
            (repMask & ~uMask) != 0 ||
            (useDepth && (repDepthMask & ~idx.uniqueDepthMask[uUid]) != 0)) {
          stmtMatchStamp_[uUid] = gen;
          stmtMatchVal_[uUid] = static_cast<uint8_t>(UidState::NoMatch);
          stmtMatchSolIdx_[uUid] = -1;
          continue;
        }
        bool runsOk = false;
        if (havePreRun) {
          std::span<const uint16_t> tDepths;
          if (useDepth) {
            const uint32_t dOff = idx.uniqueTokDepthOff[uUid];
            const uint32_t dEnd = idx.uniqueTokDepthOff[uUid + 1];
            tDepths = {idx.uniqueTokDepthPool.data() + dOff, dEnd - dOff};
          }
          runsOk = matchConstRunsRaw(repSpan,
                                     mci.runPool.data() + repRunMeta->runOff,
                                     repRunMeta->runLen,
                                     repRunMeta->trailingVars,
                                     repRunMeta->totalVars,
                                     repRunMeta->totalConsts,
                                     target, tDepths, unifier_.minSubstLen);
        } else {
          if (!constRunsBuilt) {
            buildConstRuns(db_, repSpan, minConstRuns_);
            constRunsBuilt = true;
          }
          runsOk = matchConstRuns(repSpan, minConstRuns_, target, unifier_.minSubstLen);
        }
        if (!runsOk) {
          stmtMatchStamp_[uUid] = gen;
          stmtMatchVal_[uUid] = static_cast<uint8_t>(UidState::NoMatch);
          stmtMatchSolIdx_[uUid] = -1;
          continue;
        }
        if (!ensurePrepared()) {
          if (outBatch) {
            outBatch->clear();
            return false;
          }
          outStep = step;
          outSublen = sublen;
          return true;
        }
        unifier_.unifTrialCount = 1;
        const char r0 = unifier_.unifyH(rsScheme_, target, rsState_, false);
        if (r0 == 0) {
          stmtMatchStamp_[uUid] = gen;
          stmtMatchVal_[uUid] = static_cast<uint8_t>(UidState::NoMatch);
          stmtMatchSolIdx_[uUid] = -1;
          continue;
        }
        if (r0 == 2) {
          if (outBatch) {
            canBatch = false;
            if (!outBatch->empty()) return true;
          }
          io_.print("Unification timed out.  "
                    "Larger SET UNIFICATION_TIMEOUT may improve results.\n");
          unifier_.unifTrialCount = 1;
          stmtMatchStamp_[uUid] = gen;
          stmtMatchVal_[uUid] = static_cast<uint8_t>(UidState::Sol0Timeout);
          stmtMatchSolIdx_[uUid] = -1;
          if (workerNeedsFallback_ || (isMinimizeWorker_ && !io_.printString.empty())) {
            outStep = step;
            outSublen = sublen;
            return true;
          }
          continue;
        }

        const bool willRevisit = (idx.prevSameTarget[uStep] >= 0);
        if (!willRevisit) {
          bool stepReachedF = false;
          char r = 1;
          while (r == 1) {
            (void)tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum,
                                      schReqHyps, schEHyps, rsState_, nullptr, newSubProof);
            if (lastTryHitTimeout_) {
              canBatch = false;
              if (outBatch && !outBatch->empty()) return true;
            }
            const AcceptRes ar = acceptProof(step, sublen, newSubProof, stepReachedF);
            if (ar == AcceptRes::StopNow) return true;
            if (ar == AcceptRes::ContinueBatch) {
              r = 0;
              break;
            }
            r = unifier_.unifyH(rsScheme_, target, rsState_, true);
          }
          if (r == 2) {
            if (outBatch) {
              canBatch = false;
              if (!outBatch->empty()) return true;
            }
            io_.print("Unification timed out.  "
                      "Larger SET UNIFICATION_TIMEOUT may improve results.\n");
            unifier_.unifTrialCount = 1;
            if (workerNeedsFallback_ || (isMinimizeWorker_ && !io_.printString.empty())) {
              outStep = step;
              outSublen = sublen;
              return true;
            }
          }
          if (outBatch && stepReachedF && (outBatch->empty() || outBatch->back().step != step)) {
            pushWatchAnc(step, sublen);
          }
          continue;
        }

        const int32_t entryIdx = static_cast<int32_t>(sol0PoolLen_);
        if (sol0PoolLen_ >= sol0Pool_.size()) sol0Pool_.emplace_back();
        Sol0Entry& entry = sol0Pool_[static_cast<std::size_t>(entryIdx)];
        populateSol0(repStatemNum, prvStatemNum, schReqHyps, schEHyps, rsState_, entry);
        stmtMatchStamp_[uUid] = gen;

        if (entry.impossible) {
          // Do not advance sol0PoolLen_: recycle slot immediately.
          stmtMatchSolIdx_[uUid] = -1;
          char r = unifier_.unifyH(rsScheme_, target, rsState_, true);
          if (r == 0) {
            stmtMatchVal_[uUid] = static_cast<uint8_t>(UidState::Sol0ImpExhausted);
            continue;
          }
          stmtMatchVal_[uUid] = static_cast<uint8_t>(UidState::Sol0ImpHasMore);
          bool stepReachedF = false;
          while (r == 1) {
            (void)tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum,
                                      schReqHyps, schEHyps, rsState_, nullptr, newSubProof);
            if (lastTryHitTimeout_) {
              canBatch = false;
              if (outBatch && !outBatch->empty()) return true;
            }
            const AcceptRes ar = acceptProof(step, sublen, newSubProof, stepReachedF);
            if (ar == AcceptRes::StopNow) return true;
            if (ar == AcceptRes::ContinueBatch) {
              r = 0;
              break;
            }
            r = unifier_.unifyH(rsScheme_, target, rsState_, true);
          }
          if (r == 2) {
            if (outBatch) {
              canBatch = false;
              if (!outBatch->empty()) return true;
            }
            io_.print("Unification timed out.  "
                      "Larger SET UNIFICATION_TIMEOUT may improve results.\n");
            unifier_.unifTrialCount = 1;
            if (workerNeedsFallback_ || (isMinimizeWorker_ && !io_.printString.empty())) {
              outStep = step;
              outSublen = sublen;
              return true;
            }
          }
          if (outBatch && stepReachedF && (outBatch->empty() || outBatch->back().step != step)) {
            pushWatchAnc(step, sublen);
          }
          continue;
        }

        ++sol0PoolLen_;
        stmtMatchSolIdx_[uUid] = entryIdx;
        stmtMatchVal_[uUid] = static_cast<uint8_t>(UidState::Sol0HasMore);

        bool stepReachedF = false;
        (void)tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum,
                                  schReqHyps, schEHyps, rsState_, &entry, newSubProof);
        if (lastTryHitTimeout_) {
          canBatch = false;
          if (outBatch && !outBatch->empty()) return true;
        }
        {
          const AcceptRes ar = acceptProof(step, sublen, newSubProof, stepReachedF);
          if (ar == AcceptRes::StopNow) return true;
          if (ar == AcceptRes::ContinueBatch) continue;
        }

        char r = unifier_.unifyH(rsScheme_, target, rsState_, true);
        if (r == 0) {
          stmtMatchVal_[uUid] = static_cast<uint8_t>(UidState::Sol0Exhausted);
          if (outBatch && stepReachedF) pushWatchAnc(step, sublen);
          continue;
        }
        stmtMatchVal_[uUid] = static_cast<uint8_t>(UidState::Sol0HasMore);
        while (r == 1) {
          (void)tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum,
                                    schReqHyps, schEHyps, rsState_, nullptr, newSubProof);
          if (lastTryHitTimeout_) {
            canBatch = false;
            if (outBatch && !outBatch->empty()) return true;
          }
          const AcceptRes ar = acceptProof(step, sublen, newSubProof, stepReachedF);
          if (ar == AcceptRes::StopNow) return true;
          if (ar == AcceptRes::ContinueBatch) {
            r = 0;
            break;
          }
          r = unifier_.unifyH(rsScheme_, target, rsState_, true);
        }
        if (r == 2) {
          if (outBatch) {
            canBatch = false;
            if (!outBatch->empty()) return true;
          }
          io_.print("Unification timed out.  "
                    "Larger SET UNIFICATION_TIMEOUT may improve results.\n");
          unifier_.unifTrialCount = 1;
          if (workerNeedsFallback_ || (isMinimizeWorker_ && !io_.printString.empty())) {
            outStep = step;
            outSublen = sublen;
            return true;
          }
        }
        if (outBatch && stepReachedF && (outBatch->empty() || outBatch->back().step != step)) {
          pushWatchAnc(step, sublen);
        }
        continue;
      }

      const UidState st = static_cast<UidState>(stmtMatchVal_[uUid]);
      if (st == UidState::NoMatch || st == UidState::Sol0ImpExhausted) continue;
      if (st == UidState::Sol0Timeout) {
        if (outBatch) {
          canBatch = false;
          if (!outBatch->empty()) return true;
        }
        io_.print("Unification timed out.  "
                  "Larger SET UNIFICATION_TIMEOUT may improve results.\n");
        unifier_.unifTrialCount = 1;
        if (workerNeedsFallback_ || (isMinimizeWorker_ && !io_.printString.empty())) {
          outStep = step;
          outSublen = sublen;
          return true;
        }
        continue;
      }
      bool stepReachedF = false;
      if (st != UidState::Sol0ImpHasMore) {
        const Sol0Entry& entry = sol0Pool_[static_cast<std::size_t>(stmtMatchSolIdx_[uUid])];
        (void)tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum,
                                  schReqHyps, schEHyps, rsState_, &entry, newSubProof);
        if (lastTryHitTimeout_) {
          canBatch = false;
          if (outBatch && !outBatch->empty()) return true;
        }
        {
          const AcceptRes ar = acceptProof(step, sublen, newSubProof, stepReachedF);
          if (ar == AcceptRes::StopNow) return true;
          if (ar == AcceptRes::ContinueBatch) continue;
        }
        if (st == UidState::Sol0Exhausted) {
          if (outBatch && stepReachedF) pushWatchAnc(step, sublen);
          continue;
        }
      }

      unifier_.unifTrialCount = 1;
      char r = unifier_.unifyH(rsScheme_, target, rsState_, false);
      if (r == 1) {
        r = unifier_.unifyH(rsScheme_, target, rsState_, true);
        while (r == 1) {
          (void)tryMinimizeSolution(repStatemNum, step, sublen, prvStatemNum,
                                    schReqHyps, schEHyps, rsState_, nullptr, newSubProof);
          if (lastTryHitTimeout_) {
            canBatch = false;
            if (outBatch && !outBatch->empty()) return true;
          }
          const AcceptRes ar = acceptProof(step, sublen, newSubProof, stepReachedF);
          if (ar == AcceptRes::StopNow) return true;
          if (ar == AcceptRes::ContinueBatch) {
            r = 0;
            break;
          }
          r = unifier_.unifyH(rsScheme_, target, rsState_, true);
        }
      }
      if (r == 2) {
        if (outBatch) {
          canBatch = false;
          if (!outBatch->empty()) return true;
        }
        io_.print("Unification timed out.  "
                  "Larger SET UNIFICATION_TIMEOUT may improve results.\n");
        unifier_.unifTrialCount = 1;
        if (workerNeedsFallback_ || (isMinimizeWorker_ && !io_.printString.empty())) {
          outStep = step;
          outSublen = sublen;
          return true;
        }
      }
      if (outBatch && stepReachedF && (outBatch->empty() || outBatch->back().step != step)) {
        pushWatchAnc(step, sublen);
      }
      continue;
    }

    if (outBatch) canBatch = false;
    const char match = checkStmtMatch(repStatemNum, step);
    if (match == 0) continue;

    ProofString newSubProof = replaceStatement(repStatemNum, step, prvStatemNum,
                                               true,   // scan just subproof for speed
                                               false,  // noDistinct
                                               false,  // searchMethod
                                               0,      // improveDepth
                                               2,      // overrideFlag (silent)
                                               true);  // mathboxFlag
    bool stepReachedF = false;
    const AcceptRes ar = acceptProof(step, sublen, newSubProof, stepReachedF);
    if (ar == AcceptRes::StopNow) return true;
    if (ar == AcceptRes::ContinueBatch) continue;
    if (outBatch && stepReachedF) pushWatchAnc(step, sublen);
  }
  return outBatch ? !outBatch->empty() : false;
}

void ProofAssistant::applyMinimizeBatch(std::vector<MinimizeEdit>& edits) {
  if (edits.empty()) return;
  const std::size_t oldPlen = pip.proof.size();
  struct AssignRange {
    long start;
    long len;
  };
  std::vector<AssignRange> assignRanges;
  assignRanges.reserve(edits.size());

  std::size_t readPos = 0;
  std::size_t writePos = 0;
  for (std::size_t ri = edits.size(); ri-- > 0;) {
    MinimizeEdit& e = edits[ri];
    const std::size_t uStep = static_cast<std::size_t>(e.step);
    const std::size_t uLo = static_cast<std::size_t>(e.lo);
    if (pip.proof[uStep] == kProofUnknown) io_.bug(1831);
    const std::size_t newLen = e.newSub.size();
    if (writePos != readPos && uLo > readPos) {
      for (std::size_t p = readPos; p < uLo; ++p) {
        const std::size_t wp = writePos + (p - readPos);
        pip.proof[wp] = pip.proof[p];
        pip.target[wp] = std::move(pip.target[p]);
        pip.source[wp] = std::move(pip.source[p]);
        pip.user[wp] = std::move(pip.user[p]);
      }
    }
    writePos += (uLo - readPos);
    MathString savedTarget = std::move(pip.target[uStep]);
    MathString savedUser = std::move(pip.user[uStep]);
    const std::size_t insStart = writePos;
    for (std::size_t j = 0; j < newLen; ++j) {
      const std::size_t wp = insStart + j;
      pip.proof[wp] = e.newSub[j];
      pip.source[wp].clear();
      if (j + 1 < newLen) {
        pip.target[wp].clear();
        pip.user[wp].clear();
      } else {
        pip.target[wp] = std::move(savedTarget);
        pip.user[wp] = std::move(savedUser);
      }
    }
    assignRanges.push_back({static_cast<long>(insStart), static_cast<long>(newLen)});
    writePos += newLen;
    readPos = uStep + 1;
  }
  if (writePos != readPos && readPos < oldPlen) {
    for (std::size_t p = readPos; p < oldPlen; ++p) {
      const std::size_t wp = writePos + (p - readPos);
      pip.proof[wp] = pip.proof[p];
      pip.target[wp] = std::move(pip.target[p]);
      pip.source[wp] = std::move(pip.source[p]);
      pip.user[wp] = std::move(pip.user[p]);
    }
  }
  writePos += (oldPlen - readPos);
  pip.proof.resize(writePos);
  pip.target.resize(writePos);
  pip.source.resize(writePos);
  pip.user.resize(writePos);
  invalidatePipIndex();

  for (const AssignRange& ar : assignRanges) {
    assignKnownSteps(ar.start, ar.len);
    if (workerNeedsFallback_) return;
  }
}

bool ProofAssistant::screenCandidate(StmtId repStatemNum, StmtId prvStatemNum,
                                     MinimizeHit* outHit) {
  if (outHit) outHit->clear();
  if (repStatemNum < 1 || repStatemNum > db_.numStatements) return false;
  const auto& repInfo = db_.stmtMatchInfo()[static_cast<std::size_t>(repStatemNum)];
  if (repInfo.minLen == 0 || repInfo.lacksDummyMap) return false;
  workerNeedsFallback_ = false;
  io_.printString.clear();
  long step = -1, sublen = 0;
  ProofString newSub;
  if (!findMinimizeStep(repStatemNum, prvStatemNum, false, step, sublen, newSub)) {
    return false;
  }
  if (!newSub.empty() && !workerNeedsFallback_ && io_.printString.empty()) {
    if (outHit) {
      outHit->valid = true;
      outHit->step = step;
      outHit->sublen = sublen;
      outHit->newSub = std::move(newSub);
    }
    return true;
  }
  return workerNeedsFallback_ || !io_.printString.empty();
}

bool ProofAssistant::minimizeProofWithBatch(StmtId repStatemNum,
                                            StmtId prvStatemNum,
                                            std::vector<MinimizeEdit>& initialBatch) {
  if (repStatemNum < 1 || repStatemNum > db_.numStatements) return false;
  if (initialBatch.empty()) return minimizeProof(repStatemNum, prvStatemNum, false, nullptr);
  db_.ensureAssertionIndex();
  const auto& repInfo = db_.stmtMatchInfo()[static_cast<std::size_t>(repStatemNum)];
  if (repInfo.minLen == 0 || repInfo.lacksDummyMap) return false;

  applyMinimizeBatch(initialBatch);
  if (workerNeedsFallback_) return false;
  bool changed = true;
  std::vector<MinimizeEdit> batch;
  while (true) {
    ensurePipIndex();
    if (pipIdx_->dummySteps.empty()) {
      if (!findMinimizeBatch(repStatemNum, prvStatemNum, batch)) {
        if (workerNeedsFallback_) return false;
        break;
      }
      if (workerNeedsFallback_) return false;
      applyMinimizeBatch(batch);
      if (workerNeedsFallback_) return false;
      continue;
    }
    long step = -1, sublen = 0;
    ProofString newSubProof;
    if (!findMinimizeStep(repStatemNum, prvStatemNum, false, step, sublen, newSubProof)) {
      if (workerNeedsFallback_) return false;
      break;
    }
    if (workerNeedsFallback_) return false;
    const std::size_t uStep = static_cast<std::size_t>(step);
    if (pip.proof[uStep] == kProofUnknown) io_.bug(1831);
    else deleteSubProof(step);
    const long insertStep = step - sublen + 1;
    addSubProof(newSubProof, insertStep);
    assignKnownSteps(insertStep, static_cast<long>(newSubProof.size()));
    if (workerNeedsFallback_) return false;
  }
  return changed;
}

bool ProofAssistant::minimizeProof(StmtId repStatemNum,
                                   StmtId prvStatemNum,
                                   bool allowGrowthFlag,
                                   MinimizeHit* firstHit) {
  if (repStatemNum < 1 || repStatemNum > db_.numStatements) return false;
  db_.ensureAssertionIndex();
  const auto& repInfo = db_.stmtMatchInfo()[static_cast<std::size_t>(repStatemNum)];
  if (repInfo.minLen == 0 || repInfo.lacksDummyMap) return false;

  const std::size_t startingPlen = allowGrowthFlag ? pip.proof.size() : 0;
  bool changed = false;
  bool usedFirstHit = false;
  std::vector<MinimizeEdit> batch;

  while (true) {
    const std::size_t plen = pip.proof.size();
    long step = -1, sublen = 0;
    ProofString newSubProof;
    if (!usedFirstHit && firstHit && firstHit->valid && !firstHit->newSub.empty()) {
      usedFirstHit = true;
      step = firstHit->step;
      sublen = firstHit->sublen;
      newSubProof = std::move(firstHit->newSub);
      firstHit->clear();
    } else if (!allowGrowthFlag) {
      ensurePipIndex();
      if (pipIdx_->dummySteps.empty()) {
        if (!findMinimizeBatch(repStatemNum, prvStatemNum, batch)) {
          if (workerNeedsFallback_) return false;
          break;
        }
        if (workerNeedsFallback_) return false;
        applyMinimizeBatch(batch);
        if (workerNeedsFallback_) return false;
        changed = true;
        continue;
      }
      if (!findMinimizeStep(repStatemNum, prvStatemNum, false, step, sublen, newSubProof)) {
        break;
      }
    } else if (!findMinimizeStep(repStatemNum, prvStatemNum, allowGrowthFlag,
                                 step, sublen, newSubProof)) {
      break;
    }
    if (workerNeedsFallback_) return false;
    const std::size_t uStep = static_cast<std::size_t>(step);
    if (pip.proof[uStep] == kProofUnknown) {
      if (!allowGrowthFlag) io_.bug(1831);
    } else {
      deleteSubProof(step);
    }
    const long insertStep = step - sublen + 1;
    addSubProof(newSubProof, insertStep);
    assignKnownSteps(insertStep, static_cast<long>(newSubProof.size()));
    if (workerNeedsFallback_) return false;
    changed = true;

    if (allowGrowthFlag &&
        plen > static_cast<std::size_t>(kMaxGrowthFactor) * startingPlen) {
      io_.print("Suppressed excessive MAY_GROW growth.\n");
      break;
    }
  }
  return changed;
}

void ProofAssistant::initStep(long step) {
  if (step < 0 || static_cast<std::size_t>(step) >= pip.proof.size()) return;
  const std::size_t uStep = static_cast<std::size_t>(step);
  const StmtId stmt = pip.proof[uStep];

  if (stmt < 0) {
    if (stmt == kProofUnknown) {
      pip.source[uStep].clear();
    } else {
      io_.print("step %ld stmt %ld\n", step, static_cast<long>(stmt));
      io_.bug(1809);
    }
    return;
  }
  if (stmt < 1 || stmt > db_.numStatements) return;

  const char type = db_.statements[static_cast<std::size_t>(stmt)].type;
  const auto stmtMath = db_.mathSpan(stmt);
  if (type == kStmtE || type == kStmtF) {
    pip.source[uStep].assign(stmtMath.begin(), stmtMath.end());
    return;
  }

  pip.source[uStep].assign(stmtMath.begin(), stmtMath.end());

  const auto reqHyps = db_.reqHypSpan(stmt);
  const long numHyps = static_cast<long>(reqHyps.size());
  std::vector<long> reqHypPos(static_cast<std::size_t>(numHyps), 0);
  long pos = step - 1;
  for (long hyp = numHyps - 1; hyp >= 0; --hyp) {
    if (pos < 0 || static_cast<std::size_t>(pos) >= pip.target.size()) break;
    reqHypPos[static_cast<std::size_t>(hyp)] = pos;
    const auto hMath = db_.mathSpan(reqHyps[static_cast<std::size_t>(hyp)]);
    pip.target[static_cast<std::size_t>(pos)].assign(hMath.begin(), hMath.end());
    if (hyp > 0) {
      pos -= subproofLen(pip.proof, pos);
    }
  }

  if (lacksDummyVarMapping(stmt)) return;

  const long reqVars = static_cast<long>(db_.reqVarSpan(stmt).size());
  mapReqVarsToDummyVars(stmt, reqVars);
  if (workerNeedsFallback_) return;
  applyDummyMap(pip.source[uStep]);
  for (long hyp = 0; hyp < numHyps; ++hyp) {
    const long hPos = reqHypPos[static_cast<std::size_t>(hyp)];
    if (hPos >= 0 && static_cast<std::size_t>(hPos) < pip.target.size()) {
      applyDummyMap(pip.target[static_cast<std::size_t>(hPos)]);
    }
  }
  pipDummyVars += reqVars;
  invalidatePipIndex();
}

void ProofAssistant::assignKnownSubProofs() {
  const long plen = static_cast<long>(pip.proof.size());
  for (long pos = plen - 1; pos >= 0; --pos) {
    const long subplen = subproofLen(pip.proof, pos);
    bool hasUnknown = false;
    for (long q = pos - subplen + 1; q <= pos; ++q) {
      if (pip.proof[static_cast<std::size_t>(q)] == kProofUnknown) {
        hasUnknown = true;
        break;
      }
    }
    if (hasUnknown) continue;
    assignKnownSteps(pos - subplen + 1, subplen);
    pos = pos - subplen + 1;
  }
}

void ProofAssistant::assignKnownSteps(long startStep, long sbProofLen) {
  if (sbProofLen <= 0 || startStep < 0 ||
      static_cast<std::size_t>(startStep + sbProofLen) > pip.proof.size()) {
    return;
  }

  std::vector<long> stack;
  stack.reserve(static_cast<std::size_t>(sbProofLen));
  MathString instance;
  MathString scheme;
  MathString assertion;
  UnifyState stateVector;
  const TokenId sep = db_.numMathTokens;

  auto assignTargets = [&]() {
    for (long pos = startStep; pos < startStep + sbProofLen - 1; ++pos) {
      const std::size_t uPos = static_cast<std::size_t>(pos);
      pip.target[uPos] = pip.source[uPos];
    }
  };

  for (long pos = startStep; pos < startStep + sbProofLen; ++pos) {
    const std::size_t uPos = static_cast<std::size_t>(pos);
    const StmtId stmt = pip.proof[uPos];

    if (stmt <= 0) {
      if (stmt != kProofUnknown) io_.bug(1810);
      else io_.bug(1830);
      assignTargets();
      return;
    }

    const char type = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (type == kStmtE || type == kStmtF) {
      const auto ms = db_.mathSpan(stmt);
      pip.source[uPos].assign(ms.begin(), ms.end());
      stack.push_back(pos);
      continue;
    }

    const auto reqHyps = db_.reqHypSpan(stmt);
    const std::size_t numHyps = reqHyps.size();
    if (stack.size() < numHyps) {
      io_.bug(1850);
      assignTargets();
      return;
    }

    // Build instance = $|$ h_0 $|$ h_1 $|$ ... $|$
    std::size_t instLen = 1;
    for (std::size_t k = stack.size() - numHyps; k < stack.size(); ++k) {
      instLen += pip.source[static_cast<std::size_t>(stack[k])].size() + 1;
    }
    instance.clear();
    instance.reserve(instLen);
    instance.push_back(sep);
    for (std::size_t k = stack.size() - numHyps; k < stack.size(); ++k) {
      const MathString& src = pip.source[static_cast<std::size_t>(stack[k])];
      instance.insert(instance.end(), src.begin(), src.end());
      instance.push_back(sep);
    }
    if (instance.size() != instLen) io_.bug(1811);

    // Build scheme = $|$ reqHyp_0 $|$ reqHyp_1 $|$ ... $|$
    std::size_t schemeLen = 1;
    for (StmtId h : reqHyps) {
      schemeLen += db_.mathSpan(h).size() + 1;
    }
    scheme.clear();
    scheme.reserve(schemeLen);
    scheme.push_back(sep);
    for (StmtId h : reqHyps) {
      const auto hs = db_.mathSpan(h);
      scheme.insert(scheme.end(), hs.begin(), hs.end());
      scheme.push_back(sep);
    }
    if (scheme.size() != schemeLen) io_.bug(1812);

    if (lacksDummyVarMapping(stmt)) {
      assignTargets();
      return;
    }

    mapReqVarsToDummyVars(stmt, static_cast<long>(db_.reqVarSpan(stmt).size()));
    if (workerNeedsFallback_) return;
    applyDummyMap(scheme);

    const auto stmtMath = db_.mathSpan(stmt);
    assertion.assign(stmtMath.begin(), stmtMath.end());
    applyDummyMap(assertion);

    unifier_.unifTrialCount = 0;  // No timeout
    const char u1 = unifier_.unifyH(scheme, instance, stateVector, false);
    if (u1 == 0) {
      io_.printLongLine(
          "?Error in step " + std::to_string(pos + 1) +
              ":  Could not simultaneously unify the hypotheses of \"" +
              db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName + "\":\n    " +
              db_.cvtMToString(scheme) +
              "\nwith the following statement list:\n    " +
              db_.cvtMToString(instance) +
              "\n(The $|$ tokens are internal statement separation markers)" +
              "\nZapping targets so we can proceed (but you should exit the "
              "Proof Assistant and fix this problem)" +
              "\n(This may take a while; please wait...)",
          "", " ");
      assignTargets();
      return;
    }

    bool newVar = false;
    pip.source[uPos] = unifier_.makeSubstUnif(newVar, assertion, stateVector);
    if (newVar) io_.bug(1814);

    if (unifier_.unifyH(scheme, instance, stateVector, true) != 0) {
      io_.bug(1815);
    }

    stack.resize(stack.size() - numHyps);
    stack.push_back(pos);
  }

  if (stack.size() != 1) io_.bug(1816);
  assignTargets();
  invalidatePipIndex();
}

void ProofAssistant::interactiveUnifyStep(long step, char messageFlag) {
  if (step < 0 || static_cast<std::size_t>(step) >= pip.target.size()) return;
  const std::size_t uStep = static_cast<std::size_t>(step);

  if (pip.target[uStep].empty()) {
    io_.bug(1817);
    return;
  }

  UnifyState stateVector;
  char unifFlag = 0;
  bool attempted = false;

  if (!pip.user[uStep].empty()) {
    if (pip.target[uStep] != pip.user[uStep]) {
      if (messageFlag == 0) io_.print("Step %ld:\n", step + 1);
      unifFlag = interactiveUnify(pip.target[uStep], pip.user[uStep], stateVector);
      attempted = true;
    } else if (!pip.source[uStep].empty() && pip.source[uStep] != pip.user[uStep]) {
      if (messageFlag == 0) io_.print("Step %ld:\n", step + 1);
      unifFlag = interactiveUnify(pip.source[uStep], pip.user[uStep], stateVector);
      attempted = true;
    }
  } else if (!pip.source[uStep].empty() && pip.target[uStep] != pip.source[uStep]) {
    if (messageFlag == 0) io_.print("Step %ld:\n", step + 1);
    unifFlag = interactiveUnify(pip.target[uStep], pip.source[uStep], stateVector);
    attempted = true;
  }

  if (!attempted) {
    if (messageFlag == 1) {
      io_.print("?Step %ld is already unified.\n", step + 1);
    }
    return;
  }

  if (unifFlag == 1) {
    proofChangedFlag = true;
    makeSubstAll(stateVector);
  }
}

char ProofAssistant::interactiveUnify(std::span<const TokenId> schemeA,
                                      std::span<const TokenId> schemeB,
                                      UnifyState& state) {
  if (spansEqual(schemeA, schemeB)) io_.bug(1818);

  unifier_.unifTrialCount = 1;
  long unifCount = 0;
  bool reEntryFlag = false;
  long minUnifWeight = -1;
  long maxUnifWeight = 0;
  std::vector<long> unifWeights;
  const TokenId numMathToks = db_.numMathTokens;

  while (true) {
    const char unifFlag = unifier_.unifyH(schemeA, schemeB, state, reEntryFlag);
    if (unifFlag == 2) {
      io_.printLongLine("Unify:  " + db_.cvtMToString(schemeA), "    ", " ");
      io_.printLongLine(" with:  " + db_.cvtMToString(schemeB), "    ", " ");
      io_.print("The unification timed out.  Increase timeout (SET UNIFICATION_TIMEOUT) or\n");
      io_.print("assign some variables (LET VARIABLE) or the step (LET STEP) manually.\n");
      return 2;
    }
    if (unifFlag == 0) break;
    reEntryFlag = true;

    long thisUnifWeight = state.stackTop * 2;
    long onesCount = 0;
    long unkCount = 0;
    for (long var = 0; var <= state.stackTop; ++var) {
      const std::size_t uv = static_cast<std::size_t>(var);
      const long len = state.stackUnkVarLen[uv];
      thisUnifWeight += len;
      if (len == 1) ++onesCount;
      const std::size_t start = static_cast<std::size_t>(state.stackUnkVarStart[uv]);
      for (long k = 0; k < len; ++k) {
        if (state.unifiedScheme[start + static_cast<std::size_t>(k)] > numMathToks) {
          ++unkCount;
        }
      }
    }
    thisUnifWeight = thisUnifWeight - onesCount + 7 * unkCount;

    if (minUnifWeight == -1 || thisUnifWeight < minUnifWeight) minUnifWeight = thisUnifWeight;
    if (thisUnifWeight > maxUnifWeight) maxUnifWeight = thisUnifWeight;
    unifWeights.push_back(thisUnifWeight);
    ++unifCount;
  }

  if (unifCount == 0) {
    io_.print("The unification is not possible.  The proof has an error.\n");
    return 0;
  }

  if (unifCount > 1) {
    io_.printLongLine(
        "There are " + std::to_string(unifCount) +
            " possible unifications.  Please select the correct one or QUIT if "
            "you want to UNIFY later.",
        "    ", " ");
    io_.printLongLine("Unify:  " + db_.cvtMToString(schemeA), "    ", " ");
    io_.printLongLine(" with:  " + db_.cvtMToString(schemeB), "    ", " ");
  }

  long unifTrials = 0;
  for (long trialWeight = minUnifWeight; trialWeight <= maxUnifWeight; ++trialWeight) {
    if (elementIn(1, std::span<const long>(unifWeights), trialWeight) == 0) continue;

    unifier_.unifTrialCount = 1;
    reEntryFlag = false;
    for (long unifNum = 1; unifNum <= unifCount; ++unifNum) {
      const char unifFlag = unifier_.unifyH(schemeA, schemeB, state, reEntryFlag);
      if (unifFlag != 1) io_.bug(1819);
      reEntryFlag = true;
      if (unifWeights[static_cast<std::size_t>(unifNum - 1)] != trialWeight) continue;

      if (unifCount == 1) {
        io_.print("Step was successfully unified.\n");
        return 1;
      }

      ++unifTrials;
      io_.print("Unification #%ld of %ld (weight = %ld):\n",
                unifTrials, unifCount, trialWeight);
      for (long var = 0; var <= state.stackTop; ++var) {
        const std::size_t uv = static_cast<std::size_t>(var);
        const std::size_t start = static_cast<std::size_t>(state.stackUnkVarStart[uv]);
        const std::size_t len = static_cast<std::size_t>(state.stackUnkVarLen[uv]);
        const std::string& vName =
            db_.mathTokens[static_cast<std::size_t>(state.stackUnkVar[uv])].tokenName;
        const std::span<const TokenId> valSpan(state.unifiedScheme.data() + start, len);
        io_.printLongLine(
            "  Replace \"" + vName + "\" with \"" + db_.cvtMToString(valSpan) + "\"",
            "    ", " ");
      }

      while (true) {
        const std::string ans = io_.cmdInput1("  Accept (A), reject (R), or quit (Q) <A>? ");
        if (ans.empty()) return 1;
        if (ans.size() == 1) {
          if (ans[0] == 'R' || ans[0] == 'r') break;
          if (ans[0] == 'Q' || ans[0] == 'q') return 3;
          if (ans[0] == 'A' || ans[0] == 'a') return 1;
        }
      }
    }
  }

  if (unifTrials != unifCount) io_.bug(1829);
  return 3;
}

void ProofAssistant::autoUnify(bool congrats) {
  const std::size_t plen = pip.proof.size();
  UnifyState stateVector;
  bool somethingChanged = true;
  bool somethingNotUnified = false;

  while (somethingChanged) {
    somethingChanged = false;
    for (std::size_t step = 0; step < plen; ++step) {
      for (int pass = 0; pass < 3; ++pass) {
        std::span<const TokenId> schemeA;
        std::span<const TokenId> schemeB;
        switch (pass) {
          case 0:
            schemeA = pip.target[step];
            if (schemeA.empty()) {
              io_.print("?Bad unification selected:  "
                        "A proof step should never be completely empty\n");
            }
            schemeB = pip.user[step];
            break;
          case 1:
            schemeA = pip.source[step];
            schemeB = pip.user[step];
            break;
          case 2:
            schemeA = pip.target[step];
            schemeB = pip.source[step];
            break;
          default:
            break;
        }
        if (schemeA.empty() || schemeB.empty()) continue;
        if (spansEqual(schemeA, schemeB)) continue;

        unifier_.unifTrialCount = 1;
        const char unifFlag = unifier_.uniqueUnif(schemeA, schemeB, stateVector);
        if (unifFlag != 1) somethingNotUnified = true;
        if (unifFlag == 2) {
          io_.print("A unification timeout occurred at step %ld.\n",
                    static_cast<long>(step + 1));
        }
        if (unifFlag == 0) {
          io_.print("Step %ld cannot be unified.  THERE IS AN ERROR IN THE PROOF.\n",
                    static_cast<long>(step + 1));
          continue;
        }
        if (unifFlag == 1) {
          makeSubstAll(stateVector);
          somethingChanged = true;
          proofChangedFlag = true;
        }
      }
    }
  }

  if (congrats && !somethingNotUnified &&
      elementIn(1, std::span<const StmtId>(pip.proof), kProofUnknown) == 0) {
    io_.print("CONGRATULATIONS!  The proof is complete.  Use SAVE NEW_PROOF to save it.\n");
    io_.print("Note:  The Proof Assistant does not detect $d violations.  After saving\n");
    io_.print("the proof, you should verify it with VERIFY PROOF.\n");
  }
}

void ProofAssistant::makeSubstAll(const UnifyState& state) {
  const std::size_t plen = pip.proof.size();
  bool tmpFlag = false;
  for (std::size_t step = 0; step < plen; ++step) {
    pip.target[step] = unifier_.makeSubstUnif(tmpFlag, pip.target[step], state);
    if (!pip.source[step].empty()) {
      pip.source[step] = unifier_.makeSubstUnif(tmpFlag, pip.source[step], state);
    }
    if (!pip.user[step].empty()) {
      pip.user[step] = unifier_.makeSubstUnif(tmpFlag, pip.user[step], state);
    }
  }
  invalidatePipIndex();
}

void ProofAssistant::replaceDummyVar(TokenId dummyVar, std::span<const TokenId> mString) {
  long numSubs = 0;
  long numSteps = 0;
  const TokenId targetTok = dummyVar + db_.dummyVarBase;
  const std::size_t plen = pip.proof.size();

  for (std::size_t step = 0; step < plen; ++step) {
    bool stepChanged = false;
    replaceAllToken(pip.target[step], targetTok, mString, numSubs, stepChanged);
    replaceAllToken(pip.source[step], targetTok, mString, numSubs, stepChanged);
    replaceAllToken(pip.user[step], targetTok, mString, numSubs, stepChanged);
    if (stepChanged) ++numSteps;
  }

  if (numSubs > 0) {
    proofChangedFlag = true;
    invalidatePipIndex();
    io_.print("%ld substitutions were made in %ld steps.\n", numSubs, numSteps);
  } else {
    io_.print("?The dummy variable $%ld is nowhere in the proof.\n",
              static_cast<long>(dummyVar));
  }
}

long ProofAssistant::subproofLen(std::span<const StmtId> proof, long endStep) const {
  if (proof.empty() || endStep < 0 || static_cast<std::size_t>(endStep) >= proof.size()) {
    io_.bug(1821);
    return 0;
  }
  long lvl = 1;
  long p = endStep + 1;
  while (lvl > 0) {
    --p;
    --lvl;
    if (p < 0) {
      io_.bug(1821);
      return endStep + 1;
    }
    const StmtId stmt = proof[static_cast<std::size_t>(p)];
    if (stmt < 0) continue;
    if (stmt < 1 || stmt > db_.numStatements) continue;
    const char type = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (type == kStmtE || type == kStmtF) continue;
    lvl += static_cast<long>(db_.reqHypSpan(stmt).size());
  }
  return endStep - p + 1;
}

char ProofAssistant::checkDummyVarIsolation(long testStep) const {
  if (testStep < 0 || static_cast<std::size_t>(testStep) >= pip.proof.size()) return 0;
  const std::size_t uStep = static_cast<std::size_t>(testStep);
  const TokenId numMathToks = db_.numMathTokens;

  std::vector<TokenId> dummyVarList;
  for (TokenId tok : pip.target[uStep]) {
    if (tok > numMathToks &&
        elementIn(1, std::span<const TokenId>(dummyVarList), tok) == 0) {
      dummyVarList.push_back(tok);
    }
  }
  if (dummyVarList.empty()) return 0;

  const long proofLen = static_cast<long>(pip.proof.size());
  if (testStep == proofLen - 1) return 1;

  const long parentStep = getParentStep(testStep);
  if (parentStep < 0 || static_cast<std::size_t>(parentStep) >= pip.proof.size()) return 1;

  for (TokenId tok : pip.target[static_cast<std::size_t>(parentStep)]) {
    if (tok > numMathToks &&
        elementIn(1, std::span<const TokenId>(dummyVarList), tok) != 0) {
      return 2;
    }
  }

  const StmtId parentStmt = pip.proof[static_cast<std::size_t>(parentStep)];
  if (parentStmt < 0) {
    io_.bug(1845);
    return 1;
  }
  const char pType = db_.statements[static_cast<std::size_t>(parentStmt)].type;
  if (pType != kStmtA && pType != kStmtP) {
    io_.bug(1846);
    return 1;
  }

  const auto parentHyps = db_.reqHypSpan(parentStmt);
  bool sawTestStep = false;
  long prfStep = parentStep - 1;
  for (long hyp = static_cast<long>(parentHyps.size()) - 1; hyp >= 0; --hyp) {
    if (hyp < static_cast<long>(parentHyps.size()) - 1) {
      prfStep -= subproofLen(pip.proof, prfStep);
    }
    if (prfStep == testStep) {
      sawTestStep = true;
      continue;
    }
    const char hypType =
        db_.statements[static_cast<std::size_t>(parentHyps[static_cast<std::size_t>(hyp)])].type;
    if (hypType == kStmtE) {
      for (TokenId tok : pip.target[static_cast<std::size_t>(prfStep)]) {
        if (tok > numMathToks &&
            elementIn(1, std::span<const TokenId>(dummyVarList), tok) != 0) {
          return 2;
        }
      }
    } else if (hypType != kStmtF) {
      io_.bug(1848);
    }
  }
  if (!sawTestStep) io_.bug(1847);
  return 1;
}

long ProofAssistant::getParentStep(long startStep) const {
  const long proofLen = static_cast<long>(pip.proof.size());
  if (startStep < 0 || startStep >= proofLen) return startStep;

  long stackPtr = 0;
  for (long prfStep = startStep + 1; prfStep < proofLen; ++prfStep) {
    const StmtId stmt = pip.proof[static_cast<std::size_t>(prfStep)];
    if (stmt < 0) {
      if (stmt != kProofUnknown) io_.bug(1842);
      ++stackPtr;
    } else if (stmt >= 1 && stmt <= db_.numStatements) {
      const char type = db_.statements[static_cast<std::size_t>(stmt)].type;
      if (type == kStmtE || type == kStmtF) {
        ++stackPtr;
      } else {
        if (type != kStmtA && type != kStmtP) io_.bug(1843);
        stackPtr = stackPtr - static_cast<long>(db_.reqHypSpan(stmt).size()) + 1;
        if (stackPtr <= 0) return prfStep;
      }
    } else {
      io_.bug(1843);
      ++stackPtr;
    }
  }
  if (startStep != proofLen - 1) io_.bug(1844);
  return startStep;
}

void ProofAssistant::initProofStruct(ProofInProgress& proofStruct,
                                     std::span<const StmtId> proof,
                                     StmtId proveStmt) {
  const bool swapped = (&proofStruct != &pip);
  if (swapped) std::swap(proofStruct, pip);

  ProofString tmpProof = unsquishProof(db_, proof, io_);
  if (!pip.proof.empty()) io_.bug(1876);

  pip.proof = std::move(tmpProof);
  const std::size_t plen = pip.proof.size();
  pip.target.assign(plen, MathString{});
  pip.source.assign(plen, MathString{});
  pip.user.assign(plen, MathString{});
  invalidatePipIndex();

  if (plen > 0 && proveStmt >= 1 && proveStmt <= db_.numStatements) {
    const auto stmtMath = db_.mathSpan(proveStmt);
    pip.target[plen - 1].assign(stmtMath.begin(), stmtMath.end());
    pipDummyVars = 0;
    assignKnownSubProofs();
    for (std::size_t step = 0; step < plen; ++step) {
      if (pip.source[step].empty()) {
        initStep(static_cast<long>(step));
      }
    }
    autoUnify(false);
  }

  if (swapped) std::swap(proofStruct, pip);
}

void ProofAssistant::initProofStruct(std::span<const StmtId> proof, StmtId proveStmt) {
  initProofStruct(pip, proof, proveStmt);
}

bool ProofAssistant::initProofStructFast(std::span<const StmtId> proof, StmtId proveStmt) {
  if (!pip.proof.empty()) io_.bug(1876);
  ProofString tmpProof = unsquishProof(db_, proof, io_);
  if (!tmpProof.empty() && proveStmt >= 1 && proveStmt <= db_.numStatements &&
      verifier_.verifyRawProofFast(proveStmt, tmpProof, &pip)) {
    pipDummyVars = 0;
    invalidatePipIndex();
    return true;
  }
  initProofStruct(pip, proof, proveStmt);
  return false;
}

long ProofAssistant::processUndoStack(ProofInProgress& proofStruct,
                                      UndoAction action,
                                      std::string_view info,
                                      long newStackSize) {
  const long stackEnd = static_cast<long>(undoStack.size()) - 1;
  if (undoPos < -1 || undoPos > stackEnd || undoPos > maxUndoStackSize ||
      stackEnd < -1 || stackEnd > maxUndoStackSize) {
    io_.bug(1858);
  }

  switch (action) {
    case UndoAction::GetSize:
    case UndoAction::GetStatus:
      break;

    case UndoAction::Init:
      undoStack.clear();
      undoPos = -1;
      undoOverflowed_ = false;
      undoAborted_ = false;
      break;

    case UndoAction::NewSize:
      if (undoPos > 0) {
        io_.print("The previous UNDOs are no longer available.\n");
        undoAborted_ = true;
      }
      if (undoOverflowed_) undoAborted_ = true;
      undoStack.clear();
      undoPos = -1;
      undoOverflowed_ = false;
      if (newStackSize < 0) {
        io_.bug(1867);
        newStackSize = 0;
      }
      maxUndoStackSize = newStackSize;
      break;

    case UndoAction::Push: {
      if (proofStruct.proof.empty()) {
        io_.bug(1854);
        break;
      }
      if (undoPos < stackEnd) {
        undoStack.erase(undoStack.begin() + static_cast<std::ptrdiff_t>(undoPos + 1),
                        undoStack.end());
      }
      if (undoPos == maxUndoStackSize) {
        undoOverflowed_ = true;
        if (!undoStack.empty()) {
          undoStack.pop_front();
          --undoPos;
        }
      }
      ++undoPos;
      undoStack.push_back(UndoEntry{proofStruct, std::string(info), pipDummyVars});
      break;
    }

    case UndoAction::Undo:
      if (undoPos < 0) {
        io_.bug(1864);
        break;
      }
      if (undoPos == 0) {
        if (!undoOverflowed_) {
          io_.print("There is nothing to undo.\n");
        } else {
          io_.printLongLine(
              "Exceeded maximum of " + std::to_string(maxUndoStackSize) +
                  " UNDOs.  To increase the number, see HELP SET UNDO.",
              "", " ");
        }
        break;
      }
      io_.printLongLine(
          "Undid:  " + undoStack[static_cast<std::size_t>(undoPos)].info, "", " ");
      --undoPos;
      proofStruct = undoStack[static_cast<std::size_t>(undoPos)].pip;
      pipDummyVars = undoStack[static_cast<std::size_t>(undoPos)].pipDummyVars;
      invalidatePipIndex();
      break;

    case UndoAction::Redo:
      if (undoPos >= stackEnd) {
        io_.print("There is nothing more to redo.\n");
        break;
      }
      ++undoPos;
      proofStruct = undoStack[static_cast<std::size_t>(undoPos)].pip;
      pipDummyVars = undoStack[static_cast<std::size_t>(undoPos)].pipDummyVars;
      invalidatePipIndex();
      io_.printLongLine(
          "Redid:  " + undoStack[static_cast<std::size_t>(undoPos)].info, "", " ");
      break;

    default:
      io_.bug(1865);
      break;
  }

  const long newEnd = static_cast<long>(undoStack.size()) - 1;
  if (undoPos < -1 || undoPos > newEnd || undoPos > maxUndoStackSize ||
      newEnd < -1 || newEnd > maxUndoStackSize) {
    io_.bug(1866);
  }

  if (action == UndoAction::GetStatus) {
    return (undoOverflowed_ || undoAborted_ || undoPos != 0) ? 1 : 0;
  }
  return maxUndoStackSize;
}

long ProofAssistant::processUndoStack(UndoAction action,
                                      std::string_view info,
                                      long newStackSize) {
  return processUndoStack(pip, action, info, newStackSize);
}

}  // namespace mm
