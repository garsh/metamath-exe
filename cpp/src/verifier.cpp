#include "verifier.hpp"

#include <algorithm>
#include <cstring>

#include "proof_asst.hpp"

namespace mm {
namespace {

inline uint64_t packPair(TokenId a, TokenId b) noexcept {
  if (a > b) std::swap(a, b);
  return (static_cast<uint64_t>(static_cast<uint32_t>(a)) << 32) |
         static_cast<uint64_t>(static_cast<uint32_t>(b));
}

}  // namespace

void Verifier::ensureScratchSize() {
  const std::size_t need = db_.mathTokens.size() + 4;
  if (varSubst_.size() < need) {
    varSubst_.resize(need);
    varMark_.resize(need, 0);
    disjVarSlot_.resize(need, -1);
  }
}

void Verifier::buildTheoremDisjCache(StmtId theoremStmt) {
  if (cachedDisjStmt_ == theoremStmt) return;
  cachedDisjStmt_ = theoremStmt;
  theoremDisjPairs_.clear();
  for (TokenId v : disjVarList_) {
    disjVarSlot_[static_cast<std::size_t>(v)] = -1;
  }
  disjVarList_.clear();
  useDisjBitmatrix_ = false;

  const auto reqA = db_.reqDisjASpan(theoremStmt);
  const auto reqB = db_.reqDisjBSpan(theoremStmt);
  const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(theoremStmt)];
  const std::size_t total = reqA.size() + meta.optDisjVarsA.size();
  if (total == 0) return;

  // Try compact 64-var bitmatrix first (covers virtually all theorems in set.mm).
  bool fits64 = true;
  auto ensureSlot = [&](TokenId v) noexcept -> int {
    int8_t s = disjVarSlot_[static_cast<std::size_t>(v)];
    if (s >= 0) return s;
    if (disjVarList_.size() >= 64) {
      fits64 = false;
      return -1;
    }
    const int ns = static_cast<int>(disjVarList_.size());
    disjVarSlot_[static_cast<std::size_t>(v)] = static_cast<int8_t>(ns);
    disjVarList_.push_back(v);
    disjMask_[ns] = 0;
    return ns;
  };

  for (std::size_t i = 0; i < reqA.size() && fits64; ++i) {
    const int sa = ensureSlot(reqA[i]);
    const int sb = ensureSlot(reqB[i]);
    if (fits64) {
      disjMask_[sa] |= (uint64_t{1} << sb);
      disjMask_[sb] |= (uint64_t{1} << sa);
    }
  }
  for (std::size_t i = 0; i < meta.optDisjVarsA.size() && fits64; ++i) {
    const int sa = ensureSlot(meta.optDisjVarsA[i]);
    const int sb = ensureSlot(meta.optDisjVarsB[i]);
    if (fits64) {
      disjMask_[sa] |= (uint64_t{1} << sb);
      disjMask_[sb] |= (uint64_t{1} << sa);
    }
  }

  if (fits64) {
    useDisjBitmatrix_ = true;
    return;
  }

  for (TokenId v : disjVarList_) {
    disjVarSlot_[static_cast<std::size_t>(v)] = -1;
  }
  disjVarList_.clear();

  theoremDisjPairs_.reserve(total);
  for (std::size_t i = 0; i < reqA.size(); ++i) {
    theoremDisjPairs_.push_back(packPair(reqA[i], reqB[i]));
  }
  for (std::size_t i = 0; i < meta.optDisjVarsA.size(); ++i) {
    theoremDisjPairs_.push_back(packPair(meta.optDisjVarsA[i], meta.optDisjVarsB[i]));
  }
  if (theoremDisjPairs_.size() > 16) {
    std::sort(theoremDisjPairs_.begin(), theoremDisjPairs_.end());
  }
}

bool Verifier::theoremAllowsDisjoint(TokenId a, TokenId b) const noexcept {
  if (useDisjBitmatrix_) {
    const int8_t sa = disjVarSlot_[static_cast<std::size_t>(a)];
    const int8_t sb = disjVarSlot_[static_cast<std::size_t>(b)];
    if (sa < 0 || sb < 0) return false;
    return (disjMask_[sa] & (uint64_t{1} << sb)) != 0;
  }
  if (theoremDisjPairs_.empty()) return false;
  const uint64_t key = packPair(a, b);
  if (theoremDisjPairs_.size() <= 16) {
    for (uint64_t p : theoremDisjPairs_) {
      if (p == key) return true;
    }
    return false;
  }
  return std::binary_search(theoremDisjPairs_.begin(), theoremDisjPairs_.end(), key);
}

void Verifier::reportStepError(std::size_t step, StmtId statemNum, std::string_view errMsg) {
  const WorkingProof& wp = db_.wrkProof;
  const TokenSpan& sp = wp.stepSpans[step];
  const SectionSlice& psec = db_.stmtMeta[static_cast<std::size_t>(statemNum)].proofSection;
  if (sp.isChangedSection) {
    parser_.sourceError(sp.offset, static_cast<long>(sp.length), statemNum,
                        errMsg, true, psec.view(db_.sourceBuf));
  } else {
    parser_.sourceError(sp.offset, static_cast<long>(sp.length), statemNum, errMsg);
  }
}

bool Verifier::tryFastAssignVar(StmtId substScheme,
                                std::span<const SliceRef> hypInstances,
                                SliceRef& outSlice) {
  const Statement& scheme = db_.statements[static_cast<std::size_t>(substScheme)];
  const auto reqHyps = db_.reqHypSpan(substScheme);
  const uint8_t* isVar = db_.tokenIsVar.data();
  const std::size_t numDeclaredToks = db_.tokenIsVar.size();
  auto tokIsVar = [&](TokenId t) noexcept -> bool {
    return static_cast<std::size_t>(t) < numDeclaredToks ? (isVar[static_cast<std::size_t>(t)] != 0)
                                                         : (db_.mathTokens[static_cast<std::size_t>(t)].tokenType == kTokVar);
  };

  // Pass 1: Bind every variable from its unique 2-token $f hypothesis.
  for (std::size_t j = 0; j < reqHyps.size(); ++j) {
    const StmtId hStmt = reqHyps[j];
    const Statement& hs = db_.statements[static_cast<std::size_t>(hStmt)];
    if (hs.type != kStmtF) continue;
    const auto hSpan = db_.mathSpan(hStmt);
    const SliceRef inst = hypInstances[j];
    if (inst.length == 0) return false;
    const TokenId* ip = slicePtr(inst);
    if (ip[0] != hSpan[0]) return false;  // typecode mismatch
    varSubst_[static_cast<std::size_t>(hSpan[1])] = {
        inst.offset + 1, inst.length - 1, inst.inMathPool, true};
  }

  // Pass 2: Verify every $e hypothesis matches the substituted instance.
  if (scheme.numReqFHyps != reqHyps.size()) {
    for (std::size_t j = 0; j < reqHyps.size(); ++j) {
      const StmtId hStmt = reqHyps[j];
      const Statement& hs = db_.statements[static_cast<std::size_t>(hStmt)];
      if (hs.type != kStmtE) continue;
      const auto hSpan = db_.mathSpan(hStmt);
      const SliceRef inst = hypInstances[j];
      const TokenId* ip = slicePtr(inst);
      std::size_t q = 0;
      for (TokenId tok : hSpan) {
        if (!tokIsVar(tok)) {
          if (q >= inst.length || ip[q] != tok) return false;
          ++q;
        } else {
          const SliceRef sub = varSubst_[static_cast<std::size_t>(tok)];
          if (q + sub.length > inst.length) return false;
          if (sub.length > 0) {
            const TokenId* sp = slicePtr(sub);
            if (std::memcmp(ip + q, sp, sub.length * sizeof(TokenId)) != 0) return false;
            q += sub.length;
          }
        }
      }
      if (q != inst.length) return false;
    }
  }

  // Pass 3: Verify all required $d pairs on the applied assertion.
  if (scheme.reqDisjLen > 0) {
    const auto dA = db_.reqDisjASpan(substScheme);
    const auto dB = db_.reqDisjBSpan(substScheme);
    for (std::size_t pos = 0; pos < dA.size(); ++pos) {
      const SliceRef subA = varSubst_[static_cast<std::size_t>(dA[pos])];
      const SliceRef subB = varSubst_[static_cast<std::size_t>(dB[pos])];
      const TokenId* pA = slicePtr(subA);
      const TokenId* pB = slicePtr(subB);

      // Fast path for single-token variable substitutions (the overwhelming majority in set.mm).
      if (subA.length == 1 && subB.length == 1) {
        const TokenId a = pA[0];
        const TokenId b = pB[0];
        if (!tokIsVar(a) || !tokIsVar(b)) continue;
        if (a == b || !theoremAllowsDisjoint(a, b)) return false;
        continue;
      }

      if (useDisjBitmatrix_) {
        uint64_t maskA = 0;
        for (uint32_t i = 0; i < subA.length; ++i) {
          const TokenId tok = pA[i];
          if (!tokIsVar(tok)) continue;
          const int8_t sa = disjVarSlot_[static_cast<std::size_t>(tok)];
          if (sa < 0) return false;
          maskA |= (uint64_t{1} << sa);
        }
        if (maskA == 0) continue;
        uint64_t maskB = 0;
        for (uint32_t j = 0; j < subB.length; ++j) {
          const TokenId tok = pB[j];
          if (!tokIsVar(tok)) continue;
          const int8_t sb = disjVarSlot_[static_cast<std::size_t>(tok)];
          if (sb < 0) return false;
          maskB |= (uint64_t{1} << sb);
        }
        if (maskB == 0) continue;
        if (maskA & maskB) return false;
        uint64_t m = maskA;
        while (m != 0) {
          const int sa = __builtin_ctzll(m);
          m &= (m - 1);
          if ((disjMask_[sa] & maskB) != maskB) return false;
        }
        continue;
      }

      // General case: collect distinct variables in subA with generation stamp,
      // and deduplicate subB with genB = genA + 1.
      if (markGen_ >= UINT32_MAX - 2u) {
        std::fill(varMark_.begin(), varMark_.end(), 0);
        markGen_ = 1;
      }
      const uint32_t genA = ++markGen_;
      const uint32_t genB = ++markGen_;
      aVars_.clear();
      for (uint32_t i = 0; i < subA.length; ++i) {
        const TokenId tok = pA[i];
        if (tokIsVar(tok) && varMark_[static_cast<std::size_t>(tok)] != genA) {
          varMark_[static_cast<std::size_t>(tok)] = genA;
          aVars_.push_back(tok);
        }
      }
      if (aVars_.empty()) continue;

      for (uint32_t j = 0; j < subB.length; ++j) {
        const TokenId b = pB[j];
        if (!tokIsVar(b)) continue;
        const uint32_t mk = varMark_[static_cast<std::size_t>(b)];
        if (mk == genA) return false;  // common variable
        if (mk == genB) continue;      // already checked
        varMark_[static_cast<std::size_t>(b)] = genB;
        for (TokenId a : aVars_) {
          if (!theoremAllowsDisjoint(a, b)) return false;
        }
      }
    }
  }

  // Pass 4: Pre-compute exact conclusion length, reserve once, and copy tightly.
  const auto conclSpan = db_.mathSpan(substScheme);
  std::size_t outLen = 0;
  for (TokenId tok : conclSpan) {
    if (!tokIsVar(tok)) {
      ++outLen;
    } else {
      outLen += varSubst_[static_cast<std::size_t>(tok)].length;
    }
  }
  const std::size_t startOff = tokenArena_.size();
  tokenArena_.reserve(startOff + outLen);
  for (TokenId tok : conclSpan) {
    if (!tokIsVar(tok)) {
      tokenArena_.pushBackNoCheck(tok);
    } else {
      const SliceRef sub = varSubst_[static_cast<std::size_t>(tok)];
      if (sub.length > 0) {
        if (sub.inMathPool) {
          tokenArena_.appendRawNoCheck(db_.mathPool.data() + sub.offset, sub.length);
        } else {
          tokenArena_.appendSelfNoCheck(sub.offset, sub.length);
        }
      }
    }
  }
  outSlice.offset = static_cast<uint32_t>(startOff);
  outSlice.length = static_cast<uint32_t>(outLen);
  outSlice.inMathPool = false;
  outSlice.valid = true;
  return true;
}

bool Verifier::verifyProofFast(StmtId statemNum, const WorkingProof& wp) {
  if (db_.statements[static_cast<std::size_t>(statemNum)].type != kStmtP) return false;
  if (wp.numSteps == 0) return false;

  ensureScratchSize();
  tokenArena_.clear();
  if (stepSlices_.size() < wp.numSteps) {
    stepSlices_.resize(wp.numSteps);
  }
  if (rpnSliceStack_.size() < wp.numSteps + 4) {
    rpnSliceStack_.resize(wp.numSteps + 4);
  }
  cachedDisjStmt_ = -1;
  buildTheoremDisjCache(statemNum);

  const Statement* stmts = db_.statements.data();
  const StmtId* proof = wp.proofString.data();
  SliceRef* slices = stepSlices_.data();
  SliceRef* rpn = rpnSliceStack_.data();
  std::size_t sp = 0;

  for (std::size_t step = 0; step < wp.numSteps; ++step) {
    const StmtId stmt = proof[step];
    if (stmt < 0) {
      if (stmt <= -1000) {
        const SliceRef sl = slices[static_cast<std::size_t>(-1000 - stmt)];
        slices[step] = sl;
        rpn[sp++] = sl;
        continue;
      }
      return false;  // kProofUnknown or malformed
    }
    const Statement& st = stmts[static_cast<std::size_t>(stmt)];
    if (st.type == kStmtE || st.type == kStmtF) {
      const SliceRef sl{st.mathOffset, st.mathLen, true, true};
      slices[step] = sl;
      rpn[sp++] = sl;
      continue;
    }
    if (st.type != kStmtA && st.type != kStmtP) return false;
    if (!st.canFastVerify) return false;
    const std::size_t numReqHyp = st.reqHypLen;
    if (sp < numReqHyp) return false;
    const std::size_t base = sp - numReqHyp;
    SliceRef outSlice{};
    if (!tryFastAssignVar(stmt, std::span<const SliceRef>(rpn + base, numReqHyp), outSlice)) {
      return false;
    }
    slices[step] = outSlice;
    rpn[base] = outSlice;
    sp = base + 1;
  }

  if (sp != 1) return false;
  const SliceRef finalSlice = rpn[0];
  const auto expected = db_.mathSpan(statemNum);
  if (!finalSlice.valid || finalSlice.length != expected.size()) return false;
  if (!expected.empty()) {
    const TokenId* fp = slicePtr(finalSlice);
    if (std::memcmp(fp, expected.data(), expected.size() * sizeof(TokenId)) != 0) {
      return false;
    }
  }
  return true;
}

bool Verifier::verifyRawProofFast(StmtId statemNum, std::span<const StmtId> rawProof,
                                  ProofInProgress* outPip) {
  if (statemNum < 1 || statemNum > db_.numStatements) return false;
  if (db_.statements[static_cast<std::size_t>(statemNum)].type != kStmtP) return false;
  const std::size_t plen = rawProof.size();
  if (plen == 0) return false;

  ensureScratchSize();
  tokenArena_.clear();
  if (stepSlices_.size() < plen) {
    stepSlices_.resize(plen);
  }
  if (rpnSliceStack_.size() < plen + 4) {
    rpnSliceStack_.resize(plen + 4);
  }
  cachedDisjStmt_ = -1;
  buildTheoremDisjCache(statemNum);

  const Statement* stmts = db_.statements.data();
  const StmtId numStmts = db_.numStatements;
  SliceRef* slices = stepSlices_.data();
  SliceRef* rpn = rpnSliceStack_.data();
  std::size_t sp = 0;

  for (std::size_t step = 0; step < plen; ++step) {
    const StmtId stmt = rawProof[step];
    if (stmt < 1 || stmt > numStmts) return false;
    const Statement& st = stmts[static_cast<std::size_t>(stmt)];
    if (st.type == kStmtE || st.type == kStmtF) {
      const SliceRef sl{st.mathOffset, st.mathLen, true, true};
      slices[step] = sl;
      rpn[sp++] = sl;
      continue;
    }
    if (st.type != kStmtA && st.type != kStmtP) return false;
    if (!st.canFastVerify) return false;
    const std::size_t numReqHyp = st.reqHypLen;
    if (sp < numReqHyp) return false;
    const std::size_t base = sp - numReqHyp;
    SliceRef outSlice{};
    if (!tryFastAssignVar(stmt, std::span<const SliceRef>(rpn + base, numReqHyp), outSlice)) {
      return false;
    }
    slices[step] = outSlice;
    rpn[base] = outSlice;
    sp = base + 1;
  }

  if (sp != 1) return false;
  const SliceRef finalSlice = rpn[0];
  const auto expected = db_.mathSpan(statemNum);
  if (!finalSlice.valid || finalSlice.length != expected.size()) return false;
  if (!expected.empty()) {
    const TokenId* fp = slicePtr(finalSlice);
    if (std::memcmp(fp, expected.data(), expected.size() * sizeof(TokenId)) != 0) {
      return false;
    }
  }

  if (outPip) {
    outPip->proof.assign(rawProof.begin(), rawProof.end());
    outPip->source.resize(plen);
    outPip->target.resize(plen);
    outPip->user.resize(plen);
    for (std::size_t step = 0; step < plen; ++step) {
      const SliceRef sl = slices[step];
      const TokenId* ptr = slicePtr(sl);
      auto& src = outPip->source[step];
      auto& tgt = outPip->target[step];
      if (ptr && sl.length > 0) {
        src.assign(ptr, ptr + sl.length);
        tgt.assign(ptr, ptr + sl.length);
      } else {
        src.clear();
        tgt.clear();
      }
      outPip->user[step].clear();
    }
  }
  return true;
}

Verifier::DisjointCheck Verifier::checkDisjointVars(StmtId proveStmt,
                                                    std::span<const StmtId> rawProof) {
  if (verifyRawProofFast(proveStmt, rawProof, nullptr)) return DisjointCheck::Ok;
  const StmtId numStmts = db_.numStatements;
  for (StmtId s : rawProof) {
    if (s < 1 || s > numStmts) return DisjointCheck::NeedsFallback;
    const Statement& st = db_.statements[static_cast<std::size_t>(s)];
    if ((st.type == kStmtA || st.type == kStmtP) && !st.canFastVerify) {
      return DisjointCheck::NeedsFallback;
    }
  }
  return DisjointCheck::Fail;
}

char Verifier::verifyProof(StmtId statemNum, bool populateStepMathStrings) {
  if (db_.statements[static_cast<std::size_t>(statemNum)].type != kStmtP) return 4;

  WorkingProof& wp = db_.wrkProof;
  if (wp.errorSeverity > 2) {
    if (populateStepMathStrings) {
      wp.stepMathStrings.assign(wp.numSteps, {});
      wp.mathStringAlias.assign(wp.numSteps, 0);
    }
    return wp.errorSeverity;
  }

  wp.rpnStackPtr = 0;
  if (wp.numSteps == 0) return 2;

  ensureScratchSize();
  tokenArena_.clear();
  stepSlices_.resize(wp.numSteps);
  for (std::size_t i = 0; i < wp.numSteps; ++i) {
    stepSlices_[i] = {0, 0, false, false};
  }
  cachedDisjStmt_ = -1;
  buildTheoremDisjCache(statemNum);

  char returnFlag = 0;
  const bool wantGetStep = (getStep.stepNum != 0);
  const auto sepTok = db_.numMathTokens;

  for (std::size_t step = 0; step < wp.numSteps; ++step) {
    const StmtId stmt = wp.proofString[step];

    if (stmt == kProofUnknown) {
      if (returnFlag < 1) returnFlag = 1;
      wp.rpnStack[wp.rpnStackPtr++] = step;
      continue;
    }

    if (stmt < 0) {
      if (stmt > -1000) io_.bug(2101);
      const std::size_t ref = static_cast<std::size_t>(-1000 - stmt);
      wp.rpnStack[wp.rpnStackPtr++] = step;
      stepSlices_[step] = stepSlices_[ref];
      continue;
    }

    const Statement& st = db_.statements[static_cast<std::size_t>(stmt)];
    if (st.type == kStmtE || st.type == kStmtF) {
      wp.rpnStack[wp.rpnStackPtr++] = step;
      stepSlices_[step] = {st.mathOffset, st.mathLen, true, true};
      continue;
    }

    if (st.type != kStmtA && st.type != kStmtP) io_.bug(2102);

    const std::size_t numReqHyp = st.reqHypLen;
    const std::size_t base = wp.rpnStackPtr - numReqHyp;

    bool unkHypFlag = false;
    hypInstBuf_.resize(numReqHyp);
    for (std::size_t j = 0; j < numReqHyp; ++j) {
      const std::size_t hStep = wp.rpnStack[base + j];
      const SliceRef sl = stepSlices_[hStep];
      hypInstBuf_[j] = sl;
      if (!sl.valid) unkHypFlag = true;

      if (wantGetStep) {
        if (static_cast<long>(hStep) == getStep.stepNum - 1) {
          getStep.targetParentStep = static_cast<long>(step) + 1;
          getStep.targetParentStmt = stmt;
        }
        if (static_cast<long>(step) == getStep.stepNum - 1) {
          getStep.sourceHyps.push_back(static_cast<long>(hStep));
        }
      }
    }

    SliceRef outSlice{};
    bool fastOk = false;
    if (!unkHypFlag && !wantGetStep && st.canFastVerify) {
      fastOk = tryFastAssignVar(stmt, hypInstBuf_, outSlice);
    }

    if (fastOk) {
      stepSlices_[step] = outSlice;
    } else {
      // Exact fallback using general assignVar() backtracking matcher.
      bigSchemeBuf_.clear();
      bigInstBuf_.clear();
      const auto reqHyps = db_.reqHypSpan(stmt);
      for (std::size_t j = 0; j < numReqHyp; ++j) {
        const SliceRef sl = hypInstBuf_[j];
        if (!sl.valid) {
          bigSchemeBuf_.push_back(sepTok);
          bigInstBuf_.push_back(sepTok);
        } else {
          const auto hSpan = db_.mathSpan(reqHyps[j]);
          bigSchemeBuf_.insert(bigSchemeBuf_.end(), hSpan.begin(), hSpan.end());
          bigSchemeBuf_.push_back(sepTok);
          const TokenId* ip = slicePtr(sl);
          bigInstBuf_.insert(bigInstBuf_.end(), ip, ip + sl.length);
          bigInstBuf_.push_back(sepTok);
        }
      }
      if (numReqHyp == 0) {
        bigSchemeBuf_.push_back(sepTok);
        bigInstBuf_.push_back(sepTok);
      }

      MathString res = assignVar(bigSchemeBuf_, bigInstBuf_, stmt, statemNum, step, unkHypFlag);
      if (res.empty()) {
        stepSlices_[step] = {0, 0, false, false};
        if (!unkHypFlag) returnFlag = 2;
      } else {
        const std::size_t off = tokenArena_.size();
        tokenArena_.appendRaw(res.data(), res.size());
        stepSlices_[step] = {static_cast<uint32_t>(off), static_cast<uint32_t>(res.size()),
                             false, true};
      }
    }

    wp.rpnStackPtr = base;
    wp.rpnStack[wp.rpnStackPtr++] = step;
  }

  if (wp.rpnStackPtr != 1) io_.bug(2108);

  if (returnFlag == 0) {
    const SliceRef finalSlice = stepSlices_[wp.numSteps - 1];
    const auto expected = db_.mathSpan(statemNum);
    const TokenId* fp = slicePtr(finalSlice);
    bool eq = (finalSlice.valid && finalSlice.length == expected.size());
    if (eq && !expected.empty()) {
      eq = (std::memcmp(fp, expected.data(), expected.size() * sizeof(TokenId)) == 0);
    }
    if (!eq) {
      if (wp.errorCount == 0) {
        const std::span<const TokenId> gotSpan =
            finalSlice.valid ? std::span<const TokenId>(fp, finalSlice.length)
                             : std::span<const TokenId>{};
        reportStepError(
            wp.numSteps - 1, statemNum,
            "The result of the proof (step " + std::to_string(wp.numSteps) +
                ") does not match the statement being proved.  The result is \"" +
                db_.cvtMToString(gotSpan) + "\" but the statement is \"" +
                db_.cvtMToString(expected) + "\".  Type \"SHOW PROOF " +
                db_.stmtMeta[static_cast<std::size_t>(statemNum)].labelName +
                "\" to see the proof attempt.");
      }
      ++wp.errorCount;
      returnFlag = 2;
    }
  }

  if (populateStepMathStrings) {
    wp.stepMathStrings.resize(wp.numSteps);
    wp.mathStringAlias.assign(wp.numSteps, 0);
    for (std::size_t i = 0; i < wp.numSteps; ++i) {
      const SliceRef sl = stepSlices_[i];
      if (!sl.valid) {
        wp.stepMathStrings[i].clear();
      } else {
        const TokenId* p = slicePtr(sl);
        wp.stepMathStrings[i].assign(p, p + sl.length);
      }
    }
  }

  return returnFlag;
}

MathString Verifier::assignVar(std::span<const TokenId> bigSubstSchemeAss,
                               std::span<const TokenId> bigSubstInstAss,
                               StmtId substScheme, StmtId statementNum,
                               std::size_t step, bool unkHypFlag) {
  WorkingProof& wp = db_.wrkProof;
  const Statement& scheme = db_.statements[static_cast<std::size_t>(substScheme)];
  const StatementMeta& schemeMeta = db_.stmtMeta[static_cast<std::size_t>(substScheme)];
  if (scheme.hasVarWithoutHyp) return {};

  const std::size_t bigSchemeLen = bigSubstSchemeAss.size();
  const std::size_t bigInstLen = bigSubstInstAss.size();
  const auto sepTok = db_.numMathTokens;

  std::vector<TokenId> vars = db_.extractVars(bigSubstSchemeAss);
  const std::size_t numVars = vars.size();
  if (numVars != scheme.reqVarLen) {
    if (!unkHypFlag && wp.errorCount == 0) {
      io_.bug(2103);
    }
    return {};
  }

  std::vector<long> firstSchemeOcc(numVars, -1);
  std::vector<long> varAssLen(numVars, 0);
  std::vector<long> firstInstOcc(numVars, 0);

  for (std::size_t i = 0; i < numVars; ++i) {
    db_.mathTokens[static_cast<std::size_t>(vars[i])].tmp = static_cast<int32_t>(i);
  }
  for (std::size_t i = 0; i < bigSchemeLen; ++i) {
    const TokenId tok = bigSubstSchemeAss[i];
    if (db_.mathTokens[static_cast<std::size_t>(tok)].tokenType == kTokVar) {
      const std::size_t vi = static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(tok)].tmp);
      if (firstSchemeOcc[vi] == -1) firstSchemeOcc[vi] = static_cast<long>(i);
    }
  }

  bool breakFlag = false;
  long v = -1;
  std::size_t p = 0;
  std::size_t q = 0;
  bool ambiguityCheck = false;
  MathString result;
  MathString saveResult;

  auto backtrack = [&]() -> bool {
    while (true) {
      if (v < 0) return false;
      ++varAssLen[static_cast<std::size_t>(v)];
      p = static_cast<std::size_t>(firstSchemeOcc[static_cast<std::size_t>(v)] + 1);
      q = static_cast<std::size_t>(firstInstOcc[static_cast<std::size_t>(v)] +
                                   varAssLen[static_cast<std::size_t>(v)]);
      if (q > 0 && q <= bigInstLen && bigSubstInstAss[q - 1] == sepTok) {
        --v;
        continue;
      }
      if (q >= bigInstLen) {
        --v;
        io_.bug(2104);
        continue;
      }
      return true;
    }
  };

  while (true) {
    breakFlag = false;
    while (p != bigSchemeLen - 1 || q != bigInstLen - 1) {
      const TokenId tok = bigSubstSchemeAss[p];
      if (db_.mathTokens[static_cast<std::size_t>(tok)].tokenType == kTokCon) {
        if (q < bigInstLen && tok == bigSubstInstAss[q]) {
          ++p;
          ++q;
          continue;
        }
        if (!backtrack()) {
          breakFlag = true;
          break;
        }
      } else {
        const long v1 = db_.mathTokens[static_cast<std::size_t>(tok)].tmp;
        if (v1 > v) {
          if (v1 != v + 1) io_.bug(2105);
          v = v1;
          varAssLen[static_cast<std::size_t>(v)] = 0;
          firstInstOcc[static_cast<std::size_t>(v)] = static_cast<long>(q);
          ++p;
          continue;
        }
        bool match = true;
        const long vlen = varAssLen[static_cast<std::size_t>(v1)];
        const long vstart = firstInstOcc[static_cast<std::size_t>(v1)];
        for (long i = 0; i < vlen; ++i) {
          if (q + static_cast<std::size_t>(i) >= bigInstLen ||
              bigSubstInstAss[static_cast<std::size_t>(vstart + i)] !=
                  bigSubstInstAss[q + static_cast<std::size_t>(i)]) {
            match = false;
            break;
          }
        }
        if (!match) {
          if (!backtrack()) {
            breakFlag = true;
            break;
          }
        } else {
          ++p;
          q += static_cast<std::size_t>(vlen);
        }
      }
    }

    if (breakFlag) {
      if (ambiguityCheck) return result;
      if (wp.errorCount == 0) {
        std::string details;
        const auto reqHyps = db_.reqHypSpan(substScheme);
        const std::size_t jCount = reqHyps.size();
        for (std::size_t i = 0; i < jCount; ++i) {
          const std::size_t k = wp.rpnStack[wp.rpnStackPtr - jCount + i];
          const SliceRef sl = stepSlices_[k];
          std::string instStr;
          if (!sl.valid) {
            instStr = "? (Unknown step or previous error; unification ignored)";
          } else {
            instStr = db_.cvtMToString({slicePtr(sl), sl.length});
          }
          details += "\n  Hypothesis " + std::to_string(i + 1) + ":  " +
                     db_.cvtMToString(db_.mathSpan(reqHyps[i])) +
                     "\n  Step " + std::to_string(k + 1) + ":  " + instStr;
        }
        reportStepError(step, statementNum,
                        "The hypotheses of statement \"" + schemeMeta.labelName +
                            "\" at proof step " + std::to_string(step + 1) +
                            " cannot be unified." + details);
      }
      ++wp.errorCount;
      return {};
    }

    if (ambiguityCheck) {
      if (unkHypFlag) return {};
      saveResult = result;
      result.clear();
    } else if (getStep.stepNum != 0) {
      if (static_cast<long>(step) + 1 == getStep.stepNum) {
        getStep.sourceSubstVars = db_.extractVars(db_.mathSpan(substScheme));
        getStep.sourceSubstVals.resize(getStep.sourceSubstVars.size());
        for (std::size_t m = 0; m < getStep.sourceSubstVars.size(); ++m) {
          const std::size_t pos = static_cast<std::size_t>(
              db_.mathTokens[static_cast<std::size_t>(getStep.sourceSubstVars[m])].tmp);
          const auto start = static_cast<std::size_t>(firstInstOcc[pos]);
          const auto len = static_cast<std::size_t>(varAssLen[pos]);
          getStep.sourceSubstVals[m].assign(bigSubstInstAss.begin() + static_cast<std::ptrdiff_t>(start),
                                            bigSubstInstAss.begin() + static_cast<std::ptrdiff_t>(start + len));
        }
      }
      const auto reqHyps = db_.reqHypSpan(substScheme);
      for (std::size_t j = 0; j < reqHyps.size(); ++j) {
        if (static_cast<long>(wp.rpnStack[wp.rpnStackPtr - reqHyps.size() + j]) == getStep.stepNum - 1) {
          getStep.targetSubstVars = db_.extractVars(db_.mathSpan(reqHyps[j]));
          getStep.targetSubstVals.resize(getStep.targetSubstVars.size());
          for (std::size_t m = 0; m < getStep.targetSubstVars.size(); ++m) {
            const std::size_t pos = static_cast<std::size_t>(
                db_.mathTokens[static_cast<std::size_t>(getStep.targetSubstVars[m])].tmp);
            const auto start = static_cast<std::size_t>(firstInstOcc[pos]);
            const auto len = static_cast<std::size_t>(varAssLen[pos]);
            getStep.targetSubstVals[m].assign(bigSubstInstAss.begin() + static_cast<std::ptrdiff_t>(start),
                                              bigSubstInstAss.begin() + static_cast<std::ptrdiff_t>(start + len));
          }
        }
      }
    }

    // Disjoint variable check (first unification only)
    if (!ambiguityCheck && scheme.reqDisjLen > 0) {
      const auto dA = db_.reqDisjASpan(substScheme);
      const auto dB = db_.reqDisjBSpan(substScheme);
      for (std::size_t pos = 0; pos < dA.size(); ++pos) {
        const std::size_t sA = static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(dA[pos])].tmp);
        const std::size_t sB = static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(dB[pos])].tmp);
        const std::size_t offA = static_cast<std::size_t>(firstInstOcc[sA]);
        const std::size_t lenA = static_cast<std::size_t>(varAssLen[sA]);
        const std::size_t offB = static_cast<std::size_t>(firstInstOcc[sB]);
        const std::size_t lenB = static_cast<std::size_t>(varAssLen[sB]);

        for (std::size_t a = 0; a < lenA; ++a) {
          const TokenId aTok = bigSubstInstAss[offA + a];
          if (db_.mathTokens[static_cast<std::size_t>(aTok)].tokenType == kTokCon) continue;
          for (std::size_t b = 0; b < lenB; ++b) {
            const TokenId bTok = bigSubstInstAss[offB + b];
            if (db_.mathTokens[static_cast<std::size_t>(bTok)].tokenType == kTokCon) continue;
            if (aTok == bTok) {
              if (wp.errorCount == 0) {
                reportStepError(
                    step, statementNum,
                    "There is a disjoint variable ($d) violation at proof step " +
                        std::to_string(step + 1) + ".  Assertion \"" + schemeMeta.labelName +
                        "\" requires that variables \"" +
                        db_.mathTokens[static_cast<std::size_t>(dA[pos])].tokenName + "\" and \"" +
                        db_.mathTokens[static_cast<std::size_t>(dB[pos])].tokenName +
                        "\" be disjoint.  But \"" +
                        db_.mathTokens[static_cast<std::size_t>(dA[pos])].tokenName +
                        "\" was substituted with \"" +
                        db_.cvtMToString(bigSubstInstAss.subspan(offA, lenA)) +
                        "\" and \"" +
                        db_.mathTokens[static_cast<std::size_t>(dB[pos])].tokenName +
                        "\" was substituted with \"" +
                        db_.cvtMToString(bigSubstInstAss.subspan(offB, lenB)) +
                        "\".  These substitutions have variable \"" +
                        db_.mathTokens[static_cast<std::size_t>(aTok)].tokenName + "\" in common.");
              }
            } else if (!theoremAllowsDisjoint(aTok, bTok)) {
              if (wp.errorCount == 0) {
                reportStepError(
                    step, statementNum,
                    "There is a disjoint variable ($d) violation at proof step " +
                        std::to_string(step + 1) + ".  Assertion \"" + schemeMeta.labelName +
                        "\" requires that variables \"" +
                        db_.mathTokens[static_cast<std::size_t>(dA[pos])].tokenName + "\" and \"" +
                        db_.mathTokens[static_cast<std::size_t>(dB[pos])].tokenName +
                        "\" be disjoint.  But \"" +
                        db_.mathTokens[static_cast<std::size_t>(dA[pos])].tokenName +
                        "\" was substituted with \"" +
                        db_.cvtMToString(bigSubstInstAss.subspan(offA, lenA)) +
                        "\" and \"" +
                        db_.mathTokens[static_cast<std::size_t>(dB[pos])].tokenName +
                        "\" was substituted with \"" +
                        db_.cvtMToString(bigSubstInstAss.subspan(offB, lenB)) + "\".");
                const std::string& n1 = db_.mathTokens[static_cast<std::size_t>(aTok)].tokenName;
                const std::string& n2 = db_.mathTokens[static_cast<std::size_t>(bTok)].tokenName;
                const std::string& lo = (n1 < n2) ? n1 : n2;
                const std::string& hi = (n1 < n2) ? n2 : n1;
                io_.printLongLine(
                    "Variables \"" + lo + "\" and \"" + hi +
                        "\" do not have a disjoint variable requirement in the "
                        "assertion being proved, \"" +
                        db_.stmtMeta[static_cast<std::size_t>(statementNum)].labelName + "\".",
                    "", " ");
              }
            }
          }
        }
      }
    }

    // Build substituted conclusion
    const auto concl = db_.mathSpan(substScheme);
    result.clear();
    for (TokenId tok : concl) {
      if (db_.mathTokens[static_cast<std::size_t>(tok)].tokenType == kTokCon) {
        result.push_back(tok);
      } else {
        const std::size_t vi = static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(tok)].tmp);
        const std::size_t start = static_cast<std::size_t>(firstInstOcc[vi]);
        const std::size_t len = static_cast<std::size_t>(varAssLen[vi]);
        result.insert(result.end(),
                      bigSubstInstAss.begin() + static_cast<std::ptrdiff_t>(start),
                      bigSubstInstAss.begin() + static_cast<std::ptrdiff_t>(start + len));
      }
    }

    if (ambiguityCheck) {
      if (wp.errorCount == 0) {
        reportStepError(
            step, statementNum,
            "The unification with the hypotheses of the statement at proof step " +
                std::to_string(step + 1) + " is not unique.  Two possible results at this step are \"" +
                db_.cvtMToString(saveResult) + "\" and \"" + db_.cvtMToString(result) +
                "\".  Type \"SHOW PROOF " +
                db_.stmtMeta[static_cast<std::size_t>(statementNum)].labelName +
                "\" to see the proof attempt.");
      }
      ++wp.errorCount;
      return result;
    }

    // Prepare ambiguity check
    bool hasNext = false;
    while (true) {
      --v;
      if (v < 0) break;
      ++varAssLen[static_cast<std::size_t>(v)];
      p = static_cast<std::size_t>(firstSchemeOcc[static_cast<std::size_t>(v)] + 1);
      q = static_cast<std::size_t>(firstInstOcc[static_cast<std::size_t>(v)] +
                                   varAssLen[static_cast<std::size_t>(v)]);
      if (q <= bigInstLen && bigSubstInstAss[q - 1] != sepTok) {
        hasNext = true;
        break;
      }
    }
    if (!hasNext) return result;
    ambiguityCheck = true;
  }
}

void Verifier::cleanWrkProof() {
  db_.wrkProof.cleanMathStrings();
}

}  // namespace mm
