#include "compress.hpp"

#include <algorithm>
#include <cstring>
#include <vector>

#include "flat_hash_map.hpp"

namespace mm {

static ProofString squishProofSlow(const Database& db, std::span<const StmtId> proof,
                                   ConsoleIO& io) {
  ProofString newProof(proof.begin(), proof.end());
  ProofString dummyProof(proof.begin(), proof.end());
  std::size_t dummyStep = 0;
  std::vector<std::size_t> subLenStack;
  subLenStack.reserve(proof.size());

  for (std::size_t step = 0; step < newProof.size(); ++step) {
    const StmtId curTok = dummyProof[dummyStep];
    std::size_t slen = 1;
    if (curTok > 0) {
      const char t = db.statements[static_cast<std::size_t>(curTok)].type;
      if (t == kStmtA || t == kStmtP) {
        const std::size_t nHyps = db.reqHypSpan(curTok).size();
        if (subLenStack.size() >= nHyps) {
          for (std::size_t h = 0; h < nHyps; ++h) {
            slen += subLenStack.back();
            subLenStack.pop_back();
          }
        } else {
          slen = static_cast<std::size_t>(
              db.getSubproofLen(dummyProof, static_cast<long>(dummyStep), io));
        }
      }
    }
    subLenStack.push_back(slen);
    if (slen <= 1) {
      ++dummyStep;
      continue;
    }
    const std::size_t subStart = dummyStep + 1 - slen;
    const StmtId* pat = dummyProof.data() + subStart;
    const StmtId pat0 = pat[0];
    const StmtId patLast = pat[slen - 1];

    bool found = false;
    std::size_t searchPos = step + 1;
    while (searchPos + slen <= newProof.size()) {
      // Check root token (patLast) first — much rarer than pat[0].
      bool matched = false;
      std::size_t hit = searchPos;
      const std::size_t limit = newProof.size() - slen;
      for (; hit <= limit; ++hit) {
        if (newProof[hit + slen - 1] == patLast && newProof[hit] == pat0 &&
            std::memcmp(newProof.data() + hit, pat, slen * sizeof(StmtId)) == 0) {
          matched = true;
          break;
        }
      }
      if (!matched) break;
      found = true;
      // Replace newProof[hit..hit+slen) with local label ref -1000 - step
      newProof[hit] = -1000 - static_cast<StmtId>(step);
      newProof.erase(newProof.begin() + static_cast<std::ptrdiff_t>(hit + 1),
                     newProof.begin() + static_cast<std::ptrdiff_t>(hit + slen));
      searchPos = hit + 1;
    }

    if (found) {
      subLenStack.back() = 1;
      dummyStep = subStart;
      dummyProof.resize(dummyStep);
      dummyProof.push_back(-1000 - static_cast<StmtId>(step));
      if (step + 1 < newProof.size()) {
        dummyProof.insert(dummyProof.end(),
                          newProof.begin() + static_cast<std::ptrdiff_t>(step + 1),
                          newProof.end());
      }
    }
    ++dummyStep;
  }

  return newProof;
}

static inline uint64_t squishHashMix(uint64_t h, uint64_t v) noexcept {
  h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
  h ^= (h >> 30);
  h *= 0xbf58476d1ce4e5b9ULL;
  h ^= (h >> 27);
  return h;
}

ProofString squishProof(const Database& db, std::span<const StmtId> proof, ConsoleIO& io) {
  const std::size_t n = proof.size();
  if (n <= 1) return ProofString(proof.begin(), proof.end());

  // Pass 1: single O(N) bottom-up RPN tree + exact hash-consing.
  std::vector<int32_t> stack;
  stack.reserve(std::min<std::size_t>(n, 4096));
  std::vector<int32_t> childOff(n, 0);
  std::vector<int32_t> childCnt(n, 0);
  std::vector<int32_t> childPool;
  childPool.reserve(n);
  std::vector<int32_t> canonId(n, -1);

  std::size_t htCap = 64;
  while (htCap < n * 2) htCap <<= 1;
  std::vector<int32_t> ht(htCap, -1);
  std::size_t htMask = htCap - 1;

  std::vector<StmtId> canonTok;
  std::vector<int32_t> canonKeyOff;
  std::vector<int32_t> canonKeyLen;
  std::vector<int32_t> canonKeyPool;
  std::vector<uint64_t> canonHash;
  canonTok.reserve(n);
  canonKeyOff.reserve(n);
  canonKeyLen.reserve(n);
  canonKeyPool.reserve(n);
  canonHash.reserve(n);
  std::vector<int32_t> keyTmp;

  for (std::size_t i = 0; i < n; ++i) {
    const StmtId tok = proof[i];
    if (tok <= -1000) return squishProofSlow(db, proof, io);
    std::size_t nHyps = 0;
    if (tok > 0) {
      const char t = db.statements[static_cast<std::size_t>(tok)].type;
      if (t == kStmtA || t == kStmtP) {
        nHyps = db.reqHypSpan(tok).size();
      }
    }
    if (nHyps > stack.size()) return squishProofSlow(db, proof, io);

    childCnt[i] = static_cast<int32_t>(nHyps);
    uint64_t h = squishHashMix(0x243f6a8885a308d3ULL, static_cast<uint64_t>(static_cast<int64_t>(tok)));
    keyTmp.resize(nHyps);
    if (nHyps > 0) {
      const std::size_t off = childPool.size();
      childOff[i] = static_cast<int32_t>(off);
      const std::size_t base = stack.size() - nHyps;
      for (std::size_t j = 0; j < nHyps; ++j) {
        const int32_t ch = stack[base + j];
        childPool.push_back(ch);
        const int32_t cid = canonId[static_cast<std::size_t>(ch)];
        keyTmp[j] = cid;
        h = squishHashMix(h, static_cast<uint64_t>(static_cast<uint32_t>(cid)));
      }
      stack.resize(base);
    }

    int32_t found = -1;
    std::size_t slot = static_cast<std::size_t>(h) & htMask;
    while (ht[slot] >= 0) {
      const int32_t id = ht[slot];
      const std::size_t uid = static_cast<std::size_t>(id);
      if (canonHash[uid] == h && canonTok[uid] == tok &&
          static_cast<std::size_t>(canonKeyLen[uid]) == nHyps) {
        bool eq = true;
        const std::size_t koff = static_cast<std::size_t>(canonKeyOff[uid]);
        for (std::size_t j = 0; j < nHyps; ++j) {
          if (canonKeyPool[koff + j] != keyTmp[j]) {
            eq = false;
            break;
          }
        }
        if (eq) {
          found = id;
          break;
        }
      }
      slot = (slot + 1) & htMask;
    }

    if (found < 0) {
      if ((canonTok.size() + 1) * 2 >= htCap) {
        htCap <<= 1;
        htMask = htCap - 1;
        ht.assign(htCap, -1);
        for (std::size_t id = 0; id < canonTok.size(); ++id) {
          std::size_t ns = static_cast<std::size_t>(canonHash[id]) & htMask;
          while (ht[ns] >= 0) ns = (ns + 1) & htMask;
          ht[ns] = static_cast<int32_t>(id);
        }
        slot = static_cast<std::size_t>(h) & htMask;
        while (ht[slot] >= 0) slot = (slot + 1) & htMask;
      }
      found = static_cast<int32_t>(canonTok.size());
      canonTok.push_back(tok);
      canonKeyOff.push_back(static_cast<int32_t>(canonKeyPool.size()));
      canonKeyLen.push_back(static_cast<int32_t>(nHyps));
      if (nHyps > 0) canonKeyPool.insert(canonKeyPool.end(), keyTmp.begin(), keyTmp.end());
      canonHash.push_back(h);
      ht[slot] = found;
    }
    canonId[i] = found;
    stack.push_back(static_cast<int32_t>(i));
  }

  // Pass 2: iterative explicit-stack left-to-right DFS emission.
  std::vector<int32_t> firstOutPos(canonTok.size(), -1);
  ProofString out;
  out.reserve(n);
  struct DfsFrame {
    int32_t node;
    int32_t nextChild;
  };
  std::vector<DfsFrame> dfs;
  dfs.reserve(std::min<std::size_t>(n, 4096));

  for (int32_t root : stack) {
    dfs.push_back({root, 0});
    while (!dfs.empty()) {
      DfsFrame& f = dfs.back();
      const std::size_t u = static_cast<std::size_t>(f.node);
      const int32_t nHyps = childCnt[u];
      if (f.nextChild == 0 && nHyps > 0) {
        const int32_t prev = firstOutPos[static_cast<std::size_t>(canonId[u])];
        if (prev >= 0) {
          out.push_back(-1000 - static_cast<StmtId>(prev));
          dfs.pop_back();
          continue;
        }
      }
      if (f.nextChild < nHyps) {
        const int32_t child = childPool[static_cast<std::size_t>(childOff[u] + f.nextChild)];
        ++f.nextChild;
        dfs.push_back({child, 0});
        continue;
      }
      const int32_t outPos = static_cast<int32_t>(out.size());
      out.push_back(proof[u]);
      if (nHyps > 0) {
        firstOutPos[static_cast<std::size_t>(canonId[u])] = outPos;
      }
      dfs.pop_back();
    }
  }
  return out;
}

ProofString unsquishProof(const Database& db, std::span<const StmtId> proof, ConsoleIO& io) {
  // Fast O(output_len) single forward pass when all local refs point backward (ref < step).
  const std::size_t n = proof.size();
  std::vector<std::size_t> outStart(n, 0);
  std::vector<std::size_t> outEnd(n, 0);
  std::vector<std::size_t> spanStack;
  spanStack.reserve(n);
  ProofString out;
  out.reserve(n * 2);
  bool fastOk = true;
  for (std::size_t step = 0; step < n; ++step) {
    const StmtId val = proof[step];
    if (val <= -1000) {
      const long ref = -1000 - val;
      if (ref < 0 || static_cast<std::size_t>(ref) >= step) {
        fastOk = false;
        break;
      }
      const std::size_t rs = outStart[static_cast<std::size_t>(ref)];
      const std::size_t re = outEnd[static_cast<std::size_t>(ref)];
      const std::size_t copyStart = out.size();
      const std::size_t copyLen = re - rs;
      out.resize(copyStart + copyLen);
      std::memcpy(out.data() + copyStart, out.data() + rs, copyLen * sizeof(StmtId));
      spanStack.push_back(copyStart);
      outStart[step] = copyStart;
      outEnd[step] = copyStart + copyLen;
    } else if (val > 0) {
      const std::size_t curPos = out.size();
      const char t = db.statements[static_cast<std::size_t>(val)].type;
      std::size_t subStart = curPos;
      if (t == kStmtA || t == kStmtP) {
        const std::size_t nHyps = db.reqHypSpan(val).size();
        if (spanStack.size() < nHyps) {
          fastOk = false;
          break;
        }
        if (nHyps > 0) {
          subStart = spanStack[spanStack.size() - nHyps];
          spanStack.resize(spanStack.size() - nHyps);
        }
      }
      out.push_back(val);
      spanStack.push_back(subStart);
      outStart[step] = subStart;
      outEnd[step] = curPos + 1;
    } else {
      const std::size_t curPos = out.size();
      out.push_back(val);
      spanStack.push_back(curPos);
      outStart[step] = curPos;
      outEnd[step] = curPos + 1;
    }
  }
  if (fastOk) return out;

  // Fallback backward expansion for malformed forward references.
  out.assign(proof.begin(), proof.end());
  for (long step = static_cast<long>(out.size()) - 1; step >= 0; --step) {
    const StmtId val = out[static_cast<std::size_t>(step)];
    if (val > -1000) continue;
    const long ref = -1000 - val;
    const long subLen = db.getSubproofLen(out, ref, io);
    const std::size_t subStart = static_cast<std::size_t>(ref + 1 - subLen);
    const std::size_t uStep = static_cast<std::size_t>(step);
    if (ref < step) {
      const std::size_t oldSize = out.size();
      out.resize(oldSize + static_cast<std::size_t>(subLen - 1));
      if (uStep + 1 < oldSize) {
        std::memmove(out.data() + uStep + static_cast<std::size_t>(subLen),
                     out.data() + uStep + 1,
                     (oldSize - uStep - 1) * sizeof(StmtId));
      }
      std::memcpy(out.data() + uStep, out.data() + subStart,
                  static_cast<std::size_t>(subLen) * sizeof(StmtId));
    } else {
      ProofString sub(out.begin() + static_cast<std::ptrdiff_t>(subStart),
                      out.begin() + static_cast<std::ptrdiff_t>(ref + 1));
      out.erase(out.begin() + step);
      out.insert(out.begin() + step, sub.begin(), sub.end());
    }
    step += subLen - 1;
  }
  return out;
}

std::string compressProof(const Database& db, std::span<const StmtId> proof,
                          StmtId statemNum, bool oldCompressionAlgorithm, ConsoleIO& io) {
  static constexpr const char kLetters[] = "ABCDEFGHIJKLMNOPQRST";
  static constexpr const char kDigits[] = "UVWXY";
  static constexpr char kLabelChar = 'Z';
  constexpr long kLettersLen = 20;
  constexpr long kDigitsLen = 5;

  if (db.statements[static_cast<std::size_t>(statemNum)].type != kStmtP) {
    io.bug(1344);
    return {};
  }

  const std::size_t plen = proof.size();
  const auto reqHyps = db.reqHypSpan(statemNum);
  const std::size_t numReqHyp = reqHyps.size();

  // Build union: required hypotheses first, then unique proof labels in appearance order.
  std::vector<StmtId> labelList(reqHyps.begin(), reqHyps.end());
  FlatHashMap<StmtId, bool> seen;
  seen.reserve(labelList.size() + std::min<std::size_t>(plen, 256));
  for (StmtId h : labelList) seen.emplace(h, true);
  for (StmtId s : proof) {
    if (seen.emplace(s, true).second) {
      labelList.push_back(s);
    }
  }

  std::vector<StmtId> hypList;
  std::vector<StmtId> assertionList;
  std::vector<uint8_t> localLabelFlags(plen, 0);
  long localLabels = 0;

  for (StmtId stmt : labelList) {
    if (stmt < 0) {
      if (stmt <= -1000) {
        const long ref = -1000 - stmt;
        if (ref >= static_cast<long>(plen)) io.bug(345);
        else {
          localLabelFlags[static_cast<std::size_t>(ref)] = 1;
          ++localLabels;
        }
      } else if (stmt != kProofUnknown) {
        io.bug(1346);
      }
    } else {
      const char t = db.statements[static_cast<std::size_t>(stmt)].type;
      if (t != kStmtA && t != kStmtP) hypList.push_back(stmt);
      else assertionList.push_back(stmt);
    }
  }

  std::vector<StmtId> localList;
  localList.reserve(static_cast<std::size_t>(localLabels));
  for (std::size_t step = 0; step < plen; ++step) {
    if (localLabelFlags[step]) localList.push_back(-1000 - static_cast<StmtId>(step));
  }

  std::vector<StmtId> explList;
  if (!oldCompressionAlgorithm) {
    // Explicit labels = optional hyps + assertions
    if (hypList.size() > numReqHyp) {
      explList.insert(explList.end(), hypList.begin() + static_cast<std::ptrdiff_t>(numReqHyp), hypList.end());
    }
    explList.insert(explList.end(), assertionList.begin(), assertionList.end());

    const long explLabels = static_cast<long>(explList.size());
    FlatHashMap<StmtId, long> labelRefCount;
    labelRefCount.reserve(explList.size() + numReqHyp + 4);
    for (StmtId s : proof) {
      if (s > 0 && s < statemNum) {
        ++labelRefCount[s];
      } else if (s >= statemNum) {
        io.bug(1380);
      }
    }

    std::vector<long> explRefCount(static_cast<std::size_t>(explLabels), 0);
    long maxRef = 0;
    for (long i = 0; i < explLabels; ++i) {
      auto it = labelRefCount.find(explList[static_cast<std::size_t>(i)]);
      const long cnt = (it != labelRefCount.end()) ? it->second : 0;
      explRefCount[static_cast<std::size_t>(i)] = cnt;
      if (cnt > maxRef) maxRef = cnt;
    }

    std::vector<long> explComprLen(static_cast<std::size_t>(explLabels), 0);
    long sortPos = 0;
    long maxComprLen = 0;
    for (long c = maxRef; c >= 1; --c) {
      for (long j = 0; j < explLabels; ++j) {
        if (explRefCount[static_cast<std::size_t>(j)] == c) {
          long lab = static_cast<long>(numReqHyp) + sortPos;
          long numchrs = 1;
          long k = lab / kLettersLen;
          while (k != 0) {
            ++numchrs;
            k = (k - 1) / kDigitsLen;
          }
          explComprLen[static_cast<std::size_t>(j)] = numchrs;
          if (numchrs > maxComprLen) maxComprLen = numchrs;
          ++sortPos;
        }
      }
    }

    std::vector<long> explLabelLen(static_cast<std::size_t>(explLabels), 0);
    for (long i = 0; i < explLabels; ++i) {
      const StmtId st = explList[static_cast<std::size_t>(i)];
      explLabelLen[static_cast<std::size_t>(i)] =
          static_cast<long>(db.stmtMeta[static_cast<std::size_t>(st)].labelName.size()) + 1;
    }

    std::vector<uint8_t> used(static_cast<std::size_t>(explLabels), 0);
    std::vector<StmtId> newExplList;
    newExplList.reserve(static_cast<std::size_t>(explLabels));
    std::vector<long> worth(static_cast<std::size_t>(explLabels), -1);
    std::vector<char> included;
    std::vector<long> dpBuf;
    std::vector<uint8_t> keepBuf;

    const long indent = 2 + db.getSourceIndentation(statemNum);
    long explOffset = 2;  // "( "

    for (long cl = 1; cl <= maxComprLen; ++cl) {
      long unassigned = 0;
      for (long j = 0; j < explLabels; ++j) {
        if (explComprLen[static_cast<std::size_t>(j)] == cl) {
          worth[static_cast<std::size_t>(j)] = explLabelLen[static_cast<std::size_t>(j)];
          ++unassigned;
        } else {
          worth[static_cast<std::size_t>(j)] = -1;
        }
      }
      while (unassigned > 0) {
        const long explWidth = io.screenWidth - indent - explOffset + 1;
        (void)knapsack01Into(explLabels, explLabelLen.data(), worth.data(), explWidth,
                             included, dpBuf, keepBuf);
        unassigned = 0;
        for (long j = 0; j < explLabels; ++j) {
          const std::size_t uj = static_cast<std::size_t>(j);
          if (included[uj]) {
            newExplList.push_back(explList[uj]);
            used[uj] = 1;
            worth[uj] = -1;
            explOffset += explLabelLen[uj];
          } else if (explComprLen[uj] == cl && !used[uj]) {
            ++unassigned;
          }
        }
        if (unassigned > 0) explOffset = 0;
      }
    }

    hypList.resize(std::min(hypList.size(), numReqHyp));
    assertionList = std::move(newExplList);
  }

  // Final label map: required hyps + explicit labels + local labels
  std::vector<StmtId> finalMap;
  finalMap.reserve(hypList.size() + assertionList.size() + localList.size());
  finalMap.insert(finalMap.end(), hypList.begin(), hypList.end());
  finalMap.insert(finalMap.end(), assertionList.begin(), assertionList.end());
  finalMap.insert(finalMap.end(), localList.begin(), localList.end());

  // O(1) index lookup map (eliminates O(n^2) nmbrElementIn scan!)
  FlatHashMap<StmtId, long> labelToIdx;
  labelToIdx.reserve(finalMap.size());
  for (std::size_t i = 0; i < finalMap.size(); ++i) {
    labelToIdx.emplace(finalMap[i], static_cast<long>(i));
  }

  std::string code;
  code.reserve(plen * 2 + 16);
  char encBuf[32];

  for (std::size_t step = 0; step < plen; ++step) {
    const StmtId stmt = proof[step];
    if (stmt == kProofUnknown) {
      code.push_back('?');
      continue;
    }
    auto it = labelToIdx.find(stmt);
    if (it == labelToIdx.end()) {
      io.bug(1349);
      continue;
    }
    long j = it->second + 1;
    int len = 0;
    encBuf[len++] = kLetters[(j - 1) % kLettersLen];
    j = (j - 1) / kLettersLen;
    while (j != 0) {
      encBuf[len++] = kDigits[(j - 1) % kDigitsLen];
      j = (j - 1) / kDigitsLen;
    }
    for (int i = len - 1; i >= 0; --i) {
      code.push_back(encBuf[i]);
    }
    if (localLabelFlags[step]) {
      code.push_back(kLabelChar);
    }
  }

  // Build explicit label section "( lab1 lab2 ... ) <code>"
  std::string out;
  out.reserve(code.size() + assertionList.size() * 12 + 16);
  out += "( ";
  bool first = true;
  for (std::size_t i = numReqHyp; i < hypList.size(); ++i) {
    if (!first) out.push_back(' ');
    first = false;
    out += db.stmtMeta[static_cast<std::size_t>(hypList[i])].labelName;
  }
  for (StmtId st : assertionList) {
    if (!first) out.push_back(' ');
    first = false;
    out += db.stmtMeta[static_cast<std::size_t>(st)].labelName;
  }
  if (!first) out.push_back(' ');
  out += ") ";
  out += code;
  return out;
}

long compressedProofSize(const Database& db, std::span<const StmtId> proof,
                         StmtId statemNum, ConsoleIO& io) {
  ProofString sq = squishProof(db, proof, io);
  std::string comp = compressProof(db, sq, statemNum, false, io);
  return static_cast<long>(comp.size());
}

}  // namespace mm
