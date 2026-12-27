#include "compress.hpp"

#include <algorithm>
#include <cstring>
#include <vector>

#include "flat_hash_map.hpp"

namespace mm {

ProofString squishProof(const Database& db, std::span<const StmtId> proof, ConsoleIO& io) {
  ProofString newProof(proof.begin(), proof.end());
  ProofString dummyProof(proof.begin(), proof.end());
  std::size_t dummyStep = 0;

  for (std::size_t step = 0; step < newProof.size(); ++step) {
    const long subLen = db.getSubproofLen(dummyProof, static_cast<long>(dummyStep), io);
    if (subLen <= 1) {
      ++dummyStep;
      continue;
    }
    const std::size_t slen = static_cast<std::size_t>(subLen);
    const std::size_t subStart = dummyStep + 1 - slen;
    const StmtId* pat = dummyProof.data() + subStart;

    bool found = false;
    std::size_t searchPos = step + 1;
    while (searchPos + slen <= newProof.size()) {
      // Find next occurrence of pat[0..slen) in newProof[searchPos..]
      bool matched = false;
      std::size_t hit = searchPos;
      for (; hit + slen <= newProof.size(); ++hit) {
        if (newProof[hit] == pat[0] &&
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

ProofString unsquishProof(const Database& db, std::span<const StmtId> proof, ConsoleIO& io) {
  ProofString out(proof.begin(), proof.end());
  for (long step = static_cast<long>(out.size()) - 1; step >= 0; --step) {
    const StmtId val = out[static_cast<std::size_t>(step)];
    if (val > -1000) continue;
    const long ref = -1000 - val;
    const long subLen = db.getSubproofLen(out, ref, io);
    const std::size_t subStart = static_cast<std::size_t>(ref + 1 - subLen);
    const std::size_t uStep = static_cast<std::size_t>(step);
    if (ref < step) {
      // Shift tail right once and copy subproof directly in place.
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
