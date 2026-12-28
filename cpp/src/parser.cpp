#include "parser.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <climits>
#include <condition_variable>
#include <cstring>
#include <mutex>
#include <thread>

#include "fatal.hpp"

namespace mm {
namespace {

constexpr std::array<bool, 256> makeIllegalLabelTable() noexcept {
  std::array<bool, 256> t{};
  for (int i = 0; i < 256; ++i) {
    const bool isAlphaNum =
        (i >= 'a' && i <= 'z') || (i >= 'A' && i <= 'Z') || (i >= '0' && i <= '9');
    t[i] = !isAlphaNum;
  }
  t['-'] = false;
  t['_'] = false;
  t['.'] = false;
  return t;
}

constexpr auto kIllegalLabel = makeIllegalLabelTable();

constexpr std::array<bool, 256> makeIsGraphTable() noexcept {
  std::array<bool, 256> t{};
  for (int i = 33; i <= 126; ++i) t[i] = true;
  return t;
}

constexpr auto kIsGraph = makeIsGraphTable();

constexpr std::array<bool, 256> makeIsAsciiSpaceTable() noexcept {
  std::array<bool, 256> t{};
  t[' '] = true;
  t['\t'] = true;
  t['\n'] = true;
  t['\v'] = true;
  t['\f'] = true;
  t['\r'] = true;
  return t;
}

constexpr auto kIsAsciiSpace = makeIsAsciiSpaceTable();

inline bool isAsciiSpace(unsigned char c) noexcept {
  return kIsAsciiSpace[c];
}

long saturatingMulAdd(long x, long y, long z) noexcept {
  if (x > LONG_MAX / y) return LONG_MAX;
  x *= y;
  if (x > LONG_MAX - z) return LONG_MAX;
  return x + z;
}

constexpr std::string_view kOpeningPunct = "(['\"";
constexpr std::string_view kClosingPunct = ".,;)?!:]'\"";
constexpr std::string_view kSentenceEndPunct = ")'\"";
constexpr char kAscii4 = 4;

inline std::size_t tokenLenInSection(std::string_view section, std::size_t pos) noexcept {
  if (pos >= section.size()) return 0;
  return tokenLen(section.substr(pos));
}

inline std::size_t proofTokenLenInSection(std::string_view section, std::size_t pos) noexcept {
  if (pos >= section.size()) return 0;
  return proofTokenLen(section.substr(pos));
}

}  // namespace

bool isIllegalLabelChar(unsigned char c) noexcept {
  return kIllegalLabel[c];
}

std::size_t whiteSpaceLen(std::string_view sv) noexcept {
  std::size_t i = 0;
  const std::size_t n = sv.size();
  while (i < n) {
    const unsigned char c = static_cast<unsigned char>(sv[i]);
    if (c == '$' && i + 1 < n && sv[i + 1] == '(') {
      const std::size_t close = sv.find("$)", i + 2);
      if (close == std::string_view::npos) return n;
      i = close + 2;
    } else if (c == 0 || kIsGraph[c]) {
      return i;
    } else {
      ++i;
    }
  }
  return n;
}

std::size_t rawWhiteSpaceLen(std::string_view sv) noexcept {
  std::size_t i = 0;
  const std::size_t n = sv.size();
  while (i < n) {
    const unsigned char c = static_cast<unsigned char>(sv[i]);
    if (c == 0 || kIsGraph[c]) break;
    ++i;
  }
  return i;
}

std::size_t tokenLen(std::string_view sv) noexcept {
  std::size_t i = 0;
  const std::size_t n = sv.size();
  while (i < n) {
    const unsigned char c = static_cast<unsigned char>(sv[i]);
    if (c == '$') {
      if (i + 1 < n && sv[i + 1] >= '0' && sv[i + 1] <= '9') {
        i += 2;
        continue;
      }
      return i;
    }
    if (!kIsGraph[c]) return i;
    ++i;
  }
  return n;
}

std::size_t rawTokenLen(std::string_view sv) noexcept {
  std::size_t i = 0;
  const std::size_t n = sv.size();
  while (i < n) {
    if (!kIsGraph[static_cast<unsigned char>(sv[i])]) return i;
    ++i;
  }
  return n;
}

std::size_t proofTokenLen(std::string_view sv) noexcept {
  if (sv.empty()) return 0;
  const char c0 = sv[0];
  if (c0 == ':' || c0 == '?' || c0 == '(' || c0 == ')' || c0 == '=') return 1;
  std::size_t i = 0;
  const std::size_t n = sv.size();
  while (i < n) {
    const unsigned char c = static_cast<unsigned char>(sv[i]);
    if (c == '$' || !kIsGraph[c] || c == ':' || c == '?' || c == '(' || c == ')' || c == '=') {
      return i;
    }
    ++i;
  }
  return n;
}

long countLines(std::string_view sv) noexcept {
  long lines = 0;
  for (char c : sv) {
    if (c == '\n') ++lines;
    else if (c == '\0') break;
  }
  return lines;
}

long whiteSpaceLen(const char* ptr) noexcept {
  return static_cast<long>(whiteSpaceLen(std::string_view(ptr)));
}
long rawWhiteSpaceLen(const char* ptr) noexcept {
  return static_cast<long>(rawWhiteSpaceLen(std::string_view(ptr)));
}
long tokenLen(const char* ptr) noexcept {
  return static_cast<long>(tokenLen(std::string_view(ptr)));
}
long rawTokenLen(const char* ptr) noexcept {
  return static_cast<long>(rawTokenLen(std::string_view(ptr)));
}
long proofTokenLen(const char* ptr) noexcept {
  return static_cast<long>(proofTokenLen(std::string_view(ptr)));
}

std::string Parser::getFileAndLineNum(std::size_t offset, long& lineNum) const {
  if (db_.includeCalls.size() < 2 ||
      static_cast<int64_t>(offset) >= db_.includeCalls[1].currentOffset) {
    lineNum = 0;
    return {};
  }
  const int64_t off = static_cast<int64_t>(offset);
  int64_t smallestOffset = off;
  std::size_t smallestIdx = 0;
  for (std::size_t i = 0; i < db_.includeCalls.size(); ++i) {
    const int64_t co = db_.includeCalls[i].currentOffset;
    if (co <= off && (off - co) <= smallestOffset) {
      smallestOffset = off - co;
      smallestIdx = i;
    }
  }
  const std::size_t start = static_cast<std::size_t>(db_.includeCalls[smallestIdx].currentOffset);
  lineNum = static_cast<long>(db_.includeCalls[smallestIdx].currentLine) +
            countLines(std::string_view(db_.sourceBuf).substr(start, static_cast<std::size_t>(smallestOffset)));
  return db_.includeCalls[smallestIdx].sourceFn;
}

void Parser::assignStmtFileAndLineNum(StmtId stmtNum) {
  StatementMeta& m = db_.stmtMeta[static_cast<std::size_t>(stmtNum)];
  if (m.lineNum > 0) return;
  if (m.lineNum < 0) io_.bug(1766);
  long ln = 0;
  m.fileName = getFileAndLineNum(m.statementOffset, ln);
  m.lineNum = ln;
}

void Parser::rawSourceError(std::size_t offset, long tokLen, std::string_view errMsg) {
  const std::string_view buf = db_.sourceBuf;
  if (offset > buf.size()) offset = buf.size();
  long lineNum = 0;
  const std::string fileName = getFileAndLineNum(offset, lineNum);

  std::size_t startLine = offset;
  while (startLine > 0 && (startLine == buf.size() || buf[startLine] != '\n')) {
    --startLine;
  }
  if (startLine < buf.size() && buf[startLine] == '\n' && startLine != offset) {
    ++startLine;
  }
  std::size_t endLine = offset;
  while (endLine < buf.size() && buf[endLine] != '\n' && buf[endLine] != '\0') {
    ++endLine;
  }
  const std::string_view errLine = buf.substr(startLine, endLine - startLine);
  io_.errorMessage(errLine, lineNum, static_cast<long>(offset - startLine) + 1, tokLen,
                   errMsg, fileName, 0, "", kStmtIllegal, Severity::Error);
  io_.printRaw("\n");
}

void Parser::sourceError(std::size_t offset, long tokLen, StmtId stmtNum,
                         std::string_view errMsg, bool inChangedSection,
                         std::string_view changedBuf) {
  std::string_view buf = inChangedSection ? changedBuf : std::string_view(db_.sourceBuf);
  if (offset > buf.size()) offset = buf.size();

  long lineNum = 0;
  std::string fileName;
  if (stmtNum != 0 && !inChangedSection) {
    fileName = getFileAndLineNum(offset, lineNum);
  }

  std::size_t startLine = (lineNum != 0 && offset > 0) ? offset - 1 : offset;
  while (startLine > 0 && (startLine >= buf.size() || buf[startLine] != '\n')) {
    --startLine;
  }
  if (startLine < buf.size() && buf[startLine] == '\n') ++startLine;
  if (startLine > buf.size()) startLine = buf.size();

  std::size_t endLine = offset;
  while (endLine < buf.size() && buf[endLine] != '\n' && buf[endLine] != '\0') {
    ++endLine;
  }
  if (endLine < startLine) endLine = startLine;
  const std::string_view errLine = buf.substr(startLine, endLine - startLine);

  const std::string_view stmtLabel =
      (stmtNum != 0) ? std::string_view(db_.stmtMeta[static_cast<std::size_t>(stmtNum)].labelName)
                     : std::string_view{};
  const char stmtType =
      (stmtNum != 0) ? db_.statements[static_cast<std::size_t>(stmtNum)].type : kStmtIllegal;

  if (lineNum == 0) {
    io_.errorMessage(errLine, 0, static_cast<long>(offset - startLine) + 1, tokLen,
                     errMsg, std::nullopt, stmtNum, stmtLabel, stmtType, Severity::Error);
  } else {
    io_.errorMessage(errLine, lineNum, static_cast<long>(offset - startLine) + 1, tokLen,
                     errMsg, fileName, stmtNum, stmtLabel, stmtType, Severity::Error);
  }
}

void Parser::mathTokenError(std::size_t tokenIdx, std::span<const TokenId> tokenList,
                            StmtId stmtNum, std::string_view errMsg) {
  const SectionSlice& mathSec = db_.stmtMeta[static_cast<std::size_t>(stmtNum)].mathSection;
  const std::string_view sec = mathSec.view(db_.sourceBuf);
  std::size_t pos = whiteSpaceLen(sec);
  for (std::size_t i = 0; i < tokenIdx; ++i) {
    pos += db_.mathTokens[static_cast<std::size_t>(tokenList[i])].tokenName.size();
    if (pos < sec.size()) pos += whiteSpaceLen(sec.substr(pos));
  }
  const long tokLen =
      static_cast<long>(db_.mathTokens[static_cast<std::size_t>(tokenList[tokenIdx])].tokenName.size());
  if (mathSec.changed) {
    sourceError(pos, tokLen, stmtNum, errMsg, true, sec);
  } else {
    sourceError(mathSec.offset + pos, tokLen, stmtNum, errMsg);
  }
}

InclusionInfo Parser::getNextInclusion(std::string_view fileBuf, std::size_t startOffset) {
  InclusionInfo info;
  bool lookForEnd = false;
  std::size_t pos = startOffset;
  const std::size_t n = fileBuf.size();

  while (true) {
    const char* hit = (pos < n) ? static_cast<const char*>(std::memchr(fileBuf.data() + pos, '$', n - pos)) : nullptr;
    if (!hit) {
      if (lookForEnd) {
        info.cmdType = 'E';
        info.endPos1 = 0;
        info.endPos2 = 0;
      } else {
        info.cmdType = 'N';
        info.cmdPos1 = info.cmdPos2 = info.endPos1 = info.endPos2 = 0;
        info.fileName.clear();
      }
      return info;
    }
    pos = static_cast<std::size_t>(hit - fileBuf.data());
    if (pos > 0 && !isAsciiSpace(static_cast<unsigned char>(fileBuf[pos - 1]))) {
      ++pos;
      continue;
    }
    std::size_t j = rawTokenLen(fileBuf.substr(pos));
    if (j == 0) {
      ++pos;
      continue;
    }

    if (j >= 2 && fileBuf[pos + 1] == '[') {
      if (!lookForEnd) {
        info.cmdPos1 = static_cast<long>(pos) + 1;
        pos += j;
        pos += whiteSpaceLen(fileBuf.substr(pos));
        j = rawTokenLen(fileBuf.substr(pos));
        info.fileName = std::string(fileBuf.substr(pos, j));
        pos += j;
        pos += whiteSpaceLen(fileBuf.substr(pos));
        j = rawTokenLen(fileBuf.substr(pos));
        if (j == 2 && fileBuf.substr(pos, 2) == "$]") {
          info.cmdPos2 = static_cast<long>(pos + j) + 1;
          info.endPos1 = 0;
          info.endPos2 = 0;
          info.cmdType = 'I';
          return info;
        }
        io_.print("?Missing \"$]\" after \"$[ %s\"\n", info.fileName.c_str());
        pos += j;
        continue;
      }
      pos += j;
      continue;
    } else if (j >= 2 && fileBuf[pos + 1] == '(') {
      if (!lookForEnd) info.cmdPos1 = static_cast<long>(pos) + 1;
      else info.endPos1 = static_cast<long>(pos) + 1;
      pos += j;
      pos += rawWhiteSpaceLen(fileBuf.substr(pos));
      j = rawTokenLen(fileBuf.substr(pos));
      char kind = '?';
      const std::string_view kw = fileBuf.substr(pos, j);
      if (kw == "Begin" && !lookForEnd) kind = 'B';
      else if (kw == "Skip" && !lookForEnd) kind = 'S';
      else if (kw == "End" && lookForEnd) kind = 'E';

      if (kind != '?') {
        pos += j;
        pos += rawWhiteSpaceLen(fileBuf.substr(pos));
        j = rawTokenLen(fileBuf.substr(pos));
        if (j == 2 && fileBuf.substr(pos, 2) == "$[") {
          pos += j;
          pos += rawWhiteSpaceLen(fileBuf.substr(pos));
          j = rawTokenLen(fileBuf.substr(pos));
          const std::string_view fn = fileBuf.substr(pos, j);
          bool fnOk = true;
          if (!lookForEnd) info.fileName = std::string(fn);
          else if (fn != info.fileName) fnOk = false;
          if (fnOk) {
            pos += j;
            pos += rawWhiteSpaceLen(fileBuf.substr(pos));
            j = rawTokenLen(fileBuf.substr(pos));
            if (j == 2 && fileBuf.substr(pos, 2) == "$]") {
              pos += j;
              pos += rawWhiteSpaceLen(fileBuf.substr(pos));
              j = rawTokenLen(fileBuf.substr(pos));
              if (j == 2 && fileBuf.substr(pos, 2) == "$)") {
                pos += j;
                if (!lookForEnd) {
                  info.cmdPos2 = static_cast<long>(pos) + 1 + (kind == 'B' ? 1 : 0);
                  if (kind == 'S') {
                    info.cmdType = 'S';
                    info.endPos1 = 0;
                    info.endPos2 = 0;
                    return info;
                  }
                  lookForEnd = true;
                  continue;
                } else {
                  info.cmdType = 'B';
                  info.endPos2 = static_cast<long>(pos) + 1;
                  return info;
                }
              }
            }
          }
        }
      }
      // Advance past closing $)
      const std::size_t close = fileBuf.find("$)", pos);
      if (close == std::string_view::npos) {
        io_.printRaw("?End of comment not found\n");
        pos = n;
      } else {
        pos = close + 2;
      }
      continue;
    } else {
      pos += j;
    }
  }
}

std::string Parser::readInclude(std::string_view fileBuf, std::size_t fileBufOffset,
                                const std::string& sourceFileName,
                                const std::string& rootDir,
                                long parentLineNum, bool& errorFlag) {
  InclusionInfo inc = getNextInclusion(fileBuf, 0);
  if (inc.cmdType == 'N') {
    return std::string(fileBuf);
  }
  std::string newBuf(fileBuf);
  std::size_t startOffset = 0;

  while (true) {
    if (startOffset != 0) {
      inc = getNextInclusion(newBuf, startOffset);
      if (inc.cmdType == 'N') break;
    }
    if (inc.cmdType == 'E') {
      io_.printRaw("?Error: \"$( Begin $[...\" without matching \"$( End $[...\"\n");
      startOffset = static_cast<std::size_t>(inc.cmdPos2);
      errorFlag = true;
      continue;
    }

    const std::size_t enterIdx = db_.includeCalls.size();
    db_.includeCalls.emplace_back();
    db_.includeCalls.emplace_back();
    db_.includeCalls[enterIdx].pushOrPop = false;
    db_.includeCalls[enterIdx].includedFn = inc.fileName;
    db_.includeCalls[enterIdx + 1].pushOrPop = true;
    db_.includeCalls[enterIdx + 1].includedFn = sourceFileName;

    long alreadyIdx = -1;
    for (std::size_t i = 0; i < enterIdx; ++i) {
      if (!db_.includeCalls[i].pushOrPop && db_.includeCalls[i].includedFn == inc.fileName) {
        alreadyIdx = static_cast<long>(i);
        break;
      }
    }

    std::string inclPrefix;
    std::string inclSuffix;
    std::string inclSource;
    std::size_t newInclSize = 0;

    if (alreadyIdx == -1) {
      if (inc.cmdType == 'B') {
        const std::size_t p1 = static_cast<std::size_t>(inc.cmdPos1 - 1);
        const std::size_t p2 = static_cast<std::size_t>(inc.cmdPos2 - 1);
        const std::size_t e1 = static_cast<std::size_t>(inc.endPos1 - 1);
        const std::size_t e2 = static_cast<std::size_t>(inc.endPos2 - 1);
        inclPrefix = newBuf.substr(p1, p2 - p1);
        inclSuffix = newBuf.substr(e1, e2 - e1);
        std::string tmpSource = newBuf.substr(p2, e1 - p2);

        const long befLine = parentLineNum +
            countLines(std::string_view(newBuf).substr(startOffset, p2 - startOffset));
        db_.includeCalls[enterIdx].currentLine = befLine - 1;
        const long aftLine = befLine +
            countLines(std::string_view(newBuf).substr(p2, e2 - p2)) + 1;
        db_.includeCalls[enterIdx + 1].currentLine = aftLine - 1;
        parentLineNum = aftLine;

        inclSource = readInclude(tmpSource, fileBufOffset + p1 + inclPrefix.size(),
                                 sourceFileName, rootDir, befLine, errorFlag);
        newInclSize = inclPrefix.size() + inclSource.size() + inclSuffix.size();
        startOffset = p1 + newInclSize;
      } else {  // 'I' or 'S'
        const std::string fullIncludeFn = rootDir + inc.fileName;
        auto maybeSrc = io_.readFileToString(fullIncludeFn, inc.cmdType == 'S');
        std::string tmpSource;
        if (!maybeSrc.has_value()) {
          io_.print("?Error: file \"%s\" (included in \"%s\") could not be read\n",
                    fullIncludeFn.c_str(), sourceFileName.c_str());
          errorFlag = true;
        } else {
          tmpSource = std::move(*maybeSrc);
          if (inc.cmdType == 'I') {
            io_.print("Reading included file \"%s\"... %ld bytes\n",
                      fullIncludeFn.c_str(), static_cast<long>(tmpSource.size()));
          }
        }

        inclPrefix = "$( Begin $[ " + inc.fileName + " $] $)\n";
        inclSuffix = "$( End $[ " + inc.fileName + " $] $)";

        const std::size_t p1 = static_cast<std::size_t>(inc.cmdPos1 - 1);
        const std::size_t p2 = static_cast<std::size_t>(inc.cmdPos2 - 1);
        const long befLine = parentLineNum +
            countLines(std::string_view(newBuf).substr(startOffset, p1 - startOffset));
        db_.includeCalls[enterIdx].currentLine = 0;
        const long aftLine = befLine +
            countLines(std::string_view(newBuf).substr(p1, p2 - p1));
        db_.includeCalls[enterIdx + 1].currentLine = aftLine;
        parentLineNum = aftLine;

        inclSource = readInclude(tmpSource, fileBufOffset + p1 + inclPrefix.size(),
                                 inc.fileName, rootDir, 1, errorFlag);
        std::string replacement;
        replacement.reserve(inclPrefix.size() + inclSource.size() + inclSuffix.size());
        replacement += inclPrefix;
        replacement += inclSource;
        replacement += inclSuffix;
        newInclSize = replacement.size();
        newBuf.replace(p1, p2 - p1, replacement);
        startOffset = p1 + newInclSize;
      }
    } else {
      if (inc.cmdType == 'B') {
        const std::size_t p1 = static_cast<std::size_t>(inc.cmdPos1 - 1);
        const std::size_t p2 = static_cast<std::size_t>(inc.cmdPos2 - 1);
        const std::size_t e1 = static_cast<std::size_t>(inc.endPos1 - 1);
        const std::size_t e2 = static_cast<std::size_t>(inc.endPos2 - 1);
        const std::string_view oldSrc = db_.includeCalls[static_cast<std::size_t>(alreadyIdx)].currentIncludeSource;
        const std::string_view curSrc = std::string_view(newBuf).substr(p2, e1 - p2);
        if (curSrc != oldSrc) {
          io_.print("?Warning: \"$( Begin $[...\" source, with %ld characters, mismatches\n",
                    static_cast<long>(curSrc.size()));
          io_.print("  earlier inclusion, with %ld characters.\n",
                    static_cast<long>(oldSrc.size()));
        }
        inclPrefix = "$( Skip $[ " + inc.fileName + " $] $)";
        const long befLine = parentLineNum +
            countLines(std::string_view(newBuf).substr(startOffset, p2 - startOffset));
        db_.includeCalls[enterIdx].currentLine = befLine;
        const long aftLine = befLine +
            countLines(std::string_view(newBuf).substr(p2, e2 - p2));
        db_.includeCalls[enterIdx + 1].currentLine = aftLine;
        parentLineNum = aftLine;
        newInclSize = inclPrefix.size();
        newBuf.replace(p1, e2 - p1, inclPrefix);
        startOffset = p1 + newInclSize;
      } else if (inc.cmdType == 'I') {
        const std::size_t p1 = static_cast<std::size_t>(inc.cmdPos1 - 1);
        const std::size_t p2 = static_cast<std::size_t>(inc.cmdPos2 - 1);
        inclPrefix = "$( Skip $[ " + inc.fileName + " $] $)";
        const long befLine = parentLineNum +
            countLines(std::string_view(newBuf).substr(startOffset, p1 - startOffset));
        db_.includeCalls[enterIdx].currentLine = befLine;
        const long aftLine = befLine +
            countLines(std::string_view(newBuf).substr(p1, p2 - p1));
        db_.includeCalls[enterIdx + 1].currentLine = aftLine;
        parentLineNum = aftLine;
        newInclSize = inclPrefix.size();
        newBuf.replace(p1, p2 - p1, inclPrefix);
        startOffset = p1 + newInclSize;
      } else {  // 'S'
        const std::size_t p1 = static_cast<std::size_t>(inc.cmdPos1 - 1);
        const std::size_t p2 = static_cast<std::size_t>(inc.cmdPos2 - 1);
        const long befLine = parentLineNum +
            countLines(std::string_view(newBuf).substr(startOffset, p1 - startOffset));
        db_.includeCalls[enterIdx].currentLine = befLine;
        const long aftLine = befLine +
            countLines(std::string_view(newBuf).substr(p1, p2 - p1));
        db_.includeCalls[enterIdx + 1].currentLine = aftLine - 1;
        parentLineNum = aftLine;
        newInclSize = p2 - p1;
        startOffset = p2;
      }
    }

    const std::size_t p1 = static_cast<std::size_t>(inc.cmdPos1 - 1);
    db_.includeCalls[enterIdx].currentOffset = static_cast<int64_t>(fileBufOffset + p1 + inclPrefix.size());
    if (db_.includeCalls[enterIdx].currentOffset > 0 && inc.cmdType != 'S') {
      // Match C offset convention (-1 for Begin prefix boundary)
      db_.includeCalls[enterIdx].currentOffset -= 1;
    }
    db_.includeCalls[enterIdx].sourceFn =
        (alreadyIdx >= 0 || inc.cmdType == 'B') ? sourceFileName : inc.fileName;
    db_.includeCalls[enterIdx].currentIncludeLength = static_cast<int64_t>(inclSource.size());

    db_.includeCalls[enterIdx + 1].sourceFn = sourceFileName;
    db_.includeCalls[enterIdx + 1].currentOffset = static_cast<int64_t>(fileBufOffset + p1 + newInclSize);
    db_.includeCalls[enterIdx + 1].currentIncludeLength = 0;
  }

  return newBuf;
}

std::optional<std::string> Parser::readSourceAndIncludes(const std::string& inputFn,
                                                         const std::string& rootDir) {
  const std::string fullInputFn = rootDir + inputFn;
  auto maybeBuf = io_.readFileToString(fullInputFn, true);
  bool errorFlag = false;
  std::string fileBuf;
  if (!maybeBuf.has_value()) {
    io_.print("?Error: file \"%s\" could not be read\n", fullInputFn.c_str());
    errorFlag = true;
  } else {
    fileBuf = std::move(*maybeBuf);
    io_.print("Reading source file \"%s\"... %ld bytes\n",
              fullInputFn.c_str(), static_cast<long>(fileBuf.size()));
  }

  db_.includeCalls.clear();
  IncludeCall c0;
  c0.pushOrPop = false;
  c0.sourceFn = inputFn;
  c0.includedFn = inputFn;
  c0.currentOffset = 0;
  c0.currentLine = 1;
  c0.currentIncludeLength = static_cast<int64_t>(fileBuf.size());
  db_.includeCalls.push_back(std::move(c0));

  IncludeCall c1;
  c1.pushOrPop = true;
  c1.currentLine = -1;
  db_.includeCalls.push_back(std::move(c1));

  std::string expanded = readInclude(fileBuf, 0, inputFn, rootDir, 1, errorFlag);
  db_.includeCalls[1].currentOffset = static_cast<int64_t>(expanded.size());

  if (errorFlag) {
    db_.includeCalls.clear();
    return std::nullopt;
  }
  return expanded;
}

bool Parser::readRawSource() {
  const std::string_view buf = db_.sourceBuf;
  const std::size_t n = buf.size();
  potentialStatements_ = 0;
  bool insideComment = false;
  bool insideInclude = false;

  std::size_t i = 0;
  while (i < n) {
    const unsigned char c = static_cast<unsigned char>(buf[i]);
    if (c != '$') {
      if (!kIsGraph[c] && !isAsciiSpace(c)) {
        rawSourceError(i, 1, "Illegal character (ASCII code " + std::to_string(c) + " decimal).");
      }
      ++i;
      continue;
    }

    if (i > 0 && kIsGraph[static_cast<unsigned char>(buf[i - 1])]) {
      if (!insideComment || (i + 1 < n && buf[i + 1] == ')')) {
        rawSourceError(i, 2, "A keyword must be preceded by white space.");
      }
    }
    ++i;
    if (i < n) {
      const char kw = buf[i];
      if (i + 1 < n && kIsGraph[static_cast<unsigned char>(buf[i + 1])]) {
        if (!insideComment || kw == ')') {
          rawSourceError(i + 1, 1, "A keyword must be followed by white space.");
        }
      }
      if (kw == '(') {
        if (insideComment) {
          rawSourceError(i - 1, 2, "Nested comments are not allowed.");
        }
        insideComment = true;
        continue;
      }
      if (kw == ')') {
        if (!insideComment) {
          rawSourceError(i - 1, 2, "A comment terminator was found outside of a comment.");
        }
        insideComment = false;
        continue;
      }
      if (insideComment) continue;
      if (kw == '[') {
        if (insideInclude) {
          rawSourceError(i - 1, 2, "Nested include statements are not allowed.");
        } else {
          rawSourceError(i - 1, 2, "\"$[\" is unterminated or has ill-formed \"$]\".");
        }
      } else if (kw == ']') {
        if (!insideInclude) {
          rawSourceError(i - 1, 2, "A \"$[\" is required before \"$]\".");
        } else {
          io_.bug(1759);
        }
      } else if (kw == '{' || kw == '}' || kw == '.') {
        ++potentialStatements_;
      }
    }
  }

  if (insideComment) {
    rawSourceError(n > 0 ? n - 1 : 0, 2,
                   "The last comment in the file is incomplete.  \"$)\" was expected.");
  } else if (insideInclude) {
    rawSourceError(n > 0 ? n - 1 : 0, 2,
                   "The last include statement in the file is incomplete.  \"$]\" was expected.");
  }

  io_.print("%ld bytes were read into the source buffer.\n", static_cast<long>(n));
  return true;
}

void Parser::parseKeywords() {
  potentialStatements_ += 3;
  db_.statements.clear();
  db_.statements.reserve(potentialStatements_);
  db_.stmtMeta.clear();
  db_.stmtMeta.reserve(potentialStatements_);

  db_.statements.emplace_back();  // index 0
  db_.stmtMeta.emplace_back();
  db_.stmtMeta[0].labelName = "(N/A)";
  db_.numStatements = 0;

  const std::string_view buf = db_.sourceBuf;
  const std::size_t n = buf.size();
  int mode = 0;  // 0=label, 1=math, 2=proof
  bool insideComment = false;
  char type = 0;
  std::size_t startSection = 0;
  long dollarACount = 0;
  long dollarPCount = 0;

  std::size_t i = 0;
  while (i < n) {
    const char* hit = static_cast<const char*>(std::memchr(buf.data() + i, '$', n - i));
    if (!hit) break;
    i = static_cast<std::size_t>(hit - buf.data());
    ++i;
    if (i >= n) break;
    const char kw = buf[i];
    if (kw == '(') {
      insideComment = true;
      continue;
    }
    if (kw == ')') {
      insideComment = false;
      continue;
    }
    if (insideComment) continue;

    switch (kw) {
      case 'c': case 'v': case 'e': case 'f': case 'd':
      case 'a': case 'p': case '{': case '}':
        if (mode != 0) {
          sourceError(i - 1, 2, db_.numStatements,
                      (mode == 2 || type != kStmtP) ? "Expected \"$.\" here." : "Expected \"$=\" here.");
          continue;
        }
        type = kw;
        if (type == kStmtA) ++dollarACount;
        if (type == kStmtP) ++dollarPCount;

        ++db_.numStatements;
        db_.statements.emplace_back();
        db_.stmtMeta.emplace_back();
        db_.statements.back().type = type;
        db_.stmtMeta.back().labelSection.offset = startSection;
        db_.stmtMeta.back().labelSection.length = (i - 1) - startSection;
        db_.stmtMeta.back().statementOffset = i - 1;
        startSection = i + 1;
        if (type != kStmtLb && type != kStmtRb) mode = 1;
        break;
      default:
        if (mode == 0) {
          sourceError(i - 1, 2, db_.numStatements,
                      "Expected \"$c\", \"$v\", \"$e\", \"$f\", \"$d\", \"$a\", \"$p\", \"${\", or \"$}\" here.");
          continue;
        }
        if (mode == 1) {
          if (type == kStmtP && kw != '=') {
            sourceError(i - 1, 2, db_.numStatements, "Expected \"$=\" here.");
            if (kw == '.') {
              mode = 2;
            } else {
              continue;
            }
          }
          if (type != kStmtP && kw != '.') {
            sourceError(i - 1, 2, db_.numStatements, "Expected \"$.\" here.");
            continue;
          }
          StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(db_.numStatements)];
          meta.mathSection.offset = startSection;
          meta.mathSection.length = (i - 1) >= startSection ? (i - 1) - startSection : 0;
          startSection = i + 1;
          mode = (type == kStmtP && mode != 2) ? 2 : 0;
          continue;
        }
        if (mode == 2) {
          if (kw != '.') {
            sourceError(i - 1, 2, db_.numStatements, "Expected \"$.\" here.");
            continue;
          }
          StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(db_.numStatements)];
          meta.proofSection.offset = startSection;
          meta.proofSection.length = (i - 1) >= startSection ? (i - 1) - startSection : 0;
          startSection = i + 1;
          mode = 0;
          continue;
        }
    }
  }

  if (mode != 0) {
    sourceError(n > 0 ? n - 1 : 0, 2, db_.numStatements,
                "Expected \"$.\" here (last line of file).");
    if (db_.numStatements > 0) {
      startSection = db_.stmtMeta[static_cast<std::size_t>(db_.numStatements)].labelSection.offset;
      db_.statements.pop_back();
      db_.stmtMeta.pop_back();
      --db_.numStatements;
    }
  }

  io_.print("The source has %ld statements; %ld are $a and %ld are $p.\n",
            static_cast<long>(db_.numStatements), dollarACount, dollarPCount);

  // Dummy EOF statement at [numStatements + 1]
  db_.statements.emplace_back();
  db_.stmtMeta.emplace_back();
  db_.statements.back().type = kStmtIllegal;
  db_.stmtMeta.back().labelSection.offset = startSection;
  db_.stmtMeta.back().labelSection.length = n >= startSection ? n - startSection : 0;
  db_.stmtMeta.back().statementOffset = n > 0 ? n - 1 : 0;

  // Assign pink numbers and headerStartStmt
  int32_t pink = 0;
  StmtId lastAP = 0;
  for (StmtId i = 1; i <= db_.numStatements; ++i) {
    const char t = db_.statements[static_cast<std::size_t>(i)].type;
    if (t == kStmtA || t == kStmtP) {
      db_.stmtMeta[static_cast<std::size_t>(i)].headerStartStmt = lastAP + 1;
      lastAP = i;
      ++pink;
      db_.stmtMeta[static_cast<std::size_t>(i)].pinkNumber = pink;
    }
  }
  if (db_.numStatements >= 1) {
    db_.stmtMeta[static_cast<std::size_t>(db_.numStatements)].pinkNumber = pink;
  }
}

void Parser::parseLabels() {
  db_.allLabelMap.clear();
  db_.dupAssertionLabelMap.clear();
  db_.hasDuplicateLabels = false;
  const std::size_t estAll = static_cast<std::size_t>(db_.numStatements) / 2 + 16;
  db_.allLabelMap.reserve(estAll);

  const std::string_view buf = db_.sourceBuf;
  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    const char type = db_.statements[static_cast<std::size_t>(stmt)].type;
    StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(stmt)];
    const std::string_view sec = meta.labelSection.view(buf);
    std::size_t pos = whiteSpaceLen(sec);
    const std::size_t tlen = tokenLen(sec.substr(pos));

    if (tlen > 0) {
      for (std::size_t k = 0; k < tlen; ++k) {
        if (kIllegalLabel[static_cast<unsigned char>(sec[pos + k])]) {
          sourceError(meta.labelSection.offset + pos + k, 1, stmt,
                      "Only letters, digits, \"_\", \"-\", and \".\" are allowed in labels.");
          break;
        }
      }
      if (type == kStmtD || type == kStmtRb || type == kStmtLb ||
          type == kStmtV || type == kStmtC) {
        sourceError(meta.labelSection.offset + pos, static_cast<long>(tlen), stmt,
                    "A label isn't allowed for this statement type.");
      }
      meta.labelName = std::string(sec.substr(pos, tlen));

      auto [it, inserted] = db_.allLabelMap.emplace(meta.labelName, stmt);
      if (!inserted) {
        if (!db_.hasDuplicateLabels) {
          db_.hasDuplicateLabels = true;
          // Preserve first assertion mapping if colliding label was a non-assertion.
        }
        sourceError(meta.labelSection.offset + pos, static_cast<long>(tlen), stmt,
                    "This label is declared more than once.  All labels must be unique.");
        if (type == kStmtA || type == kStmtP) {
          const char prevType = db_.statements[static_cast<std::size_t>(it->second)].type;
          if (prevType != kStmtA && prevType != kStmtP) {
            db_.dupAssertionLabelMap.emplace(meta.labelName, stmt);
          }
        }
      }

      pos += tlen;
      pos += whiteSpaceLen(sec.substr(pos));
      const std::size_t extra = tokenLen(sec.substr(pos));
      if (extra > 0) {
        sourceError(meta.labelSection.offset + pos, static_cast<long>(extra), stmt,
                    "A statement may have only one label.");
      }
    } else {
      if (type == kStmtE || type == kStmtF || type == kStmtA || type == kStmtP) {
        sourceError(meta.labelSection.offset + pos, 2, stmt,
                    "A label is required for this statement type.");
      }
    }
  }

  // Ensure no trailing tokens after the last statement
  const StatementMeta& lastMeta = db_.stmtMeta[static_cast<std::size_t>(db_.numStatements + 1)];
  const std::string_view tail = lastMeta.labelSection.view(buf);
  const std::size_t ws = whiteSpaceLen(tail);
  const std::size_t extra = tokenLen(tail.substr(ws));
  if (extra > 0) {
    sourceError(lastMeta.labelSection.offset + ws, static_cast<long>(extra), 0,
                "There should be no tokens after the last statement.");
  }
}

void Parser::parseMathDecl() {
  db_.mathTokens.clear();
  db_.mathTokenFirst.clear();
  db_.mathTokenMulti.clear();
  db_.numMathTokens = 0;

  std::size_t potentialSymbols = 0;
  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (t == kStmtC || t == kStmtV) {
      potentialSymbols += db_.stmtMeta[static_cast<std::size_t>(stmt)].mathSection.length;
    }
  }
  db_.mathTokens.reserve(potentialSymbols / 2 + 128);
  db_.mathTokenFirst.reserve(potentialSymbols / 2 + 64);

  std::vector<TokenId> tmpMath;
  const std::string_view buf = db_.sourceBuf;
  db_.maxSymbolLen = 0;

  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (t != kStmtC && t != kStmtV) continue;

    const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(stmt)];
    const std::string_view sec = meta.mathSection.view(buf);
    std::size_t pos = 0;
    tmpMath.clear();

    while (true) {
      pos += whiteSpaceLen(sec.substr(pos));
      const std::size_t tlen = tokenLenInSection(sec, pos);
      if (tlen == 0) break;

      const TokenId tid = db_.numMathTokens++;
      MathToken tok;
      tok.tokenName = std::string(sec.substr(pos, tlen));
      tok.tokenType = (t == kStmtC) ? kTokCon : kTokVar;
      tok.active = false;
      tok.scope = 0;
      tok.tmp = 0;
      tok.statement = stmt;
      tok.endStatement = db_.numStatements;
      if (tlen > db_.maxSymbolLen) db_.maxSymbolLen = tlen;

      auto [it, inserted] = db_.mathTokenFirst.emplace(tok.tokenName, tid);
      if (!inserted) {
        auto& vec = db_.mathTokenMulti[it->second];
        if (vec.empty()) vec.push_back(it->second);
        vec.push_back(tid);
      }

      db_.mathTokens.push_back(std::move(tok));
      tmpMath.push_back(tid);
      pos += tlen;
    }

    db_.setMathString(stmt, tmpMath);
    if (tmpMath.empty()) {
      sourceError(meta.mathSection.offset + pos, 2, stmt,
                  "At least one math symbol should be declared.");
    }
  }

  // Reserve "$|$" boundary token at index numMathTokens
  MathToken sep;
  sep.tokenName = "$|$";
  sep.tokenType = kTokCon;
  sep.endStatement = db_.numStatements;
  db_.mathTokens.push_back(std::move(sep));

  // Build symbol length existence bitmap and dense tokenIsVar table.
  db_.symbolLenExists.assign(db_.maxSymbolLen + 1, 0);
  db_.tokenIsVar.assign(static_cast<std::size_t>(db_.numMathTokens) + 1, 0);
  for (TokenId i = 0; i < db_.numMathTokens; ++i) {
    const MathToken& mt = db_.mathTokens[static_cast<std::size_t>(i)];
    db_.symbolLenExists[mt.tokenName.size()] = 1;
    db_.tokenIsVar[static_cast<std::size_t>(i)] = (mt.tokenType == kTokVar) ? 1 : 0;
  }

  // Check for labels colliding with math tokens
  for (TokenId i = 0; i < db_.numMathTokens; ++i) {
    const MathToken& tok = db_.mathTokens[static_cast<std::size_t>(i)];
    const StmtId coll = db_.lookupAnyLabel(tok.tokenName);
    if (coll > 0) {
      const StatementMeta& cm = db_.stmtMeta[static_cast<std::size_t>(coll)];
      const std::string_view lsec = cm.labelSection.view(buf);
      const std::size_t ws = whiteSpaceLen(lsec);
      const std::size_t tl = tokenLen(lsec.substr(ws));
      assignStmtFileAndLineNum(coll);
      assignStmtFileAndLineNum(tok.statement);
      const StatementMeta& tm = db_.stmtMeta[static_cast<std::size_t>(tok.statement)];
      sourceError(cm.labelSection.offset + ws, static_cast<long>(tl), coll,
                  "This label has the same name as the math token declared on line " +
                      std::to_string(tm.lineNum) + " of file \"" + tm.fileName + "\".");
    }
  }
}

void Parser::parseStatements(bool& minSubstLenZero) {
  db_.dummyVarBase = db_.numMathTokens;
  db_.currentScope = 0;
  StmtId beginScopeStmt = 0;
  int undeclErrorCount = 0;

  struct ActiveSym { TokenId tokenNum; int32_t scope; uint8_t tmpFlag; };
  struct ActiveHyp { StmtId stmtNum; std::vector<TokenId> vars; int32_t scope; };
  struct ActiveDisj { TokenId a; TokenId b; StmtId stmtNum; int32_t scope; };

  std::vector<ActiveSym> activeConsts;
  std::vector<ActiveSym> activeVars;
  std::vector<ActiveHyp> activeEHyps;
  std::vector<ActiveHyp> activeFHyps;
  std::vector<ActiveDisj> activeDisj;

  // Map from variable TokenId -> activeVars index (resized as undeclared tokens appear).
  std::vector<int32_t> varStackIdx(static_cast<std::size_t>(db_.numMathTokens) + 128, -1);
  // Fast O(1) active $f lookup per variable (valid whenever malformedActiveFCount == 0).
  struct ActiveFEntry { TokenId varTok; StmtId prevStmt; int32_t scope; };
  std::vector<StmtId> activeFForVar(static_cast<std::size_t>(db_.numMathTokens) + 128, 0);
  std::vector<ActiveFEntry> activeFEntries;
  int malformedActiveFCount = 0;

  // 1-char ASCII math token direct lookup table (skips hash lookup for '(', ')', 'A', 'x', etc.).
  std::array<TokenId, 128> singleCharTok;
  singleCharTok.fill(-1);
  const bool noMultiToks = db_.mathTokenMulti.empty();
  if (noMultiToks) {
    for (TokenId tid = 0; tid < db_.numMathTokens; ++tid) {
      const std::string& nm = db_.mathTokens[static_cast<std::size_t>(tid)].tokenName;
      if (nm.size() == 1 && static_cast<unsigned char>(nm[0]) < 128) {
        singleCharTok[static_cast<unsigned char>(nm[0])] = tid;
      }
    }
  }

  db_.allFStmts.clear();
  db_.allVDecls.clear();

  std::vector<TokenId> wrkMath;
  std::vector<TokenId> reqVars;
  std::vector<StmtId> reqHyps;
  std::vector<StmtId> reqFHyps;
  std::vector<StmtId> optHyps;
  std::vector<TokenId> reqDisjA, reqDisjB, optDisjA, optDisjB;
  std::vector<StmtId> reqDisjStmt, optDisjStmt;

  // Pre-reserve contiguous pools conservatively to avoid excess RSS and repeated reallocs.
  if (db_.numStatements > 0) {
    const std::size_t estStmts = static_cast<std::size_t>(db_.numStatements);
    db_.mathPool.reserve(estStmts * 4);
    db_.reqHypPool.reserve(estStmts);
    db_.reqVarPool.reserve(estStmts);
  }

  // Fast pair set for active $d deduplication (for huge scopes).
  const std::string_view buf = db_.sourceBuf;

  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    Statement& st = db_.statements[static_cast<std::size_t>(stmt)];
    StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(stmt)];
    st.beginScopeStmt = beginScopeStmt;
    st.endScopeStmt = 0;
    st.scope = db_.currentScope;
    const char type = st.type;

    switch (type) {
      case kStmtLb:
        ++db_.currentScope;
        if (db_.currentScope > 32000) {
          FatalError::exitAt(MM_FATAL_FILE, __LINE__,
                             "Out of memory: #16 (more than 32000 \"${\"s)\n");
        }
        beginScopeStmt = stmt;
        break;

      case kStmtRb:
        while (!activeConsts.empty() && activeConsts.back().scope >= db_.currentScope) {
          const TokenId tid = activeConsts.back().tokenNum;
          db_.mathTokens[static_cast<std::size_t>(tid)].active = false;
          db_.mathTokens[static_cast<std::size_t>(tid)].endStatement = stmt;
          activeConsts.pop_back();
        }
        while (!activeVars.empty() && activeVars.back().scope >= db_.currentScope) {
          const TokenId tid = activeVars.back().tokenNum;
          db_.mathTokens[static_cast<std::size_t>(tid)].active = false;
          db_.mathTokens[static_cast<std::size_t>(tid)].endStatement = stmt;
          if (static_cast<std::size_t>(tid) < varStackIdx.size()) varStackIdx[static_cast<std::size_t>(tid)] = -1;
          activeVars.pop_back();
        }
        while (!activeEHyps.empty() && activeEHyps.back().scope >= db_.currentScope) {
          activeEHyps.pop_back();
        }
        while (!activeFHyps.empty() && activeFHyps.back().scope >= db_.currentScope) {
          activeFHyps.pop_back();
        }
        while (!activeFEntries.empty() && activeFEntries.back().scope >= db_.currentScope) {
          const auto& fe = activeFEntries.back();
          if (fe.varTok < 0) {
            --malformedActiveFCount;
          } else if (static_cast<std::size_t>(fe.varTok) < activeFForVar.size()) {
            activeFForVar[static_cast<std::size_t>(fe.varTok)] = fe.prevStmt;
          }
          activeFEntries.pop_back();
        }
        while (!activeDisj.empty() && activeDisj.back().scope >= db_.currentScope) {
          activeDisj.pop_back();
        }
        --db_.currentScope;
        if (db_.currentScope < 0) {
          sourceError(meta.labelSection.offset + meta.labelSection.length, 2, stmt,
                      "Too many \"$}\"s at this point.");
        }
        if (beginScopeStmt > 0) {
          db_.statements[static_cast<std::size_t>(beginScopeStmt)].endScopeStmt = stmt;
          beginScopeStmt = db_.statements[static_cast<std::size_t>(beginScopeStmt)].beginScopeStmt;
        }
        break;

      case kStmtC:
      case kStmtV: {
        if (type == kStmtC && db_.currentScope > 0) {
          sourceError(meta.labelSection.offset + meta.labelSection.length, 2, stmt,
                      "A \"$c\" constant declaration may occur in the outermost scope only.");
        }
        const auto mspan = db_.mathSpan(stmt);
        for (std::size_t i = 0; i < mspan.size(); ++i) {
          const TokenId tid = mspan[i];
          MathToken& tok = db_.mathTokens[static_cast<std::size_t>(tid)];
          auto firstIt = db_.mathTokenFirst.find(tok.tokenName);
          if (firstIt != db_.mathTokenFirst.end()) {
            auto multiIt = db_.mathTokenMulti.find(firstIt->second);
            if (multiIt != db_.mathTokenMulti.end()) {
              bool hasCon = false, hasVar = false;
              for (TokenId other : multiIt->second) {
                const MathToken& ot = db_.mathTokens[static_cast<std::size_t>(other)];
                if (ot.active && ot.scope <= db_.currentScope) {
                  mathTokenError(i, mspan, stmt,
                                 "This symbol has already been declared in this scope.");
                }
                if (ot.tokenType == kTokCon) hasCon = true;
                if (ot.tokenType == kTokVar) hasVar = true;
              }
              if ((hasCon && tok.tokenType == kTokVar) || (hasVar && tok.tokenType == kTokCon)) {
                mathTokenError(i, mspan, stmt,
                               "A symbol may not be both a constant and a variable.");
              }
            }
          }
          tok.active = true;
          tok.scope = db_.currentScope;
          if (type == kStmtV) {
            if (static_cast<std::size_t>(tid) >= varStackIdx.size()) {
              varStackIdx.resize(static_cast<std::size_t>(tid) + 64, -1);
            }
            varStackIdx[static_cast<std::size_t>(tid)] = static_cast<int32_t>(activeVars.size());
            tok.tmp = static_cast<int32_t>(activeVars.size());
            activeVars.push_back({tid, db_.currentScope, 0});
            db_.allVDecls.push_back({tid, stmt, beginScopeStmt});
          } else {
            activeConsts.push_back({tid, db_.currentScope, 0});
          }
        }
        break;
      }

      case kStmtD:
      case kStmtF:
      case kStmtE:
      case kStmtA:
      case kStmtP: {
        wrkMath.clear();
        const std::string_view sec = meta.mathSection.view(buf);
        std::size_t pos = 0;

        while (true) {
          pos += whiteSpaceLen(sec.substr(pos));
          const std::size_t origLen = tokenLenInSection(sec, pos);
          if (origLen == 0) break;

          const std::string_view tokStr = sec.substr(pos, origLen);
          TokenId tid = -1;
          bool found = false;

          if (origLen <= db_.maxSymbolLen && db_.symbolLenExists[origLen]) {
            TokenId fastTid = -1;
            if (noMultiToks && origLen == 1 && static_cast<unsigned char>(tokStr[0]) < 128) {
              fastTid = singleCharTok[static_cast<unsigned char>(tokStr[0])];
            }
            if (fastTid >= 0) {
              found = true;
              tid = fastTid;
              if (!db_.mathTokens[static_cast<std::size_t>(tid)].active) {
                sourceError(meta.mathSection.offset + pos, static_cast<long>(origLen), stmt,
                            "This math symbol is not active (i.e. was not declared in this scope).");
                if (activeVars.empty()) activeVars.push_back({tid, db_.currentScope, 0});
                db_.mathTokens[static_cast<std::size_t>(tid)].tmp = 0;
                if (static_cast<std::size_t>(tid) >= varStackIdx.size()) {
                  varStackIdx.resize(static_cast<std::size_t>(tid) + 64, -1);
                }
                if (varStackIdx[static_cast<std::size_t>(tid)] < 0) {
                  varStackIdx[static_cast<std::size_t>(tid)] = 0;
                }
              }
            } else if (!noMultiToks || origLen != 1 || static_cast<unsigned char>(tokStr[0]) >= 128) {
              auto it = db_.mathTokenFirst.find(tokStr);
              if (it != db_.mathTokenFirst.end()) {
                found = true;
                auto multiIt = noMultiToks ? db_.mathTokenMulti.end()
                                           : db_.mathTokenMulti.find(it->second);
                if (multiIt == db_.mathTokenMulti.end()) {
                  tid = it->second;
                  if (!db_.mathTokens[static_cast<std::size_t>(tid)].active) {
                    sourceError(meta.mathSection.offset + pos, static_cast<long>(origLen), stmt,
                                "This math symbol is not active (i.e. was not declared in this scope).");
                    if (activeVars.empty()) activeVars.push_back({tid, db_.currentScope, 0});
                    db_.mathTokens[static_cast<std::size_t>(tid)].tmp = 0;
                    if (static_cast<std::size_t>(tid) >= varStackIdx.size()) {
                      varStackIdx.resize(static_cast<std::size_t>(tid) + 64, -1);
                    }
                    if (varStackIdx[static_cast<std::size_t>(tid)] < 0) {
                      varStackIdx[static_cast<std::size_t>(tid)] = 0;
                    }
                  }
                } else {
                  int32_t maxScope = -1;
                  for (TokenId cand : multiIt->second) {
                    const MathToken& ct = db_.mathTokens[static_cast<std::size_t>(cand)];
                    if (ct.active && ct.scope > maxScope) {
                      tid = cand;
                      maxScope = ct.scope;
                      if (maxScope == db_.currentScope) break;
                    }
                  }
                  if (maxScope == -1) {
                    tid = it->second;
                    sourceError(meta.mathSection.offset + pos, static_cast<long>(origLen), stmt,
                                "This math symbol is not active (i.e. was not declared in this scope).");
                    if (activeVars.empty()) activeVars.push_back({tid, db_.currentScope, 0});
                    db_.mathTokens[static_cast<std::size_t>(tid)].tmp = 0;
                  }
                }
              }
            }
          }

          if (!found) {
            sourceError(meta.mathSection.offset + pos, static_cast<long>(origLen), stmt,
                        "This math symbol was not declared (with a \"$c\" or \"$v\" statement).");
            ++undeclErrorCount;
            tid = db_.numMathTokens + undeclErrorCount;
            db_.dummyVarBase = tid;
            if (static_cast<std::size_t>(tid) >= db_.mathTokens.size()) {
              db_.mathTokens.resize(static_cast<std::size_t>(tid) + 2);
            }
            MathToken& placeholder = db_.mathTokens[static_cast<std::size_t>(tid)];
            placeholder.tokenName = std::string(tokStr);
            placeholder.tokenType = kTokVar;
            placeholder.active = false;
            placeholder.scope = 0;
            placeholder.tmp = 0;
            placeholder.statement = 0;
            placeholder.endStatement = db_.numStatements;
            if (activeVars.empty()) activeVars.push_back({tid, db_.currentScope, 0});
            if (static_cast<std::size_t>(tid) >= varStackIdx.size()) {
              varStackIdx.resize(static_cast<std::size_t>(tid) + 64, 0);
            }
          }

          if (db_.mathTokens[static_cast<std::size_t>(tid)].tokenType == kTokVar &&
              !db_.mathTokens[static_cast<std::size_t>(tid)].active) {
            st.hasVarWithoutHyp = true;
          }

          if (type == kStmtD) {
            if (db_.mathTokens[static_cast<std::size_t>(tid)].tokenType == kTokCon) {
              sourceError(meta.mathSection.offset + pos, static_cast<long>(origLen), stmt,
                          "Constant symbols are not allowed in a \"$d\" statement.");
            }
          } else {
            if (wrkMath.empty()) {
              if (db_.mathTokens[static_cast<std::size_t>(tid)].tokenType != kTokCon) {
                std::string msg = "The first symbol must be a constant in a \"$";
                msg.push_back(type);
                msg += "\" statement.";
                sourceError(meta.mathSection.offset + pos, static_cast<long>(origLen), stmt, msg);
              }
            } else if (type == kStmtF) {
              if (wrkMath.size() == 1 &&
                  db_.mathTokens[static_cast<std::size_t>(tid)].tokenType == kTokCon) {
                sourceError(meta.mathSection.offset + pos, static_cast<long>(origLen), stmt,
                            "The second symbol must be a variable in a \"$f\" statement.");
              } else if (wrkMath.size() == 2) {
                sourceError(meta.mathSection.offset + pos, static_cast<long>(origLen), stmt,
                            "There cannot be more than two symbols in a \"$f\" statement.");
              }
            }
          }

          wrkMath.push_back(tid);
          pos += origLen;
        }

        if (type == kStmtD) {
          if (wrkMath.size() < 2) {
            sourceError(meta.mathSection.offset + pos, 2, stmt,
                        "A \"$d\" statement requires at least two variable symbols.");
          }
        } else {
          if (wrkMath.empty()) {
            sourceError(meta.mathSection.offset + pos, 2, stmt,
                        "This statement type requires at least one math symbol.");
            wrkMath.push_back(db_.numMathTokens);  // "$|$" placeholder
          } else if (type == kStmtF && wrkMath.size() < 2) {
            sourceError(meta.mathSection.offset + pos, 2, stmt,
                        "A \"$f\" statement requires two math symbols.");
          }
        }

        db_.setMathString(stmt, wrkMath);
        break;
      }

      default:
        io_.bug(1707);
    }

    // Build hypothesis, variable, and disjoint stacks
    if (type == kStmtD) {
      const auto mspan = db_.mathSpan(stmt);
      for (std::size_t i = 0; i + 1 < mspan.size(); ++i) {
        const TokenId p = mspan[i];
        for (std::size_t j = i + 1; j < mspan.size(); ++j) {
          TokenId m = p;
          TokenId n = mspan[j];
          if (m == n) {
            mathTokenError(j, mspan, stmt, "All variables in a \"$d\" statement must be unique.");
            break;
          }
          if (m > n) std::swap(m, n);
          bool dup = false;
          for (const auto& d : activeDisj) {
            if (d.a == m && d.b == n) {
              dup = true;
              break;
            }
          }
          if (!dup) activeDisj.push_back({m, n, stmt, db_.currentScope});
        }
      }
    } else if (type == kStmtF || type == kStmtE) {
      const auto mspan = db_.mathSpan(stmt);
      ActiveHyp h;
      h.stmtNum = stmt;
      h.scope = db_.currentScope;
      for (TokenId tid : mspan) {
        if (db_.mathTokens[static_cast<std::size_t>(tid)].tokenType == kTokVar) {
          const int32_t sidx = db_.mathTokens[static_cast<std::size_t>(tid)].tmp;
          if (!activeVars[static_cast<std::size_t>(sidx)].tmpFlag) {
            h.vars.push_back(tid);
            activeVars[static_cast<std::size_t>(sidx)].tmpFlag = 1;
          }
        }
      }
      for (TokenId tid : h.vars) {
        activeVars[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(tid)].tmp)].tmpFlag = 0;
      }
      if (type == kStmtE) {
        activeEHyps.push_back(std::move(h));
      } else {
        db_.allFStmts.push_back(stmt);
        const bool isSimpleF =
            (mspan.size() == 2 &&
             db_.mathTokens[static_cast<std::size_t>(mspan[0])].tokenType == kTokCon &&
             db_.mathTokens[static_cast<std::size_t>(mspan[1])].tokenType == kTokVar);
        if (isSimpleF) {
          const TokenId v = mspan[1];
          if (static_cast<std::size_t>(v) >= activeFForVar.size()) {
            activeFForVar.resize(static_cast<std::size_t>(v) + 64, 0);
          }
          if (activeFForVar[static_cast<std::size_t>(v)] == 0) {
            activeFEntries.push_back({v, 0, db_.currentScope});
            activeFForVar[static_cast<std::size_t>(v)] = stmt;
          } else {
            ++malformedActiveFCount;
            activeFEntries.push_back({-1, 0, db_.currentScope});
          }
        } else {
          ++malformedActiveFCount;
          activeFEntries.push_back({-1, 0, db_.currentScope});
        }
        activeFHyps.push_back(std::move(h));
      }
    } else if (type == kStmtA || type == kStmtP) {
      reqVars.clear();
      reqHyps.clear();
      optHyps.clear();

      const auto mspan = db_.mathSpan(stmt);
      for (TokenId tid : mspan) {
        if (db_.mathTokens[static_cast<std::size_t>(tid)].tokenType == kTokVar) {
          const int32_t sidx = db_.mathTokens[static_cast<std::size_t>(tid)].tmp;
          if (!activeVars[static_cast<std::size_t>(sidx)].tmpFlag) {
            reqVars.push_back(tid);
            activeVars[static_cast<std::size_t>(sidx)].tmpFlag = 2;
          }
        }
      }

      for (const auto& eh : activeEHyps) {
        reqHyps.push_back(eh.stmtNum);
        for (TokenId tid : eh.vars) {
          const int32_t sidx = db_.mathTokens[static_cast<std::size_t>(tid)].tmp;
          if (!activeVars[static_cast<std::size_t>(sidx)].tmpFlag) {
            reqVars.push_back(tid);
          }
          activeVars[static_cast<std::size_t>(sidx)].tmpFlag = 1;
        }
      }
      db_.setReqVarList(stmt, reqVars);

      const std::size_t eCount = reqHyps.size();
      const bool fastSimpleF = (malformedActiveFCount == 0 && undeclErrorCount == 0);
      if (fastSimpleF) {
        reqFHyps.clear();
        for (TokenId v : reqVars) {
          const StmtId fhStmt = (static_cast<std::size_t>(v) < activeFForVar.size())
                                    ? activeFForVar[static_cast<std::size_t>(v)]
                                    : 0;
          if (fhStmt != 0) {
            reqFHyps.push_back(fhStmt);
            activeVars[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(v)].tmp)].tmpFlag = 1;
          }
        }
        std::sort(reqFHyps.begin(), reqFHyps.end());
        reqHyps.insert(reqHyps.end(), reqFHyps.begin(), reqFHyps.end());
      } else {
        for (const auto& fh : activeFHyps) {
          if (fh.vars.empty()) {
            reqHyps.push_back(fh.stmtNum);
            continue;
          }
          const TokenId firstV = fh.vars[0];
          uint8_t reqFlag = activeVars[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(firstV)].tmp)].tmpFlag;
          if (reqFlag) {
            reqHyps.push_back(fh.stmtNum);
            reqFlag = 1;
            activeVars[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(firstV)].tmp)].tmpFlag = 1;
          } else {
            optHyps.push_back(fh.stmtNum);
          }
          for (std::size_t j = 1; j < fh.vars.size(); ++j) {
            const TokenId v = fh.vars[j];
            const int32_t sidx = db_.mathTokens[static_cast<std::size_t>(v)].tmp;
            if (activeVars[static_cast<std::size_t>(sidx)].tmpFlag == 2) {
              activeVars[static_cast<std::size_t>(sidx)].tmpFlag = 1;
            }
            if (reqFlag != activeVars[static_cast<std::size_t>(sidx)].tmpFlag) {
              const auto fspan = db_.mathSpan(fh.stmtNum);
              const long mpos = elementIn<TokenId>(1, fspan, v);
              mathTokenError(static_cast<std::size_t>(mpos > 0 ? mpos - 1 : 0), fspan, fh.stmtNum,
                             reqFlag
                                 ? "This variable does not occur in statement " + std::to_string(stmt) +
                                       " (label \"" + meta.labelName + "\") or statement " + std::to_string(stmt) +
                                       "'s \"$e\" hypotheses, whereas variable \"" +
                                       db_.mathTokens[static_cast<std::size_t>(firstV)].tokenName +
                                       "\" DOES occur.  A \"$f\" hypothesis may not contain such a mixture of variables."
                                 : "This variable occurs in statement " + std::to_string(stmt) +
                                       " (label \"" + meta.labelName + "\") or statement " + std::to_string(stmt) +
                                       "'s \"$e\" hypotheses, whereas variable \"" +
                                       db_.mathTokens[static_cast<std::size_t>(firstV)].tokenName +
                                       "\" does NOT occur.  A \"$f\" hypothesis may not contain such a mixture of variables.");
              break;
            }
          }
        }
      }

      // Verify all vars in assertion appeared in some hypothesis
      if (!fastSimpleF || reqFHyps.size() != reqVars.size()) {
        for (std::size_t j = 0; j < mspan.size(); ++j) {
          const TokenId tid = mspan[j];
          if (db_.mathTokens[static_cast<std::size_t>(tid)].tokenType == kTokVar) {
            const int32_t sidx = db_.mathTokens[static_cast<std::size_t>(tid)].tmp;
            if (activeVars[static_cast<std::size_t>(sidx)].tmpFlag == 2) {
              mathTokenError(j, mspan, stmt,
                             "This variable does not occur in any active \"$e\" or \"$f\" hypothesis.  "
                             "All variables in \"$a\" and \"$p\" statements must appear in at least one such hypothesis.");
              activeVars[static_cast<std::size_t>(sidx)].tmpFlag = 1;
              st.hasVarWithoutHyp = true;
            }
          }
        }
      }

      // Merge-sort $e and $f required hypotheses by statement number using reusable scratch.
      if (eCount > 0 && eCount < reqHyps.size()) {
        mergeScratch_.resize(reqHyps.size());
        std::merge(reqHyps.begin(),
                   reqHyps.begin() + static_cast<std::ptrdiff_t>(eCount),
                   reqHyps.begin() + static_cast<std::ptrdiff_t>(eCount),
                   reqHyps.end(),
                   mergeScratch_.begin());
        reqHyps.swap(mergeScratch_);
      }
      db_.setReqHypList(stmt, reqHyps);
      st.numReqFHyps = static_cast<uint32_t>(reqHyps.size() - eCount);

      // Partition $d pairs into required and optional
      reqDisjA.clear(); reqDisjB.clear(); reqDisjStmt.clear();
      optDisjA.clear(); optDisjB.clear(); optDisjStmt.clear();
      for (const auto& d : activeDisj) {
        const bool reqA = activeVars[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(d.a)].tmp)].tmpFlag != 0;
        const bool reqB = activeVars[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(d.b)].tmp)].tmpFlag != 0;
        if (reqA && reqB) {
          reqDisjA.push_back(d.a);
          reqDisjB.push_back(d.b);
          reqDisjStmt.push_back(d.stmtNum);
        } else if (type == kStmtP) {
          optDisjA.push_back(d.a);
          optDisjB.push_back(d.b);
          optDisjStmt.push_back(d.stmtNum);
        }
      }
      db_.setReqDisjVars(stmt, reqDisjA, reqDisjB, reqDisjStmt);
      if (type == kStmtP) {
        meta.optDisjVarsA = optDisjA;
        meta.optDisjVarsB = optDisjB;
        meta.optDisjVarsStmt = optDisjStmt;
      }

      // Reset tmpFlag in O(reqVars).
      for (TokenId v : reqVars) {
        activeVars[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(v)].tmp)].tmpFlag = 0;
      }

      // Empty substitution auto-detection ("$a wff $.")
      if (type == kStmtA && !minSubstLenZero &&
          mspan.size() == 1 && mspan[0] != db_.numMathTokens) {
        minSubstLenZero = true;
        db_.hasEmptySubst = true;
        io_.printLongLine("SET EMPTY_SUBSTITUTION was turned ON (allowed) for this database.",
                          "    ", " ");
      }

      // Check Metamath spec: unique $f per var, and every var in $e/$a/$p has an active $f.
      bool allVarsHaveSimpleF = !st.hasVarWithoutHyp;
      if (fastSimpleF && reqFHyps.size() == reqVars.size()) {
        // Every active $f is simple and unique, and every required var has one.
        allVarsHaveSimpleF = !st.hasVarWithoutHyp;
      } else {
        for (std::size_t i = 0; i <= reqHyps.size(); ++i) {
          const StmtId m = (i < reqHyps.size()) ? reqHyps[i] : stmt;
          const Statement& ms = db_.statements[static_cast<std::size_t>(m)];
          const StatementMeta& mm = db_.stmtMeta[static_cast<std::size_t>(m)];
          const auto mhSpan = db_.mathSpan(m);
          if (ms.type != kStmtF) {
            for (TokenId tid : mhSpan) {
              if (db_.mathTokens[static_cast<std::size_t>(tid)].tokenType == kTokCon) continue;
              bool foundF = false;
              for (std::size_t k = 0; k < i; ++k) {
                const StmtId nStmt = reqHyps[k];
                if (db_.statements[static_cast<std::size_t>(nStmt)].type != kStmtF) continue;
                const auto nSpan = db_.mathSpan(nStmt);
                if (nSpan.size() != 2) continue;
                if (nSpan[1] == tid) {
                  foundF = true;
                  break;
                }
              }
              if (!foundF) {
                allVarsHaveSimpleF = false;
                sourceError(mm.mathSection.offset, 0, m,
                            "The variable \"" + db_.mathTokens[static_cast<std::size_t>(tid)].tokenName +
                                "\" does not appear in an active \"$f\" statement.");
              }
            }
          } else {
            if (mhSpan.size() != 2) {
              allVarsHaveSimpleF = false;
              continue;
            }
            const TokenId tid = mhSpan[1];
            for (std::size_t k = 0; k < i; ++k) {
              const StmtId nStmt = reqHyps[k];
              if (db_.statements[static_cast<std::size_t>(nStmt)].type != kStmtF) continue;
              const auto nSpan = db_.mathSpan(nStmt);
              if (nSpan.size() != 2) continue;
              if (nSpan[1] == tid) {
                allVarsHaveSimpleF = false;
                assignStmtFileAndLineNum(nStmt);
                const StatementMeta& nm = db_.stmtMeta[static_cast<std::size_t>(nStmt)];
                sourceError(mm.mathSection.offset, 0, m,
                            "The variable \"" + db_.mathTokens[static_cast<std::size_t>(tid)].tokenName +
                                "\" already appears in the earlier active \"$f\" statement \"" +
                                nm.labelName + "\" on line " + std::to_string(nm.lineNum) +
                                " in file \"" + nm.fileName + "\".");
                break;
              }
            }
          }
        }
      }
      st.canFastVerify = allVarsHaveSimpleF && (st.numReqFHyps == st.reqVarLen);
    }
  }

  if (db_.currentScope > 0) {
    const StatementMeta& lastMeta = db_.stmtMeta[static_cast<std::size_t>(db_.numStatements)];
    const std::string msg = (db_.currentScope == 1)
                                ? "A \"$}\" is missing at the end of the file."
                                : std::to_string(db_.currentScope) + " \"$}\"s are missing at the end of the file.";
    sourceError(lastMeta.labelSection.offset + lastMeta.labelSection.length, 2, 0, msg);
  }

  // Add second "$|$" boundary after undeclared placeholders so dummy variables never alias them.
  if (undeclErrorCount > 0) {
    ++db_.dummyVarBase;
    if (static_cast<std::size_t>(db_.dummyVarBase) >= db_.mathTokens.size()) {
      db_.mathTokens.resize(static_cast<std::size_t>(db_.dummyVarBase) + 1);
    }
    MathToken& sep = db_.mathTokens[static_cast<std::size_t>(db_.dummyVarBase)];
    sep.tokenName = "$|$";
    sep.tokenType = kTokCon;
    sep.active = false;
    sep.scope = 0;
    sep.tmp = 0;
    sep.statement = 0;
    sep.endStatement = db_.numStatements;
  }
}

bool Parser::readDatabase(const std::string& inputFn, const std::string& rootDir,
                          bool& minSubstLenZero) {
  auto expanded = readSourceAndIncludes(inputFn, rootDir);
  if (!expanded.has_value()) return false;
  db_.sourceBuf = std::move(*expanded);
  readRawSource();
  parseKeywords();
  parseLabels();
  parseMathDecl();
  parseStatements(minSubstLenZero);
  db_.sourceHasBeenRead = true;
  db_.sourceChanged = false;
  return true;
}

std::string Parser::shortDumpRPNStack(std::string_view changedBuf) const {
  const WorkingProof& wp = db_.wrkProof;
  if (wp.rpnStackPtr == 0) return "RPN stack is empty";
  std::string out;
  for (std::size_t i = 0; i < wp.rpnStackPtr; ++i) {
    const std::size_t k = wp.rpnStack[i];
    const TokenSpan& sp = wp.stepSpans[k];
    std::string_view tok = sp.literal;
    if (tok.empty()) {
      const std::string_view src =
          sp.isChangedSection ? changedBuf : std::string_view(db_.sourceBuf);
      if (sp.offset <= src.size()) {
        tok = src.substr(sp.offset, std::min(sp.length, src.size() - sp.offset));
      }
    }
    if (i > 0) out += ", ";
    if (wp.rpnStackPtr == 2 && i == 1) {
      out.resize(out.size() - 2);
      out += " and  ";
    } else if (wp.rpnStackPtr > 2 && i + 1 == wp.rpnStackPtr) {
      out.resize(out.size() - 2);
      out += ", and  ";
    }
    out.push_back('"');
    out += tok;
    out += "\" (step " + std::to_string(k + 1) + ")";
  }
  if (wp.rpnStackPtr == 1) return "RPN stack contains one entry, " + out;
  return "RPN stack contains " + std::to_string(wp.rpnStackPtr) + " entries: " + out;
}

char Parser::parseProof(StmtId statemNum) {
  WorkingProof& wp = db_.wrkProof;
  if (statemNum < 1 || statemNum > db_.numStatements ||
      db_.statements[static_cast<std::size_t>(statemNum)].type != kStmtP) {
    io_.bug(1723);
    wp.errorSeverity = 4;
    return 4;
  }

  const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(statemNum)];
  const SectionSlice& psec = meta.proofSection;
  const std::string_view sec = psec.view(db_.sourceBuf);
  if (sec.empty() && !psec.changed && psec.offset == 0) {
    wp.errorSeverity = 4;
    return 4;
  }

  std::size_t pos = whiteSpaceLen(sec);
  if (pos < sec.size() && sec[pos] == '(') {
    wp.errorSeverity = parseCompressedProof(statemNum);
    return wp.errorSeverity;
  }

  wp.clearForProof();
  char returnFlag = 0;

  auto errAt = [&](std::size_t relPos, long tlen, std::string_view msg) {
    if (psec.changed) {
      sourceError(relPos, tlen, statemNum, msg, true, sec);
    } else {
      sourceError(psec.offset + relPos, tlen, statemNum, msg);
    }
  };

  // Tokenize proof section
  while (pos < sec.size()) {
    const std::size_t tlen = proofTokenLenInSection(sec, pos);
    if (tlen == 0) break;
    wp.tokenSpans.push_back({pos, tlen, psec.changed, {}});
    pos += tlen;
    if (pos < sec.size()) pos += whiteSpaceLen(sec.substr(pos));
  }
  wp.numTokens = wp.tokenSpans.size();

  if (wp.numTokens == 0) {
    if (wp.errorCount == 0) {
      errAt(pos, 2, "The proof is empty.  If you don't know the proof, make it a \"?\".");
    }
    ++wp.errorCount;
    if (returnFlag < 1) returnFlag = 1;
    wp.tokenSpans.push_back({0, 1, psec.changed, "?"});
    wp.numTokens = 1;
  }

  // Populate active hypothesis lookup map
  for (StmtId h : db_.getOptHypList(statemNum)) {
    wp.hypAndLocMap.emplace(db_.stmtMeta[static_cast<std::size_t>(h)].labelName, h);
  }
  for (StmtId h : db_.reqHypSpan(statemNum)) {
    wp.hypAndLocMap.emplace(db_.stmtMeta[static_cast<std::size_t>(h)].labelName, h);
  }

  auto tokText = [&](const TokenSpan& sp) -> std::string_view {
    return sp.literal.empty() ? sec.substr(sp.offset, sp.length) : sp.literal;
  };

  if (tokText(wp.tokenSpans[0])[0] == ':') {
    if (wp.errorCount == 0) {
      errAt(wp.tokenSpans[0].offset, 1,
            "The colon at proof step 1 must be preceded by a local label.");
    }
    if (returnFlag < 2) returnFlag = 2;
    wp.tokenSpans[0].literal = "?";
    ++wp.errorCount;
  }
  if (wp.numTokens > 0 && tokText(wp.tokenSpans[wp.numTokens - 1])[0] == ':') {
    if (wp.errorCount == 0) {
      errAt(wp.tokenSpans[wp.numTokens - 1].offset, 1,
            "The colon in the last proof step must be followed by a label.");
    }
    if (returnFlag < 2) returnFlag = 2;
    ++wp.errorCount;
    --wp.numTokens;
    wp.tokenSpans.pop_back();
  }

  bool explicitTargets = false;
  bool labelFlag = false;
  std::unordered_map<std::string, std::size_t, StringHash, StringEq> declaredLocals;

  for (std::size_t tok = 0; tok < wp.numTokens; ++tok) {
    const std::string_view tv = tokText(wp.tokenSpans[tok]);
    if (tok + 2 < wp.numTokens && tokText(wp.tokenSpans[tok + 1])[0] == '=') {
      explicitTargets = true;
      continue;
    }
    if (tv[0] == '=') continue;

    if (tv[0] != ':') {
      wp.stepSpans.push_back(wp.tokenSpans[tok]);
      wp.localLabelFlag.push_back(labelFlag);
      labelFlag = false;
      continue;
    }

    // Colon: previous token was a local label declaration.
    labelFlag = true;
    wp.stepSpans.pop_back();
    wp.localLabelFlag.pop_back();
    const TokenSpan& lspan = wp.tokenSpans[tok - 1];
    const std::string_view lname = tokText(lspan);
    const std::size_t nextStep = wp.stepSpans.size();

    for (std::size_t j = 0; j < lname.size(); ++j) {
      if (kIllegalLabel[static_cast<unsigned char>(lname[j])]) {
        if (wp.errorCount == 0) {
          errAt(lspan.offset + j, 1,
                "The local label at proof step " + std::to_string(nextStep + 1) +
                    " is incorrect.  Only letters, digits, \"_\", \"-\", and \".\" are allowed in local labels.");
        }
        if (returnFlag < 2) returnFlag = 2;
        ++wp.errorCount;
      }
    }

    const StmtId existingAssertion = db_.lookupLabel(lname);
    if (existingAssertion > 0 && existingAssertion <= statemNum) {
      if (wp.errorCount == 0) {
        assignStmtFileAndLineNum(existingAssertion);
        const StatementMeta& em = db_.stmtMeta[static_cast<std::size_t>(existingAssertion)];
        errAt(lspan.offset, static_cast<long>(lspan.length),
              "The local label at proof step " + std::to_string(nextStep + 1) +
                  " is the same as the label of statement " + std::to_string(existingAssertion) +
                  " at line " + std::to_string(em.lineNum) + " in file \"" + em.fileName +
                  "\".  Local labels must be different from active statement labels.");
      }
      ++wp.errorCount;
      if (returnFlag < 2) returnFlag = 2;
    }

    auto dupHypIt = wp.hypAndLocMap.find(lname);
    if (dupHypIt != wp.hypAndLocMap.end()) {
      if (dupHypIt->second > 0) {
        if (wp.errorCount == 0) {
          assignStmtFileAndLineNum(dupHypIt->second);
          const StatementMeta& em = db_.stmtMeta[static_cast<std::size_t>(dupHypIt->second)];
          errAt(lspan.offset, static_cast<long>(lspan.length),
                "The local label at proof step " + std::to_string(nextStep + 1) +
                    " is the same as the label of statement " + std::to_string(dupHypIt->second) +
                    " at line " + std::to_string(em.lineNum) + " in file \"" + em.fileName +
                    "\".  Local labels must be different from active statement labels.");
        }
      } else {
        const std::size_t prevStep = static_cast<std::size_t>(-1000 - dupHypIt->second);
        if (wp.errorCount == 0) {
          errAt(lspan.offset, static_cast<long>(lspan.length),
                "The local label at proof step " + std::to_string(nextStep + 1) +
                    " is the same as the one declared at step " + std::to_string(prevStep + 1) + ".");
        }
      }
      ++wp.errorCount;
      if (returnFlag < 2) returnFlag = 2;
    } else {
      wp.hypAndLocMap.emplace(std::string(lname), -static_cast<StmtId>(nextStep) - 1000);
    }
  }

  wp.numSteps = wp.stepSpans.size();

  // Collect explicit target labels if /EXPLICIT proof format
  std::vector<std::string_view> targetLabels;
  bool targetsComplete = false;
  if (explicitTargets) {
    targetLabels.resize(wp.numSteps);
    targetsComplete = true;
    std::size_t step = 0;
    for (std::size_t tok = 0; tok + 2 < wp.numTokens; ++tok) {
      if (tokText(wp.tokenSpans[tok + 1])[0] == '=') {
        if (step >= wp.numSteps) {
          if (wp.errorCount == 0) {
            errAt(wp.tokenSpans[tok].offset, static_cast<long>(wp.tokenSpans[tok].length),
                  "There are more target labels than proof steps.");
          }
          ++wp.errorCount;
          if (returnFlag < 2) returnFlag = 2;
          break;
        }
        targetLabels[step] = tokText(wp.tokenSpans[tok]);
        if (wp.tokenSpans[tok + 2].offset != wp.stepSpans[step].offset) {
          if (wp.errorCount == 0) {
            errAt(wp.tokenSpans[tok].offset, static_cast<long>(wp.tokenSpans[tok].length),
                  "The target label for step " + std::to_string(step + 1) +
                      " is not assigned to that step.  (Check for missing or extra \"=\".)");
          }
          ++wp.errorCount;
          if (returnFlag < 2) returnFlag = 2;
        }
        ++step;
      }
    }
    if (step != wp.numSteps) {
      if (wp.errorCount == 0) {
        const TokenSpan& last = wp.tokenSpans[wp.numTokens - 1];
        errAt(last.offset, static_cast<long>(last.length),
              "There are " + std::to_string(wp.numSteps) + " proof steps but only " +
                  std::to_string(step) + " target labels.");
      }
      ++wp.errorCount;
      if (returnFlag < 2) returnFlag = 2;
      targetsComplete = false;
    }
  }

  wp.proofString.resize(wp.numSteps);
  wp.rpnStack.resize(wp.numSteps + 4);
  std::vector<std::size_t> oldStepNums;
  if (explicitTargets) {
    oldStepNums.resize(wp.numSteps);
    for (std::size_t i = 0; i < wp.numSteps; ++i) oldStepNums[i] = i;
  }

  for (std::size_t step = 0; step < wp.numSteps; ++step) {
    const TokenSpan& sp = wp.stepSpans[step];
    const std::string_view tv = tokText(sp);

    if (tv[0] == '?') {
      if (returnFlag < 1) returnFlag = 1;
      wp.proofString[step] = kProofUnknown;
      wp.rpnStack[wp.rpnStackPtr++] = step;
      continue;
    }

    auto hIt = wp.hypAndLocMap.find(tv);
    if (hIt != wp.hypAndLocMap.end()) {
      const StmtId j = hIt->second;
      wp.proofString[step] = j;
      wp.rpnStack[wp.rpnStackPtr++] = step;
      if (j < 0) {
        const std::size_t ref = static_cast<std::size_t>(-1000 - j);
        if (ref > step) {
          if (wp.errorCount == 0) {
            errAt(sp.offset, static_cast<long>(sp.length),
                  "Proof step " + std::to_string(step + 1) +
                      " references a local label before it is declared.");
          }
          wp.proofString[step] = kProofUnknown;
          ++wp.errorCount;
          if (returnFlag < 2) returnFlag = 2;
        }
        if (wp.localLabelFlag[step]) {
          if (wp.errorCount == 0) {
            errAt(sp.offset, static_cast<long>(sp.length),
                  "The local label reference at proof step " + std::to_string(step + 1) +
                      " declares a local label.  Only \"$a\" and \"$p\" statement labels may have local label declarations.");
          }
          ++wp.errorCount;
          if (returnFlag < 2) returnFlag = 2;
        }
      } else if (wp.localLabelFlag[step]) {
        if (wp.errorCount == 0) {
          errAt(sp.offset, static_cast<long>(sp.length),
                "The hypothesis reference at proof step " + std::to_string(step + 1) +
                    " declares a local label.  Only \"$a\" and \"$p\" statement labels may have local label declarations.");
        }
        ++wp.errorCount;
        if (returnFlag < 2) returnFlag = 2;
      }
      continue;
    }

    const StmtId j = db_.lookupLabel(tv);
    if (j < 0) {
      if (wp.errorCount == 0) {
        errAt(sp.offset, static_cast<long>(sp.length),
              "The token at proof step " + std::to_string(step + 1) +
                  " is not an active statement label or a local label.");
      }
      ++wp.errorCount;
      wp.proofString[step] = kProofUnknown;
      wp.rpnStack[wp.rpnStackPtr++] = step;
      if (returnFlag < 2) returnFlag = 2;
      continue;
    }

    wp.proofString[step] = j;
    if (j >= statemNum) {
      if (wp.errorCount == 0) {
        if (j == statemNum) {
          errAt(sp.offset, static_cast<long>(sp.length),
                "The label at proof step " + std::to_string(step + 1) +
                    " is the label of this statement.  A statement may not be used to prove itself.");
        } else {
          assignStmtFileAndLineNum(j);
          const StatementMeta& fm = db_.stmtMeta[static_cast<std::size_t>(j)];
          errAt(sp.offset, static_cast<long>(sp.length),
                "The label \"" + fm.labelName + "\" at proof step " + std::to_string(step + 1) +
                    " is the label of a future statement (at line " + std::to_string(fm.lineNum) +
                    " in file " + fm.fileName + ").  Only local labels or previous, active statements may be referenced.");
        }
      }
      ++wp.errorCount;
      if (returnFlag < 2) returnFlag = 2;
    }

    const std::size_t numReqHyp = db_.statements[static_cast<std::size_t>(j)].reqHypLen;
    if (wp.rpnStackPtr < numReqHyp) {
      if (wp.errorCount == 0) {
        // Compute message using current stepSpans (convert local offsets to full-buf only if needed)
        std::string dump;
        if (wp.rpnStackPtr == 0) {
          dump = "RPN stack is empty";
        } else {
          for (std::size_t i = 0; i < wp.rpnStackPtr; ++i) {
            const std::size_t k = wp.rpnStack[i];
            if (i > 0) dump += ", ";
            if (wp.rpnStackPtr == 2 && i == 1) { dump.resize(dump.size() - 2); dump += " and  "; }
            else if (wp.rpnStackPtr > 2 && i + 1 == wp.rpnStackPtr) { dump.resize(dump.size() - 2); dump += ", and  "; }
            dump.push_back('"');
            dump += tokText(wp.stepSpans[k]);
            dump += "\" (step " + std::to_string(k + 1) + ")";
          }
          dump = (wp.rpnStackPtr == 1 ? "RPN stack contains only one entry, "
                                      : "RPN stack contains only " + std::to_string(wp.rpnStackPtr) + " entries: ") + dump;
        }
        const std::string hypStr = (numReqHyp == 1) ? "a hypothesis" : std::to_string(numReqHyp) + " hypotheses";
        errAt(sp.offset, static_cast<long>(sp.length),
              "At proof step " + std::to_string(step + 1) + ", statement \"" +
                  db_.stmtMeta[static_cast<std::size_t>(j)].labelName + "\" requires " +
                  hypStr + " but the " + dump + ".");
      }
      ++wp.errorCount;
      wp.proofString[step] = kProofUnknown;
      wp.rpnStack[wp.rpnStackPtr++] = step;
      if (returnFlag < 3) returnFlag = 3;
      continue;
    }

    if (explicitTargets && targetsComplete) {
      const auto reqHyps = db_.reqHypSpan(j);
      const long conclLen = db_.getSubproofLen(
          std::span<const StmtId>(wp.proofString.data(), step + 1), static_cast<long>(step), io_);
      std::vector<ProofString> hypSubs(numReqHyp);
      std::vector<std::vector<std::size_t>> hypOlds(numReqHyp);
      std::vector<std::size_t> hypEndSteps(numReqHyp);

      for (std::size_t i = 0; i < numReqHyp; ++i) {
        const std::size_t hs = wp.rpnStack[wp.rpnStackPtr - numReqHyp + i];
        hypEndSteps[i] = hs;
        const long hlen = db_.getSubproofLen(
            std::span<const StmtId>(wp.proofString.data(), hs + 1), static_cast<long>(hs), io_);
        const std::size_t hstart = hs + 1 - static_cast<std::size_t>(hlen);
        hypSubs[i].assign(wp.proofString.begin() + static_cast<std::ptrdiff_t>(hstart),
                          wp.proofString.begin() + static_cast<std::ptrdiff_t>(hs + 1));
        hypOlds[i].assign(oldStepNums.begin() + static_cast<std::ptrdiff_t>(hstart),
                          oldStepNums.begin() + static_cast<std::ptrdiff_t>(hs + 1));
      }

      ProofString rearranged;
      std::vector<std::size_t> rearrangedOld;
      bool allMatched = true;
      for (std::size_t i = 0; i < numReqHyp; ++i) {
        const std::string_view expectedName = db_.stmtMeta[static_cast<std::size_t>(reqHyps[i])].labelName;
        long foundIdx = -1;
        for (std::size_t k = 0; k < numReqHyp; ++k) {
          if (targetLabels[hypEndSteps[k]] == expectedName) {
            foundIdx = static_cast<long>(k);
            break;
          }
        }
        if (foundIdx < 0) {
          if (wp.errorCount == 0) {
            errAt(sp.offset, 1,
                  "The target labels for the hypotheses for step " + std::to_string(step + 1) +
                      " do not match hypothesis \"" + std::string(expectedName) +
                      "\" of the assertion \"" + db_.stmtMeta[static_cast<std::size_t>(j)].labelName +
                      "\" in step " + std::to_string(step + 1) + ".");
          }
          ++wp.errorCount;
          if (returnFlag < 2) returnFlag = 2;
          allMatched = false;
          break;
        }
        const auto& hs = hypSubs[static_cast<std::size_t>(foundIdx)];
        const auto& ho = hypOlds[static_cast<std::size_t>(foundIdx)];
        rearranged.insert(rearranged.end(), hs.begin(), hs.end());
        rearrangedOld.insert(rearrangedOld.end(), ho.begin(), ho.end());
      }
      if (allMatched && rearranged.size() == static_cast<std::size_t>(conclLen - 1)) {
        const std::size_t dstStart = step + 1 - static_cast<std::size_t>(conclLen);
        std::copy(rearranged.begin(), rearranged.end(),
                  wp.proofString.begin() + static_cast<std::ptrdiff_t>(dstStart));
        std::copy(rearrangedOld.begin(), rearrangedOld.end(),
                  oldStepNums.begin() + static_cast<std::ptrdiff_t>(dstStart));
      }
    }

    wp.rpnStackPtr -= numReqHyp;
    wp.rpnStack[wp.rpnStackPtr++] = step;
  }

  if (wp.rpnStackPtr != 1) {
    if (wp.errorCount == 0 && wp.numSteps > 0) {
      const TokenSpan& last = wp.stepSpans[wp.numSteps - 1];
      std::string dump;
      if (wp.rpnStackPtr == 0) dump = "RPN stack is empty";
      else {
        for (std::size_t i = 0; i < wp.rpnStackPtr; ++i) {
          const std::size_t k = wp.rpnStack[i];
          if (i > 0) dump += ", ";
          if (wp.rpnStackPtr == 2 && i == 1) { dump.resize(dump.size() - 2); dump += " and  "; }
          else if (wp.rpnStackPtr > 2 && i + 1 == wp.rpnStackPtr) { dump.resize(dump.size() - 2); dump += ", and  "; }
          dump.push_back('"');
          dump += tokText(wp.stepSpans[k]);
          dump += "\" (step " + std::to_string(k + 1) + ")";
        }
        dump = (wp.rpnStackPtr == 1 ? "RPN stack contains one entry, "
                                    : "RPN stack contains " + std::to_string(wp.rpnStackPtr) + " entries: ") + dump;
      }
      errAt(last.offset, static_cast<long>(last.length),
            "After proof step " + std::to_string(wp.numSteps) + " (the last step), the " +
                dump + ".  It should contain exactly one entry.");
    }
    ++wp.errorCount;
    if (returnFlag < 3) returnFlag = 3;
  }

  if (explicitTargets && targetsComplete) {
    // Remap local label references via oldStepNums
    for (std::size_t step = 0; step < wp.numSteps; ++step) {
      StmtId k = wp.proofString[step];
      if (k <= -1000) {
        const std::size_t orig = static_cast<std::size_t>(-1000 - k);
        if (orig < wp.numSteps && oldStepNums[orig] != orig) {
          for (std::size_t m = 0; m < wp.numSteps; ++m) {
            if (oldStepNums[m] == orig) {
              wp.proofString[step] = -1000 - static_cast<StmtId>(m);
              break;
            }
          }
        }
      }
    }
    // Move forward-referenced subproofs down
    bool moved = false;
    do {
      moved = false;
      for (std::size_t step = 0; step < wp.numSteps; ++step) {
        const StmtId val = wp.proofString[step];
        if (val <= -1000) {
          const std::size_t k = static_cast<std::size_t>(-1000 - val);
          if (k > step && k < wp.numSteps) {
            const std::size_t m = static_cast<std::size_t>(
                db_.getSubproofLen(std::span<const StmtId>(wp.proofString.data(), k + 1),
                                   static_cast<long>(k), io_));
            ProofString next;
            next.reserve(wp.numSteps);
            next.insert(next.end(), wp.proofString.begin(),
                        wp.proofString.begin() + static_cast<std::ptrdiff_t>(step));
            next.insert(next.end(), wp.proofString.begin() + static_cast<std::ptrdiff_t>(k + 1 - m),
                        wp.proofString.begin() + static_cast<std::ptrdiff_t>(k + 1));
            next.insert(next.end(), wp.proofString.begin() + static_cast<std::ptrdiff_t>(step + 1),
                        wp.proofString.begin() + static_cast<std::ptrdiff_t>(k + 1 - m));
            next.push_back(val);
            next.insert(next.end(), wp.proofString.begin() + static_cast<std::ptrdiff_t>(k + 1),
                        wp.proofString.end());
            for (std::size_t i = 0; i < wp.numSteps; ++i) {
              if (next[i] <= -1000) {
                long j = -1000 - next[i];
                if (j > static_cast<long>(step) && j <= static_cast<long>(k - m)) {
                  j += static_cast<long>(m) - 1;
                } else if (j > static_cast<long>(k - m) && j <= static_cast<long>(k)) {
                  j += static_cast<long>(step + m) - 1 - static_cast<long>(k);
                }
                next[i] = -j - 1000;
              }
            }
            wp.proofString = std::move(next);
            moved = true;
            break;
          }
        }
      }
    } while (moved);
  }

  // Convert local step span offsets to full sourceBuf offsets when unmodified.
  if (!psec.changed) {
    for (auto& sp : wp.stepSpans) {
      if (sp.literal.empty()) sp.offset += psec.offset;
    }
  }

  wp.errorSeverity = returnFlag;
  return returnFlag;
}

char Parser::parseCompressedProof(StmtId statemNum) {
  WorkingProof& wp = db_.wrkProof;
  const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(statemNum)];
  const SectionSlice& psec = meta.proofSection;
  const std::string_view sec = psec.view(db_.sourceBuf);

  wp.clearForProof();
  char returnFlag = 0;

  auto errAt = [&](std::size_t relPos, long tlen, std::string_view msg) {
    if (psec.changed) sourceError(relPos, tlen, statemNum, msg, true, sec);
    else sourceError(psec.offset + relPos, tlen, statemNum, msg);
  };

  std::size_t pos = whiteSpaceLen(sec);
  if (pos >= sec.size() || sec[pos] != '(') {
    io_.bug(1712);
    wp.errorSeverity = 3;
    return 3;
  }
  ++pos;

  // labelSpans is reset by clearForProof and reused across proofs.
  std::vector<TokenSpan>& labelSpans = wp.labelSpans;
  while (true) {
    if (pos < sec.size()) pos += whiteSpaceLen(sec.substr(pos));
    const std::size_t tlen = proofTokenLenInSection(sec, pos);
    if (tlen == 0) {
      if (wp.errorCount == 0) {
        errAt(pos, 2, "A \")\" which ends the label list is not present.");
      }
      ++wp.errorCount;
      if (returnFlag < 3) returnFlag = 3;
      break;
    }
    if (sec[pos] == ')') {
      ++pos;
      break;
    }
    labelSpans.push_back({pos, tlen, psec.changed, {}});
    pos += tlen;
  }

  const std::size_t startProofPos = pos;

  const auto reqHyps = db_.reqHypSpan(statemNum);
  const bool useDirectLookup = !db_.hasDuplicateLabels;

  if (!useDirectLookup) {
    // Populate hypothesis map only when duplicate labels exist.
    const auto optHyps = db_.getOptHypList(statemNum);
    for (StmtId h : optHyps) {
      wp.hypAndLocMap.emplace(db_.stmtMeta[static_cast<std::size_t>(h)].labelName, h);
    }
    for (StmtId h : reqHyps) {
      wp.hypAndLocMap.emplace(db_.stmtMeta[static_cast<std::size_t>(h)].labelName, -1000 - h);
    }
  }

  wp.compressedPfLabelMap.reserve(reqHyps.size() + labelSpans.size() + 64);
  for (StmtId h : reqHyps) {
    wp.compressedPfLabelMap.push_back(h);
  }

  for (std::size_t i = 0; i < labelSpans.size(); ++i) {
    const TokenSpan& sp = labelSpans[i];
    const std::string_view tv = sec.substr(sp.offset, sp.length);
    StmtId j = -1;
    if (useDirectLookup) {
      j = db_.lookupAnyLabel(tv);
      if (j < 0) {
        if (wp.errorCount == 0) {
          errAt(sp.offset, static_cast<long>(sp.length),
                "This token is not the label of an assertion or optional hypothesis.");
        }
        ++wp.errorCount;
        wp.compressedPfLabelMap.push_back(kProofUnknown);
        if (returnFlag < 2) returnFlag = 2;
        continue;
      }
      const char jt = db_.statements[static_cast<std::size_t>(j)].type;
      if (jt == kStmtF || jt == kStmtE) {
        if (std::find(reqHyps.begin(), reqHyps.end(), j) != reqHyps.end()) {
          if (wp.errorCount == 0) {
            errAt(sp.offset, static_cast<long>(sp.length),
                  "Required hypotheses may not be explicitly declared.");
          }
          ++wp.errorCount;
          if (returnFlag < 1) returnFlag = 1;
          wp.compressedPfLabelMap.push_back(j);
          continue;
        }
        if (jt == kStmtF && db_.isStmtActiveAt(j, statemNum)) {
          wp.compressedPfLabelMap.push_back(j);
          continue;
        }
        if (wp.errorCount == 0) {
          errAt(sp.offset, static_cast<long>(sp.length),
                "This token is not the label of an assertion or optional hypothesis.");
        }
        ++wp.errorCount;
        wp.compressedPfLabelMap.push_back(kProofUnknown);
        if (returnFlag < 2) returnFlag = 2;
        continue;
      }
    } else {
      auto hIt = wp.hypAndLocMap.find(tv);
      if (hIt != wp.hypAndLocMap.end()) {
        j = hIt->second;
        if (j < 0) {
          j = -1000 - j;
          if (wp.errorCount == 0) {
            errAt(sp.offset, static_cast<long>(sp.length),
                  "Required hypotheses may not be explicitly declared.");
          }
          ++wp.errorCount;
          if (returnFlag < 1) returnFlag = 1;
        }
        wp.compressedPfLabelMap.push_back(j);
        continue;
      }
      j = db_.lookupLabel(tv);
      if (j < 0) {
        if (wp.errorCount == 0) {
          errAt(sp.offset, static_cast<long>(sp.length),
                "This token is not the label of an assertion or optional hypothesis.");
        }
        ++wp.errorCount;
        wp.compressedPfLabelMap.push_back(kProofUnknown);
        if (returnFlag < 2) returnFlag = 2;
        continue;
      }
    }
    wp.compressedPfLabelMap.push_back(j);
    if (j >= statemNum) {
      if (wp.errorCount == 0) {
        if (j == statemNum) {
          errAt(sp.offset, static_cast<long>(sp.length),
                "The label at proof step " + std::to_string(i + 1) +
                    " is the label of this statement.  A statement may not be used to prove itself.");
        } else {
          assignStmtFileAndLineNum(j);
          const StatementMeta& fm = db_.stmtMeta[static_cast<std::size_t>(j)];
          errAt(sp.offset, static_cast<long>(sp.length),
                "The label \"" + fm.labelName + "\" at proof step " + std::to_string(i + 1) +
                    " is the label of a future statement (at line " + std::to_string(fm.lineNum) +
                    " in file " + fm.fileName + ").  Only previous statements may be referenced.");
        }
      }
      ++wp.errorCount;
      if (returnFlag < 2) returnFlag = 2;
    }
  }

  // Detect obsolete buggy compression ("UV" present without "UU")
  const std::string_view code = sec.substr(startProofPos);
  bool buggyAlgo = false;
  if (code.find("UV") != std::string_view::npos && code.find("UU") == std::string_view::npos) {
    buggyAlgo = true;
    io_.print("?Warning: the proof of \"%s\" uses obsolete compression.\n",
              meta.labelName.c_str());
    io_.printRaw(" Please SAVE PROOF * / COMPRESSED to reformat your proofs.\n");
  }

  wp.proofString.reserve(code.size() + 4);
  wp.rpnStack.reserve(code.size() + 4);
  wp.stepSpans.reserve(code.size() + 4);

  long labelMapIndex = 0;
  std::size_t labelStart = startProofPos;
  pos = startProofPos;

  while (pos < sec.size()) {
    const unsigned char ch = static_cast<unsigned char>(sec[pos]);
    if (ch >= 'A' && ch <= 'T') {
      if (labelMapIndex == 0) labelStart = pos;
      const std::size_t tokLenVal = pos - labelStart + 1;
      labelMapIndex = saturatingMulAdd(labelMapIndex, 20, ch - 'A');
      if (labelMapIndex >= static_cast<long>(wp.compressedPfLabelMap.size())) {
        if (wp.errorCount == 0) {
          const std::string valStr = (labelMapIndex == LONG_MAX)
                                         ? "too large to represent"
                                         : std::to_string(labelMapIndex);
          errAt(labelStart, static_cast<long>(tokLenVal),
                "This compressed label reference is outside the range of the label list.  "
                "The compressed label value is " + valStr +
                    " but the largest label defined is " +
                    std::to_string(static_cast<long>(wp.compressedPfLabelMap.size()) - 1) + ".");
        }
        ++wp.errorCount;
        if (returnFlag < 2) returnFlag = 2;
        labelMapIndex = 0;
      }

      const StmtId stmt = wp.compressedPfLabelMap.empty()
                              ? kProofUnknown
                              : wp.compressedPfLabelMap[static_cast<std::size_t>(labelMapIndex)];
      const std::size_t curStep = wp.proofString.size();
      wp.stepSpans.push_back({psec.changed ? labelStart : (psec.offset + labelStart),
                              tokLenVal, psec.changed, {}});
      wp.proofString.push_back(stmt);

      bool isLeaf = (stmt < 0);
      if (!isLeaf) {
        const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
        if (t != kStmtA && t != kStmtP) isLeaf = true;
      }
      if (isLeaf) {
        wp.rpnStack.push_back(curStep);
      } else {
        const std::size_t numReq = db_.statements[static_cast<std::size_t>(stmt)].reqHypLen;
        if (wp.rpnStack.size() < numReq) {
          if (wp.errorCount == 0) {
            const std::size_t saved = wp.rpnStackPtr;
            wp.rpnStackPtr = wp.rpnStack.size();
            const std::string dump = shortDumpRPNStack(psec.changed ? sec : std::string_view{});
            wp.rpnStackPtr = saved;
            const std::string hypStr = (numReq == 1) ? "a hypothesis" : std::to_string(numReq) + " hypotheses";
            errAt(pos, static_cast<long>(tokLenVal),
                  "At proof step " + std::to_string(curStep + 1) + ", statement \"" +
                      db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName + "\" requires " +
                      hypStr + " but the " + dump + ".");
          }
          ++wp.errorCount;
          wp.proofString[curStep] = kProofUnknown;
          wp.rpnStack.push_back(curStep);
          if (returnFlag < 3) returnFlag = 3;
          labelMapIndex = 0;
          ++pos;
          continue;
        }
        wp.rpnStack.resize(wp.rpnStack.size() - numReq);
        wp.rpnStack.push_back(curStep);
      }
      labelMapIndex = 0;
    } else if (ch >= 'U' && ch <= 'Y') {
      if (labelMapIndex == 0) {
        labelMapIndex = (ch - 'U') + 1;
        labelStart = pos;
      } else {
        labelMapIndex = saturatingMulAdd(labelMapIndex, 5, (ch - 'U') + 1);
        if (buggyAlgo && labelMapIndex != LONG_MAX) --labelMapIndex;
      }
    } else if (ch == 'Z') {
      if (labelMapIndex != 0) {
        if (wp.errorCount == 0) errAt(pos, 1, "A compressed label character was expected here.");
        ++wp.errorCount;
        if (returnFlag < 2) returnFlag = 2;
        labelMapIndex = 0;
      }
      if (wp.proofString.empty()) {
        wp.compressedPfLabelMap.push_back(kProofUnknown);
        if (wp.errorCount == 0) errAt(pos, 1, "A local label character must occur after a proof step.");
        ++wp.errorCount;
        if (returnFlag < 2) returnFlag = 2;
      } else {
        const StmtId last = wp.proofString.back();
        wp.compressedPfLabelMap.push_back(-1000 - static_cast<StmtId>(wp.proofString.size() - 1));
        bool isLeaf = (last < 0);
        if (!isLeaf) {
          const char t = db_.statements[static_cast<std::size_t>(last)].type;
          if (t != kStmtA && t != kStmtP) isLeaf = true;
        }
        if (isLeaf) {
          if (wp.errorCount == 0) {
            errAt(pos, 1,
                  "The hypothesis or local label reference at proof step " +
                      std::to_string(wp.proofString.size()) +
                      " declares a local label.  Only \"$a\" and \"$p\" statement labels may have local label declarations.");
          }
          ++wp.errorCount;
          if (returnFlag < 2) returnFlag = 2;
        }
      }
    } else if (isAsciiSpace(static_cast<unsigned char>(ch))) {
      // skip
    } else if (ch == '$') {
      if (pos + 1 < sec.size() && sec[pos + 1] == '.') {
        break;
      } else if (pos + 1 < sec.size() && sec[pos + 1] == '(') {
        pos += whiteSpaceLen(sec.substr(pos));
        continue;
      } else {
        if (wp.errorCount == 0) errAt(pos + 1, 1, "Expected \".\" or \"(\" here.");
        ++wp.errorCount;
        if (returnFlag < 2) returnFlag = 2;
      }
    } else if (ch == '?') {
      if (labelMapIndex != 0) {
        if (wp.errorCount == 0) errAt(pos, 1, "A compressed label character was expected here.");
        ++wp.errorCount;
        if (returnFlag < 2) returnFlag = 2;
        labelMapIndex = 0;
      }
      if (returnFlag < 1) returnFlag = 1;
      const std::size_t curStep = wp.proofString.size();
      wp.stepSpans.push_back({psec.changed ? pos : (psec.offset + pos),
                              1, psec.changed, {}});
      wp.proofString.push_back(kProofUnknown);
      wp.rpnStack.push_back(curStep);
    } else {
      if (wp.errorCount == 0) errAt(pos, 1, "This character is not legal in a compressed proof.");
      ++wp.errorCount;
      if (returnFlag < 2) returnFlag = 2;
    }
    ++pos;
  }

  if (labelMapIndex != 0) {
    if (wp.errorCount == 0) errAt(pos, 1, "A compressed label character was expected here.");
    ++wp.errorCount;
    if (returnFlag < 2) returnFlag = 2;
  }

  if (wp.proofString.empty()) {
    if (wp.errorCount == 0) {
      errAt(pos, 2, "The proof is empty.  If you don't know the proof, make it a \"?\".");
    }
    ++wp.errorCount;
    wp.stepSpans.push_back({psec.changed ? pos : (psec.offset + pos),
                            1, psec.changed, "?"});
    wp.proofString.push_back(kProofUnknown);
    wp.rpnStack.push_back(0);
    if (returnFlag < 1) returnFlag = 1;
  }

  wp.numSteps = wp.proofString.size();
  wp.rpnStackPtr = wp.rpnStack.size();

  if (wp.rpnStackPtr != 1) {
    if (wp.errorCount == 0) {
      const TokenSpan& last = wp.stepSpans.back();
      const std::string dump = shortDumpRPNStack(psec.changed ? sec : std::string_view{});
      const std::size_t relOff = psec.changed ? last.offset : (last.offset - psec.offset);
      errAt(relOff, static_cast<long>(last.length),
            "After proof step " + std::to_string(wp.numSteps) + " (the last step), the " +
                dump + ".  It should contain exactly one entry.");
    }
    ++wp.errorCount;
    if (returnFlag < 3) returnFlag = 3;
  }

  wp.errorSeverity = returnFlag;
  return returnFlag;
}

bool Parser::parseCompressedProofFast(StmtId statemNum, WorkingProof& wp) const {
  if (db_.hasDuplicateLabels) return false;
  if (statemNum < 1 || statemNum > db_.numStatements) return false;
  const Statement& targetSt = db_.statements[static_cast<std::size_t>(statemNum)];
  if (targetSt.type != kStmtP) return false;

  const SectionSlice& psec = db_.stmtMeta[static_cast<std::size_t>(statemNum)].proofSection;
  const std::string_view sec = psec.view(db_.sourceBuf);
  const std::size_t n = sec.size();
  std::size_t pos = whiteSpaceLen(sec);
  if (pos >= n || sec[pos] != '(') return false;
  ++pos;

  wp.numTokens = 0;
  wp.numSteps = 0;
  wp.rpnStackPtr = 0;
  wp.errorCount = 0;
  wp.errorSeverity = 0;
  wp.proofString.clear();
  wp.compressedPfLabelMap.clear();

  const auto reqHyps = db_.reqHypSpan(statemNum);
  wp.compressedPfLabelMap.reserve(reqHyps.size() + 64);
  for (StmtId h : reqHyps) wp.compressedPfLabelMap.push_back(h);

  const Statement* stmts = db_.statements.data();
  while (true) {
    if (pos < n) pos += whiteSpaceLen(sec.substr(pos));
    const std::size_t tlen = proofTokenLenInSection(sec, pos);
    if (tlen == 0) return false;
    if (sec[pos] == ')') {
      ++pos;
      break;
    }
    const std::string_view tv = sec.substr(pos, tlen);
    pos += tlen;

    const StmtId j = db_.lookupAnyLabel(tv);
    if (j < 0) return false;
    const char jt = stmts[static_cast<std::size_t>(j)].type;
    if (jt == kStmtF || jt == kStmtE) {
      if (std::find(reqHyps.begin(), reqHyps.end(), j) != reqHyps.end()) return false;
      if (jt != kStmtF || !db_.isStmtActiveAt(j, statemNum)) return false;
    } else if (j >= statemNum) {
      return false;
    }
    wp.compressedPfLabelMap.push_back(j);
  }

  const std::string_view code = sec.substr(pos);
  if (code.find("UV") != std::string_view::npos && code.find("UU") == std::string_view::npos) {
    return false;
  }

  wp.proofString.reserve(code.size() + 4);
  const std::size_t baseMapSize = wp.compressedPfLabelMap.size();
  (void)baseMapSize;
  long labelMapIndex = 0;
  long rpnDepth = 0;
  bool seenDot = false;

  while (pos < n) {
    const unsigned char ch = static_cast<unsigned char>(sec[pos]);
    if (ch >= 'A' && ch <= 'T') {
      labelMapIndex = saturatingMulAdd(labelMapIndex, 20, ch - 'A');
      if (labelMapIndex < 0 ||
          static_cast<std::size_t>(labelMapIndex) >= wp.compressedPfLabelMap.size()) {
        return false;
      }
      const StmtId stmt = wp.compressedPfLabelMap[static_cast<std::size_t>(labelMapIndex)];
      wp.proofString.push_back(stmt);
      if (stmt < 0) {
        if (stmt > -1000) return false;
        ++rpnDepth;
      } else {
        const Statement& st = stmts[static_cast<std::size_t>(stmt)];
        if (st.type == kStmtA || st.type == kStmtP) {
          const long numReq = static_cast<long>(st.reqHypLen);
          if (rpnDepth < numReq) return false;
          rpnDepth = rpnDepth - numReq + 1;
        } else {
          ++rpnDepth;
        }
      }
      labelMapIndex = 0;
    } else if (ch >= 'U' && ch <= 'Y') {
      if (labelMapIndex == 0) {
        labelMapIndex = (ch - 'U') + 1;
      } else {
        labelMapIndex = saturatingMulAdd(labelMapIndex, 5, (ch - 'U') + 1);
        if (labelMapIndex == LONG_MAX) return false;
      }
    } else if (ch == 'Z') {
      if (labelMapIndex != 0 || wp.proofString.empty()) return false;
      const StmtId last = wp.proofString.back();
      if (last < 0) return false;
      const char t = stmts[static_cast<std::size_t>(last)].type;
      if (t != kStmtA && t != kStmtP) return false;
      wp.compressedPfLabelMap.push_back(
          -1000 - static_cast<StmtId>(wp.proofString.size() - 1));
    } else if (isAsciiSpace(ch)) {
      // skip
    } else if (ch == '$') {
      if (pos + 1 < n && sec[pos + 1] == '.') {
        seenDot = true;
        break;
      } else if (pos + 1 < n && sec[pos + 1] == '(') {
        pos += whiteSpaceLen(sec.substr(pos));
        continue;
      } else {
        return false;
      }
    } else {
      // Includes '?' (incomplete proof) or invalid characters -> serial fallback.
      return false;
    }
    ++pos;
  }
  (void)seenDot;
  if (labelMapIndex != 0 || wp.proofString.empty() || rpnDepth != 1) return false;
  wp.numSteps = wp.proofString.size();
  return true;
}

ProofString Parser::getProof(StmtId statemNum, bool printFlag) {
  parseProof(statemNum);
  if (db_.wrkProof.errorSeverity > 1) {
    if (printFlag) {
      io_.printRaw("The starting proof has a severe error.  It will not be used.\n");
    }
    return {kProofUnknown};
  }
  return db_.wrkProof.proofString;
}

MathString Parser::parseMathTokens(std::string_view userText, StmtId statemNum) {
  MathString result;
  if (db_.numMathTokens == 0) {
    io_.bug(1717);
    return result;
  }

  for (TokenId i = 0; i < db_.numMathTokens; ++i) {
    MathToken& tok = db_.mathTokens[static_cast<std::size_t>(i)];
    tok.active = (tok.statement <= statemNum && tok.endStatement >= statemNum);
  }
  const int32_t targetScope = db_.statements[static_cast<std::size_t>(statemNum)].scope;
  const std::string text = "\n" + std::string(userText);
  std::size_t pos = 0;
  int errCount = 0;

  while (pos < text.size()) {
    pos += whiteSpaceLen(std::string_view(text).substr(pos));
    const std::size_t origLen = tokenLen(std::string_view(text).substr(pos));
    if (origLen == 0) break;

    std::size_t rem = origLen;
    while (rem > 0) {
      std::size_t tryLen = std::min(rem, db_.maxSymbolLen);
      bool matched = false;
      bool hadErr = false;
      TokenId tid = -1;

      for (; tryLen > 0; --tryLen) {
        if (!db_.symbolLenExists[tryLen]) continue;
        const std::string_view trial = std::string_view(text).substr(pos, tryLen);
        auto it = db_.mathTokenFirst.find(trial);
        if (it == db_.mathTokenFirst.end()) continue;

        auto multiIt = db_.mathTokenMulti.find(it->second);
        if (multiIt == db_.mathTokenMulti.end()) {
          tid = it->second;
          if (!db_.mathTokens[static_cast<std::size_t>(tid)].active) {
            if (++errCount <= 1) {
              sourceError(pos, static_cast<long>(tryLen), 0,
                          "This math symbol is not active (i.e. was not declared in this scope).",
                          true, text);
            }
            hadErr = true;
          }
        } else {
          int32_t maxSc = -1;
          for (TokenId cand : multiIt->second) {
            const MathToken& ct = db_.mathTokens[static_cast<std::size_t>(cand)];
            if (ct.active && ct.scope > maxSc) {
              tid = cand;
              maxSc = ct.scope;
              if (maxSc == targetScope) break;
            }
          }
          if (maxSc == -1) {
            if (++errCount <= 1) {
              sourceError(pos, static_cast<long>(tryLen), 0,
                          "This math symbol is not active (i.e. was not declared in this scope).",
                          true, text);
            }
            hadErr = true;
          }
        }
        matched = true;
        break;
      }

      if (!matched) {
        if (text[pos] == '$') {
          std::size_t k = 1;
          while (k < rem && text[pos + k] >= '0' && text[pos + k] <= '9') ++k;
          if (k > 1) {
            tryLen = k;
            const TokenId dnum = static_cast<TokenId>(val(std::string_view(text).substr(pos + 1, k - 1)));
            tid = db_.dummyVarBase + dnum;
            if (dnum > db_.dummyVars) {
              db_.declareDummyVars(dnum - db_.dummyVars);
            }
            matched = true;
          }
        }
      }

      if (!matched) {
        tryLen = rem;
        if (++errCount <= 1) {
          sourceError(pos, static_cast<long>(tryLen), 0,
                      "This math symbol was not declared (with a \"$c\" or \"$v\" statement).",
                      true, text);
        }
        hadErr = true;
      }

      if (!hadErr) result.push_back(tid);
      pos += tryLen;
      rem -= tryLen;
    }
  }
  return result;
}

std::string Parser::rewrapComment(std::string_view commentIn) {
  std::string comment;
  comment.reserve(commentIn.size() + 64);

  // Pass 1: Surround backquotes with space (except `` escapes and _ / - after closing `).
  bool mathmode = false;
  comment.append(commentIn.data(), std::min<std::size_t>(2, commentIn.size()));
  for (std::size_t i = 2; i < commentIn.size(); ++i) {
    const char c = commentIn[i];
    if (c == '`') {
      mathmode = !mathmode;
      const bool adjTick =
          (i > 0 && commentIn[i - 1] == '`') || (i + 1 < commentIn.size() && commentIn[i + 1] == '`');
      if (adjTick) {
        comment.push_back('`');
        continue;
      }
      if (!comment.empty() && comment.back() != ' ') comment.push_back(' ');
      comment.push_back('`');
      if (i + 1 < commentIn.size() && commentIn[i + 1] != ' ' && commentIn[i + 1] != '\n') {
        if (mathmode || (commentIn[i + 1] != '_' && commentIn[i + 1] != '-')) {
          comment.push_back(' ');
        }
      }
    } else {
      comment.push_back(c);
    }
  }

  // Pass 2: Surround ~ with space when comment has no math symbols.
  if (comment.find('`', 1) == std::string::npos) {
    std::string tmp;
    tmp.reserve(comment.size() + 16);
    tmp.append(comment.data(), std::min<std::size_t>(2, comment.size()));
    for (std::size_t i = 2; i < comment.size(); ++i) {
      const char c = comment[i];
      if (c == '~') {
        const bool adjTilde =
            (i > 0 && comment[i - 1] == '~') || (i + 1 < comment.size() && comment[i + 1] == '~');
        if (adjTilde) {
          tmp.push_back('~');
          continue;
        }
        if (!tmp.empty() && tmp.back() != ' ') tmp.push_back(' ');
        tmp.push_back('~');
        if (i + 1 < comment.size() && comment[i + 1] != ' ') {
          tmp.push_back(' ');
        }
      } else {
        tmp.push_back(c);
      }
    }
    comment.swap(tmp);
  }

  // Single newlines -> space
  for (std::size_t i = 2; i + 2 < comment.size(); ++i) {
    if (comment[i] == '\n' && comment[i - 1] != '\n' && comment[i + 1] != '\n') {
      comment[i] = ' ';
    }
  }
  comment = edit(comment, EditFlags::kReduceBlanks);

  // Strip trailing spaces and blank lines before $)
  if (comment.size() >= 4) {
    if (comment[comment.size() - 3] != ' ') {
      io_.bug(1730);
    } else {
      std::size_t end = comment.size() - 3;
      while (end > 0 && (comment[end - 1] == ' ' || comment[end - 1] == '\n')) --end;
      if (end < comment.size() - 3) {
        const char tail[3] = {comment[comment.size() - 3], comment[comment.size() - 2],
                              comment[comment.size() - 1]};
        comment.resize(end);
        comment.append(tail, 3);
      }
    }
  }

  // Append period if comment ends with lowercase letter
  if (comment.size() >= 4 && std::islower(static_cast<unsigned char>(comment[comment.size() - 4]))) {
    comment.insert(comment.size() - 3, 1, '.');
  }

  // Protect spaces inside math mode (`...`)
  mathmode = false;
  for (std::size_t i = 3; i + 2 < comment.size(); ++i) {
    if (comment[i] == '`') mathmode = !mathmode;
    if (mathmode && comment[i] == ' ') comment[i] = kAscii4;
  }

  const std::string_view pMarkup =
      db_.proofDiscouragedMarkup.empty() ? kProofDiscouragedMarkup : std::string_view(db_.proofDiscouragedMarkup);
  const std::string_view uMarkup =
      db_.usageDiscouragedMarkup.empty() ? kUsageDiscouragedMarkup : std::string_view(db_.usageDiscouragedMarkup);
  auto protectMarkup = [&](std::string_view tag) {
    const std::size_t p = comment.find(tag);
    if (p != std::string::npos) {
      for (std::size_t j = p + 1; j < p + tag.size() - 1; ++j) {
        if (comment[j] == ' ') comment[j] = kAscii4;
      }
    }
  };
  protectMarkup(pMarkup);
  protectMarkup(uMarkup);

  // Linear pass: double spaces after end of sentence / colon.
  {
    std::string tmp;
    tmp.reserve(comment.size() + 16);
    const std::size_t n = comment.size();
    for (std::size_t i = 0; i < n; ++i) {
      const char c = comment[i];
      tmp.push_back(c);
      if (i >= 2 && (c == '.' || c == '?' || c == '!' || c == ':')) {
        if (c == '.' && comment[i - 1] >= 'A' && comment[i - 1] <= 'Z') continue;
        std::size_t sp = i + 1;
        if (sp < n && kSentenceEndPunct.find(comment[sp]) != std::string_view::npos) {
          tmp.push_back(comment[sp]);
          ++sp;
          ++i;
        }
        if (sp < n && comment[sp] == ' ' && sp + 1 < n) {
          const char next = comment[sp + 1];
          if ((next >= 'A' && next <= 'Z') || kOpeningPunct.find(next) != std::string_view::npos) {
            tmp.append(2, ' ');
            i = sp;
          }
        }
      }
    }
    comment.swap(tmp);
  }

  std::string tmpl(comment.size(), ' ');
  for (std::size_t i = 3; i + 2 < comment.size(); ++i) {
    if (comment[i] == ' ') {
      if (comment[i - 1] == '~' && comment[i - 2] != '~') {
        tmpl[i] = kAscii4;
      } else if ((comment[i - 2] == ' ' || kOpeningPunct.find(comment[i - 2]) != std::string_view::npos) &&
                 kOpeningPunct.find(comment[i - 1]) != std::string_view::npos) {
        tmpl[i] = kAscii4;
      } else if ((comment[i + 2] == ' ' || comment[i + 2] == '\n' || comment[i + 2] == kAscii4 ||
                  kClosingPunct.find(comment[i + 2]) != std::string_view::npos) &&
                 kClosingPunct.find(comment[i + 1]) != std::string_view::npos) {
        tmpl[i] = kAscii4;
      } else if (comment[i - 3] == ' ' && comment[i - 2] == 'p' && comment[i - 1] == '.') {
        tmpl[i] = kAscii4;
      }
    }
  }
  if (comment.size() >= 3) tmpl[comment.size() - 3] = kAscii4;

  for (std::size_t i = 3; i + 2 < comment.size(); ++i) {
    if (tmpl[i] == kAscii4) comment[i] = kAscii4;
  }
  return comment;
}

std::string Parser::outputStatement(StmtId stmt, int reformatFlag, bool wantText,
                                    std::string_view prewrappedComment) {
  if (stmt == 1) {
    previousType_ = kStmtIllegal;
    dollarDpos_ = 0;
  }

  Statement& st = db_.statements[static_cast<std::size_t>(stmt)];
  StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(stmt)];

  const std::string_view labelView = meta.labelSection.view(db_.sourceBuf);
  if (stmt == db_.numStatements + 1) {
    return wantText ? std::string(labelView) : std::string{};
  }

  const std::string_view mathView = meta.mathSection.view(db_.sourceBuf);
  const std::string_view labelSave = labelView;
  const std::string_view mathSave = mathView;

  if (reformatFlag == 0) {
    if (!wantText) return {};
    const std::string_view proofView = meta.proofSection.view(db_.sourceBuf);
    std::string out;
    out.reserve(labelView.size() + mathView.size() + proofView.size() + 8);
    out.append(labelView);
    out.push_back('$');
    out.push_back(st.type);
    if (meta.mathSection.length != 0) {
      out.append(mathView);
      if (st.type == kStmtP) {
        out.append("$=");
        out.append(proofView);
      }
      out.append("$.");
    }
    return out;
  }

  std::string& labelSection = scratchA_;
  std::string& mathSection = scratchB_;
  std::string& tmpBuf = scratchC_;
  labelSection.assign(labelView);
  mathSection.assign(mathView);

  if (reformatFlag > 0) {
    constexpr long kIndentFirst = 2;
    constexpr long kIndentIncr = 2;
    long indent = kIndentFirst + kIndentIncr * st.scope;
    if (st.type == kStmtRb) indent -= kIndentIncr;

    if (labelSection.find('\t') != std::string::npos) {
      labelSection = edit(labelSection, EditFlags::kUntab);
    }
    if (mathSection.find('\t') != std::string::npos) {
      mathSection = edit(mathSection, EditFlags::kUntab);
    }

    // Remove trailing spaces before '\n' and collapse 4+ consecutive newlines in one pass.
    {
      tmpBuf.clear();
      tmpBuf.reserve(labelSection.size());
      int nlRun = 0;
      for (char c : labelSection) {
        if (c == '\n') {
          while (!tmpBuf.empty() && tmpBuf.back() == ' ') tmpBuf.pop_back();
          if (++nlRun <= 3) tmpBuf.push_back(c);
        } else {
          nlRun = 0;
          tmpBuf.push_back(c);
        }
      }
      labelSection.swap(tmpBuf);
    }

    if (st.type == kStmtLb || st.type == kStmtRb || st.type == kStmtV ||
        st.type == kStmtC || st.type == kStmtD) {
      while (!labelSection.empty() && (labelSection.back() == ' ' || labelSection.back() == '\t')) {
        labelSection.pop_back();
      }
      if (!labelSection.empty() && labelSection.back() != '\n') labelSection.push_back('\n');
      if (st.type == kStmtLb && previousType_ == kStmtRb) {
        if (labelSection.empty()) labelSection = "\n\n";
        else if (labelSection.find("\n\n") == std::string::npos) labelSection.push_back('\n');
      }
      if (labelSection.empty()) labelSection = "  ";
      else labelSection.append(static_cast<std::size_t>(indent), ' ');

      if (st.type == kStmtD) {
        mathSection = edit(mathSection, EditFlags::kReduceBlanks);
        const bool onlyWs = std::all_of(labelSection.begin(), labelSection.end(),
                                        [](char c) { return c == ' ' || c == '\t' || c == '\n'; });
        if (onlyWs && previousType_ == kStmtD &&
            dollarDpos_ + 2 + static_cast<long>(mathSection.size()) + 4 <= io_.screenWidth) {
          labelSection = "  ";
          dollarDpos_ += 2 + static_cast<long>(mathSection.size()) + 4;
        } else if (onlyWs && previousType_ == kStmtD) {
          dollarDpos_ = indent + static_cast<long>(mathSection.size()) + 4;
          labelSection = "\n" + space(indent);
        } else {
          dollarDpos_ = indent + static_cast<long>(mathSection.size()) + 4;
        }
      }
    } else if (st.type == kStmtA || st.type == kStmtP) {
      const long cStart = rinstr(labelSection, "$(");
      const long cEnd = rinstr(labelSection, "$)") + 1;
      if (cEnd < cStart) {
        io_.printRaw("?Make sure syntax passes before running / REWRAP.\n");
        io_.bug(1725);
      }
      std::string comment = (cStart != 0)
                                ? seg(labelSection, cStart, cEnd)
                                : "$( PLEASE PUT DESCRIPTION HERE. $)";
      labelSection = (cStart > 1) ? labelSection.substr(0, static_cast<std::size_t>(cStart - 1)) : "";
      long pos = rinstr(labelSection, "\n");
      if (previousType_ == kStmtE && pos == 2 && !labelSection.empty() && labelSection[0] == '\n') {
        labelSection.erase(0, 1);
        pos = 1;
      }
      if (pos == 0 && stmt > 1) {
        labelSection = edit(labelSection, EditFlags::kDiscardTrailingBlanks) + "\n";
        pos = static_cast<long>(labelSection.size());
      }
      const bool nowrapHtml = (comment.find("<HTML>") != std::string::npos);
      std::string_view commentSrc;
      if (!nowrapHtml) {
        labelSection = labelSection.substr(0, static_cast<std::size_t>(pos));
        if (!prewrappedComment.empty()) {
          commentSrc = prewrappedComment;
        } else {
          if (reformatFlag == 2) {
            comment = rewrapComment(comment);
          }
          // Indent continuation lines inside comment
          tmpBuf.clear();
          tmpBuf.reserve(comment.size() + 32);
          for (std::size_t i = 0; i < comment.size(); ++i) {
            tmpBuf.push_back(comment[i]);
            if (comment[i] == '\n') {
              std::size_t k = i + 1;
              while (k < comment.size() && comment[k] == ' ') ++k;
              if (k < comment.size() && comment[k] != '\n') {
                tmpBuf.append(static_cast<std::size_t>(indent + 3), ' ');
              }
              i = k - 1;
            }
          }
          comment.swap(tmpBuf);

          if (io_.outputToString) io_.bug(1726);
          io_.outputToString = true;
          io_.printString.clear();
          io_.printLongLine(space(indent) + comment, space(indent + 3), " ");
          comment = std::move(io_.printString);
          io_.printString.clear();
          io_.outputToString = false;

          for (std::size_t i = 2; i + 2 < comment.size(); ++i) {
            if (comment[i] == kAscii4) comment[i] = ' ';
          }
          commentSrc = comment;
        }
      } else {
        comment.push_back('\n');
        commentSrc = comment;
      }

      // Strip trailing spaces before '\n'
      {
        tmpBuf.clear();
        tmpBuf.reserve(commentSrc.size());
        for (char c : commentSrc) {
          if (c == '\n') {
            while (!tmpBuf.empty() && tmpBuf.back() == ' ') tmpBuf.pop_back();
          }
          tmpBuf.push_back(c);
        }
      }

      labelSection += tmpBuf;
      labelSection.append(static_cast<std::size_t>(indent), ' ');
      labelSection += meta.labelName;
      labelSection.push_back(' ');
    } else if (st.type == kStmtE || st.type == kStmtF) {
      long pos = rinstr(labelSection, meta.labelName);
      if (pos > 0) labelSection.resize(static_cast<std::size_t>(pos - 1));
      pos = rinstr(labelSection, "\n");
      if (pos == 0 && stmt > 1) {
        labelSection = edit(labelSection, EditFlags::kDiscardTrailingBlanks) + "\n";
        pos = static_cast<long>(labelSection.size());
      }
      labelSection.resize(static_cast<std::size_t>(pos));
      if ((previousType_ == kStmtD || previousType_ == kStmtE) &&
          labelSection.find("$(") == std::string::npos) {
        labelSection = "\n";
      }
      labelSection.append(static_cast<std::size_t>(indent), ' ');
      labelSection += meta.labelName;
      labelSection.push_back(' ');
    }

    // Reformat mathSection in linear time (collapse blank lines & inline multi-spaces)
    {
      tmpBuf.clear();
      tmpBuf.reserve(mathSection.size());
      for (std::size_t i = 0; i < mathSection.size(); ++i) {
        const char c = mathSection[i];
        if (c == '\n' && !tmpBuf.empty() && tmpBuf.back() == '\n') continue;
        if (c == ' ' && !tmpBuf.empty() && tmpBuf.back() == ' ') {
          // Preserve indentation at start of line
          bool atLineStart = true;
          for (std::size_t k = tmpBuf.size(); k > 0; --k) {
            if (tmpBuf[k - 1] == '\n') break;
            if (tmpBuf[k - 1] != ' ') { atLineStart = false; break; }
          }
          if (!atLineStart) continue;
        }
        tmpBuf.push_back(c);
      }
      mathSection.swap(tmpBuf);
    }

    if (st.type != kStmtD) dollarDpos_ = 0;
    previousType_ = st.type;
  }

  std::string out;
  if (wantText) {
    const std::string_view proofView = meta.proofSection.view(db_.sourceBuf);
    out.reserve(labelSection.size() + mathSection.size() + proofView.size() + 8);
    out.append(labelSection);
    out.push_back('$');
    out.push_back(st.type);
    if (meta.mathSection.length != 0) {
      out.append(mathSection);
      if (st.type == kStmtP) {
        out.append("$=");
        out.append(proofView);
      }
      out.append("$.");
    }
  }

  if (labelSection != labelSave) meta.labelSection.setOwned(labelSection);
  if (mathSection != mathSave) meta.mathSection.setOwned(mathSection);
  return out;
}

void Parser::reformatAll(int reformatFlag) {
  if (reformatFlag <= 0) return;
  const StmtId total = db_.numStatements;
  StmtId curStmt = 1;
  if (reformatFlag == 2) {
    if (db_.proofDiscouragedMarkup.empty()) {
      db_.proofDiscouragedMarkup = kProofDiscouragedMarkup;
      db_.usageDiscouragedMarkup = kUsageDiscouragedMarkup;
    }
    std::vector<StmtId> apStmts;
    apStmts.reserve(static_cast<std::size_t>(total) / 4);
    for (StmtId i = 1; i <= total; ++i) {
      const char t = db_.statements[static_cast<std::size_t>(i)].type;
      if (t == kStmtA || t == kStmtP) apStmts.push_back(i);
    }
    const unsigned hc = std::thread::hardware_concurrency();
    const std::size_t numWorkers =
        std::max<std::size_t>(1, std::min<std::size_t>(hc ? hc : 1, 8));
    if (numWorkers > 1 && apStmts.size() >= 128) {
      constexpr std::size_t kWindow = 1024;
      const std::size_t nW =
          std::min<std::size_t>(numWorkers, (apStmts.size() + 63) / 64);
      std::vector<std::string> winBuf[2];
      winBuf[0].resize(kWindow);
      winBuf[1].resize(kWindow);

      struct RewrapPool {
        std::vector<std::thread> threads;
        std::mutex mu;
        std::condition_variable cvStart;
        std::condition_variable cvDone;
        uint64_t epoch = 0;
        std::size_t doneCount = 0;
        std::size_t nWorkers = 0;
        std::size_t wStart = 0;
        std::size_t wLen = 0;
        int bufIdx = 0;
        bool stop = false;

        ~RewrapPool() {
          {
            std::lock_guard<std::mutex> lk(mu);
            stop = true;
            ++epoch;
          }
          cvStart.notify_all();
          for (std::thread& th : threads) {
            if (th.joinable()) th.join();
          }
        }

        void launch(std::size_t start, std::size_t len, int buf) {
          {
            std::lock_guard<std::mutex> lk(mu);
            wStart = start;
            wLen = len;
            bufIdx = buf;
            doneCount = 0;
            ++epoch;
          }
          cvStart.notify_all();
        }

        void waitDone() {
          std::unique_lock<std::mutex> lk(mu);
          cvDone.wait(lk, [&]() { return doneCount == nWorkers; });
        }
      } pool;
      pool.nWorkers = nW;
      pool.threads.reserve(nW);
      for (std::size_t wi = 0; wi < nW; ++wi) {
        pool.threads.emplace_back([&, wi]() {
          ConsoleIO tmpIo;
          tmpIo.screenWidth = io_.screenWidth;
          tmpIo.outputToString = true;
          Parser tmpParser(db_, tmpIo);
          std::string labelBuf;
          std::string tmpBuf;
          uint64_t myEpoch = 0;
          for (;;) {
            std::size_t wStart = 0;
            std::size_t wLen = 0;
            int bufIdx = 0;
            {
              std::unique_lock<std::mutex> lk(pool.mu);
              pool.cvStart.wait(lk, [&]() { return pool.epoch != myEpoch; });
              myEpoch = pool.epoch;
              if (pool.stop) return;
              wStart = pool.wStart;
              wLen = pool.wLen;
              bufIdx = pool.bufIdx;
            }
            // Contiguous slice per worker avoids false sharing and keeps full-window buffers on the same thread arena.
            const std::size_t tBeg = (wi * wLen) / nW;
            const std::size_t tEnd = ((wi + 1) * wLen) / nW;
            auto& curWin = winBuf[bufIdx];
            for (std::size_t slot = tBeg; slot < tEnd; ++slot) {
              std::string& dst = curWin[slot];
              dst.clear();
              const StmtId stmt = apStmts[wStart + slot];
              const Statement& st = db_.statements[static_cast<std::size_t>(stmt)];
              const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(stmt)];
              const long indent = 2 + 2 * st.scope;
              std::string_view lv = meta.labelSection.view(db_.sourceBuf);
              if (lv.find('\t') != std::string_view::npos) {
                labelBuf = edit(lv, EditFlags::kUntab);
              } else {
                labelBuf.assign(lv.data(), lv.size());
              }
              tmpBuf.clear();
              tmpBuf.reserve(labelBuf.size());
              int nlRun = 0;
              for (char c : labelBuf) {
                if (c == '\n') {
                  while (!tmpBuf.empty() && tmpBuf.back() == ' ') tmpBuf.pop_back();
                  if (++nlRun <= 3) tmpBuf.push_back(c);
                } else {
                  nlRun = 0;
                  tmpBuf.push_back(c);
                }
              }
              labelBuf.swap(tmpBuf);
              const long cStart = rinstr(labelBuf, "$(");
              const long cEnd = rinstr(labelBuf, "$)") + 1;
              if (cEnd < cStart) continue;  // let serial path report bug(1725)
              std::string comment = (cStart != 0)
                                        ? seg(labelBuf, cStart, cEnd)
                                        : "$( PLEASE PUT DESCRIPTION HERE. $)";
              if (comment.find("<HTML>") != std::string::npos) continue;
              comment = tmpParser.rewrapComment(comment);
              tmpBuf.clear();
              tmpBuf.reserve(comment.size() + 32);
              for (std::size_t i = 0; i < comment.size(); ++i) {
                tmpBuf.push_back(comment[i]);
                if (comment[i] == '\n') {
                  std::size_t k = i + 1;
                  while (k < comment.size() && comment[k] == ' ') ++k;
                  if (k < comment.size() && comment[k] != '\n') {
                    tmpBuf.append(static_cast<std::size_t>(indent + 3), ' ');
                  }
                  i = k - 1;
                }
              }
              comment.swap(tmpBuf);
              tmpIo.printString.clear();
              tmpIo.printLongLine(space(indent) + comment, space(indent + 3), " ");
              for (std::size_t i = 2; i + 2 < tmpIo.printString.size(); ++i) {
                if (tmpIo.printString[i] == kAscii4) tmpIo.printString[i] = ' ';
              }
              dst.assign(tmpIo.printString.data(), tmpIo.printString.size());
              tmpIo.printString.clear();
            }
            {
              std::lock_guard<std::mutex> lk(pool.mu);
              if (++pool.doneCount == pool.nWorkers) {
                pool.cvDone.notify_one();
              }
            }
          }
        });
      }

      // Pipeline window w+1 parallel rewrap with window w serial outputStatement.
      const std::size_t firstLen = std::min(kWindow, apStmts.size());
      pool.launch(0, firstLen, 0);
      std::size_t apPos = 0;
      for (std::size_t w = 0, wStart = 0; wStart < apStmts.size(); ++w, wStart += kWindow) {
        const std::size_t wEnd = std::min(wStart + kWindow, apStmts.size());
        const int curBuf = static_cast<int>(w & 1U);
        pool.waitDone();
        if (wEnd < apStmts.size()) {
          const std::size_t nextLen = std::min(kWindow, apStmts.size() - wEnd);
          pool.launch(wEnd, nextLen, 1 - curBuf);
        }
        const StmtId endStmt = apStmts[wEnd - 1];
        const auto& curWin = winBuf[curBuf];
        for (; curStmt <= endStmt; ++curStmt) {
          std::string_view pw;
          if (apPos < wEnd && curStmt == apStmts[apPos]) {
            pw = curWin[apPos - wStart];
            ++apPos;
          }
          (void)outputStatement(curStmt, reformatFlag, false, pw);
        }
      }
    }
  }

  for (; curStmt <= total + 1; ++curStmt) {
    (void)outputStatement(curStmt, reformatFlag, false, {});
  }
}

bool Parser::writeSourceToFile(std::FILE* fp) const {
  bool sawInclude = (db_.includeCalls.size() > 1);
  const std::string_view src = db_.sourceBuf;
  for (StmtId stmt = 1; stmt <= db_.numStatements + 1; ++stmt) {
    const Statement& st = db_.statements[static_cast<std::size_t>(stmt)];
    const StatementMeta& m = db_.stmtMeta[static_cast<std::size_t>(stmt)];
    const std::string_view lv = m.labelSection.view(src);
    if (!lv.empty()) {
      if (!sawInclude && lv.find("$[") != std::string_view::npos) sawInclude = true;
      std::fwrite(lv.data(), 1, lv.size(), fp);
    }
    if (st.type == kStmtIllegal) continue;
    const char hdr[2] = {'$', st.type};
    std::fwrite(hdr, 1, 2, fp);
    if (st.type == kStmtLb || st.type == kStmtRb) continue;
    const std::string_view mv = m.mathSection.view(src);
    if (!mv.empty()) std::fwrite(mv.data(), 1, mv.size(), fp);
    if (st.type == kStmtP) {
      std::fwrite("$=", 1, 2, fp);
      const std::string_view pv = m.proofSection.view(src);
      if (!pv.empty()) std::fwrite(pv.data(), 1, pv.size(), fp);
    }
    std::fwrite("$.", 1, 2, fp);
  }
  return sawInclude;
}

std::string Parser::writeSourceToBuffer() const {
  std::size_t total = 0;
  for (StmtId stmt = 1; stmt <= db_.numStatements + 1; ++stmt) {
    const Statement& st = db_.statements[static_cast<std::size_t>(stmt)];
    const StatementMeta& m = db_.stmtMeta[static_cast<std::size_t>(stmt)];
    total += m.labelSection.length + m.mathSection.length + m.proofSection.length;
    if (st.type == kStmtLb || st.type == kStmtRb) total += 2;
    else if (st.type == kStmtP) total += 6;
    else if (st.type != kStmtIllegal) total += 4;
  }

  std::string buf;
  buf.reserve(total);
  const std::string_view src = db_.sourceBuf;
  for (StmtId stmt = 1; stmt <= db_.numStatements + 1; ++stmt) {
    const Statement& st = db_.statements[static_cast<std::size_t>(stmt)];
    const StatementMeta& m = db_.stmtMeta[static_cast<std::size_t>(stmt)];
    buf += m.labelSection.view(src);
    if (st.type == kStmtIllegal) continue;
    buf.push_back('$');
    buf.push_back(st.type);
    if (st.type == kStmtLb || st.type == kStmtRb) continue;
    buf += m.mathSection.view(src);
    if (st.type == kStmtP) {
      buf += "$=";
      buf += m.proofSection.view(src);
    }
    buf += "$.";
  }
  return buf;
}

void Parser::writeSplitSource(std::string& fileBuf, const std::string& fileName,
                              const std::string& rootDir, const std::string& outputFn,
                              bool noVersioning, bool noDelete) {
  std::size_t startOffset = 0;
  const std::string fileNameWithPath = rootDir + fileName;

  while (true) {
    InclusionInfo inc = getNextInclusion(fileBuf, startOffset);
    if (inc.cmdType == 'N') {
      bool writeFlag = (fileName == outputFn);
      if (!writeFlag) {
        auto existing = io_.readFileToString(fileNameWithPath, false);
        if (!existing.has_value()) {
          const std::string bak = fileNameWithPath + "~1";
          auto existingBak = io_.readFileToString(bak, false);
          if (!existingBak.has_value() || *existingBak != fileBuf) {
            writeFlag = true;
          } else {
            io_.print("Recovering \"%s\" from \"%s\"...\n", fileNameWithPath.c_str(), bak.c_str());
            std::rename(bak.c_str(), fileNameWithPath.c_str());
          }
        } else if (*existing != fileBuf) {
          writeFlag = true;
        } else {
          io_.print("Content of \"%s\" did not change.\n", fileNameWithPath.c_str());
        }
      }
      if (writeFlag) {
        std::FILE* fp = io_.fSafeOpen(fileNameWithPath, "w", false);
        if (!fp) {
          io_.print("?Error: couldn't create the file \"%s\"\n", fileNameWithPath.c_str());
          io_.printRaw("  Make sure any directories needed have been created.\n");
          io_.printRaw("  Try WRITE SOURCE without / SPLIT to recover your work.\n");
        } else {
          io_.print("Writing \"%s\"...\n", fileNameWithPath.c_str());
          std::fwrite(fileBuf.data(), 1, fileBuf.size(), fp);
          std::fclose(fp);
        }
      }
      break;
    } else if (inc.cmdType == 'S') {
      const std::string repl = "$[ " + inc.fileName + " $]";
      const std::size_t p1 = static_cast<std::size_t>(inc.cmdPos1 - 1);
      const std::size_t p2 = static_cast<std::size_t>(inc.cmdPos2 - 1);
      fileBuf.replace(p1, p2 - p1, repl);
      startOffset = p1 + repl.size();
    } else if (inc.cmdType == 'B') {
      const std::string repl = "$[ " + inc.fileName + " $]";
      const std::size_t p1 = static_cast<std::size_t>(inc.cmdPos1 - 1);
      const std::size_t p2 = static_cast<std::size_t>(inc.cmdPos2 - 1);
      const std::size_t e1 = static_cast<std::size_t>(inc.endPos1 - 1);
      const std::size_t e2 = static_cast<std::size_t>(inc.endPos2 - 1);
      std::string includeBuf = fileBuf.substr(p2, e1 - p2);
      fileBuf.replace(p1, e2 - p1, repl);
      startOffset = p1 + repl.size();
      writeSplitSource(includeBuf, inc.fileName, rootDir, outputFn, noVersioning, noDelete);
    } else if (inc.cmdType == 'E') {
      io_.print("?Unterminated \"$( Begin $[...\" inclusion markup in \"%s\".",
                fileNameWithPath.c_str());
      startOffset = static_cast<std::size_t>(inc.cmdPos2 - 1);
    } else {
      io_.bug(1753);
      break;
    }
  }
}

void Parser::deleteSplits(std::string_view fileBuf, const std::string& rootDir, bool noVersioning) {
  std::size_t startOffset = 0;
  while (true) {
    InclusionInfo inc = getNextInclusion(fileBuf, startOffset);
    if (inc.cmdType == 'B') {
      const std::string path = rootDir + inc.fileName;
      std::FILE* fp = std::fopen(path.c_str(), "r");
      if (fp) {
        std::fclose(fp);
        if (noVersioning) io_.print("Deleting \"%s\"...\n", path.c_str());
        else io_.print("Renaming \"%s\" to \"%s~1\"...\n", path.c_str(), path.c_str());
        (void)io_.fSafeOpen(path, "d", noVersioning);
      }
      startOffset = static_cast<std::size_t>(inc.cmdPos2 - 1);
    } else if (inc.cmdType == 'N') {
      break;
    } else if (inc.cmdType == 'S' || inc.cmdType == 'E') {
      startOffset = static_cast<std::size_t>(inc.cmdPos2 - 1);
    } else {
      io_.bug(1755);
      break;
    }
  }
}

}  // namespace mm
