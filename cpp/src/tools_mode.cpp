#include "tools_mode.hpp"

#include <algorithm>
#include <cstdio>
#include <cstring>
#include <deque>
#include <string>
#include <string_view>
#include <vector>

#include "help.hpp"
#include "str_util.hpp"

namespace mm {
namespace {

// Set to 79, 80, etc. - length of line after tag is added.
constexpr long kReviseLineLength = 80;

constexpr std::string_view kDelStartTag = "/******* Start of deleted section *******";
constexpr std::string_view kDelEndTag = "******* End of deleted section *******/";

struct FileGuard {
  std::FILE* fp = nullptr;
  FileGuard() = default;
  explicit FileGuard(std::FILE* f) noexcept : fp(f) {}
  ~FileGuard() { close(); }

  FileGuard(const FileGuard&) = delete;
  FileGuard& operator=(const FileGuard&) = delete;
  FileGuard(FileGuard&& other) noexcept : fp(other.fp) { other.fp = nullptr; }
  FileGuard& operator=(FileGuard&& other) noexcept {
    if (this != &other) {
      close();
      fp = other.fp;
      other.fp = nullptr;
    }
    return *this;
  }

  void close() noexcept {
    if (fp != nullptr) {
      std::fclose(fp);
      fp = nullptr;
    }
  }
  std::FILE* get() const noexcept { return fp; }
  explicit operator bool() const noexcept { return fp != nullptr; }
};

// Reads one line of arbitrary length from stream (without trailing '\n').
// Matches linput() in src/mmvstr.c, including safe handling of embedded NUL bytes.
bool readLine(std::FILE* stream, std::string& target) {
  char buf[10001];
  bool gotAny = false;
  bool eolFound = false;
  target.clear();
  while (!eolFound && std::fgets(buf, static_cast<int>(sizeof(buf)), stream) != nullptr) {
    // Use strlen so a leading NUL byte yields len == 0 and never underflows len - 1.
    const std::size_t len = std::strlen(buf);
    eolFound = (len > 0 && buf[len - 1] == '\n');
    if (eolFound) {
      target.append(buf, len - 1);
    } else {
      target.append(buf, len);
    }
    gotAny = true;
  }
  return gotAny;
}

std::string normalizeOutputFileName(const std::string& inName, ConsoleIO& io) {
  if (inName.size() >= 2 && inName[inName.size() - 2] == '~') {
    std::string outName = inName.substr(0, inName.size() - 2);
    io.print("The output file will be called %s.\n", outName.c_str());
    return outName;
  }
  return inName;
}

// Strip any old tag from line and put new tag on it (from src/mmword.c).
std::string stripAndTag(std::string_view line, std::string_view tag,
                        bool tagBlankLines, ConsoleIO* io) {
  std::string line1 = edit(line, EditFlags::kDiscardTrailingBlanks | EditFlags::kUntab);

  // Get last comment on line.
  long i = 0;
  while (true) {
    const long j = instr(i + 1, line1, "/*");
    if (j == 0) break;
    i = j;
  }
  if (i > 0) {
    const long j = instr(i, line1, "*/");
    if (j == static_cast<long>(line1.size()) - 1) {
      const std::string_view comment = segView(line1, i + 2, j - 1);
      bool validTag = true;
      for (char ch : comment) {
        if (std::string_view(" 1234567890#").find(ch) == std::string_view::npos) {
          validTag = false;
          break;
        }
      }
      if (validTag) {
        line1 = edit(leftView(line1, i - 1), EditFlags::kDiscardTrailingBlanks);
      }
    }
  }

  // Count blank lines concatenated to the beginning of this line.
  std::size_t n = 0;
  while (n < line1.size() && line1[n] == '\n') ++n;

  // Add the tag.
  if (!tag.empty()) {
    const long bodyLen = static_cast<long>(line1.size() - n);
    const long targetLen = kReviseLineLength - 1 - static_cast<long>(tag.size());
    if (bodyLen < targetLen) {
      line1.append(static_cast<std::size_t>(targetLen - bodyLen), ' ');
    }
    line1.push_back(' ');
    line1.append(tag);
    if (static_cast<long>(line1.size() - n) > kReviseLineLength && io != nullptr) {
      io->print("Warning: The following line has > %ld characters after tag is added:\n",
                kReviseLineLength);
      io->print("%s\n", line1.c_str());
    }
  }

  // Add tags to blank lines if tagBlankLines is set.
  if (tagBlankLines && n > 0) {
    std::string body = line1.substr(n);
    std::string prefix;
    const long pad = kReviseLineLength - static_cast<long>(tag.size());
    for (std::size_t k = 0; k < n; ++k) {
      if (pad > 0) prefix.append(static_cast<std::size_t>(pad), ' ');
      prefix.append(tag);
      prefix.push_back('\n');
    }
    line1 = prefix + body;
  }

  return line1;
}

std::string stripShortTagComments(std::string s) {
  while (true) {
    const long i = instr(1, s, "/*");
    if (i == 0) break;
    const long i2 = instr(i + 2, s, "*/");
    if (i2 == 0) break;
    const long i3 = instr(i + 2, s, "/*");
    if (i3 != 0 && i3 < i2) break;  // Nested comment
    if (i2 - i > 7) break;          // Only ignore short comments (tags)
    s = left(s, i - 1) + right(s, i2 + 2);
  }
  return s;
}

// Return 0 if difference lines are the same, non-zero otherwise.
bool revLinesDiffer(std::string_view s1, std::string_view s2) {
  std::string t1 = edit(s1, EditFlags::kDiscardAllBlanks | EditFlags::kDiscardCtrl);
  std::string t2 = edit(s2, EditFlags::kDiscardAllBlanks | EditFlags::kDiscardCtrl);
  t1 = stripShortTagComments(std::move(t1));
  t2 = stripShortTagComments(std::move(t2));
  return t1 != t2;
}

struct RevLine {
  std::string text;
  bool isEof = false;

  bool sameAs(const RevLine& other) const {
    if (isEof || other.isEof) return isEof == other.isEof;
    return !revLinesDiffer(text, other.text);
  }
};

struct ReviseState {
  std::FILE* f1 = nullptr;
  std::FILE* f2 = nullptr;
  std::FILE* f3 = nullptr;
  std::string addTag;
  std::string delStartCompact;
  std::string delEndCompact;
  long addTagRev = 0;
  bool eof1 = false;
  bool eof2 = false;
  RevLine l1;
  RevLine l2;
  std::vector<RevLine> line1;
  std::vector<RevLine> line2;
  std::deque<RevLine> reserve1;
  std::deque<RevLine> reserve2;
  ConsoleIO& io;

  ReviseState(std::FILE* fp1, std::FILE* fp2, std::FILE* fp3,
              std::string_view tag, ConsoleIO& console)
      : f1(fp1),
        f2(fp2),
        f3(fp3),
        addTag(tag),
        delStartCompact(edit(kDelStartTag, EditFlags::kDiscardAllBlanks)),
        delEndCompact(edit(kDelEndTag, EditFlags::kDiscardAllBlanks)),
        addTagRev(getRevision(tag)),
        io(console) {
    l1.isEof = true;
    l2.isEof = true;
  }

  // Subroutine: get next l1 from original file (gosub_7320 in src/mmword.c).
  void nextL1() {
    if (!reserve1.empty()) {
      l1 = std::move(reserve1.front());
      reserve1.pop_front();
      return;
    }
    if (eof1) {
      l1 = RevLine{"", true};
      return;
    }
    std::string pendingBlanks;
    std::string raw;
    while (true) {
      if (!readLine(f1, raw)) {
        eof1 = true;
        l1 = RevLine{"", true};
        return;
      }
      raw = edit(raw, EditFlags::kDiscardCtrl | EditFlags::kDiscardTrailingBlanks |
                          EditFlags::kUntab);
      if (raw.empty()) {
        pendingBlanks.push_back('\n');
        continue;
      }
      l1 = RevLine{pendingBlanks + raw, false};
      return;
    }
  }

  // Subroutine: get next l2 from edited file (gosub_7330 in src/mmword.c).
  void nextL2() {
    if (!reserve2.empty()) {
      l2 = std::move(reserve2.front());
      reserve2.pop_front();
      return;
    }
    if (eof2) {
      l2 = RevLine{"", true};
      return;
    }
    std::string pendingBlanks;
    std::string raw;
    bool stripDeletedSectionMode = false;
    while (true) {
      if (!readLine(f2, raw)) {
        eof2 = true;
        l2 = RevLine{"", true};
        return;
      }
      raw = edit(raw, EditFlags::kDiscardCtrl | EditFlags::kDiscardTrailingBlanks |
                          EditFlags::kUntab);
      const std::string compact =
          edit(raw, EditFlags::kDiscardAllBlanks | EditFlags::kDiscardCtrl);
      if (startsWith(compact, delStartCompact) && getRevision(raw) == addTagRev) {
        stripDeletedSectionMode = true;
        continue;
      }
      if (stripDeletedSectionMode) {
        if (startsWith(compact, delEndCompact) && getRevision(raw) == addTagRev) {
          stripDeletedSectionMode = false;
        }
        continue;
      }
      if (getRevision(raw) == addTagRev) {
        raw = stripAndTag(raw, "", false, &io);
      }
      if (raw.empty()) {
        pendingBlanks.push_back('\n');
        continue;
      }
      l2 = RevLine{pendingBlanks + raw, false};
      return;
    }
  }

  void run(long m) {
    if (m < 1) m = 1;

    while (true) {
      if (l1.sameAs(l2)) {
        if (!l2.isEof) {
          std::fprintf(f3, "%s\n", l2.text.c_str());
        }
        nextL1();
        nextL2();
        if (l1.isEof && l2.isEof) {
          return;
        }
        continue;
      }

      // Start of a difference section.
      line1.clear();
      line2.clear();
      line1.push_back(l1);
      line2.push_back(l2);
      for (long i0 = 1; i0 < m; ++i0) {
        nextL1();
        line1.push_back(l1);
      }
      for (long i0 = 1; i0 < m; ++i0) {
        nextL2();
        line2.push_back(l2);
      }

      long i1 = m - 1;
      long i2 = m - 1;
      long matchEnd = 0;
      bool matchedInFile1 = false;

      // Modified DEC FILCOM.BAS compare loop.
      while (true) {
        nextL1();
        ++i1;
        line1.push_back(l1);

        long t = 0;
        long i = 0;
        bool found = false;
        while (i <= i2 - m + 1) {
          RevLine& a = line1[static_cast<std::size_t>(i1 + t - m + 1)];
          RevLine& b = line2[static_cast<std::size_t>(i + t)];
          if (!a.sameAs(b)) {
            t = 0;
            ++i;
          } else {
            // Ensure edited version is used for final output.
            a = b;
            ++t;
            if (t == m) {
              matchEnd = i + m - 1;
              matchedInFile1 = true;
              found = true;
              break;
            }
          }
        }
        if (found) break;

        nextL2();
        ++i2;
        line2.push_back(l2);

        t = 0;
        i = 0;
        while (i <= i1 - m + 1) {
          RevLine& a = line1[static_cast<std::size_t>(i + t)];
          RevLine& b = line2[static_cast<std::size_t>(i2 + t - m + 1)];
          if (!a.sameAs(b)) {
            t = 0;
            ++i;
          } else {
            a = b;
            ++t;
            if (t == m) {
              matchEnd = i + m - 1;
              matchedInFile1 = false;
              found = true;
              break;
            }
          }
        }
        if (found) break;
      }

      if (matchedInFile1) {
        for (long j = i2; j >= matchEnd + 1; --j) {
          reserve2.push_front(std::move(line2[static_cast<std::size_t>(j)]));
        }
        i2 = matchEnd;
      } else {
        for (long j = i1; j >= matchEnd + 1; --j) {
          reserve1.push_front(std::move(line1[static_cast<std::size_t>(j)]));
        }
        i1 = matchEnd;
      }

      // Emit deleted lines from original file.
      bool printedAtLeastOne = false;
      std::string blanksPrefix;
      for (long i = 0; i <= i1 - m; ++i) {
        RevLine& cur = line1[static_cast<std::size_t>(i)];
        if (!cur.isEof) {
          if (!printedAtLeastOne) {
            printedAtLeastOne = true;
            while (!cur.text.empty() && cur.text.front() == '\n') {
              std::fprintf(f3, "\n");
              cur.text.erase(0, 1);
            }
            std::size_t sp = 0;
            while (sp < cur.text.size() && cur.text[sp] == ' ') ++sp;
            blanksPrefix.assign(sp, ' ');
            const std::string header =
                stripAndTag(blanksPrefix + std::string(kDelStartTag), addTag, false, &io);
            std::fprintf(f3, "%s\n", header.c_str());
          }
          std::fprintf(f3, "%s\n", cur.text.c_str());
        }
      }
      if (printedAtLeastOne) {
        const std::string footer =
            stripAndTag(blanksPrefix + std::string(kDelEndTag), addTag, false, &io);
        std::fprintf(f3, "%s\n", footer.c_str());
      }

      // Emit tagged edited lines.
      for (long i = 0; i <= i1 - m; ++i) {
        if (i <= i2 - m) {
          const RevLine& cur = line2[static_cast<std::size_t>(i)];
          if (!cur.isEof) {
            const std::string tagged = stripAndTag(cur.text, addTag, i != 0, &io);
            std::fprintf(f3, "%s\n", tagged.c_str());
          }
        }
      }
      for (long i = i1 - m + 1; i <= i2 - m; ++i) {
        const RevLine& cur = line2[static_cast<std::size_t>(i)];
        if (!cur.isEof) {
          const std::string tagged = stripAndTag(cur.text, addTag, i != 0, &io);
          std::fprintf(f3, "%s\n", tagged.c_str());
        }
      }

      // Emit matching synchronization lines.
      for (long i = 0; i <= m - 1; ++i) {
        const RevLine& cur = line1[static_cast<std::size_t>(i1 - m + 1 + i)];
        if (!cur.isEof) {
          std::fprintf(f3, "%s\n", cur.text.c_str());
        }
      }

      l1 = RevLine{"", true};
      l2 = RevLine{"", true};
    }
  }
};

enum class LineCmdMode {
  None,
  Add,
  Delete,
  Clean,
  Substitute,
  Swap,
  Insert,
  Break,
  Build,
  Match,
  Right,
  Tag,
};

enum class WholeFileMode {
  None,
  Sort,
  Unduplicate,
  Duplicate,
  Unique,
  Reverse,
};

long parseCleanFlags(std::string_view spec) {
  const std::string upper = toUpperAscii(spec);
  long flags = 0;
  if (upper.find('P') != std::string::npos) flags += EditFlags::kClearParity;
  if (upper.find('D') != std::string::npos) flags += EditFlags::kDiscardAllBlanks;
  if (upper.find('G') != std::string::npos) flags += EditFlags::kDiscardCtrl;
  if (upper.find('B') != std::string::npos) flags += EditFlags::kDiscardLeadingBlanks;
  if (upper.find('R') != std::string::npos) flags += EditFlags::kReduceBlanks;
  if (upper.find('C') != std::string::npos) flags += EditFlags::kUpperCase;
  if (upper.find('E') != std::string::npos) flags += EditFlags::kDiscardTrailingBlanks;
  if (upper.find('Q') != std::string::npos) flags += EditFlags::kPreserveQuotes;
  if (upper.find('L') != std::string::npos) flags += EditFlags::kLowerCase;
  if (upper.find('T') != std::string::npos) flags += EditFlags::kTab;
  if (upper.find('U') != std::string::npos) flags += EditFlags::kUntab;
  if (upper.find('V') != std::string::npos) flags += EditFlags::kScreenGraphics;
  return flags;
}

void runLineCommand(LineCmdMode mode, ConsoleIO& io, CommandLine& cli) {
  FileGuard f1(io.fSafeOpen(cli.fullArg[1], "r", false));
  if (!f1) return;

  long maxLen = 0;
  if (mode == LineCmdMode::Right) {
    std::string line;
    while (readLine(f1.get(), line)) {
      if (static_cast<long>(line.size()) > maxLen) {
        maxLen = static_cast<long>(line.size());
      }
    }
    std::rewind(f1.get());
  }

  const std::string outName = normalizeOutputFileName(cli.fullArg[1], io);
  const std::string tmpName = io.getTmpName("zz~tools");
  FileGuard f2(io.fSafeOpen(tmpName, "w", false));
  if (!f2) return;

  long lines = 0;
  long changedLines = 0;
  long firstChangedLine = 0;
  long twoMatches = 0;
  bool changedFlag = false;
  bool outMsgFlag = false;

  std::string summaryLine;
  std::string buildBuf;
  std::string bufferedLine;
  bool hasBufferedLine = false;

  // Mode-specific setup.
  long cleanFlags = 0;
  std::string substNewStr;
  long substOccur = 1;  // -1 = ALL
  bool substJoinLines = false;
  long insertCol = 1;
  std::string tagStartMatch;
  std::string tagEndMatch;
  long tagStartCount = 1;
  long tagEndCount = 1;
  long tagStartCounter = 0;
  long tagEndCounter = 0;

  switch (mode) {
    case LineCmdMode::Tag:
      tagStartMatch = cli.fullArg[4];
      tagStartCount = static_cast<long>(val(cli.fullArg[5]));
      if (tagStartCount == 0) tagStartCount = 1;
      tagEndMatch = cli.fullArg[6];
      tagEndCount = static_cast<long>(val(cli.fullArg[7]));
      if (tagEndCount == 0) tagEndCount = 1;
      break;
    case LineCmdMode::Clean:
      cleanFlags = parseCleanFlags(cli.fullArg[2]);
      break;
    case LineCmdMode::Substitute:
      substNewStr = cli.fullArg[3];
      if (!cli.fullArg[4].empty() &&
          (cli.fullArg[4][0] == 'A' || cli.fullArg[4][0] == 'a')) {
        substOccur = -1;
      } else {
        substOccur = static_cast<long>(val(cli.fullArg[4]));
        if (substOccur == 0) substOccur = 1;
      }
      if (cli.fullArg[2].find("\\n") != std::string::npos) {
        substJoinLines = true;
        substOccur = 1;
      }
      if (cli.fullArg[3] == "\\n") {
        substNewStr = "\n";
      }
      break;
    case LineCmdMode::Insert:
      insertCol = static_cast<long>(val(cli.fullArg[3]));
      break;
    case LineCmdMode::Break:
    case LineCmdMode::Build:
    case LineCmdMode::Match:
      outMsgFlag = true;
      break;
    default:
      break;
  }

  std::string str1;
  while (true) {
    if (hasBufferedLine) {
      str1 = std::move(bufferedLine);
      bufferedLine.clear();
      hasBufferedLine = false;
    } else {
      if (!readLine(f1.get(), str1)) break;
    }
    ++lines;
    const long oldChangedLines = changedLines;
    std::string str2 = str1;
    bool emitMatch = true;

    switch (mode) {
      case LineCmdMode::Add:
        str2 = cli.fullArg[2] + str1 + cli.fullArg[3];
        if (str1 != str2) ++changedLines;
        break;

      case LineCmdMode::Tag:
        if (tagStartCounter < tagStartCount) {
          if (tagStartMatch.empty() || instr(1, str1, tagStartMatch) != 0) {
            ++tagStartCounter;
          }
        }
        if (tagStartCounter == tagStartCount && tagEndCounter < tagEndCount) {
          str2 = cli.fullArg[2] + str1 + cli.fullArg[3];
          if (str1 != str2) ++changedLines;
          if (tagEndMatch.empty() || instr(1, str1, tagEndMatch) != 0) {
            ++tagEndCounter;
          }
        }
        break;

      case LineCmdMode::Delete: {
        const std::string& startStr = cli.fullArg[2];
        const std::string& endStr = cli.fullArg[3];
        const long p1 = startStr.empty() ? 1 : instr(1, str1, startStr);
        const long p2 = endStr.empty()
                            ? (static_cast<long>(str1.size()) + 1)
                            : (p1 > 0 ? instr(p1, str1, endStr) : 0);
        if (p1 != 0 && p2 != 0) {
          str2 = left(str1, p1 - 1) +
                 right(str1, p2 + static_cast<long>(endStr.size()));
          ++changedLines;
        }
        break;
      }

      case LineCmdMode::Clean:
        if (cleanFlags != 0) {
          str2 = edit(str1, cleanFlags);
          if (str1 != str2) ++changedLines;
        }
        break;

      case LineCmdMode::Substitute: {
        const std::string& oldStr = cli.fullArg[2];
        const std::string& reqMatch = cli.fullArg[5];
        bool doSubst = !oldStr.empty();
        if (doSubst && !reqMatch.empty() && instr(1, str2, reqMatch) == 0) {
          doSubst = false;
        }
        if (substJoinLines && doSubst) {
          std::string nextLine;
          if (readLine(f1.get(), nextLine)) {
            std::string joined = str1 + "\\n" + nextLine;
            if (instr(1, joined, oldStr) != 0) {
              str2 = std::move(joined);
            } else {
              bufferedLine = std::move(nextLine);
              hasBufferedLine = true;
              doSubst = false;
            }
          } else {
            io.print("Warning: file %s has an odd number of lines\n", cli.fullArg[1].c_str());
          }
        }
        long p = 0;
        long p1 = 0;
        while (doSubst) {
          p1 = instr(p1 + 1, str2, oldStr);
          if (p1 == 0) break;
          ++p;
          if (p == substOccur || substOccur == -1) {
            str2 = left(str2, p1 - 1) + substNewStr +
                   right(str2, p1 + static_cast<long>(oldStr.size()));
            if (!substNewStr.empty() && substNewStr[0] == '\n') {
              ++lines;
              ++changedLines;
            }
            p1 = p1 + static_cast<long>(substNewStr.size()) - 1;
            if (substOccur != -1) break;
          }
        }
        if (str1 != str2) ++changedLines;
        break;
      }

      case LineCmdMode::Swap: {
        const std::string& midStr = cli.fullArg[2];
        if (!midStr.empty()) {
          const long p1 = instr(1, str1, midStr);
          if (p1 != 0) {
            if (instr(p1 + 1, str1, midStr) != 0) ++twoMatches;
            str2 = right(str1, p1 + static_cast<long>(midStr.size())) +
                   midStr + left(str1, p1 - 1);
            if (str1 != str2) ++changedLines;
          }
        }
        break;
      }

      case LineCmdMode::Insert:
        if (static_cast<long>(str2.size()) < insertCol - 1) {
          str2.append(static_cast<std::size_t>(insertCol - 1 - static_cast<long>(str2.size())),
                      ' ');
        }
        str2 = left(str2, insertCol - 1) + cli.fullArg[2] + right(str2, insertCol);
        if (str1 != str2) ++changedLines;
        break;

      case LineCmdMode::Break: {
        ++changedLines;
        const std::string& delims = cli.fullArg[2];
        for (char dch : delims) {
          if (dch == '\0') continue;
          const std::string dstr(1, dch);
          long p = 0;
          while (true) {
            p = instr(p + 1, str2, dstr);
            if (p == 0) break;
            str2 = left(str2, p - 1) + " " + mid(str2, p, 1) + " " + right(str2, p + 1);
            // Skip past inserted spaces so space-as-delimiter doesn't loop forever.
            p += 2;
          }
        }
        str2 = edit(str2, EditFlags::kDiscardLeadingBlanks | EditFlags::kReduceBlanks |
                              EditFlags::kDiscardTrailingBlanks);
        for (char& ch : str2) {
          if (ch == ' ') {
            ch = '\n';
            ++changedLines;
          }
        }
        if (str2.empty()) --changedLines;
        break;
      }

      case LineCmdMode::Build:
        if (!str2.empty()) {
          if (buildBuf.empty()) {
            buildBuf = str2;
          } else if (static_cast<long>(buildBuf.size() + str2.size()) > 72) {
            buildBuf += "\n" + str2;
            ++changedLines;
          } else {
            buildBuf += " " + str2;
          }
          const std::size_t nl = buildBuf.find('\n');
          if (nl != std::string::npos) {
            str2 = buildBuf.substr(0, nl);
            buildBuf.erase(0, nl + 1);
          } else {
            str2.clear();
          }
        }
        break;

      case LineCmdMode::Match: {
        const std::string& needle = cli.fullArg[2];
        bool matched = needle.empty() ? !str1.empty() : (instr(1, str1, needle) != 0);
        if (!cli.fullArg[3].empty() &&
            (cli.fullArg[3][0] == 'n' || cli.fullArg[3][0] == 'N')) {
          matched = !matched;
        }
        emitMatch = matched;
        if (matched) ++changedLines;
        break;
      }

      case LineCmdMode::Right: {
        const long pad = maxLen - static_cast<long>(str2.size());
        if (pad > 0) str2 = space(pad) + str2;
        if (str1 != str2) ++changedLines;
        break;
      }

      case LineCmdMode::None:
        break;
    }

    if (lines == 1) summaryLine = left(str2, 79);
    if (oldChangedLines != changedLines && !changedFlag) {
      changedFlag = true;
      summaryLine = left(str2, 79);
      firstChangedLine = lines;
      if ((mode == LineCmdMode::Substitute && !substNewStr.empty() && substNewStr[0] == '\n') ||
          mode == LineCmdMode::Build) {
        firstChangedLine = 1;
      }
    }

    if (((mode != LineCmdMode::Build && mode != LineCmdMode::Break) || !str2.empty()) &&
        (mode != LineCmdMode::Match || emitMatch)) {
      std::fprintf(f2.get(), "%s\n", str2.c_str());
    }
  }

  if (mode == LineCmdMode::Build && !buildBuf.empty()) {
    std::fprintf(f2.get(), "%s\n", buildBuf.c_str());
    ++changedLines;
    if (summaryLine.empty()) summaryLine = buildBuf;
  }

  const std::size_t nl = summaryLine.find('\n');
  if (nl != std::string::npos) summaryLine.resize(nl);

  if (!outMsgFlag) {
    if (!changedFlag) {
      if (lines == 0) {
        io.print("The file %s has no lines.\n", cli.fullArg[1].c_str());
      } else {
        io.print("The file %s has %ld line%s; none were changed.  First line:\n",
                 outName.c_str(), lines, (lines == 1) ? "" : "s");
        io.print("%s\n", summaryLine.c_str());
      }
    } else {
      io.print("The file %s has %ld line%s; %ld w%s changed.  First changed line is %ld:\n",
               outName.c_str(), lines, (lines == 1) ? "" : "s",
               changedLines, (changedLines == 1) ? "as" : "ere", firstChangedLine);
      io.print("%s\n", summaryLine.c_str());
    }
    if (twoMatches > 0) {
      io.print("Warning:  %ld line%s more than one \"%s\".  The first one was used.\n",
               twoMatches, (twoMatches == 1) ? " has" : "s have",
               cli.fullArg[2].c_str());
    }
  } else {
    io.print("The input had %ld line%s, the output has %ld line%s.%s\n",
             lines, (lines == 1) ? "" : "s",
             changedLines, (changedLines == 1) ? "" : "s",
             (changedLines == 0) ? "" : " First output line:");
    if (changedLines != 0) io.print("%s\n", summaryLine.c_str());
  }

  f1.close();
  f2.close();
  io.fSafeRename(tmpName, outName);
}

void runWholeFileCommand(WholeFileMode mode, ConsoleIO& io, CommandLine& cli) {
  FileGuard f1(io.fSafeOpen(cli.fullArg[1], "r", false));
  if (!f1) return;

  const std::string outName = normalizeOutputFileName(cli.fullArg[1], io);
  const std::string tmpName = io.getTmpName("zz~tools");
  FileGuard f2(io.fSafeOpen(tmpName, "w", false));
  if (!f2) return;

  std::vector<std::string> allLines;
  std::string line;
  while (readLine(f1.get(), line)) {
    allLines.push_back(std::move(line));
  }
  f1.close();

  const std::size_t numLines = allLines.size();
  if (mode != WholeFileMode::Sort && mode != WholeFileMode::Reverse) {
    io.print("The input file has %ld lines.\n", static_cast<long>(numLines));
  }

  if (mode != WholeFileMode::Reverse) {
    const std::string sortKey = (mode == WholeFileMode::Sort) ? cli.fullArg[2] : std::string{};
    if (sortKey.empty()) {
      std::stable_sort(allLines.begin(), allLines.end());
    } else {
      std::stable_sort(allLines.begin(), allLines.end(),
                       [&sortKey](const std::string& a, const std::string& b) {
                         const long n1 = instr(1, a, sortKey);
                         const long n2 = instr(1, b, sortKey);
                         return rightView(a, n1) < rightView(b, n2);
                       });
    }
  } else {
    std::reverse(allLines.begin(), allLines.end());
  }

  long outCount = 0;
  std::string firstOut;
  for (std::size_t i = 0; i < numLines; ++i) {
    bool emit = false;
    switch (mode) {
      case WholeFileMode::Sort:
      case WholeFileMode::Reverse:
        emit = true;
        break;
      case WholeFileMode::Unduplicate:
        emit = (i == 0 || allLines[i - 1] != allLines[i]);
        break;
      case WholeFileMode::Duplicate:
        emit = (i > 0 && allLines[i - 1] == allLines[i] &&
                (i + 1 == numLines || allLines[i] != allLines[i + 1]));
        break;
      case WholeFileMode::Unique:
        emit = ((i == 0 || allLines[i - 1] != allLines[i]) &&
                (i + 1 == numLines || allLines[i] != allLines[i + 1]));
        break;
      case WholeFileMode::None:
        break;
    }
    if (emit) {
      std::fprintf(f2.get(), "%s\n", allLines[i].c_str());
      ++outCount;
      if (outCount == 1) firstOut = left(allLines[i], 79);
    }
  }

  io.print("The output file has %ld lines.  The first line is:\n", outCount);
  io.print("%s\n", firstOut.c_str());

  f2.close();
  io.fSafeRename(tmpName, outName);
}

}  // namespace

long highestRevision(const std::string& fileName, ConsoleIO& /*io*/) {
  FileGuard fp(std::fopen(fileName.c_str(), "r"));
  if (!fp) return 0;
  std::string line;
  long largest = 0;
  while (readLine(fp.get(), line)) {
    const long rev = getRevision(line);
    if (rev > largest) largest = rev;
  }
  return largest;
}

long getRevision(std::string_view line) {
  if (instr(1, line, "/*") == 0) return 0;
  const std::string str1 = edit(line, EditFlags::kDiscardAllBlanks);
  const std::string str2 =
      edit(stripAndTag(str1, "", false, nullptr), EditFlags::kDiscardAllBlanks);
  if (str1 == str2) return 0;

  std::string tag = edit(segView(str1, static_cast<long>(str2.size()) + 3,
                                 static_cast<long>(str1.size()) - 2),
                         EditFlags::kDiscardAllBlanks);
  if (!tag.empty() && tag[0] == '#') {
    tag.erase(0, 1);
  }
  return static_cast<long>(val(tag));
}

void revise(std::FILE* f1, std::FILE* f2, std::FILE* f3,
            std::string_view addTag, long m, ConsoleIO& io) {
  FileGuard g1(f1);
  FileGuard g2(f2);
  FileGuard g3(f3);
  if (!g1 || !g2 || !g3) return;
  ReviseState state(g1.get(), g2.get(), g3.get(), addTag, io);
  state.run(m);
}

void executeToolsCommand(ConsoleIO& io, CommandLine& cli) {
  if (cli.cmdMatches("BEEP") || cli.cmdMatches("B")) {
    io.print("%c", 7);
    return;
  }

  if (cli.cmdMatches("HELP")) {
    printHelp(io, cli, cli.fullArgString);
    return;
  }

  if (cli.cmdMatches("EXIT") || cli.cmdMatches("QUIT")) {
    if (!io.listMode) {
      if (!cli.pfasMode) {
        io.printRaw("Exiting the Text Tools.  Type EXIT again to exit Metamath.\n");
      } else {
        io.printRaw("Exiting the Text Tools.  Type EXIT again to exit the Proof Assistant.\n");
      }
      cli.toolsMode = false;
    }
    return;
  }

  if (cli.cmdMatches("SUBMIT")) {
    if (io.submitStack.size() >= kMaxCommandFileNesting) {
      io.printRaw("?The SUBMIT nesting level has been exceeded.\n");
      return;
    }
    std::FILE* fp = io.fSafeOpen(cli.fullArg[1], "r", false);
    if (!fp) return;
    const bool silent = (cli.switchPos("SILENT") != 0) || io.commandFileSilentFlag;
    io.submitStack.push_back({fp, cli.fullArg[1], silent});
    io.commandFileSilentFlag = silent;
    if (!io.commandFileSilentFlag) {
      io.print("Taking command lines from file \"%s\"...\n", cli.fullArg[1].c_str());
    }
    return;
  }

  LineCmdMode lineMode = LineCmdMode::None;
  if (cli.cmdMatches("ADD")) lineMode = LineCmdMode::Add;
  else if (cli.cmdMatches("DELETE")) lineMode = LineCmdMode::Delete;
  else if (cli.cmdMatches("CLEAN")) lineMode = LineCmdMode::Clean;
  else if (cli.cmdMatches("SUBSTITUTE") || cli.cmdMatches("S")) lineMode = LineCmdMode::Substitute;
  else if (cli.cmdMatches("SWAP")) lineMode = LineCmdMode::Swap;
  else if (cli.cmdMatches("INSERT")) lineMode = LineCmdMode::Insert;
  else if (cli.cmdMatches("BREAK")) lineMode = LineCmdMode::Break;
  else if (cli.cmdMatches("BUILD")) lineMode = LineCmdMode::Build;
  else if (cli.cmdMatches("MATCH")) lineMode = LineCmdMode::Match;
  else if (cli.cmdMatches("RIGHT")) lineMode = LineCmdMode::Right;
  else if (cli.cmdMatches("TAG")) lineMode = LineCmdMode::Tag;

  if (lineMode != LineCmdMode::None) {
    runLineCommand(lineMode, io, cli);
    return;
  }

  WholeFileMode wholeMode = WholeFileMode::None;
  if (cli.cmdMatches("SORT")) wholeMode = WholeFileMode::Sort;
  else if (cli.cmdMatches("UNDUPLICATE")) wholeMode = WholeFileMode::Unduplicate;
  else if (cli.cmdMatches("DUPLICATE")) wholeMode = WholeFileMode::Duplicate;
  else if (cli.cmdMatches("UNIQUE")) wholeMode = WholeFileMode::Unique;
  else if (cli.cmdMatches("REVERSE")) wholeMode = WholeFileMode::Reverse;

  if (wholeMode != WholeFileMode::None) {
    runWholeFileCommand(wholeMode, io, cli);
    return;
  }

  if (cli.cmdMatches("PARALLEL")) {
    FileGuard f1(io.fSafeOpen(cli.fullArg[1], "r", false));
    FileGuard f2(io.fSafeOpen(cli.fullArg[2], "r", false));
    if (!f1 || !f2) return;

    const std::string tmpName = io.getTmpName("zz~tools");
    FileGuard f3(io.fSafeOpen(tmpName, "w", false));
    if (!f3) return;

    bool ok1 = true;
    bool ok2 = true;
    long count1 = 0;
    long count2 = 0;
    bool haveFirst = false;
    std::string firstLine;
    std::string s1;
    std::string s2;
    while (true) {
      if (ok1) {
        ok1 = readLine(f1.get(), s1);
        if (ok1) ++count1;
        else s1.clear();
      }
      if (ok2) {
        ok2 = readLine(f2.get(), s2);
        if (ok2) ++count2;
        else s2.clear();
      }
      if (!ok1 && !ok2) break;
      std::string out = s1 + cli.fullArg[4] + s2;
      std::fprintf(f3.get(), "%s\n", out.c_str());
      if (!haveFirst) {
        firstLine = std::move(out);
        haveFirst = true;
      }
    }

    if (count1 == count2) {
      io.print("The input files each had %ld lines.  The first output line is:\n", count1);
    } else {
      io.print("Warning: file \"%s\" had %ld lines while file \"%s\" had %ld lines.\n",
               cli.fullArg[1].c_str(), count1, cli.fullArg[2].c_str(), count2);
      const long maxCount = std::max(count1, count2);
      io.print("The output file \"%s\" has %ld lines.  The first line is:\n",
               cli.fullArg[3].c_str(), maxCount);
    }
    io.print("%s\n", firstLine.c_str());

    f1.close();
    f2.close();
    f3.close();
    io.fSafeRename(tmpName, cli.fullArg[3]);
    return;
  }

  if (cli.cmdMatches("NUMBER")) {
    FileGuard f1(io.fSafeOpen(cli.fullArg[1], "w", false));
    if (!f1) return;
    const long first = static_cast<long>(val(cli.fullArg[2]));
    const long last = static_cast<long>(val(cli.fullArg[3]));
    const long incr = static_cast<long>(val(cli.fullArg[4]));
    if (incr == 0 && first <= last) {
      io.printRaw("?Increment cannot be zero.\n");
      return;
    }
    for (long i = first; i <= last; i += incr) {
      if (incr < 0) break;
      std::fprintf(f1.get(), "%s\n", formatNum(static_cast<double>(i)).c_str());
    }
    return;
  }

  if (cli.cmdMatches("COUNT")) {
    FileGuard f1(io.fSafeOpen(cli.fullArg[1], "r", false));
    if (!f1) return;
    const std::string& needle = cli.fullArg[2];
    long lines = 0;
    long lineMatches = 0;
    long totalMatches = 0;
    long longestLen = 0;
    long firstLongestLine = 0;
    long numLongest = 0;
    long firstMatchLine = 0;
    double sum = 0.0;
    std::string firstMatchText;
    std::string longestText;
    std::string line;

    while (readLine(f1.get(), line)) {
      ++lines;
      const long len = static_cast<long>(line.size());
      if (longestLen < len) {
        longestLen = len;
        longestText = line;
        firstLongestLine = lines;
        numLongest = 0;
      }
      if (longestLen == len) {
        ++numLongest;
      }
      if (needle.empty()) {
        if (firstMatchLine == 0) {
          firstMatchLine = lines;
          firstMatchText = line;
        }
        ++lineMatches;
        ++totalMatches;
      } else if (instr(1, line, needle) != 0) {
        if (firstMatchLine == 0) {
          firstMatchLine = lines;
          firstMatchText = line;
        }
        ++lineMatches;
        long p = 0;
        while (true) {
          p = instr(p + 1, line, needle);
          if (p == 0) break;
          ++totalMatches;
        }
      }
      sum += val(line);
    }

    io.print("The file has %ld lines.  The string \"%s\" occurs %ld times on %ld lines.\n",
             lines, needle.c_str(), totalMatches, lineMatches);
    if (firstMatchLine != 0) {
      io.print("The first occurrence is on line %ld:\n", firstMatchLine);
      io.print("%s\n", firstMatchText.c_str());
    }
    io.print("The first longest line (out of %ld) is line %ld and has %ld characters:\n",
             numLongest, firstLongestLine, longestLen);
    io.printLongLine(longestText, "    ", "");
    io.printLongLine("Stripping all but digits, \".\", and \"-\", the sum of lines is " +
                         formatNum(sum),
                     "    ", " ");
    return;
  }

  if (cli.cmdMatches("TYPE") || cli.cmdMatches("T")) {
    FileGuard f1(io.fSafeOpen(cli.fullArg[1], "r", false));
    if (!f1) return;
    long count = 10;
    if (cli.rawArgs.size() > 2) {
      if (!cli.fullArg[2].empty() &&
          (cli.fullArg[2][0] == 'A' || cli.fullArg[2][0] == 'a')) {
        count = -1;
      } else {
        count = static_cast<long>(val(cli.fullArg[2]));
      }
    }
    std::string line;
    for (long i = 0; count == -1 || i < count; ++i) {
      if (!readLine(f1.get(), line)) break;
      if (!io.print("%s\n", line.c_str())) break;
    }
    return;
  }

  if (cli.cmdMatches("UPDATE")) {
    FileGuard f1(io.fSafeOpen(cli.fullArg[1], "r", false));
    FileGuard f2(io.fSafeOpen(cli.fullArg[2], "r", false));
    if (!f1 || !f2) return;
    if (getRevision(cli.fullArg[4]) == 0) {
      io.printRaw(
          "?The revision tag must be of the form /*nn*/ or /*#nn*/.  Please try again.\n");
      return;
    }
    const std::string tmpName = io.getTmpName("zz~tools");
    FileGuard f3(io.fSafeOpen(tmpName, "w", false));
    if (!f3) return;

    revise(f1.get(), f2.get(), f3.get(), cli.fullArg[4],
           static_cast<long>(val(cli.fullArg[5])), io);
    // revise() took ownership of closing f1, f2, f3.
    f1.fp = nullptr;
    f2.fp = nullptr;
    f3.fp = nullptr;

    io.fSafeRename(tmpName, cli.fullArg[3]);
    return;
  }

  if (cli.cmdMatches("COPY") || cli.cmdMatches("C")) {
    const std::string tmpName = io.getTmpName("zz~tools");
    FileGuard fOut(io.fSafeOpen(tmpName, "w", false));
    if (!fOut) return;

    const bool multiple = (cli.fullArg[1].find(',') != std::string::npos);
    std::string remaining = cli.fullArg[1] + ",";
    long totalLines = 0;
    bool error = false;

    while (!remaining.empty()) {
      const std::size_t comma = remaining.find(',');
      const std::string srcName = remaining.substr(0, comma);
      remaining.erase(0, comma + 1);

      FileGuard fIn(io.fSafeOpen(srcName, "r", false));
      if (!fIn) {
        error = true;
        break;
      }
      long fileLines = 0;
      std::string line;
      while (readLine(fIn.get(), line)) {
        ++totalLines;
        ++fileLines;
        std::fprintf(fOut.get(), "%s\n", line.c_str());
      }
      if (multiple) {
        io.print("The input file \"%s\" has %ld lines.\n", srcName.c_str(), fileLines);
      }
    }

    if (error) {
      fOut.close();
      std::remove(tmpName.c_str());
      return;
    }

    fOut.close();
    io.print("The output file \"%s\" has %ld lines.\n", cli.fullArg[2].c_str(), totalLines);
    io.fSafeRename(tmpName, cli.fullArg[2]);
    return;
  }

  io.printRaw("?This command has not been implemented yet.\n");
}

}  // namespace mm
