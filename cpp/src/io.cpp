#include "io.hpp"

#include <cstdarg>
#include <cstdlib>
#include <cstring>
#include <ctime>

#include "fatal.hpp"
#include "str_util.hpp"

namespace mm {
namespace {

constexpr std::size_t kCmdBufferSize = 2000;
constexpr int kMaxVersions = 9;

}  // namespace

ConsoleIO::~ConsoleIO() {
  if (!outputToString) std::fflush(stdout);
  if (logFileOpen && logFilePtr != nullptr) {
    std::fclose(logFilePtr);
    logFilePtr = nullptr;
    logFileOpen = false;
  }
  while (!submitStack.empty()) {
    if (submitStack.back().fp != nullptr) {
      std::fclose(submitStack.back().fp);
    }
    submitStack.pop_back();
  }
}

void ConsoleIO::ensureBackBufferInit() {
  if (backBufferPos_ == 0) {
    backBuffer_.clear();
    backBuffer_.emplace_back();  // guard page at index 0
    backBufferPos_ = 1;
  }
}

void ConsoleIO::clearBackBuffer() {
  backBuffer_.clear();
  backBuffer_.emplace_back();
  backBufferPos_ = 1;
}

int ConsoleIO::readScrollAnswer() {
  int first = std::getchar();
  if (first == EOF || first == '\n') return first;
  int next = std::getchar();
  if (next == '\n') return first;
  while (next != '\n' && next != EOF) next = std::getchar();
  return next == EOF ? EOF : 0;
}

bool ConsoleIO::runScrollPrompt(bool fromCmdInput) {
  while (true) {
    const long bufLen = static_cast<long>(backBuffer_.size());
    if (fromCmdInput && backBufferPos_ == bufLen) break;
    if (backBufferPos_ < 1 || backBufferPos_ > bufLen) {
      std::printf("*** BUG #1502 %ld\n", backBufferPos_);
      std::fflush(stdout);
    }
    if (backBufferPos_ == 1) {
      std::printf(
          "Press <return> for more, Q <return> to quit, S <return> to scroll to end... ");
    } else {
      std::printf(
          "Press <return> for more, Q <ret> quit, S <ret> scroll, B <ret> back up... ");
    }
    std::fflush(stdout);

    int c = readScrollAnswer();
    if (c == EOF) {
      std::printf("\n");
      std::fflush(stdout);
      if (!fromCmdInput) quitPrint = true;
      break;
    }
    if (c == '\n') {
      if (backBufferPos_ == bufLen) {
        break;
      }
      ++backBufferPos_;
      std::printf("%s", backBuffer_[static_cast<std::size_t>(backBufferPos_ - 1)].c_str());
      std::fflush(stdout);
      continue;
    }
    if (c != 0) {
      if (c == 'q' || c == 'Q') {
        if (!fromCmdInput) quitPrint = true;
        break;
      }
      if (c == 's' || c == 'S') {
        while (backBufferPos_ + 1 <= bufLen) {
          ++backBufferPos_;
          std::printf("%s", backBuffer_[static_cast<std::size_t>(backBufferPos_ - 1)].c_str());
          std::fflush(stdout);
        }
        if (!fromCmdInput) localScrollMode_ = false;
        break;
      }
      if (backBufferPos_ > 1 && (c == 'b' || c == 'B')) {
        --backBufferPos_;
        std::printf("%s", backBuffer_[static_cast<std::size_t>(backBufferPos_ - 1)].c_str());
        std::fflush(stdout);
        continue;
      }
      std::printf("%c", 7);
      std::fflush(stdout);
    }
  }
  return !quitPrint;
}

bool ConsoleIO::emitBuffer(std::string& buf) {
  // Replace QUOTED_SPACE back to ASCII space
  for (char& ch : buf) {
    if (ch == kQuotedSpace) ch = ' ';
  }

  const std::size_t nlpos = buf.find('\n');
  const long lineLen = static_cast<long>(buf.size());

  if (lineLen > screenWidth + 1 && !outputToString) {
    if (nlpos == std::string::npos) {
      printLongLine(buf, "", "");
    } else {
      printLongLine(std::string_view(buf).substr(0, buf.size() - 1), "", "");
    }
    return !quitPrint;
  }

  if (!outputToString && !commandFileSilentFlag) {
    std::fwrite(buf.data(), 1, buf.size(), stdout);
    if (nlpos != std::string::npos) {
      ++printedLines_;
      if (!(scrollMode && localScrollMode_)) {
        if (printedLines_ > screenHeight) {
          printedLines_ = 1;
          ++backBufferPos_;
          backBuffer_.emplace_back();
        }
      }
    }
    if (backBufferPos_ >= 1 &&
        static_cast<std::size_t>(backBufferPos_) <= backBuffer_.size()) {
      backBuffer_[static_cast<std::size_t>(backBufferPos_ - 1)] += buf;
    }
  }

  if (logFileOpen && logFilePtr != nullptr && !outputToString) {
    std::fwrite(buf.data(), 1, buf.size(), logFilePtr);
    std::fflush(logFilePtr);
  }
  if (listMode && listFilePtr != nullptr && !outputToString) {
    std::fprintf(listFilePtr, "! %s", buf.c_str());
  }
  if (outputToString) {
    printString += buf;
  }
  return !quitPrint;
}

bool ConsoleIO::printRaw(std::string_view text) {
  ensureBackBufferInit();

  const bool needScroll =
      (!quitPrint && submitStack.empty() && scrollMode && localScrollMode_ &&
       printedLines_ >= screenHeight && !outputToString) ||
      backFromCmdInput_;

  if (needScroll) {
    std::fflush(stdout);
    runScrollPrompt(backFromCmdInput_);
    if (backFromCmdInput_) return !quitPrint;
    printedLines_ = 0;
    if (!quitPrint) {
      ++backBufferPos_;
      backBuffer_.emplace_back();
    }
  }

  if (quitPrint && !outputToString) return false;

  std::string buf(text);
  return emitBuffer(buf);
}

bool ConsoleIO::print(const char* fmt, ...) {
  ensureBackBufferInit();

  const bool needScroll =
      (!quitPrint && submitStack.empty() && scrollMode && localScrollMode_ &&
       printedLines_ >= screenHeight && !outputToString) ||
      backFromCmdInput_;

  if (needScroll) {
    std::fflush(stdout);
    runScrollPrompt(backFromCmdInput_);
    if (backFromCmdInput_) return !quitPrint;
    printedLines_ = 0;
    if (!quitPrint) {
      ++backBufferPos_;
      backBuffer_.emplace_back();
    }
  }

  if (quitPrint && !outputToString) return false;

  char stackBuf[512];
  va_list ap;
  va_start(ap, fmt);
  const int needed = std::vsnprintf(stackBuf, sizeof(stackBuf), fmt, ap);
  va_end(ap);
  if (needed < 0) {
    FatalError::exitAt(MM_FATAL_FILE, __LINE__,
                       MM_BUG_CHECK_FATAL_FORMAT
                       "*** FATAL ERROR ***  vsnprintf() could not size the output\n",
                       1527u);
  }

  std::string buf;
  if (static_cast<std::size_t>(needed) < sizeof(stackBuf)) {
    buf.assign(stackBuf, static_cast<std::size_t>(needed));
  } else {
    buf.resize(static_cast<std::size_t>(needed));
    va_start(ap, fmt);
    const int written = std::vsnprintf(buf.data(), buf.size() + 1, fmt, ap);
    va_end(ap);
    if (written != needed) {
      FatalError::exitAt(MM_FATAL_FILE, __LINE__,
                         MM_BUG_CHECK_FATAL_FORMAT
                         "*** FATAL ERROR ***  vsprintf() wrote %u characters, not %u\n",
                         1528u, static_cast<unsigned>(written), static_cast<unsigned>(needed));
    }
  }
  return emitBuffer(buf);
}

void ConsoleIO::printLongLine(std::string_view line, std::string_view startNextLine,
                              std::string_view breakMatch) {
  if (line.empty()) {
    printRaw("\n");
    return;
  }

  std::string multiLine(line);
  std::string startNext(startNextLine);
  std::string brk(breakMatch);

  bool treeIndent = false;
  if (!brk.empty() && brk[0] == 1) {
    treeIndent = true;
    brk[0] = ' ';
  }

  if (!brk.empty() && brk[0] == '"') {
    brk[0] = ' ';
    bool quoteMode = false;
    for (std::size_t i = 0; i < multiLine.size(); ++i) {
      if (multiLine[i] == '"' && i > 0) {
        if (!quoteMode && multiLine[i - 1] == '=') {
          quoteMode = true;
        } else {
          quoteMode = false;
        }
      }
      if (multiLine[i] == ' ' && quoteMode) {
        multiLine[i] = kQuotedSpace;
      }
    }
  }

  bool tildeFlag = false;
  if (!startNext.empty() && startNext[0] == '~') {
    tildeFlag = true;
    startNext = " ";
  }

  std::size_t cursor = 0;
  while (cursor < multiLine.size()) {
    const std::size_t nl = multiLine.find('\n', cursor);
    std::string_view longLine;
    if (nl != std::string::npos) {
      longLine = std::string_view(multiLine).substr(cursor, nl - cursor);
      cursor = nl + 1;
    } else {
      longLine = std::string_view(multiLine).substr(cursor);
      cursor = multiLine.size();
    }

    const long savedWidth = screenWidth;

    while (true) {
      bool restarted = false;
      bool firstLine = true;
      long startLen = static_cast<long>(startNext.size());
      if (startLen > screenWidth - 4) {
        startLen = screenWidth - 4;
        if (startLen < 0) startLen = 0;
        startNext.resize(static_cast<std::size_t>(startLen));
      }

      const long brkBs = (!brk.empty() && brk[0] == '\\') ? 1L : 0L;
      const long tildeSub = tildeFlag ? 1L : 0L;
      std::string prefix;
      std::string outLine;

      while (static_cast<long>(longLine.size()) + (firstLine ? 0L : startLen) >
             screenWidth - tildeSub - brkBs) {
        long p = screenWidth - tildeSub - brkBs + 1;
        if (!firstLine) p -= startLen;

        if (p < 4) {
          FatalError::exitAt(MM_FATAL_FILE, __LINE__,
                             MM_BUG_CHECK_FATAL_FORMAT
                             "*** FATAL ERROR ***  Line break position below 4\n",
                             1524u);
        }

        const bool compressedMode =
            (!brk.empty() && brk[0] == '&' &&
             ((longLine.size() < 3 ||
               instr(p, leftView(longLine, static_cast<long>(longLine.size()) - 3), " ") == 0) &&
              longLine[static_cast<std::size_t>(p - 3)] != ' ')) ||
            (!brk.empty() && brk[0] == '&' &&
             longLine[static_cast<std::size_t>(p - 4)] == ')');

        if (!compressedMode && !brk.empty()) {
          const char* matchChars = (brk[0] != '\\') ? brk.c_str() : " ";
          while (p > 0 && std::strchr(matchChars, longLine[static_cast<std::size_t>(p - 1)]) == nullptr) {
            --p;
          }
          if (p <= 0) {
            ++screenWidth;
            restarted = true;
            break;
          }
        }

        if (p <= 0) {
          p = screenWidth - tildeSub - brkBs + 1;
          if (!firstLine) p -= startLen;
          if (p <= 0) p = 1;
        }
        if (p == 1 && !longLine.empty() && longLine[0] != ' ') {
          FatalError::exitAt(MM_FATAL_FILE, __LINE__,
                             MM_BUG_CHECK_FATAL_FORMAT
                             "*** FATAL ERROR ***  Line break would not shorten the line\n",
                             1516u);
        }

        if (firstLine) {
          firstLine = false;
          prefix.clear();
        } else {
          prefix = startNext;
          if (treeIndent && startLen + p - 1 < screenWidth) {
            prefix.append(static_cast<std::size_t>(screenWidth - startLen - p + 1), ' ');
          }
        }

        outLine.clear();
        outLine.reserve(prefix.size() + static_cast<std::size_t>(p) + 2);
        outLine += prefix;
        outLine.append(longLine.data(), static_cast<std::size_t>(p - 1));
        if (tildeFlag) outLine.push_back('~');
        outLine.push_back('\n');
        printRaw(outLine);

        if (longLine[static_cast<std::size_t>(p - 1)] == ' ' && !brk.empty()) {
          if (static_cast<std::size_t>(p) < longLine.size() &&
              longLine[static_cast<std::size_t>(p)] == ' ') {
            longLine.remove_prefix(static_cast<std::size_t>(p + 1));
          } else {
            longLine.remove_prefix(static_cast<std::size_t>(p));
          }
        } else {
          longLine.remove_prefix(static_cast<std::size_t>(p - 1));
        }
      }

      if (restarted) continue;

      if (!firstLine) {
        outLine.clear();
        outLine += startNext;
        if (treeIndent) {
          const long pad = screenWidth - startLen - static_cast<long>(longLine.size());
          if (pad > 0) outLine.append(static_cast<std::size_t>(pad), ' ');
        }
        outLine.append(longLine.data(), longLine.size());
        outLine.push_back('\n');
        printRaw(outLine);
      } else {
        outLine.clear();
        outLine.reserve(longLine.size() + 1);
        outLine.append(longLine.data(), longLine.size());
        outLine.push_back('\n');
        printRaw(outLine);
      }
      break;
    }

    screenWidth = savedWidth;
  }
}

std::optional<std::string> ConsoleIO::cmdInput(std::FILE* stream, const char* ask) {
  std::string buf(kCmdBufferSize, '\0');
  while (true) {
    if (ask != nullptr && !commandFileSilentFlag) {
      std::printf("%s", ask);
    }
    std::fflush(stdout);

    std::fill(buf.begin(), buf.end(), '\0');
    if (std::fgets(buf.data(), static_cast<int>(kCmdBufferSize), stream) == nullptr) {
      return std::nullopt;
    }

    // Use strlen so leading NUL byte behaves safely (matches fuzz/cases/cmdinput-nul-byte.cmd).
    std::size_t len = std::strlen(buf.c_str());
    std::string line(buf.c_str(), len);

    if (line.empty()) {
      std::printf("***BUG #1507\n");
      std::fflush(stdout);
    } else if (line.back() != '\n') {
      if (!std::feof(stream)) {
        std::printf("***BUG #1525\n");
        std::fflush(stdout);
      }
      line.push_back('\n');
    }

    if (!line.empty() && line.back() == '\n') {
      line.pop_back();
    } else if (!line.empty()) {
      std::printf("***BUG #1519\n");
      std::fflush(stdout);
    }

    if ((line == "B" || line == "b") && backBuffer_.size() > 1 && submitStack.empty() &&
        scrollMode && localScrollMode_ && !outputToString) {
      backBufferPos_ = static_cast<long>(backBuffer_.size()) - 1;
      std::printf("%s", backBuffer_[static_cast<std::size_t>(backBufferPos_ - 1)].c_str());
      std::fflush(stdout);
      backFromCmdInput_ = true;
      printRaw("");
      backFromCmdInput_ = false;
    } else {
      if (!submitStack.empty()) return line;
      if (!line.empty()) return line;
      if (ask != nullptr && commandPrompt != ask) return line;
    }
  }
}

std::string ConsoleIO::cmdInput1(std::string_view ask) {
  std::string ask1(ask);
  while (static_cast<long>(ask1.size()) > screenWidth) {
    long p = screenWidth - 1;
    while (p > 0 && ask1[static_cast<std::size_t>(p)] != ' ') --p;
    if (p == 0) p = screenWidth - 1;
    print("%s\n", ask1.substr(0, static_cast<std::size_t>(p)).c_str());
    ask1.erase(0, static_cast<std::size_t>(p));
  }
  if (static_cast<long>(ask1.size()) > screenWidth - 10) {
    long p = screenWidth - 11;
    while (p > 0 && ask1[static_cast<std::size_t>(p)] != ' ') --p;
    if (p > 0) {
      print("%s\n", ask1.substr(0, static_cast<std::size_t>(p)).c_str());
      ask1.erase(0, static_cast<std::size_t>(p));
    }
  }

  printedLines_ = 0;
  quitPrint = false;
  localScrollMode_ = true;

  if (submitStack.empty()) {
    auto maybeLine = cmdInput(stdin, ask1.c_str());
    std::string line;
    if (!maybeLine.has_value()) {
      line = startsWith(ask1, "Do") ? "Y" : "EXIT";
      std::printf("%s\n", line.c_str());
    } else {
      line = std::move(*maybeLine);
    }
    if (logFileOpen && logFilePtr != nullptr) {
      std::fprintf(logFilePtr, "%s%s\n", ask1.c_str(), line.c_str());
    }
    clearBackBuffer();
    backBuffer_[0] = ask1 + line + "\n";
    if (listMode && listFilePtr != nullptr) {
      std::fprintf(listFilePtr, "! %s\n", line.c_str());
    }
    return line;
  }

  auto maybeLine = cmdInput(submitStack.back().fp, nullptr);
  if (!maybeLine.has_value()) {
    std::string closedName = submitStack.back().fileName;
    std::fclose(submitStack.back().fp);
    submitStack.pop_back();
    print("%s[End of command file \"%s\".]\n", ask1.c_str(), closedName.c_str());
    commandFileSilentFlag = submitStack.empty() ? false : submitStack.back().silent;
    return {};
  }

  std::string line = edit(*maybeLine, EditFlags::kDiscardCR);
  printRaw(ask1 + line + "\n");
  return line;
}

void ConsoleIO::errorMessage(std::optional<std::string_view> line,
                             long lineNum, long column, long tokenLength,
                             std::string_view error,
                             std::optional<std::string_view> fileName,
                             long statementNum,
                             std::string_view stmtLabel,
                             char stmtType,
                             Severity severity) {
  std::optional<std::string> lineCopy;
  if (line.has_value()) {
    if (!line->empty() && line->back() == '\n') {
      bug(1509);
    }
    lineCopy = std::string(*line);
  }

  if (fileName.has_value()) {
    printRaw("\n");
  }

  std::string prefix;
  switch (severity) {
    case Severity::Notice:  prefix = "?Notice"; break;
    case Severity::Warning: prefix = "?Warning"; break;
    case Severity::Error:   prefix = "?Error"; break;
    case Severity::Fatal:   prefix = "?Fatal error"; break;
  }
  if (lineNum != 0) {
    prefix += " on line " + std::to_string(lineNum);
    if (fileName.has_value()) {
      prefix += " of file \"";
      prefix += *fileName;
      prefix += "\"";
    }
  } else if (fileName.has_value()) {
    prefix += " in file \"";
    prefix += *fileName;
    prefix += "\"";
  }
  if (statementNum != 0) {
    prefix += " at statement " + std::to_string(statementNum);
    if (!stmtLabel.empty()) {
      prefix += ", label \"";
      prefix += stmtLabel;
      prefix += "\"";
    }
    prefix += ", type \"$";
    prefix.push_back(stmtType);
    prefix += "\"";
  }
  prefix.push_back(':');
  printLongLine(prefix, "", " ");

  if (lineCopy.has_value()) {
    printLongLine(*lineCopy, "", "");
    if (column > 0 && tokenLength > 0) {
      std::string ptr;
      ptr.reserve(static_cast<std::size_t>(column + tokenLength));
      for (long j = 0; j < column - 1; ++j) {
        if (static_cast<std::size_t>(j) < lineCopy->size() &&
            (*lineCopy)[static_cast<std::size_t>(j)] == '\t') {
          ptr.push_back('\t');
        } else {
          ptr.push_back(' ');
        }
      }
      ptr.append(static_cast<std::size_t>(tokenLength), '^');
      printLongLine(ptr, "", "");
    }
  }
  printLongLine(error, "", " ");
  if (severity == Severity::Error) ++errorCount;
  if (severity == Severity::Fatal) {
    printRaw("Aborting Metamath.\n");
    std::exit(EXIT_FAILURE);
  }
}

std::FILE* ConsoleIO::fSafeOpen(const std::string& fileName, const char* mode, bool noVersioning) {
  if (std::strcmp(mode, "r") == 0) {
    std::FILE* fp = std::fopen(fileName.c_str(), "r");
    if (!fp) {
      print("?Sorry, couldn't open the file \"%s\".\n", fileName.c_str());
    }
    return fp;
  }

  if (std::strcmp(mode, "w") == 0 || std::strcmp(mode, "d") == 0) {
    if (!noVersioning) {
      std::FILE* check = std::fopen(fileName.c_str(), "r");
      if (check) {
        std::fclose(check);
        const std::string prefix = fileName + "~";
        std::string bak1 = prefix + "1";
        check = std::fopen(bak1.c_str(), "r");
        if (check) {
          std::fclose(check);
          int lastVer = 0;
          for (int v = 1; v <= kMaxVersions; ++v) {
            std::string name = prefix + std::to_string(v);
            std::FILE* f = std::fopen(name.c_str(), "r");
            if (!f) break;
            std::fclose(f);
            lastVer = v;
          }
          if (lastVer == kMaxVersions) {
            std::string name = prefix + std::to_string(kMaxVersions);
            std::FILE* f = std::fopen(name.c_str(), "r");
            if (f) {
              std::fclose(f);
              std::remove(name.c_str());
            }
            --lastVer;
          }
          for (int v = lastVer; v >= 1; --v) {
            std::string oldName = prefix + std::to_string(v);
            std::FILE* f = std::fopen(oldName.c_str(), "r");
            if (!f) continue;
            std::fclose(f);
            std::string newName = prefix + std::to_string(v + 1);
            std::rename(oldName.c_str(), newName.c_str());
          }
        }
        std::rename(fileName.c_str(), bak1.c_str());
      }
    }

    if (std::strcmp(mode, "w") == 0) {
      std::FILE* fp = std::fopen(fileName.c_str(), "w");
      if (!fp) {
        print("?Sorry, couldn't open the file \"%s\".\n", fileName.c_str());
      }
      return fp;
    }
    if (noVersioning) {
      if (std::remove(fileName.c_str()) != 0) {
        print("?Sorry, couldn't delete the file \"%s\".\n", fileName.c_str());
      }
    }
    return nullptr;
  }

  bug(1510);
  return nullptr;
}

int ConsoleIO::fSafeRename(const std::string& oldFileName, const std::string& newFileName) {
  int error = 0;
  std::FILE* fp = fSafeOpen(newFileName, "w", false);
  if (!fp) error = -1;
  if (!error) {
    error = std::fclose(fp);
    if (error) print("?Empty \"%s\" couldn't be closed.\n", newFileName.c_str());
  }
  if (!error) {
    error = std::remove(newFileName.c_str());
    if (error) print("?Empty \"%s\" couldn't be deleted.\n", newFileName.c_str());
  }
  if (!error) {
    error = std::rename(oldFileName.c_str(), newFileName.c_str());
    if (error) {
      print("?Rename of \"%s\" to \"%s\" failed.\n",
            oldFileName.c_str(), newFileName.c_str());
    }
  }
  if (error) {
    print("?Sorry, couldn't rename the file \"%s\" to \"%s\".\n",
          oldFileName.c_str(), newFileName.c_str());
    print("\"%s\" may be empty; try recovering from \"%s\".\n",
          newFileName.c_str(), oldFileName.c_str());
  }
  return error;
}

std::string ConsoleIO::getTmpName(std::string_view filePrefix) {
  while (true) {
    ++tmpCounter_;
    std::string fname = std::string(filePrefix) + std::to_string(tmpCounter_) + ".tmp";
    std::FILE* fp = std::fopen(fname.c_str(), "r");
    if (!fp) return fname;
    std::fclose(fp);
    if (tmpCounter_ > 1000) {
      print("?Warning: too many %.*snnn.tmp files - will reuse %s\n",
            static_cast<int>(filePrefix.size()), filePrefix.data(), fname.c_str());
      return fname;
    }
  }
}

std::optional<std::string> ConsoleIO::readFileToString(const std::string& fileName, bool verbose) {
  std::FILE* fp = std::fopen(fileName.c_str(), "r");
  if (!fp) {
    if (verbose) print("?Sorry, couldn't open the file \"%s\".\n", fileName.c_str());
    return std::nullopt;
  }
  if (std::fseek(fp, 0, SEEK_END) != 0) {
    std::fclose(fp);
    if (verbose) print("?Sorry, \"%s\" doesn't seem to be a regular file.\n", fileName.c_str());
    return std::nullopt;
  }
  const long fileSize = std::ftell(fp);
  if (fileSize < 0) {
    std::fclose(fp);
    if (verbose) print("?Sorry, \"%s\" doesn't seem to be a regular file.\n", fileName.c_str());
    return std::nullopt;
  }
  if (std::fseek(fp, 0, SEEK_SET) != 0) {
    std::fclose(fp);
    bug(1512);
  }

  std::string content;
  content.resize(static_cast<std::size_t>(fileSize) + 2);
  const std::size_t got = std::fread(content.data(), 1, static_cast<std::size_t>(fileSize) + 1, fp);
  if (!std::feof(fp)) {
    std::fclose(fp);
    printRaw("Note:  This bug will occur if there is a disk file read error.\n");
    bug(1513);
  }
  std::fclose(fp);
  content.resize(got);

  // Check UTF-16LE ASCII subset
  if (content.size() > 1 &&
      static_cast<unsigned char>(content[0]) == 0xFF &&
      static_cast<unsigned char>(content[1]) == 0xFE) {
    if ((content.size() & 1) != 0) {
      if (verbose) {
        print("?Sorry, there are an odd number of characters (%ld) in Unicode file \"%s\".\n",
              static_cast<long>(content.size()), fileName.c_str());
      }
      return std::nullopt;
    }
    std::string ascii;
    ascii.reserve(content.size() / 2);
    for (std::size_t j = 2; j < content.size(); j += 2) {
      if (content[j + 1] != '\0') {
        if (verbose) {
          const long code = static_cast<unsigned char>(content[j]) +
                            static_cast<unsigned char>(content[j + 1]) * 256L;
          print("?Sorry, the Unicode file \"%s\" has a non-ASCII \ncharacter code %ld at byte %ld.\n",
                fileName.c_str(), code, static_cast<long>(j));
        }
        return std::nullopt;
      }
      if (content[j] == '\0') {
        if (verbose) {
          print("?Sorry, the Unicode file \"%s\" has a NUL character at byte %ld.\n",
                fileName.c_str(), static_cast<long>(j));
        }
        return std::nullopt;
      }
      if (content[j] != '\r') ascii.push_back(content[j]);
    }
    content = std::move(ascii);
  }

  // Single memchr scan for NUL and CR (matches C fast path & NUL rejection semantics).
  const void* nulHit = std::memchr(content.data(), '\0', content.size());
  const void* crHit = std::memchr(content.data(), '\r', content.size());

  if (nulHit != nullptr && (crHit == nullptr || nulHit < crHit)) {
    const long pos = static_cast<long>(static_cast<const char*>(nulHit) - content.data());
    if (verbose) {
      print("?Sorry, the file \"%s\" has a NUL character at byte %ld.\n",
            fileName.c_str(), pos + 1);
    }
    return std::nullopt;
  }

  if (crHit != nullptr) {
    if (verbose) {
      print("?Warning: the file \"%s\" has carriage-returns.  Cleaning them up...\n",
            fileName.c_str());
    }
    std::string cleaned;
    cleaned.reserve(content.size());
    for (std::size_t j = 0; j < content.size(); ++j) {
      const char c = content[j];
      if (c == '\0') {
        if (verbose) {
          print("?Sorry, the file \"%s\" has a NUL character at byte %ld.\n",
                fileName.c_str(), static_cast<long>(j) + 1);
        }
        return std::nullopt;
      }
      if (c == '\r') {
        if (j + 1 < content.size() && content[j + 1] == '\n') {
          continue;  // CRLF -> LF
        }
        cleaned.push_back('\n');  // CR -> LF
      } else {
        cleaned.push_back(c);
      }
    }
    content = std::move(cleaned);
  }

  if (content.empty() || content.back() != '\n') {
    if (verbose) {
      print("?Warning: the last line in file \"%s\" is incomplete.\n", fileName.c_str());
    }
    content.push_back('\n');
  }

  return content;
}

void ConsoleIO::bug(int bugNum) {
  outputToString = false;
  print(MM_BUG_CHECK_FORMAT, bugNum);
  printLongLine("If you believe this is a bug in Metamath, please report it.", "", " ");
  std::fflush(stdout);
  if (submitStack.empty()) {
    std::string ans = cmdInput1("Do you want to continue (Y/N) <N>? ");
    if (!ans.empty() && (ans[0] == 'Y' || ans[0] == 'y')) {
      return;
    }
  }
  std::exit(EXIT_FAILURE);
}

double ConsoleIO::getRunTime(double& timeSinceLastCall) {
#ifdef CLOCKS_PER_SEC
  const double now = static_cast<double>(std::clock()) / static_cast<double>(CLOCKS_PER_SEC);
  timeSinceLastCall = now - prevRunTime_;
  prevRunTime_ = now;
  return now;
#else
  printRaw("The clock() function is not implemented on this computer.\n");
  timeSinceLastCall = 0.0;
  return 0.0;
#endif
}

}  // namespace mm
