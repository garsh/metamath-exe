#pragma once

#include <cstdio>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace mm {

constexpr int kDefaultScreenWidth = 79;
constexpr int kDefaultScreenHeight = 23;
constexpr std::size_t kMaxCommandFileNesting = 10;
constexpr char kQuotedSpace = 3;  // ETX placeholder preventing line break inside HTML attr quotes

enum class Severity {
  Notice,
  Warning,
  Error,
  Fatal,
};

struct SubmitFrame {
  std::FILE* fp = nullptr;
  std::string fileName;
  bool silent = false;
};

// Encapsulates all Metamath console I/O, paging back-buffer, logging, SUBMIT stack,
// and safe file operations (modernized from src/mminou.c/h).
class ConsoleIO {
 public:
  ConsoleIO() = default;
  ~ConsoleIO();

  ConsoleIO(const ConsoleIO&) = delete;
  ConsoleIO& operator=(const ConsoleIO&) = delete;

  // Formatted output (equivalent to print2). Returns !quitPrint.
  bool print(const char* fmt, ...)
#if defined(__GNUC__)
      __attribute__((format(printf, 2, 3)))
#endif
      ;
  // Direct unformatted string output (fast path avoiding vsnprintf overhead).
  bool printRaw(std::string_view text);

  // Wrapped multi-line output (exact parity with printLongLine in mminou.c).
  void printLongLine(std::string_view line, std::string_view startNextLine,
                     std::string_view breakMatch);

  // Interactive / SUBMIT input.
  // cmdInput returns std::nullopt on EOF.
  std::optional<std::string> cmdInput(std::FILE* stream, const char* ask);
  // cmdInput1 handles wrapping of prompt, ^D exit, logging, backBuffer reset, SUBMIT EOF.
  std::string cmdInput1(std::string_view ask);

  // Structured error message (matching errorMessage in mminou.c).
  // stmtLabel and stmtType are optional (stmtNum == 0 omits statement info).
  void errorMessage(std::optional<std::string_view> line,
                    long lineNum, long column, long tokenLength,
                    std::string_view error,
                    std::optional<std::string_view> fileName,
                    long statementNum,
                    std::string_view stmtLabel,
                    char stmtType,
                    Severity severity);

  // Safe file opening with ~1..~9 backup versioning. Mode: "r", "w", or "d".
  std::FILE* fSafeOpen(const std::string& fileName, const char* mode, bool noVersioning);
  // Safe rename with backup of destination. Returns 0 on success.
  int fSafeRename(const std::string& oldFileName, const std::string& newFileName);
  std::string getTmpName(std::string_view filePrefix);

  // Read an entire file into a std::string (handles UTF-16LE ASCII subset, CR cleanup,
  // NUL rejection, incomplete last-line warning). Returns std::nullopt on failure.
  std::optional<std::string> readFileToString(const std::string& fileName, bool verbose);

  // Fatal/non-fatal bug check prompt matching src/mmdata.c bug().
  void bug(int bugNum);

  // CPU elapsed time (matches getRunTime in mminou.c).
  double getRunTime(double& timeSinceLastCall);

  // Reset paging/backbuffer state.
  void clearBackBuffer();

  // Public session state (formerly globals in mminou.h).
  int errorCount = 0;

  bool logFileOpen = false;
  std::FILE* logFilePtr = nullptr;
  std::FILE* listFilePtr = nullptr;
  bool listMode = false;

  bool outputToString = false;
  std::string printString;

  std::vector<SubmitFrame> submitStack;  // size() == g_commandFileNestingLevel
  bool commandFileSilentFlag = false;

  std::FILE* inputFp = nullptr;
  std::string inputFn;
  std::string outputFn;

  long screenWidth = kDefaultScreenWidth;
  long screenHeight = kDefaultScreenHeight;
  bool scrollMode = true;   // 1 = prompted scroll, 0 = continuous
  bool quitPrint = false;

  std::string commandPrompt = "MM> ";

 private:
  void ensureBackBufferInit();
  bool runScrollPrompt(bool fromCmdInput);
  int readScrollAnswer();
  bool emitBuffer(std::string& buf);

  int printedLines_ = 0;
  bool localScrollMode_ = true;
  std::vector<std::string> backBuffer_;
  long backBufferPos_ = 0;  // 1-based index into backBuffer_, 0 = uninitialized
  bool backFromCmdInput_ = false;
  long tmpCounter_ = 0;
  double prevRunTime_ = 0.0;
};

}  // namespace mm
