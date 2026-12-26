#pragma once

#include <string>
#include <string_view>
#include <vector>

#include "database.hpp"
#include "io.hpp"

namespace mm {

// Command-line tokenizer, abbreviation matcher, and grammar validator
// (modernized from src/mmcmdl.c/h).
class CommandLine {
 public:
  CommandLine(Database& db, ConsoleIO& io) : db_(db), io_(io) {}

  void reset();
  void parseCommandLine(std::string_view line);
  bool processCommandLine();

  bool cmdMatches(std::string_view cmdString) const noexcept;
  bool lastArgMatches(std::string_view argString) const noexcept;
  long switchPos(std::string_view swString) const noexcept;
  void printCommandError(std::string_view line, std::size_t arg, std::string_view errorMsg);

  // Parsed tokens & state (formerly globals in mmcmdl.h).
  std::vector<std::string> rawArgs;
  std::vector<long> rawArgCols;  // 1-based column (including prompt)
  std::vector<std::string> fullArg;
  std::string fullArgString;
  std::string commandLine;

  StmtId showStatement = 0;
  std::string logFileName;
  std::string texFileName;
  std::string rootDirectory;

  bool pfasMode = false;
  bool toolsMode = false;
  bool queryMode = false;
  bool commandEcho = false;
  bool memoryStatus = false;
  bool texFileOpen = false;
  bool proofChanged = false;

  // Settings surfaced to prompts in SET commands.
  long userMaxProveFloat = 50000;
  long userMaxUnifTrials = 100000;
  long minSubstLen = 1;
  bool hentyFilter = true;
  long undoStackSize = 20;

  // Callback for highestRevision() during TOOLS> UPDATE prompt.
  long (*highestRevisionFn)(const std::string& fileName, ConsoleIO& io) = nullptr;

 private:
  bool getFullArg(std::size_t arg, std::string_view cmdList);

  Database& db_;
  ConsoleIO& io_;
};

}  // namespace mm
