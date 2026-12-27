#pragma once

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>

#include "database.hpp"
#include "io.hpp"

namespace mm {

// Bounds-safe lexer primitives (modernized from src/mmpars.c).
// All functions respect the buffer end (sv.size()) and never read past it.
std::size_t whiteSpaceLen(std::string_view sv) noexcept;
std::size_t rawWhiteSpaceLen(std::string_view sv) noexcept;
std::size_t tokenLen(std::string_view sv) noexcept;
std::size_t rawTokenLen(std::string_view sv) noexcept;
std::size_t proofTokenLen(std::string_view sv) noexcept;
long countLines(std::string_view sv) noexcept;

// C-string convenience overloads (for callers with NUL-terminated buffers).
long whiteSpaceLen(const char* ptr) noexcept;
long rawWhiteSpaceLen(const char* ptr) noexcept;
long tokenLen(const char* ptr) noexcept;
long rawTokenLen(const char* ptr) noexcept;
long proofTokenLen(const char* ptr) noexcept;

struct InclusionInfo {
  long cmdPos1 = 0;  // 1-based
  long cmdPos2 = 0;  // 1-based
  long endPos1 = 0;  // 1-based
  long endPos2 = 0;  // 1-based
  char cmdType = 'N';  // 'B', 'I', 'S', 'E', 'N'
  std::string fileName;
};

// Source reader, lexer, statement/proof parser, and source writer/splitter.
class Parser {
 public:
  Parser(Database& db, ConsoleIO& io) : db_(db), io_(io) {}

  // Top-level READ pipeline. Returns true on success.
  bool readDatabase(const std::string& inputFn, const std::string& rootDir,
                    bool& minSubstLenZero);

  std::optional<std::string> readSourceAndIncludes(const std::string& inputFn,
                                                   const std::string& rootDir);
  bool readRawSource();
  void parseKeywords();
  void parseLabels();
  void parseMathDecl();
  void parseStatements(bool& minSubstLenZero);

  // Proof parsing (populates db_.wrkProof).
  char parseProof(StmtId statemNum);
  char parseCompressedProof(StmtId statemNum);
  // Zero-span read-only compressed proof fast path for parallel verification.
  // Returns true iff statemNum is a clean compressed proof (no errors, '?', or obsolete UV).
  bool parseCompressedProofFast(StmtId statemNum, WorkingProof& wp) const;
  ProofString getProof(StmtId statemNum, bool printFlag);

  // User math expression parser (supports dummy variables $1, $2, ...).
  MathString parseMathTokens(std::string_view userText, StmtId statemNum);

  // File & line resolution and diagnostics.
  std::string getFileAndLineNum(std::size_t offset, long& lineNum) const;
  void assignStmtFileAndLineNum(StmtId stmtNum);
  void rawSourceError(std::size_t offset, long tokLen, std::string_view errMsg);
  void sourceError(std::size_t offset, long tokLen, StmtId stmtNum,
                   std::string_view errMsg, bool inChangedSection = false,
                   std::string_view changedBuf = {});
  void mathTokenError(std::size_t tokenIdx, std::span<const TokenId> tokenList,
                      StmtId stmtNum, std::string_view errMsg);
  std::string shortDumpRPNStack(std::string_view changedBuf = {}) const;

  // Source output & file splitting.
  std::string outputStatement(StmtId stmt, int reformatFlag, bool wantText = true,
                              std::string* prewrappedComment = nullptr);
  void reformatAll(int reformatFlag);
  std::string rewrapComment(std::string_view comment);
  std::string writeSourceToBuffer() const;
  bool writeSourceToFile(std::FILE* fp) const;  // returns true if "$[" seen in output
  void writeSplitSource(std::string& fileBuf, const std::string& fileName,
                        const std::string& rootDir, const std::string& outputFn,
                        bool noVersioning, bool noDelete);
  void deleteSplits(std::string_view fileBuf, const std::string& rootDir,
                    bool noVersioning);
  InclusionInfo getNextInclusion(std::string_view fileBuf, std::size_t startOffset);

 private:
  std::string readInclude(std::string_view fileBuf, std::size_t fileBufOffset,
                          const std::string& sourceFileName,
                          const std::string& rootDir,
                          long parentLineNum, bool& errorFlag);

  Database& db_;
  ConsoleIO& io_;
  std::size_t potentialStatements_ = 0;
  char previousType_ = kStmtIllegal;
  long dollarDpos_ = 0;
  std::string scratchA_;
  std::string scratchB_;
  std::string scratchC_;
  std::vector<StmtId> mergeScratch_;
};

// Legal label character lookup helper.
bool isIllegalLabelChar(unsigned char c) noexcept;

}  // namespace mm
