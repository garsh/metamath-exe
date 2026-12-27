#pragma once

#include <cstdio>
#include <functional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "database.hpp"
#include "flat_hash_map.hpp"
#include "io.hpp"
#include "parser.hpp"
#include "str_util.hpp"

namespace mm {

// Colors for HTML pages (matching src/mmwtex.h).
inline constexpr std::string_view GREEN_TITLE_COLOR = "\"#006633\"";
inline constexpr std::string_view MINT_BACKGROUND_COLOR = "\"#EEFFFA\"";
inline constexpr std::string_view PINK_NUMBER_COLOR = "\"#FA8072\"";
inline constexpr std::string_view PURPLISH_BIBLIO_COLOR = "\"#FAEEFF\"";
inline constexpr std::string_view SANDBOX_COLOR = "\"#FFFFD9\"";
inline constexpr std::string_view PINK_NBSP = "&nbsp;";

// Action bit flags for printTexComment() (matching src/mmwtex.h).
inline constexpr long kErrorsOnly = 1;
inline constexpr long kProcessSymbols = 2;
inline constexpr long kProcessLabels = 4;
inline constexpr long kAddColoredLabelNumber = 8;
inline constexpr long kProcessBibrefs = 16;
inline constexpr long kProcessUnderscores = 32;
inline constexpr long kConvertToHtml = 64;
inline constexpr long kMetamathComment = 128;
inline constexpr long kProcessEverything = kProcessSymbols | kProcessLabels |
                                           kAddColoredLabelNumber |
                                           kProcessBibrefs |
                                           kProcessUnderscores |
                                           kConvertToHtml | kMetamathComment;

// Lexer helpers for $t typesetting definition comments (matching src/mmwtex.c).
std::size_t texDefWhiteSpaceLen(std::string_view sv) noexcept;
std::size_t texDefTokenLen(std::string_view sv) noexcept;

// Encapsulates Metamath's TeX, HTML, ALT_HTML, bibliography, theorem list,
// section heading, and mathbox rendering state and logic (from src/mmwtex.c/h).
class TexHtmlRenderer {
 public:
  TexHtmlRenderer(Database& db, Parser& parser, ConsoleIO& io);

  // Undo readTexDefs() and clear all $t definitions and derived HTML fields.
  void eraseTexDefs();

  // Read and parse the database's $t comment.
  // Returns 0 = OK, 1 = warnings only, 2 = severe error.
  int readTexDefs(bool errorsOnly, bool gifCheck);

  // Convert ASCII to \tt LaTeX or HTML-escaped text (caller wraps in {\tt } for TeX).
  std::string asciiToTt(std::string_view s) const;

  // Convert a single math symbol token to its LaTeX/HTML/ALT_HTML equivalent.
  std::string tokenToTex(std::string_view mtoken, StmtId statemNum);
  // Zero-copy view variant using `fallback` only when the token is undefined.
  std::string_view tokenToTexView(std::string_view mtoken, StmtId statemNum,
                                  std::string& fallback);

  // Convert a whitespace-separated math comment section to TeX or HTML.
  std::string asciiMathToTex(std::string_view mathComment, StmtId statemNum);

  // Extract the next comment mode section ($l, $m, $n with DOLLAR_SUBST prefix).
  // Sets mode to 0 when end of string is reached; advances src. Returns zero-copy content view.
  std::string_view getCommentModeSection(std::string_view& src, char& mode) const;

  // Output LaTeX or HTML page header to texFilePtr.
  void printTexHeader(bool texHeaderFlag);

  // Render an embedded comment to texFilePtr (or validate only if kErrorsOnly).
  // Returns true if any error or warning was reported.
  bool printTexComment(std::string_view commentPtr, bool htmlCenterFlag,
                       long actionBits, bool fileCheck);

  // Thread-safe zero-alloc fast validation for verifyMarkup (errorsOnly, !fileCheck, HTML mode).
  // Returns true only when guaranteed warning-free; returns false to replay via printTexComment.
  bool fastCheckTexComment(std::string_view commentPtr) const;

  // Render a long math expression / proof step to texFilePtr.
  void printTexLongMath(std::span<const TokenId> mathString,
                        std::string_view startPrefix,
                        std::string_view contPrefix,
                        StmtId hypStmt,
                        long indentationLevel);

  // Output LaTeX or HTML page trailer to texFilePtr.
  void printTexTrailer(bool texTrailerFlag);

  // WRITE THEOREM_LIST / THEOREMS_PER_PAGE command implementation.
  void writeTheoremList(long theoremsPerPage, bool showLemmas, bool noVersioning);

  // Extract section headings (####, #*#*, =-=-, -.-.) preceding stmt.
  // Returns true if a warning was emitted.
  bool getSectionHeadings(StmtId stmt,
                          std::string& hugeHdrTitle,
                          std::string& bigHdrTitle,
                          std::string& smallHdrTitle,
                          std::string& tinyHdrTitle,
                          std::string& hugeHdrComment,
                          std::string& bigHdrComment,
                          std::string& smallHdrComment,
                          std::string& tinyHdrComment,
                          bool fineResolution,
                          bool fullComment);

  // Rainbow-colored statement number HTML snippet.
  std::string pinkHTML(StmtId statemNum) const;
  std::string pinkRangeHTML(StmtId statemNum1, StmtId statemNum2) const;

  // Convert spectrum index (1..maxColor, or -1 for black) to 6-hex-digit RGB string.
  std::string spectrumToRGB(long color, long maxColor) const;

  // Return TeX, GIF HTML, or Unicode HTML string for a math token span.
  std::string getTexLongMath(std::span<const TokenId> mathString, StmtId statemNum);

  // Return TeX or HTML for "hyp & ... & hyp => assertion".
  std::string getTexOrHtmlHypAndAssertion(StmtId statemNum);

  // WRITE BIBLIOGRAPHY command and VERIFY MARKUP bibliography checker.
  // Returns 0 = OK, 1 = warning(s), 2 = error.
  int writeBibliography(const std::string& bibFile,
                        std::string_view labelMatch,
                        bool errorsOnly,
                        bool fileCheck);

  // Mathbox queries & management.
  bool inDiffMathboxes(StmtId stmt1, StmtId stmt2);
  const std::string& getMathboxUser(StmtId stmt);
  long getMathboxNum(StmtId stmt);
  void assignMathboxInfo();
  long getMathboxLoc(std::vector<StmtId>& outStart,
                     std::vector<StmtId>& outEnd,
                     std::vector<std::string>& outUser);
  void resetMathboxInfo();

  // Optional callback if caller needs extra bibliography info from command layer.
  std::function<std::string(StmtId)> getBibExtraFn;

  // Mode and output state (encapsulating mmwtex.h globals).
  bool oldTexFlag = false;
  bool htmlFlag = false;
  bool altHtmlFlag = false;
  bool texDefsRead = false;

  bool texFileOpen = false;
  std::FILE* texFilePtr = nullptr;
  std::string texFileName;

  // Statement currently being shown/rendered (mirrors g_showStatement).
  StmtId showStatement = 0;

  // Extended / main HTML settings from $t comment.
  StmtId extHtmlStmt = 0;
  std::string extHtmlLabel;
  std::string extHtmlTitle;
  std::string extHtmlTitleAbbr;
  std::string extHtmlHome;
  std::string extHtmlHomeHREF;
  std::string extHtmlHomeIMG;

  std::string htmlVarColor;
  std::string htmlHome;
  std::string htmlHomeHREF;
  std::string htmlHomeIMG;
  std::string htmlBibliography;
  std::string extHtmlBibliography;
  std::string htmlCSS;
  std::string htmlFont;
  std::string htmlExtUrl;
  std::string htmlTitle;
  std::string htmlTitleAbbr;
  std::string htmlDir;
  std::string altHtmlDir;

  // Sandbox / mathbox HTML settings.
  std::string sandboxHome;
  std::string sandboxHomeHREF;
  std::string sandboxHomeIMG;
  std::string sandboxTitle;
  std::string sandboxTitleAbbr;

  // Mathbox state.
  StmtId mathboxStmt = 0;
  std::vector<StmtId> mathboxStart;
  std::vector<StmtId> mathboxEnd;
  std::vector<std::string> mathboxUser;

  // Cached <A NAME=...> anchor tag lists from bibliography HTML files.
  std::string htmlBibTags;
  std::string extHtmlBibTags;

  // Accessors for the $t symbol maps.
  const FlatHashMap<std::string, std::string>& texDefs() const noexcept {
    return texDefs_;
  }
  const FlatHashMap<std::string, std::string>& htmlDefs() const noexcept {
    return htmlDefs_;
  }
  const FlatHashMap<std::string, std::string>& altHtmlDefs() const noexcept {
    return altHtmlDefs_;
  }

 private:
  const FlatHashMap<std::string, std::string>& activeDefs() const noexcept {
    if (!htmlFlag) return texDefs_;
    return altHtmlFlag ? altHtmlDefs_ : htmlDefs_;
  }
  const std::vector<std::string_view>& activeDefsByTok() const noexcept {
    if (!htmlFlag) return texDefsByTok_;
    return altHtmlFlag ? altHtmlDefsByTok_ : htmlDefsByTok_;
  }
  std::string_view tokenIdToTexView(TokenId tokId, StmtId statemNum, std::string& fallback);

  Database& db_;
  Parser& parser_;
  ConsoleIO& io_;

  int saveHtmlFlag_ = -1;
  int saveAltHtmlFlag_ = 1;

  FlatHashMap<std::string, std::string> texDefs_;
  FlatHashMap<std::string, std::string> htmlDefs_;
  FlatHashMap<std::string, std::string> altHtmlDefs_;
  std::vector<std::string_view> texDefsByTok_;
  std::vector<std::string_view> htmlDefsByTok_;
  std::vector<std::string_view> altHtmlDefsByTok_;
};

}  // namespace mm
