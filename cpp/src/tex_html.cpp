#include "tex_html.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdio>
#include <cstring>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

namespace mm {
namespace {

constexpr char kDollarSubst = 2;
constexpr std::string_view kOpeningPunct = "(['\"";
constexpr std::string_view kClosingPunct = ".,;)?!:]'\"_-";
constexpr long kIndentationOffset = 1;
constexpr long kTrimThreshold = 60;
constexpr std::size_t kMaxDescrLen = 87;
constexpr std::string_view kMbLabel = "mathbox";
constexpr std::string_view kMbTag = "Mathbox for ";

// Unescape doubled quote characters matching outer quote `q` in linear time.
std::string unescapeDoubledQuote(std::string_view sv, char q) {
  std::string out;
  out.reserve(sv.size());
  for (std::size_t i = 0; i < sv.size(); ++i) {
    out.push_back(sv[i]);
    if (sv[i] == q && i + 1 < sv.size() && sv[i + 1] == q) {
      ++i;
    }
  }
  return out;
}

std::string extractUpperAbbr(std::string_view title) {
  std::string abbr;
  for (char c : title) {
    if (c >= 'A' && c <= 'Z') abbr.push_back(c);
  }
  return abbr;
}

// Read a single line from fp without length limit, stripping trailing \n (matching linput).
bool readLineFromFile(std::FILE* fp, std::string& out) {
  out.clear();
  char buf[1024];
  bool gotAny = false;
  while (std::fgets(buf, sizeof(buf), fp) != nullptr) {
    gotAny = true;
    const std::size_t len = std::strlen(buf);
    if (len > 0 && buf[len - 1] == '\n') {
      out.append(buf, len - 1);
      break;
    }
    out.append(buf, len);
  }
  return gotAny;
}

bool isSingleAsciiLetter(std::string_view sv) noexcept {
  return sv.size() == 1 && std::isalpha(static_cast<unsigned char>(sv[0])) != 0;
}

void replaceAllInPlace(std::string& s, std::string_view from, std::string_view to) {
  if (from.empty()) return;
  std::size_t pos = s.find(from);
  if (pos == std::string::npos) return;
  std::string out;
  out.reserve(s.size());
  std::size_t last = 0;
  while (pos != std::string::npos) {
    out.append(s, last, pos - last);
    out.append(to);
    last = pos + from.size();
    pos = s.find(from, last);
  }
  out.append(s, last, s.size() - last);
  s.swap(out);
}

// Replace first occurrence of `from` starting at `start` (0-based). Returns true if found.
bool replaceFirstFrom(std::string& s, std::size_t start, std::string_view from,
                      std::string_view to) {
  const std::size_t pos = s.find(from, start);
  if (pos == std::string::npos) return false;
  s.replace(pos, from.size(), to);
  return true;
}

// Bibliography keyword table matching src/mmwtex.c (first 5 most frequent, then alphabetical).
constexpr std::array<std::string_view, 43> kBibKeywords = {{
    "THEOREM",      "EQUATION",    "DEFINITION",  "LEMMA",        "EXERCISE",
    "AXIOM",        "CHAPTER",     "CLAIM",       "COMPARE",      "CONCLUSION",
    "CONDITION",    "CONJECTURE",  "COROLLARY",   "CRITERIA",     "CRITERION",
    "EXAMPLE",      "FACT",        "FIGURE",      "INTRODUCTION", "ITEM",
    "LEMMAS",       "LINE",        "LINES",       "NOTATION",     "NOTE",
    "OBSERVATION",  "PARAGRAPH",   "PART",        "POSTULATE",    "PROBLEM",
    "PROOF",        "PROPERTY",    "PROPOSITION", "REMARK",       "RESULT",
    "RULE",         "SCHEME",      "SCOLIA",      "SCOLION",      "SECTION",
    "STATEMENT",    "SUBSECTION",  "TABLE",
}};

struct BibKeywordBuckets {
  std::array<uint8_t, 256> start{};
  std::array<uint8_t, 256> count{};
  std::array<uint8_t, 43> indices{};
  constexpr BibKeywordBuckets() {
    std::array<uint8_t, 256> freq{};
    for (std::size_t i = 0; i < kBibKeywords.size(); ++i) {
      ++freq[static_cast<unsigned char>(kBibKeywords[i][0])];
    }
    uint8_t pos = 0;
    for (std::size_t c = 0; c < 256; ++c) {
      start[c] = pos;
      pos = static_cast<uint8_t>(pos + freq[c]);
    }
    std::array<uint8_t, 256> cur = start;
    for (std::size_t i = 0; i < kBibKeywords.size(); ++i) {
      const unsigned char ch = static_cast<unsigned char>(kBibKeywords[i][0]);
      indices[cur[ch]++] = static_cast<uint8_t>(i);
      ++count[ch];
    }
  }
};
constexpr BibKeywordBuckets kBibKeywordBuckets{};

// Precomputed RGB reference table matching PARTITIONS=28 in src/mmwtex.c.
constexpr int kSpectrumPartitions = 28;
constexpr std::array<double, kSpectrumPartitions + 1> kRedRef = {{
    251, 247, 238, 222, 203, 178, 154, 127, 110, 86,
     60,  30,   0,   0,   0,   0,   0,   0,   3, 71,
    110, 137, 169, 186, 204, 213, 221, 233, 239,
}};
constexpr std::array<double, kSpectrumPartitions + 1> kGreenRef = {{
      0,  12,  44,  71,  89, 108, 122, 131, 136, 141,
    144, 147, 148, 145, 145, 143, 140, 133, 127, 119,
    109,  99,  78,  57,  33,  16,   0,   0,   0,
}};
constexpr std::array<double, kSpectrumPartitions + 1> kBlueRef = {{
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,   0,  22,  61,  94, 127, 164, 218, 255, 255,
    255, 255, 255, 255, 249, 235, 222, 172, 132,
}};

// Exact keyword list matching src/mmwtex.c readTexDefs().
constexpr std::string_view kTexDefKeywords =
    "latexdef,htmldef,htmlvarcolor,htmltitle,htmlhome"
    ",althtmldef,exthtmltitle,exthtmlhome,exthtmllabel,htmldir"
    ",althtmldir,htmlbibliography,exthtmlbibliography"
    ",htmlcss,htmlfont,htmlexturl";

enum TexDefCmd : long {
  kCmdUnknown = 0,
  kCmdLatexDef = 1,
  kCmdHtmlDef = 2,
  kCmdHtmlVarColor = 3,
  kCmdHtmlTitle = 4,
  kCmdHtmlHome = 5,
  kCmdAltHtmlDef = 6,
  kCmdExtHtmlTitle = 7,
  kCmdExtHtmlHome = 8,
  kCmdExtHtmlLabel = 9,
  kCmdHtmlDir = 10,
  kCmdAltHtmlDir = 11,
  kCmdHtmlBibliography = 12,
  kCmdExtHtmlBibliography = 13,
  kCmdHtmlCss = 14,
  kCmdHtmlFont = 15,
  kCmdHtmlExtUrl = 16,
};

bool isSymDefCmd(long cmd) noexcept {
  return cmd == kCmdLatexDef || cmd == kCmdHtmlDef || cmd == kCmdAltHtmlDef;
}

std::string_view sliceBetween(std::string_view s, long start1, long stop1) noexcept {
  return segView(s, start1, stop1);
}

// Check if position `pos0` (0-based) is inside the first `<HTML>...</HTML>` block
// using the exact 1-based condition from mmwtex.c:
// pos1 > instr(1, s, "<HTML>") && pos1 < instr(1, s, "</HTML>").
bool inHtmlTagRange(std::string_view s, long pos1) noexcept {
  const long openPos = instr(1, s, "<HTML>");
  const long closePos = instr(1, s, "</HTML>");
  return pos1 > openPos && pos1 < closePos;
}

}  // namespace

std::size_t texDefWhiteSpaceLen(std::string_view sv) noexcept {
  std::size_t i = 0;
  const std::size_t n = sv.size();
  while (i < n) {
    const unsigned char ch = static_cast<unsigned char>(sv[i]);
    if (std::isalnum(ch)) return i;
    if (ch == '/' && i + 1 < n && sv[i + 1] == '*') {
      const std::size_t close = sv.find("*/", i + 2);
      if (close == std::string_view::npos) return n;
      i = close + 2;
      continue;
    }
    if (std::isgraph(ch)) return i;
    ++i;
  }
  return i;
}

std::size_t texDefTokenLen(std::string_view sv) noexcept {
  if (sv.empty()) return 0;
  const std::size_t n = sv.size();
  const unsigned char first = static_cast<unsigned char>(sv[0]);
  if (first == '"' || first == '\'') {
    const char q = sv[0];
    std::size_t i = 1;
    while (i < n) {
      const std::size_t next = sv.find(q, i);
      if (next == std::string_view::npos) return n;
      if (next + 1 < n && sv[next + 1] == q) {
        i = next + 2;
        continue;
      }
      return next + 1;
    }
    return n;
  }
  if (std::ispunct(first)) return 1;
  std::size_t i = 0;
  while (i < n && std::isalnum(static_cast<unsigned char>(sv[i]))) {
    ++i;
  }
  return i;
}

TexHtmlRenderer::TexHtmlRenderer(Database& db, Parser& parser, ConsoleIO& io)
    : db_(db), parser_(parser), io_(io) {}

void TexHtmlRenderer::eraseTexDefs() {
  texDefsRead = false;
  texDefs_.clear();
  htmlDefs_.clear();
  altHtmlDefs_.clear();
  texDefsByTok_.clear();
  htmlDefsByTok_.clear();
  altHtmlDefsByTok_.clear();

  htmlTitle.clear();
  htmlTitleAbbr.clear();
  htmlHome.clear();
  htmlHomeHREF.clear();
  htmlHomeIMG.clear();
  htmlCSS.clear();
  htmlFont.clear();
  htmlVarColor.clear();
  htmlExtUrl.clear();
  htmlBibliography.clear();
  extHtmlLabel.clear();
  extHtmlTitle.clear();
  extHtmlTitleAbbr.clear();
  extHtmlHome.clear();
  extHtmlHomeHREF.clear();
  extHtmlHomeIMG.clear();
  extHtmlBibliography.clear();
  htmlDir.clear();
  altHtmlDir.clear();
  sandboxHome.clear();
  sandboxHomeHREF.clear();
  sandboxHomeIMG.clear();
  sandboxTitle.clear();
  sandboxTitleAbbr.clear();
  htmlBibTags.clear();
  extHtmlBibTags.clear();
}

int TexHtmlRenderer::readTexDefs(bool errorsOnly, bool gifCheck) {
  const int curHtml = htmlFlag ? 1 : 0;
  const int curAlt = altHtmlFlag ? 1 : 0;

  if (saveHtmlFlag_ != curHtml || saveAltHtmlFlag_ != curAlt || !texDefsRead) {
    eraseTexDefs();
    saveHtmlFlag_ = curHtml;
    saveAltHtmlFlag_ = curAlt;
    if (!htmlFlag && altHtmlFlag) {
      io_.bug(2301);
    }
  } else {
    return 0;
  }

  // Default values overridden by $t directives if present.
  htmlTitle = "Metamath Test Page";
  htmlHome =
      "<A HREF=\"mmset.html\"><FONT SIZE=-2 FACE=sans-serif>"
      "<IMG SRC=\"mm.gif\" BORDER=0 ALT="
      "\"Home\" HEIGHT=32 WIDTH=32 ALIGN=MIDDLE STYLE=\"margin-bottom:0px\">"
      "Home</FONT></A>";

  if (!errorsOnly) {
    io_.print("Reading definitions from $t statement of %s...\n", io_.inputFn.c_str());
  }

  // Locate the single comment containing $t across statements 1..numStatements+1.
  std::string fileBuf;
  bool foundDollarT = false;
  std::size_t dollarTOffset = 0;

  const StmtId totalStmts = db_.numStatements;
  for (StmtId i = 1; i <= totalStmts + 1; ++i) {
    const SectionSlice& sec = db_.stmtMeta[static_cast<std::size_t>(i)].labelSection;
    const std::string_view sv = sec.view(db_.sourceBuf);
    if (sv.find("$t") != std::string_view::npos) {
      if (foundDollarT) {
        io_.print("?Error: There are two comments containing a $t keyword in \"%s\".\n",
                  io_.inputFn.c_str());
        return 2;
      }
      foundDollarT = true;
      fileBuf.assign(sv.data(), sv.size());
      dollarTOffset = sec.offset;
    }
  }

  // Find $t inside fileBuf.
  const std::size_t tPos = fileBuf.find("$t");
  if (!foundDollarT || tPos == std::string::npos) {
    io_.print("?Error: There is no $t command in the file \"%s\".\n", io_.inputFn.c_str());
    io_.printRaw("The file should have exactly one comment of the form $(...$t...$) with\n");
    io_.printRaw("the LaTeX and HTML definitions between $t and $).\n");
    return 2;
  }

  const std::size_t startIdx = tPos + 2;
  const std::size_t endIdx = fileBuf.find("$)", startIdx);
  if (endIdx == std::string::npos) {
    io_.print("?Error: There is no $) comment closure after the $t keyword in \"%s\".\n",
              io_.inputFn.c_str());
    return 2;
  }

  if (fileBuf.find("$t", endIdx) != std::string::npos) {
    io_.print("?Error: There are two comments containing a $t keyword in \"%s\".\n",
              io_.inputFn.c_str());
    return 2;
  }

  // Content strictly between $t and $), terminated with '\n' like C code.
  const std::string_view body(fileBuf.data() + startIdx, endIdx - startIdx);
  std::size_t pos = 0;

  struct SingleLineErr {
    std::size_t offset = 0;
    long len = 0;
  };
  std::vector<SingleLineErr> singleLineErrors;

  struct DefEntry {
    std::string name;
    std::string equiv;
  };
  std::vector<DefEntry> activeList;
  long numSymbs = 0;

  while (pos < body.size()) {
    pos += texDefWhiteSpaceLen(body.substr(pos));
    std::size_t tokLen = texDefTokenLen(body.substr(pos));
    if (tokLen == 0) break;

    const std::string_view cmdStr = body.substr(pos, tokLen);
    const long cmd = lookupEntry(cmdStr, kTexDefKeywords);
    if (cmd == kCmdUnknown) {
      parser_.rawSourceError(
          dollarTOffset + startIdx + pos,
          static_cast<long>(tokLen),
          "Expected \"latexdef\", \"htmldef\", \"htmlvarcolor\","
          " \"htmltitle\", \"htmlhome\", \"althtmldef\","
          " \"exthtmltitle\", \"exthtmlhome\", \"exthtmllabel\","
          " \"htmldir\", \"althtmldir\","
          " \"htmlbibliography\", \"exthtmlbibliography\","
          " \"htmlcss\", \"htmlfont\","
          " or \"htmlexturl\" here.");
      return 2;
    }
    pos += tokLen;

    std::string symName;
    if (isSymDefCmd(cmd)) {
      pos += texDefWhiteSpaceLen(body.substr(pos));
      tokLen = texDefTokenLen(body.substr(pos));
      if (tokLen == 0 || (body[pos] != '"' && body[pos] != '\'')) {
        std::size_t errPos = pos;
        long errLen = static_cast<long>(tokLen);
        if (tokLen == 0) {
          if (errPos > 0) --errPos;
          errLen = 1;
        }
        parser_.rawSourceError(dollarTOffset + startIdx + errPos, errLen,
                               "Expected a quoted string here.");
        return 2;
      }
      const char q = body[pos];
      const std::string_view raw =
          (tokLen >= 2) ? body.substr(pos + 1, tokLen - 2) : std::string_view{};
      symName = unescapeDoubledQuote(raw, q);
      pos += tokLen;

      // Expect "as".
      pos += texDefWhiteSpaceLen(body.substr(pos));
      tokLen = texDefTokenLen(body.substr(pos));
      if (tokLen == 0 || body.substr(pos, tokLen) != "as") {
        std::size_t errPos = pos;
        long errLen = static_cast<long>(tokLen);
        if (tokLen == 0) {
          if (errPos > 0) --errPos;
          errLen = 1;
        }
        parser_.rawSourceError(dollarTOffset + startIdx + errPos, errLen,
                               "Expected the keyword \"as\" here.");
        return 2;
      }
      pos += tokLen;
    }

    // Parse "<string>" + "<string>" + ... ;
    std::string value;
    while (true) {
      pos += texDefWhiteSpaceLen(body.substr(pos));
      tokLen = texDefTokenLen(body.substr(pos));
      if (tokLen == 0 || (body[pos] != '"' && body[pos] != '\'')) {
        std::size_t errPos = pos;
        long errLen = static_cast<long>(tokLen);
        if (tokLen == 0) {
          if (errPos > 0) --errPos;
          errLen = 1;
        }
        parser_.rawSourceError(dollarTOffset + startIdx + errPos, errLen,
                               "Expected a quoted string here.");
        return 2;
      }
      const char q = body[pos];
      const std::string_view raw =
          (tokLen >= 2) ? body.substr(pos + 1, tokLen - 2) : std::string_view{};
      std::string part = unescapeDoubledQuote(raw, q);
      const std::size_t nlPos = part.find('\n');
      if (nlPos != std::string::npos) {
        singleLineErrors.push_back(
            {dollarTOffset + startIdx + pos, static_cast<long>(nlPos + 1)});
      }
      value.append(part);
      pos += tokLen;

      pos += texDefWhiteSpaceLen(body.substr(pos));
      tokLen = texDefTokenLen(body.substr(pos));
      if (tokLen != 1 || (body[pos] != '+' && body[pos] != ';')) {
        std::size_t errPos = pos;
        long errLen = static_cast<long>(tokLen);
        if (tokLen == 0) {
          if (errPos > 0) --errPos;
          errLen = 1;
        }
        parser_.rawSourceError(dollarTOffset + startIdx + errPos, errLen,
                               "Expected \"+\" or \";\" here.");
        return 2;
      }
      const char delim = body[pos];
      pos += tokLen;
      if (delim == ';') break;
    }

    const bool isActiveMode =
        (cmd == kCmdLatexDef && !htmlFlag) ||
        (cmd == kCmdHtmlDef && htmlFlag && !altHtmlFlag) ||
        (cmd == kCmdAltHtmlDef && htmlFlag && altHtmlFlag);

    if (cmd == kCmdLatexDef) {
      texDefs_.insert_or_assign(symName, value);
    } else if (cmd == kCmdHtmlDef) {
      htmlDefs_.insert_or_assign(symName, value);
    } else if (cmd == kCmdAltHtmlDef) {
      altHtmlDefs_.insert_or_assign(symName, value);
    } else if (cmd == kCmdHtmlVarColor) {
      htmlVarColor.append(" &nbsp;");
      htmlVarColor.append(value);
    } else if (cmd == kCmdHtmlTitle) {
      htmlTitle = std::move(value);
    } else if (cmd == kCmdHtmlHome) {
      htmlHome = std::move(value);
    } else if (cmd == kCmdExtHtmlTitle) {
      extHtmlTitle = std::move(value);
    } else if (cmd == kCmdExtHtmlHome) {
      extHtmlHome = std::move(value);
    } else if (cmd == kCmdExtHtmlLabel) {
      extHtmlLabel = std::move(value);
    } else if (cmd == kCmdHtmlDir) {
      htmlDir = std::move(value);
    } else if (cmd == kCmdAltHtmlDir) {
      altHtmlDir = std::move(value);
    } else if (cmd == kCmdHtmlBibliography) {
      htmlBibliography = std::move(value);
    } else if (cmd == kCmdExtHtmlBibliography) {
      extHtmlBibliography = std::move(value);
    } else if (cmd == kCmdHtmlCss) {
      htmlCSS = std::move(value);
      replaceAllInPlace(htmlCSS, "\\n", "\n");
    } else if (cmd == kCmdHtmlFont) {
      htmlFont = std::move(value);
    } else if (cmd == kCmdHtmlExtUrl) {
      htmlExtUrl = std::move(value);
    }

    if (isActiveMode) {
      activeList.push_back({std::move(symName), std::move(value)});
      ++numSymbs;
    }
  }

  if (!errorsOnly) {
    io_.print("%ld typesetting statements were read from \"%s\".\n", numSymbs,
              io_.inputFn.c_str());
  }

  // Report any multi-line string errors collected during parsing (matches pass-2 order).
  for (const auto& e : singleLineErrors) {
    parser_.rawSourceError(e.offset, e.len, "String should be on a single line.");
  }

  // Sort active definitions by token name to match C warning order.
  std::sort(activeList.begin(), activeList.end(),
            [](const DefEntry& a, const DefEntry& b) { return a.name < b.name; });

  const std::string_view defKind =
      htmlFlag ? (altHtmlFlag ? "an althtmldef" : "an htmldef") : "a latexdef";
  bool warningFound = false;

  // Duplicate definitions check.
  for (std::size_t i = 1; i < activeList.size(); ++i) {
    if (activeList[i].name == activeList[i - 1].name) {
      std::string msg;
      msg.reserve(64 + activeList[i].name.size() + defKind.size());
      msg.append("?Warning: Token ");
      msg.append(activeList[i].name);
      msg.append(" is defined more than once in ");
      msg.append(defKind);
      msg.append(" statement.");
      io_.printLongLine(msg, "", " ");
      warningFound = true;
    }
  }

  // Check all definitions correspond to a declared $v or $c math token.
  for (const auto& entry : activeList) {
    const auto it = db_.mathTokenFirst.find(entry.name);
    if (it == db_.mathTokenFirst.end() || it->second >= db_.numMathTokens) {
      std::string msg;
      msg.reserve(96 + entry.name.size() + defKind.size());
      msg.append("?Warning: The token \"");
      msg.append(entry.name);
      msg.append("\", which was defined in ");
      msg.append(defKind);
      msg.append(" statement, was not declared in any $v or $c statement.");
      io_.printLongLine(msg, "", " ");
      warningFound = true;
    }
  }

  // Check all declared math tokens have typesetting definitions.
  const auto& curMap = activeDefs();
  for (TokenId i = 0; i < db_.numMathTokens; ++i) {
    const std::string& tokName = db_.mathTokens[static_cast<std::size_t>(i)].tokenName;
    if (curMap.find(tokName) == curMap.end()) {
      std::string msg;
      msg.reserve(104 + tokName.size() + defKind.size());
      msg.append("?Warning: The token \"");
      msg.append(tokName);
      msg.append("\", which was defined in a $v or $c statement, was not declared in ");
      msg.append(defKind);
      msg.append(" statement.");
      io_.printLongLine(msg, "", " ");
      warningFound = true;
    }
  }

  // Check that all GIFs/PNGs referenced in IMG SRC=... exist.
  if (htmlFlag) {
    for (const auto& entry : activeList) {
      const std::string_view equiv = entry.equiv;
      std::size_t k = 0;
      while (true) {
        const std::size_t j = equiv.find("IMG SRC=", k);
        if (j == std::string_view::npos) break;
        if (j + 8 >= equiv.size()) break;
        const char quote = equiv[j + 8];
        const std::size_t endQ = equiv.find(quote, j + 9);
        if (endQ == std::string_view::npos) break;
        const std::string imgName(equiv.substr(j + 9, endQ - (j + 9)));
        k = endQ + 1;
        if (gifCheck) {
          std::FILE* tmpFp = std::fopen(imgName.c_str(), "r");
          if (!tmpFp) {
            std::string msg;
            msg.reserve(80 + imgName.size());
            msg.append("?Warning: The file \"");
            msg.append(imgName);
            msg.append("\", which is referenced in an htmldef statement, was not found.");
            io_.printLongLine(msg, "", " ");
            warningFound = true;
          } else {
            std::fclose(tmpFp);
          }
        }
      }
    }
  }

  // Look up extended database start label.
  if (!extHtmlLabel.empty()) {
    StmtId found = db_.lookupAnyLabel(extHtmlLabel);
    if (found < 1) {
      found = totalStmts + 1;
      io_.printLongLine(
          "?Warning: There is no statement with label \"" + extHtmlLabel +
              "\" (specified by exthtmllabel in the database source $t comment).  "
              "Use SHOW LABELS for a list of valid labels.",
          "", " ");
      warningFound = true;
    }
    extHtmlStmt = found;
  } else {
    extHtmlStmt = totalStmts + 1;
  }

  assignMathboxInfo();
  if (extHtmlStmt == totalStmts + 1) extHtmlStmt = mathboxStmt;

  sandboxHome =
      "<A HREF=\"mmtheorems.html#sandbox:bighdr\">"
      "<FONT SIZE=-2 FACE=sans-serif>"
      "<IMG SRC=\"_sandbox.gif\" BORDER=0 ALT="
      "\"Table of Contents\" HEIGHT=32 WIDTH=32 ALIGN=MIDDLE>"
      "Table of Contents</FONT></A>";
  sandboxHomeHREF = "mmtheorems.html#sandbox:bighdr";
  sandboxHomeIMG = "_sandbox.gif";
  sandboxTitleAbbr = "Users' Mathboxes";
  sandboxTitle = "Users' Mathboxes";

  // Extract derived variables from htmlHome.
  long p1 = instr(1, htmlHome, "HREF=\"") + 5;
  if (p1 == 5) {
    io_.printLongLine("?Warning: In the $t comment, htmlhome has no 'HREF=\"'.", "", " ");
    warningFound = true;
  }
  long p2 = instr(p1 + 1, htmlHome, "\"");
  htmlHomeHREF = seg(htmlHome, p1 + 1, p2 - 1);

  p1 = instr(1, htmlHome, "IMG SRC=\"") + 8;
  if (p1 == 8) {
    io_.printLongLine("?Warning: In the $t comment, htmlhome has no 'IMG SRC=\"'.", "", " ");
    warningFound = true;
  }
  p2 = instr(p1 + 1, htmlHome, "\"");
  htmlHomeIMG = seg(htmlHome, p1 + 1, p2 - 1);

  htmlTitleAbbr = extractUpperAbbr(htmlTitle) + " Home";

  if (extHtmlStmt < totalStmts + 1 && extHtmlStmt != mathboxStmt) {
    p1 = instr(1, extHtmlHome, "HREF=\"") + 5;
    if (p1 == 5) {
      io_.printLongLine("?Warning: In the $t comment, exthtmlhome has no 'HREF=\"'.", "", " ");
      warningFound = true;
    }
    p2 = instr(p1 + 1, extHtmlHome, "\"");
    extHtmlHomeHREF = seg(extHtmlHome, p1 + 1, p2 - 1);

    p1 = instr(1, extHtmlHome, "IMG SRC=\"") + 8;
    if (p1 == 8) {
      io_.printLongLine("?Warning: In the $t comment, exthtmlhome has no 'IMG SRC=\"'.", "", " ");
      warningFound = true;
    }
    p2 = instr(p1 + 1, extHtmlHome, "\"");
    extHtmlHomeIMG = seg(extHtmlHome, p1 + 1, p2 - 1);

    extHtmlTitleAbbr = extractUpperAbbr(extHtmlTitle) + " Home";
  }

  // Build O(1) TokenId -> definition views for active $t maps.
  const auto buildByTok = [&](const FlatHashMap<std::string, std::string>& defs,
                              std::vector<std::string_view>& out) {
    out.assign(static_cast<std::size_t>(db_.numMathTokens), std::string_view{});
    for (TokenId tid = 0; tid < db_.numMathTokens; ++tid) {
      const auto it = defs.find(db_.mathTokens[static_cast<std::size_t>(tid)].tokenName);
      if (it != defs.end()) {
        out[static_cast<std::size_t>(tid)] = it->second;
      }
    }
  };
  if (!htmlFlag) {
    buildByTok(texDefs_, texDefsByTok_);
  } else if (altHtmlFlag) {
    buildByTok(altHtmlDefs_, altHtmlDefsByTok_);
  } else {
    buildByTok(htmlDefs_, htmlDefsByTok_);
  }

  texDefsRead = true;
  return warningFound ? 1 : 0;
}

std::string TexHtmlRenderer::asciiToTt(std::string_view s) const {
  if (htmlFlag && s.find_first_of("<>\"") == std::string_view::npos) {
    return std::string(s);
  }
  std::string out;
  out.reserve(s.size() + s.size() / 4);
  if (!htmlFlag) {
    for (char c : s) {
      switch (c) {
        case ' ':
        case '$':
        case '%':
        case '#':
        case '{':
        case '}':
        case '&':
          out.push_back('\\');
          out.push_back(c);
          break;
        case '^':
          out.append("\\^{ }");
          break;
        case '\\':
        case '|':
        case '<':
        case '>':
        case '"':
        case '~':
        case '_':
          out.append("\\char`\\");
          out.push_back(c);
          break;
        default:
          out.push_back(c);
          break;
      }
    }
  } else {
    for (std::size_t i = 0; i < s.size(); ++i) {
      const char c = s[i];
      if (c == '<') {
        if (s.substr(i, 6) == "<HTML>") {
          out.append("<HTML>");
          if (i + 6 < s.size()) out.push_back(s[i + 6]);
          i += 6;
          continue;
        }
        if (s.substr(i, 7) == "</HTML>") {
          out.append("</HTML>");
          if (i + 7 < s.size()) out.push_back(s[i + 7]);
          i += 7;
          continue;
        }
        out.append("&lt;");
      } else if (c == '>') {
        out.append("&gt;");
      } else if (c == '"') {
        out.append("&quot;");
      } else {
        out.push_back(c);
      }
    }
  }
  return out;
}

std::string_view TexHtmlRenderer::tokenToTexView(std::string_view mtoken, StmtId statemNum,
                                                 std::string& fallback) {
  if (!texDefsRead) {
    io_.bug(2320);
  }

  const auto& defs = activeDefs();
  const auto it = defs.find(mtoken);
  if (it != defs.end()) {
    return it->second;
  }

  // Warn user (bypassing outputToString).
  const bool saveOutputToString = io_.outputToString;
  io_.outputToString = false;
  if (statemNum < 0 || statemNum > db_.numStatements) io_.bug(2331);
  if (statemNum > 0) {
    std::string msg;
    msg.append("?Warning: In the comment for statement \"");
    msg.append(db_.stmtMeta[static_cast<std::size_t>(statemNum)].labelName);
    msg.append("\", math symbol token \"");
    msg.append(mtoken);
    msg.append("\" does not have a LaTeX and/or an HTML definition.");
    io_.printLongLine(msg, "", " ");
  } else {
    std::string msg;
    msg.append("?Warning: Math symbol token \"");
    msg.append(mtoken);
    msg.append("\" does not have a LaTeX and/or an HTML definition.");
    io_.printLongLine(msg, "", " ");
  }
  io_.outputToString = saveOutputToString;

  // Built-in fallback conversion.
  std::string_view src = mtoken;
  if (src.size() >= 2 && src[0] == '~' &&
      std::isalpha(static_cast<unsigned char>(src[1]))) {
    src.remove_prefix(1);
  }

  fallback.clear();
  fallback.reserve(src.size() * 2 + 12);
  if (!htmlFlag) fallback.append("\\mathrm{");
  for (char c : src) {
    if (std::ispunct(static_cast<unsigned char>(c))) {
      const char one[1] = {c};
      const std::string esc = asciiToTt(std::string_view(one, 1));
      if (!htmlFlag) {
        fallback.append("{\\tt ");
        fallback.append(esc);
        fallback.push_back('}');
      } else {
        fallback.append(esc);
      }
    } else {
      fallback.push_back(c);
    }
  }
  if (!htmlFlag) fallback.push_back('}');
  return fallback;
}

std::string_view TexHtmlRenderer::tokenIdToTexView(TokenId tokId, StmtId statemNum,
                                                    std::string& fallback) {
  const auto& byTok = activeDefsByTok();
  if (tokId >= 0 && static_cast<std::size_t>(tokId) < byTok.size()) {
    const std::string_view v = byTok[static_cast<std::size_t>(tokId)];
    if (v.data() != nullptr) return v;
  }
  return tokenToTexView(db_.mathTokens[static_cast<std::size_t>(tokId)].tokenName,
                        statemNum, fallback);
}

std::string TexHtmlRenderer::tokenToTex(std::string_view mtoken, StmtId statemNum) {
  std::string fallback;
  const std::string_view v = tokenToTexView(mtoken, statemNum, fallback);
  if (v.data() == fallback.data() && v.size() == fallback.size()) {
    return fallback;
  }
  return std::string(v);
}

std::string TexHtmlRenderer::asciiMathToTex(std::string_view mathComment, StmtId statemNum) {
  std::string texLine;
  texLine.reserve(mathComment.size() * 2);
  std::string lastTex;
  std::size_t pos = 0;

  std::string fallbackTex;
  while (pos < mathComment.size()) {
    pos += whiteSpaceLen(mathComment.substr(pos));
    const std::size_t len = tokenLen(mathComment.substr(pos));
    if (len == 0) break;

    const std::string_view tok = mathComment.substr(pos, len);
    pos += len;

    const std::string_view tex = tokenToTexView(tok, statemNum, fallbackTex);
    if (!htmlFlag) {
      const bool alphnew = !tex.empty() &&
                           std::isalpha(static_cast<unsigned char>(tex[0])) != 0;
      const bool unknownnew = startsWith(tex, "\\mathrm{");
      const bool alphold = !lastTex.empty() &&
                           std::isalpha(static_cast<unsigned char>(lastTex[0])) != 0;
      // Preserve exact C behavior (checks tex for unknownold).
      const bool unknownold = startsWith(tex, "\\mathrm{");
      if ((alphold || unknownold) && (alphnew || unknownnew)) {
        texLine.append("\\,");
      }
      texLine.append(tex);
      texLine.push_back(' ');
    } else {
      texLine.append(tex);
    }
    lastTex = std::move(tex);
  }
  return texLine;
}

std::string_view TexHtmlRenderer::getCommentModeSection(std::string_view& src, char& mode) const {
  if (!io_.outputToString) io_.bug(2319);

  if (src.empty()) {
    mode = 0;
    return {};
  }

  std::size_t stripPrefix = 0;
  if (src[0] != kDollarSubst) {
    mode = 'n';
  } else if (src.size() >= 2) {
    stripPrefix = 2;
    switch (src[1]) {
      case 'l':
      case 'm':
      case 'n':
        mode = src[1];
        break;
      case ')':
        io_.bug(2317);
        mode = 0;
        return {};
      default:
        mode = 'n';
        break;
    }
  } else {
    mode = 'n';
    stripPrefix = src.size();
  }

  std::size_t p = 1;
  while (p < src.size()) {
    if (src[p] == kDollarSubst && p + 1 < src.size()) {
      const char next = src[p + 1];
      if (next == 'l' || next == 'm' || next == 'n' || next == ')') {
        if (next == ')') io_.bug(2318);
        break;
      }
    }
    ++p;
  }

  const std::string_view section = (p > stripPrefix) ? src.substr(stripPrefix, p - stripPrefix)
                                                     : std::string_view{};
  src.remove_prefix(p);
  return section;
}

void TexHtmlRenderer::printTexHeader(bool texHeaderFlag) {
  if (readTexDefs(false, true) == 2) {
    io_.printRaw("?There was an error in the $t comment's LaTeX/HTML definitions.\n");
    return;
  }

  io_.outputToString = true;

  if (!htmlFlag) {
    io_.print("%% This LaTeX file was created by Metamath on %s %s.\n",
              currentDate().c_str(), currentTime().c_str());

    if (texHeaderFlag && !oldTexFlag) {
      io_.printRaw("\\documentclass{article}\n");
      io_.printRaw("\\usepackage{amssymb} % amssymb must be loaded before phonetic\n");
      io_.printRaw("\\usepackage{phonetic} % for \\riota\n");
      io_.printRaw("\\usepackage{mathrsfs} % for \\mathscr\n");
      io_.printRaw("\\usepackage{mathtools} % loads package amsmath\n");
      io_.printRaw("\\usepackage{amsthm} % amsthm must be loaded after amsmath\n");
      io_.printRaw("\\theoremstyle{plain}\n");
      io_.printRaw("\\newtheorem{theorem}{Theorem}[section]\n");
      io_.printRaw("\\newtheorem{definition}[theorem]{Definition}\n");
      io_.printRaw("\\newtheorem{lemma}[theorem]{Lemma}\n");
      io_.printRaw("\\newtheorem{axiom}{Axiom}\n");
      io_.printRaw("\\allowdisplaybreaks[1] % Allow page breaks in {align}\n");
      io_.printRaw("\\usepackage[plainpages=false,pdfpagelabels]{hyperref}\n");
      io_.printRaw("\\hypersetup{colorlinks} % Get rid of boxes around links\n");
      io_.printRaw("\\begin{document}\n");
      io_.printRaw("\n");
    }

    if (texHeaderFlag && oldTexFlag) {
      io_.printRaw("\\documentclass[leqno]{article}\n");
      io_.printRaw("\\usepackage{amssymb} % amssymb must be loaded before phonetic\n");
      io_.printRaw("\\usepackage{phonetic} % for \\riota\n");
      io_.printRaw("\\usepackage{mathrsfs} % for \\mathscr\n");
      io_.printRaw("\\usepackage{mathtools} % loads package amsmath\n");
      io_.printRaw("\\raggedbottom\n");
      io_.printRaw("\\raggedright\n");
      io_.printRaw("%\\title{Your title here}\n");
      io_.printRaw("%\\author{Your name here}\n");
      io_.printRaw("\\begin{document}\n");
      io_.printRaw("%\\maketitle\n");
      io_.printRaw("\\newbox\\mlinebox\n");
      io_.printRaw("\\newbox\\mtrialbox\n");
      io_.printRaw("\\newbox\\startprefix  % Prefix for first line of a formula\n");
      io_.printRaw("\\newbox\\contprefix  % Prefix for continuation line of a formula\n");
      io_.printRaw("\\def\\startm{  % Initialize formula line\n");
      io_.printRaw("  \\setbox\\mlinebox=\\hbox{\\unhcopy\\startprefix}\n");
      io_.printRaw("}\n");
      io_.printRaw("\\def\\m#1{  % Add a symbol to the formula\n");
      io_.printRaw("  \\setbox\\mtrialbox=\\hbox{\\unhcopy\\mlinebox $\\,#1$}\n");
      io_.printRaw("  \\ifdim\\wd\\mtrialbox>\\hsize\n");
      io_.printRaw("    \\box\\mlinebox\n");
      io_.printRaw("    \\setbox\\mlinebox=\\hbox{\\unhcopy\\contprefix $\\,#1$}\n");
      io_.printRaw("  \\else\n");
      io_.printRaw("    \\setbox\\mlinebox=\\hbox{\\unhbox\\mtrialbox}\n");
      io_.printRaw("  \\fi\n");
      io_.printRaw("}\n");
      io_.printRaw("\\def\\endm{  % Output the last line of a formula\n");
      io_.printRaw("  \\box\\mlinebox\n");
      io_.printRaw("}\n");
    }
  } else {
    io_.printRaw("<!DOCTYPE HTML PUBLIC \"-//W3C//DTD HTML 4.01 Transitional//EN\"\n");
    io_.printRaw("    \"http://www.w3.org/TR/html4/loose.dtd\">\n");
    io_.printRaw("<HTML LANG=\"EN-US\">\n");
    io_.printRaw("<HEAD>\n");
    io_.printRaw("<META HTTP-EQUIV=\"Content-Type\" CONTENT=\"text/html; charset=iso-8859-1\">\n");
    io_.printRaw("<META NAME=\"viewport\" CONTENT=\"width=device-width, initial-scale=1.0\">\n");

    io_.printRaw("<STYLE TYPE=\"text/css\">\n");
    io_.printRaw("<!--\n");
    io_.printRaw("img { margin-bottom: -4px }\n");
    io_.printRaw(".r { font-family: \"Arial Narrow\";\n");
    io_.printRaw("     font-size: x-small;\n");
    io_.printRaw("   }\n");
    io_.printRaw(".i { font-family: \"Arial Narrow\";\n");
    io_.printRaw("     font-size: x-small;\n");
    io_.printRaw("     color: gray;\n");
    io_.printRaw("   }\n");
    io_.printRaw("-->\n");
    io_.printRaw("</STYLE>\n");
    io_.printLongLine(htmlCSS, "", " ");

    const std::string_view pageBase =
        leftView(texFileName, static_cast<long>(texFileName.size()) - 5);
    std::string localSandboxTitle;

    if (showStatement < extHtmlStmt) {
      io_.printRaw("<TITLE>");
      io_.printRaw(pageBase);
      io_.printRaw(" - ");
      io_.printRaw(htmlTitle);
      io_.printRaw("</TITLE>\n");
    } else if (showStatement < mathboxStmt) {
      io_.printRaw("<TITLE>");
      io_.printRaw(pageBase);
      io_.printRaw(" - ");
      io_.printRaw(extHtmlTitle);
      io_.printRaw("</TITLE>\n");
    } else {
      std::string hugeHdr, bigHdr, smallHdr, tinyHdr;
      std::string hugeHdrC, bigHdrC, smallHdrC, tinyHdrC;
      for (StmtId i = showStatement; i > mathboxStmt; --i) {
        const char t = db_.statements[static_cast<std::size_t>(i)].type;
        if (t == kStmtA || t == kStmtP) {
          getSectionHeadings(i, hugeHdr, bigHdr, smallHdr, tinyHdr,
                             hugeHdrC, bigHdrC, smallHdrC, tinyHdrC,
                             false, false);
          if (!bigHdr.empty()) break;
        }
      }
      localSandboxTitle = !bigHdr.empty() ? bigHdr : sandboxTitle;
      io_.printLongLine("<TITLE>" + std::string(pageBase) + " - " + localSandboxTitle + "</TITLE>",
                        "", "\"");
    }

    io_.printRaw(
        "<LINK REL=\"shortcut icon\" HREF=\"favicon.ico\" TYPE=\"image/x-icon\">\n");
    io_.printRaw("</HEAD>\n");
    io_.printRaw("<BODY BGCOLOR=\"#FFFFFF\">\n");
    io_.printRaw("<TABLE BORDER=0 CELLSPACING=0 CELLPADDING=0 WIDTH=\"100%\">\n");
    io_.printRaw("  <TR>\n");
    io_.printRaw("    <TD ALIGN=LEFT VALIGN=TOP WIDTH=\"25%\"><A HREF=\n");

    const std::string& homeHref = (showStatement < extHtmlStmt)
                                      ? htmlHomeHREF
                                      : ((showStatement < mathboxStmt) ? extHtmlHomeHREF
                                                                       : sandboxHomeHREF);
    const std::string& homeImg = (showStatement < extHtmlStmt)
                                     ? htmlHomeIMG
                                     : ((showStatement < mathboxStmt) ? extHtmlHomeIMG
                                                                      : sandboxHomeIMG);
    const std::string& titleAbbr = (showStatement < extHtmlStmt)
                                       ? htmlTitleAbbr
                                       : ((showStatement < mathboxStmt) ? extHtmlTitleAbbr
                                                                        : sandboxTitleAbbr);
    const std::string& pageTitle = (showStatement < extHtmlStmt)
                                       ? htmlTitle
                                       : ((showStatement < mathboxStmt) ? extHtmlTitle
                                                                        : localSandboxTitle);

    io_.print("    \"%s\"><IMG SRC=\"%s\"\n", homeHref.c_str(), homeImg.c_str());
    io_.printRaw("      BORDER=0\n");
    io_.print("      ALT=\"%s\"\n", titleAbbr.c_str());
    io_.print("      TITLE=\"%s\"\n", titleAbbr.c_str());
    io_.printRaw("      HEIGHT=32 WIDTH=32 ALIGN=TOP STYLE=\"margin-bottom:0px\"></A>\n");
    io_.printRaw("    </TD>\n");
    io_.print("    <TD ALIGN=CENTER COLSPAN=2 VALIGN=TOP><FONT SIZE=\"+3\" COLOR=%.*s><B>\n",
              static_cast<int>(GREEN_TITLE_COLOR.size()), GREEN_TITLE_COLOR.data());
    io_.print("%s\n", pageTitle.c_str());
    io_.printRaw("      </B></FONT></TD>\n");

    if (texHeaderFlag) {
      io_.printRaw("    <TD ALIGN=RIGHT VALIGN=TOP WIDTH=\"25%\">\n");
      io_.printRaw("      <FONT SIZE=-1 FACE=sans-serif>\n");

      const StmtId totalStmts = db_.numStatements;
      StmtId prevStmt = 0;
      bool wrapped = false;
      for (StmtId i = showStatement - 1; i >= 1; --i) {
        const char t = db_.statements[static_cast<std::size_t>(i)].type;
        if (t == kStmtP || t == kStmtA) {
          prevStmt = i;
          break;
        }
      }
      if (prevStmt == 0) {
        wrapped = true;
        for (StmtId i = totalStmts; i >= 1; --i) {
          const char t = db_.statements[static_cast<std::size_t>(i)].type;
          if (t == kStmtP || t == kStmtA) {
            prevStmt = i;
            break;
          }
        }
      }
      if (prevStmt == 0) io_.bug(2314);
      io_.print("      <A HREF=\"%s.html\">\n",
                db_.stmtMeta[static_cast<std::size_t>(prevStmt)].labelName.c_str());
      io_.printRaw(!wrapped ? "      &lt; Previous</A>&nbsp;&nbsp;\n"
                            : "      &lt; Wrap</A>&nbsp;&nbsp;\n");

      StmtId nextStmt = 0;
      wrapped = false;
      for (StmtId i = showStatement + 1; i <= totalStmts; ++i) {
        const char t = db_.statements[static_cast<std::size_t>(i)].type;
        if (t == kStmtP || t == kStmtA) {
          nextStmt = i;
          break;
        }
      }
      if (nextStmt == 0) {
        wrapped = true;
        for (StmtId i = 1; i <= totalStmts; ++i) {
          const char t = db_.statements[static_cast<std::size_t>(i)].type;
          if (t == kStmtP || t == kStmtA) {
            nextStmt = i;
            break;
          }
        }
      }
      if (nextStmt == 0) io_.bug(2315);
      io_.print("      <A HREF=\"%s.html\">%s</A>\n",
                db_.stmtMeta[static_cast<std::size_t>(nextStmt)].labelName.c_str(),
                !wrapped ? "Next &gt;" : "Wrap &gt;");

      io_.printRaw("      </FONT><FONT FACE=sans-serif SIZE=-2>\n");
      const auto& curMeta = db_.stmtMeta[static_cast<std::size_t>(showStatement)];
      const long pageNum = ((curMeta.pinkNumber - 1) / 100) + 1;
      io_.printLongLine("      <BR><A HREF=\"mmtheorems" + std::to_string(pageNum) +
                            ".html#" + curMeta.labelName + "\">Nearby theorems</A>",
                        " ", " ");
      io_.printRaw("      </FONT>\n");
      io_.printRaw("    </TD>\n");
      io_.printRaw("  </TR>\n");
      io_.printRaw("  <TR>\n");
      io_.printRaw("    <TD COLSPAN=2 ALIGN=LEFT VALIGN=TOP><FONT SIZE=-2\n");
      io_.printRaw("      FACE=sans-serif>\n");
      io_.printRaw("      <A HREF=\"../mm.html\">Mirrors</A>&nbsp; &gt;\n");
      io_.printRaw("      &nbsp;<A HREF=\"../index.html\">Home</A>&nbsp; &gt;\n");
      const std::string& bcHref =
          (showStatement < extHtmlStmt)
              ? htmlHomeHREF
              : ((showStatement < mathboxStmt) ? extHtmlHomeHREF : htmlHomeHREF);
      const std::string& bcAbbr =
          (showStatement < extHtmlStmt)
              ? htmlTitleAbbr
              : ((showStatement < mathboxStmt) ? extHtmlTitleAbbr : htmlTitleAbbr);
      io_.print("      &nbsp;<A HREF=\"%s\">%s</A>&nbsp; &gt;\n",
                bcHref.c_str(), bcAbbr.c_str());
      io_.printRaw("      &nbsp;<A HREF=\"mmtheorems.html\">Th. List</A>&nbsp; &gt;\n");
      if (showStatement >= mathboxStmt) {
        io_.printRaw("      &nbsp;<A HREF=\"mmtheorems.html#sandbox:bighdr\">\n");
        io_.printRaw("      Mathboxes</A>&nbsp; &gt;\n");
      }
      io_.print("      &nbsp;%.*s\n", static_cast<int>(pageBase.size()), pageBase.data());
      io_.printRaw("      </FONT>\n");
      io_.printRaw("    </TD>\n");
      io_.printRaw("    <TD COLSPAN=2 ALIGN=RIGHT VALIGN=TOP>\n");
      io_.printRaw("      <FONT SIZE=-2 FACE=sans-serif>\n");

      std::string extUrl = htmlExtUrl;
      replaceAllInPlace(extUrl, "*", curMeta.labelName);
      io_.printLongLine(extUrl, "", " ");

      if (!htmlDir.empty()) {
        if (altHtmlFlag) {
          io_.print("      <A HREF=\"%s%s\">GIF version</A>\n",
                    htmlDir.c_str(), texFileName.c_str());
        } else {
          io_.print("      <A HREF=\"%s%s\">Unicode version</A>\n",
                    altHtmlDir.c_str(), texFileName.c_str());
        }
      }
    } else {
      io_.printRaw("      <TD ALIGN=RIGHT VALIGN=TOP\n");
      io_.printRaw("       ><FONT FACE=sans-serif SIZE=-2>\n");
      if (!htmlDir.empty()) {
        io_.printRaw("\n");
        if (altHtmlFlag) {
          io_.printRaw("This is the Unicode version.<BR>\n");
          io_.print("<A HREF=\"%s%s\">Change to GIF version</A>\n",
                    htmlDir.c_str(), texFileName.c_str());
        } else {
          io_.printRaw("This is the GIF version.<BR>\n");
          io_.print("<A HREF=\"%s%s\">Change to Unicode version</A>\n",
                    altHtmlDir.c_str(), texFileName.c_str());
        }
      } else {
        io_.printRaw("&nbsp;\n");
      }
    }

    io_.printRaw("      </FONT>\n");
    io_.printRaw("    </TD>\n");
    io_.printRaw("  </TR>\n");
    io_.printRaw("</TABLE>\n");
    io_.printRaw("<HR NOSHADE SIZE=1>\n");
  }

  std::fwrite(io_.printString.data(), 1, io_.printString.size(), texFilePtr);
  io_.printString.clear();
  io_.outputToString = false;
}

bool TexHtmlRenderer::fastCheckTexComment(std::string_view cmt) const {
  if (!texDefsRead || !htmlFlag) return false;
  // Conservatively replay serially on HTML tags, comments with "$)", or anything unusual.
  if (cmt.find('<') != std::string_view::npos ||
      cmt.find("$)") != std::string_view::npos ||
      cmt.find(kDollarSubst) != std::string_view::npos) {
    return false;
  }
  const auto& defs = activeDefs();
  const std::size_t n = cmt.size();
  bool inMath = false;
  std::size_t i = 0;
  while (i < n) {
    const unsigned char c = static_cast<unsigned char>(cmt[i]);
    if (inMath) {
      if (c == '`') {
        if (i + 1 < n && cmt[i + 1] == '`') {
          // Escaped backtick inside math — let exact path handle tokenization.
          return false;
        }
        inMath = false;
        ++i;
        continue;
      }
      // Skip whitespace matching TexDefWhiteSpaceLen.
      while (i < n && std::isspace(static_cast<unsigned char>(cmt[i]))) ++i;
      if (i >= n) break;
      if (cmt[i] == '`') continue;
      // Read token matching TexDefTokenLen / standard whitespace-delimited token.
      const std::size_t tokStart = i;
      while (i < n && !std::isspace(static_cast<unsigned char>(cmt[i])) && cmt[i] != '`') ++i;
      const std::string_view tok(cmt.data() + tokStart, i - tokStart);
      if (defs.find(tok) == defs.end()) return false;
      continue;
    }
    if (c == '`') {
      if (i + 1 < n && cmt[i + 1] == '`') {
        i += 2;
        continue;
      }
      inMath = true;
      ++i;
      continue;
    }
    if (c == '[') {
      if (i + 1 < n && cmt[i + 1] == '[') {
        i += 2;
        continue;
      }
      const std::size_t closeBr = cmt.find(']', i + 1);
      if (closeBr != std::string_view::npos) {
        const std::string_view inside = cmt.substr(i, closeBr - i + 1);
        if (inside.find_first_of(" \n\r\t\f") == std::string_view::npos) {
          i = closeBr + 1;
          continue;
        }
      }
      ++i;
      continue;
    }
    if (c == '~') {
      if (i + 1 < n && cmt[i + 1] == '~') {
        i += 2;
        continue;
      }
      ++i;
      while (i < n && std::isspace(static_cast<unsigned char>(cmt[i]))) ++i;
      const std::size_t lStart = i;
      while (i < n && !std::isspace(static_cast<unsigned char>(cmt[i]))) {
        if (cmt[i] == '~' || cmt[i] == '`') return false;
        ++i;
      }
      const std::string_view lbl(cmt.data() + lStart, i - lStart);
      if (lbl.empty()) return false;
      if (lbl.find_first_of("<>\"_&[") != std::string_view::npos) return false;
      if (startsWith(lbl, "http://") || startsWith(lbl, "https://") || startsWith(lbl, "mm")) {
        continue;
      }
      if (db_.lookupLabel(lbl) < 0) return false;
      continue;
    }
    ++i;
  }
  return !inMath;
}

bool TexHtmlRenderer::printTexComment(std::string_view commentPtr, bool htmlCenterFlag,
                                      long actionBits, bool fileCheck) {
  const bool errorsOnly = (actionBits & kErrorsOnly) != 0;
  const bool processSymbols = (actionBits & kProcessSymbols) != 0;
  const bool processLabels = (actionBits & kProcessLabels) != 0;
  const bool addColoredLabelNumber = (actionBits & kAddColoredLabelNumber) != 0;
  const bool processBibrefs = (actionBits & kProcessBibrefs) != 0;
  const bool processUnderscores = (actionBits & kProcessUnderscores) != 0;
  const bool convertToHtml = (actionBits & kConvertToHtml) != 0;
  const bool metamathComment = (actionBits & kMetamathComment) != 0;

  if (io_.outputToString) io_.bug(2309);
  if (!errorsOnly && !texFilePtr) io_.bug(2321);
  if (!texDefsRead) return false;

  std::string cmt;
  if (metamathComment) {
    const std::size_t endPos = commentPtr.find("$)");
    if (endPos != std::string_view::npos) {
      cmt.assign(commentPtr.data(), endPos);
    } else {
      cmt.assign(commentPtr.data(), commentPtr.size());
    }
  } else {
    cmt.assign(commentPtr.data(), commentPtr.size());
  }

  std::string cmtMasked = cmt;
  bool preformattedMode = false;
  bool returnVal = false;

  const std::string_view curStmtLabel =
      (showStatement >= 0 && showStatement <= db_.numStatements)
          ? std::string_view(db_.stmtMeta[static_cast<std::size_t>(showStatement)].labelName)
          : std::string_view{};

  // Phase 1: HTML entity escaping (skipping math inside `...`).
  if (htmlFlag) {
    if (convertToHtml) {
      preformattedMode = cmt.find("<HTML>") != std::string::npos;
    } else {
      preformattedMode = true;
    }

    int mode = 1;  // 1 normal, -1 math
    std::string newCmt;
    std::string newMasked;
    newCmt.reserve(cmt.size() + 32);
    newMasked.reserve(cmt.size() + 32);

    std::size_t start = 0;
    const std::size_t n = cmt.size();
    while (start < n) {
      std::size_t scan = start;
      std::size_t tickPos = std::string::npos;
      while (scan < n) {
        const std::size_t hit = cmt.find('`', scan);
        if (hit == std::string::npos) break;
        if (hit + 1 < n && cmt[hit + 1] == '`') {
          scan = hit + 2;
          continue;
        }
        tickPos = hit;
        break;
      }
      const std::size_t end = (tickPos == std::string::npos) ? n : (tickPos + 1);
      const std::string_view slice(cmt.data() + start, end - start);
      if (mode == 1 && !preformattedMode) {
        const std::string esc = asciiToTt(slice);
        newCmt.append(esc);
        newMasked.append(esc);
      } else {
        newCmt.append(slice);
        if (mode == -1) {
          if (tickPos != std::string::npos) {
            newMasked.append(tickPos - start, ' ');
            newMasked.push_back(cmtMasked[tickPos]);
          } else {
            newMasked.append(end - start, ' ');
          }
        } else {
          newMasked.append(cmtMasked.data() + start, end - start);
        }
      }
      start = end;
      mode = -mode;
    }
    cmt = std::move(newCmt);
    cmtMasked = std::move(newMasked);

    if (htmlCenterFlag) {
      constexpr std::string_view kOpen =
          "<CENTER><TABLE><TR><TD ALIGN=LEFT><B>Description: </B>";
      constexpr std::string_view kClose = "</TD></TR></TABLE></CENTER>";
      std::string wrap;
      wrap.reserve(kOpen.size() + cmt.size() + kClose.size());
      wrap.append(kOpen).append(cmt).append(kClose);
      cmt = std::move(wrap);

      wrap.clear();
      wrap.reserve(kOpen.size() + cmtMasked.size() + kClose.size());
      wrap.append(kOpen).append(cmtMasked).append(kClose);
      cmtMasked = std::move(wrap);
    }

    // Mask '_' inside ~label so it won't become a subscript.
    std::size_t p = 0;
    const std::size_t mn = cmtMasked.size();
    while (p < mn) {
      const std::size_t tilde = cmtMasked.find('~', p);
      if (tilde == std::string::npos) break;
      if (tilde + 1 < mn && cmtMasked[tilde + 1] == '~') {
        p = tilde + 2;
        continue;
      }
      p = tilde + 1;
      while (p < mn && std::isspace(static_cast<unsigned char>(cmtMasked[p]))) ++p;
      while (p < mn && !std::isspace(static_cast<unsigned char>(cmtMasked[p]))) {
        if (cmtMasked[p] == '_') cmtMasked[p] = '?';
        ++p;
      }
    }
  }

  // Phase 2: LaTeX '$' escaping.
  if (!htmlFlag) {
    std::string newCmt;
    std::string newMasked;
    newCmt.reserve(cmt.size() + 16);
    newMasked.reserve(cmtMasked.size() + 16);
    const long openHtml = instr(1, cmt, "<HTML>");
    const long closeHtml = instr(1, cmt, "</HTML>");
    for (std::size_t i = 0; i < cmt.size(); ++i) {
      if (cmt[i] == '$') {
        const long pos1 = static_cast<long>(i) + 1;
        // Compute shifted condition equivalent to C's in-place loop (using original offsets).
        if (!(pos1 > openHtml && pos1 < closeHtml)) {
          newCmt.append("\\$");
          newMasked.append("\\$");
          continue;
        }
      }
      newCmt.push_back(cmt[i]);
      newMasked.push_back(cmtMasked[i]);
    }
    cmt = std::move(newCmt);
    cmtMasked = std::move(newMasked);
  }

  // Phase 3: Remaining LaTeX special chars.
  if (!htmlFlag) {
    const std::size_t bracePos = cmt.find("} ");
    const std::size_t startIdx = (bracePos != std::string::npos) ? (bracePos + 1) : 0;
    std::string newCmt;
    std::string newMasked;
    newCmt.reserve(cmt.size() + 32);
    newMasked.reserve(cmtMasked.size() + 32);
    newCmt.append(cmt, 0, startIdx);
    newMasked.append(cmtMasked, 0, startIdx);
    bool tmpMath = false;
    for (std::size_t i = startIdx; i < cmt.size(); ++i) {
      char ch = cmt[i];
      if (ch == '`') tmpMath = !tmpMath;
      if (tmpMath || (i > 0 && ch == '_' && cmt[i - 1] == '$')) {
        newCmt.push_back(ch);
        newMasked.push_back(cmtMasked[i]);
        continue;
      }
      switch (ch) {
        case '|': ch = '/'; break;
        case '<': ch = '{'; break;
        case '>': ch = '}'; break;
        case '_': ch = '-'; break;
        default: break;
      }
      if (std::strchr("%#{}&^|<>_", ch) != nullptr) {
        const char one[1] = {ch};
        const std::string esc = asciiToTt(std::string_view(one, 1));
        newCmt.append(esc);
        newMasked.append(esc);
      } else {
        newCmt.push_back(ch);
        newMasked.push_back(cmtMasked[i]);
      }
    }
    cmt = std::move(newCmt);
    cmtMasked = std::move(newMasked);
  }

  // Phase 4: HTML underscore handling (_italic_, a_sub, __ literal).
  if (htmlFlag && processUnderscores) {
    std::size_t pos0 = 0;
    while (pos0 < cmtMasked.size()) {
      const std::size_t hit = cmtMasked.find('_', pos0);
      if (hit == std::string::npos) break;
      const long pos1 = static_cast<long>(hit) + 1;

      if (inHtmlTagRange(cmt, pos1)) {
        pos0 = hit + 1;
        continue;
      }

      // Check token start for URL/mm prefix.
      std::size_t ws = hit;
      while (ws > 0 && !std::isspace(static_cast<unsigned char>(cmt[ws]))) {
        --ws;
      }
      const std::size_t tokStart = (std::isspace(static_cast<unsigned char>(cmt[ws]))) ? (ws + 1) : ws;
      const std::string_view tokPrefix(cmt.data() + tokStart, cmt.size() - tokStart);
      if (startsWith(tokPrefix, "http://") || startsWith(tokPrefix, "https://") ||
          startsWith(tokPrefix, "mm")) {
        pos0 = hit + 1;
        continue;
      }

      // Double-underscore escape "__" -> "_".
      if (hit + 1 < cmt.size() && cmt[hit + 1] == '_') {
        cmt.erase(hit + 1, 1);
        cmtMasked.erase(hit + 1, 1);
        pos0 = hit + 1;
        continue;
      }

      // Check subscript <nonws>_<nonws>.
      if (hit > 0 &&
          !std::isspace(static_cast<unsigned char>(cmt[hit - 1])) &&
          kOpeningPunct.find(cmt[hit - 1]) == std::string_view::npos) {
        if (hit + 1 < cmt.size() &&
            !std::isspace(static_cast<unsigned char>(cmt[hit + 1])) &&
            kClosingPunct.find(cmt[hit + 1]) == std::string_view::npos) {
          std::size_t endSub = hit + 1;
          while (endSub < cmt.size()) {
            const char c = cmt[endSub];
            if (std::isspace(static_cast<unsigned char>(c)) ||
                kOpeningPunct.find(c) != std::string_view::npos ||
                kClosingPunct.find(c) != std::string_view::npos) {
              break;
            }
            ++endSub;
          }
          constexpr std::string_view kSubOpen = "<SUB><FONT SIZE=\"-1\">";
          constexpr std::string_view kSubClose = "</FONT></SUB>";
          std::string sub(cmt.data() + hit + 1, endSub - (hit + 1));
          std::string subM(cmtMasked.data() + hit + 1, endSub - (hit + 1));
          cmt.replace(hit, endSub - hit, std::string(kSubOpen) + sub + std::string(kSubClose));
          cmtMasked.replace(hit, endSub - hit,
                            std::string(kSubOpen) + subM + std::string(kSubClose));
          pos0 = hit + kSubOpen.size() + sub.size() + kSubClose.size();
          continue;
        } else {
          pos0 = hit + 1;
          continue;
        }
      }

      // Check italic _alphanum...alphanum_.
      if (hit + 1 >= cmt.size() || !std::isalnum(static_cast<unsigned char>(cmt[hit + 1]))) {
        pos0 = hit + 1;
        continue;
      }
      const std::size_t closeHit = cmtMasked.find('_', hit + 1);
      if (closeHit == std::string::npos) break;
      if (closeHit == 0 || !std::isalnum(static_cast<unsigned char>(cmt[closeHit - 1]))) {
        pos0 = hit + 1;
        continue;
      }
      if (closeHit + 1 < cmt.size() &&
          std::isalnum(static_cast<unsigned char>(cmt[closeHit + 1]))) {
        pos0 = hit + 1;
        continue;
      }
      std::string inner(cmt.data() + hit + 1, closeHit - (hit + 1));
      std::string innerM(cmtMasked.data() + hit + 1, closeHit - (hit + 1));
      cmt.replace(hit, closeHit - hit + 1, "<I>" + inner + "</I>");
      cmtMasked.replace(hit, closeHit - hit + 1, "<I>" + innerM + "</I>");
      pos0 = hit + 3 + inner.size() + 4;
    }
  }

  // Phase 5: Opening double quote -> ```` (becomes `` after math escape pass) for LaTeX.
  if (!htmlFlag) {
    bool leftQuote = true;
    std::string newCmt;
    std::string newMasked;
    newCmt.reserve(cmt.size() + 16);
    newMasked.reserve(cmtMasked.size() + 16);
    for (std::size_t i = 0; i < cmt.size(); ++i) {
      if (cmtMasked[i] == '"') {
        if (leftQuote) {
          newCmt.append("````");
          newMasked.append("````");
        } else {
          newCmt.push_back(cmt[i]);
          newMasked.push_back(cmtMasked[i]);
        }
        leftQuote = !leftQuote;
      } else {
        newCmt.push_back(cmt[i]);
        newMasked.push_back(cmtMasked[i]);
      }
    }
    cmt = std::move(newCmt);
    cmtMasked = std::move(newMasked);
  }

  // Phase 6: Bibliography hyperlinks in HTML mode.
  if (htmlFlag && processBibrefs) {
    std::string& storedTags = (showStatement < extHtmlStmt)
                                  ? htmlBibTags
                                  : ((showStatement < mathboxStmt) ? extHtmlBibTags : htmlBibTags);
    const std::string& bibFileName =
        (showStatement < extHtmlStmt)
            ? htmlBibliography
            : ((showStatement < mathboxStmt) ? extHtmlBibliography : htmlBibliography);

    std::size_t pos0 = 0;
    while (pos0 < cmtMasked.size()) {
      const std::size_t openBr = cmtMasked.find('[', pos0);
      if (openBr == std::string::npos) break;

      // Escape double "[[" -> "[".
      if (openBr + 1 < cmtMasked.size() && cmtMasked[openBr + 1] == '[') {
        cmt.erase(openBr, 1);
        cmtMasked.erase(openBr, 1);
        pos0 = openBr + 1;
        continue;
      }

      const std::size_t closeBr = cmtMasked.find(']', openBr + 1);
      if (closeBr == std::string::npos) break;

      const std::string_view bibTag(cmtMasked.data() + openBr, closeBr - openBr + 1);
      if (bibTag.find_first_of(" \n\r\t\f") != std::string_view::npos) {
        pos0 = openBr + 1;
        continue;
      }

      if (fileCheck && storedTags.empty()) {
        std::optional<std::string> contents;
        if (!bibFileName.empty()) {
          if (!errorsOnly) {
            io_.print("Reading HTML bibliographic tags from file \"%s\"...\n",
                      bibFileName.c_str());
          }
          contents = io_.readFileToString(bibFileName, false);
        }
        if (!contents.has_value()) {
          if (!bibFileName.empty()) {
            io_.printLongLine(
                "?Warning: Couldn't open or read the file \"" + bibFileName +
                    "\".  The bibliographic hyperlinks will not be checked for correctness."
                    "  The first one is \"" + std::string(bibTag) +
                    "\" in the comment for statement \"" + std::string(curStmtLabel) + "\".",
                "", " ");
          } else {
            io_.printLongLine(
                "?Warning: There is no bibliography, so bibliographic hyperlinks will not be"
                " checked for correctness.  The first one is \"" + std::string(bibTag) +
                "\" in the comment for statement \"" + std::string(curStmtLabel) + "\".",
                "", " ");
          }
          returnVal = true;
          storedTags = "?";
        } else {
          std::string compact = edit(*contents, EditFlags::kDiscardAllBlanks);
          std::string compactUpper = edit(compact, EditFlags::kUpperCase);
          std::unordered_set<std::string> seen;
          std::size_t hp = 0;
          while (true) {
            hp = compactUpper.find("<ANAME=", hp);
            if (hp == std::string::npos) break;
            std::size_t nameStart = hp + 7;
            if (nameStart < compact.size() &&
                (compact[nameStart] == '\'' || compact[nameStart] == '"')) {
              ++nameStart;
            }
            const std::size_t gtPos = compact.find('>', nameStart);
            if (gtPos == std::string::npos) break;
            std::size_t nameEnd = gtPos;
            if (nameEnd > nameStart &&
                (compact[nameEnd - 1] == '\'' || compact[nameEnd - 1] == '"')) {
              --nameEnd;
            }
            hp = gtPos + 1;
            if (nameEnd <= nameStart) continue;
            const std::string_view tagName(compact.data() + nameStart, nameEnd - nameStart);
            std::string bracketed;
            bracketed.reserve(tagName.size() + 2);
            bracketed.push_back('[');
            bracketed.append(tagName);
            bracketed.push_back(']');
            if (!seen.insert(bracketed).second) {
              io_.printLongLine(
                  "?Error: There two occurrences of bibliographic reference \"" +
                      std::string(tagName) + "\" in the file \"" + bibFileName + "\".",
                  "", " ");
              returnVal = true;
            }
            storedTags.append(bracketed);
          }
          if (storedTags.empty()) storedTags = "[";
        }
      }

      const std::string_view tagInner(bibTag.data() + 1, bibTag.size() - 2);
      if (!storedTags.empty() && storedTags[0] == '[') {
        if (storedTags.find(bibTag) == std::string::npos) {
          io_.printLongLine(
              "?Error: The bibliographic reference \"" + std::string(bibTag) +
                  "\" in statement \"" + std::string(curStmtLabel) +
                  "\" was not found as an <A NAME=\"" + std::string(tagInner) +
                  "\"></A> anchor in the file \"" + bibFileName + "\".",
              "", " ");
          returnVal = true;
        }
      }

      std::string replacement;
      replacement.reserve(bibFileName.size() + tagInner.size() * 2 + 24);
      replacement.append("[<A HREF=\"");
      replacement.append(bibFileName);
      replacement.push_back('#');
      replacement.append(tagInner);
      replacement.append("\">");
      replacement.append(tagInner);
      replacement.append("</A>]");

      cmt.replace(openBr, closeBr - openBr + 1, replacement);
      cmtMasked.replace(openBr, closeBr - openBr + 1, replacement);
      pos0 = openBr + replacement.size();
    }
  }

  if (cmt.size() != cmtMasked.size()) io_.bug(2334);

  // Phase 7: Convert `...` and ~label into DOLLAR_SUBST m/l/n markers in linear time.
  {
    std::string out;
    out.reserve(cmt.size() + 64);
    char mode = 'n';
    const std::size_t n = cmt.size();

    auto stripTrailingOpenSpace = [&](bool allowBracket) {
      if (out.size() >= 2 && out[out.size() - 1] == ' ' &&
          (out[out.size() - 2] == '(' || (allowBracket && out[out.size() - 2] == '['))) {
        out.pop_back();
      } else if (!allowBracket && out.size() >= 8 && out.back() == ' ' &&
                 std::string_view(out.data() + out.size() - 7, 7) == "&quot; ") {
        const char prev = out[out.size() - 8];
        if (prev == '(' || prev == ' ') {
          out.pop_back();
        }
      }
    };

    for (std::size_t i = 0; i < n; ++i) {
      const char ch = cmt[i];

      if (ch == '`') {
        if (i + 1 < n && cmt[i + 1] == '`') {
          if (processSymbols) {
            out.push_back('`');
            ++i;
            continue;
          }
          out.push_back('`');
          continue;
        }
        mode = (mode != 'm') ? 'm' : 'n';
        if (processSymbols) {
          if (mode == 'm') {
            stripTrailingOpenSpace(false);
          }
          out.push_back(kDollarSubst);
          out.push_back(mode);
          if (mode == 'n') {
            if (i + 2 < n && cmt[i + 1] == ' ' &&
                kClosingPunct.find(cmt[i + 2]) != std::string_view::npos) {
              ++i;
            } else if (i + 8 < n && std::string_view(cmt.data() + i + 1, 7) == " &quot;" &&
                       kClosingPunct.find(cmt[i + 8]) != std::string_view::npos) {
              ++i;
            }
          }
        } else {
          out.push_back('`');
        }
        continue;
      }

      if (ch == '~' && mode != 'm') {
        if ((i + 1 < n && cmt[i + 1] == '~') || !processLabels) {
          if (processLabels) {
            out.push_back('~');
            ++i;
            continue;
          }
          out.push_back('~');
          continue;
        }
        if (mode != 'l') {
          mode = 'l';
          stripTrailingOpenSpace(true);
          out.push_back(kDollarSubst);
          out.push_back('l');
          while (i + 1 < n && std::isspace(static_cast<unsigned char>(cmt[i + 1]))) {
            ++i;
          }
        } else {
          io_.outputToString = false;
          io_.printLongLine(
              "?Warning: There is a \"~\" inside of a label in the comment of statement \"" +
                  std::string(curStmtLabel) +
                  "\".  Use \"~~\" to escape \"~\" in an http reference.",
              "", " ");
          returnVal = true;
          io_.outputToString = true;
          mode = 'n';
          stripTrailingOpenSpace(true);
          out.push_back(kDollarSubst);
          out.push_back('n');
        }
        continue;
      }

      if (!processLabels && mode == 'l') io_.bug(2344);

      if ((std::isspace(static_cast<unsigned char>(ch)) || ch == '<') && mode == 'l') {
        mode = 'n';
        out.push_back(kDollarSubst);
        out.push_back('n');
        if (ch == ' ' && i + 1 < n &&
            kClosingPunct.find(cmt[i + 1]) != std::string_view::npos) {
          continue;
        }
        out.push_back(ch);
        continue;
      }

      out.push_back(ch);
    }
    cmt = std::move(out);
  }

  // Phase 8: Put <HTML> and </HTML> at beginning of line (when convertToHtml).
  if (convertToHtml) {
    auto ensureOwnLine = [&](std::string_view tag) {
      std::size_t searchPos = 0;
      while (true) {
        const std::size_t hit = cmt.find(tag, searchPos);
        if (hit == std::string::npos) break;
        bool atLineStart = true;
        std::size_t back = hit;
        while (back > 0) {
          --back;
          if (cmt[back] == '\n') break;
          if (cmt[back] != ' ' && cmt[back] != '\t' && cmt[back] != '\r' && cmt[back] != '\f') {
            atLineStart = false;
            break;
          }
        }
        if (hit == 0 || atLineStart) {
          searchPos = hit + 1;
          continue;
        }
        cmt.insert(hit, 1, '\n');
        searchPos = hit + 2;
      }
    };
    ensureOwnLine("<HTML>");
    ensureOwnLine("</HTML>");
  }

  // Phase 9: Emit lines.
  io_.outputToString = true;

  std::size_t cmtPos = 0;
  const std::size_t cmtLen = cmt.size();
  // Mirror C's `tmp` variable lifetime across `case 'l'` iterations (tests/underscores.html relies on this).
  std::string lastLabelPink;

  while (true) {
    const std::size_t lineStart = cmtPos;
    bool textMode = true;
    bool lastLineFlag = false;
    while (true) {
      if (cmtPos >= cmtLen) {
        lastLineFlag = true;
        break;
      }
      if (cmt[cmtPos] == '\n' && textMode) break;
      if (cmt[cmtPos] == kDollarSubst && cmtPos + 1 < cmtLen) {
        if (cmt[cmtPos + 1] == ')') {
          io_.bug(2312);
          lastLineFlag = true;
          break;
        }
        ++cmtPos;
        if (cmt[cmtPos] == 'm' || cmt[cmtPos] == 'l') textMode = false;
        if (cmt[cmtPos] == 'n') textMode = true;
      }
      ++cmtPos;
    }

    const std::string_view sourceLine(cmt.data() + lineStart, cmtPos - lineStart);
    if (cmtPos < cmtLen) ++cmtPos;

    // Convert sections of sourceLine.
    std::string outputLine;
    outputLine.reserve(sourceLine.size() + 32);
    std::string_view src = sourceLine;
    char mode = 0;

    while (true) {
      const std::string_view content = getCommentModeSection(src, mode);
      if (mode == 0) break;

      if (mode == 'n') {
        if (!errorsOnly) outputLine.append(content);
      } else if (mode == 'l') {
        if (!processLabels) io_.bug(2345);
        std::string labelTrim =
            edit(content, EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks |
                              EditFlags::kReduceBlanks);
        std::string tmpStr = asciiToTt(labelTrim);
        if (tmpStr.empty()) {
          io_.outputToString = false;
          io_.printLongLine(
              "?Error: There is a \"~\" with no label in the comment of statement \"" +
                  std::string(curStmtLabel) +
                  "\".  Check that \"`\" inside of a math symbol is escaped with \"``\".",
              "", " ");
          returnVal = true;
          io_.outputToString = true;
        }

        if (startsWith(tmpStr, "http://") || startsWith(tmpStr, "https://") ||
            startsWith(tmpStr, "mm")) {
          if (!errorsOnly) {
            if (htmlFlag) {
              outputLine.append("<A HREF=\"");
              outputLine.append(tmpStr);
              outputLine.append("\">");
              outputLine.append(tmpStr);
              outputLine.append("</A>");
              outputLine.append(lastLabelPink);
            } else {
              const std::size_t tildeEsc = tmpStr.find("\\char`\\~");
              if (tildeEsc != std::string::npos) {
                tmpStr.erase(tildeEsc, 7);  // keep trailing '~'
              }
              outputLine.append("\\url{");
              outputLine.append(tmpStr);
              outputLine.push_back('}');
              outputLine.append(lastLabelPink);
            }
          }
        } else {
          const StmtId lblStmt = db_.lookupLabel(tmpStr);
          if (lblStmt < 0) {
            io_.outputToString = false;
            io_.printLongLine(
                "?Warning: The label token \"" + tmpStr +
                    "\" (referenced in comment of statement \"" + std::string(curStmtLabel) +
                    "\") is not a $a or $p statement label.",
                "", " ");
            io_.outputToString = true;
            returnVal = true;
          }
          if (!errorsOnly) {
            if (!htmlFlag) {
              outputLine.append("{\\tt ");
              outputLine.append(tmpStr);
              outputLine.push_back('}');
            } else {
              lastLabelPink.clear();
              if (addColoredLabelNumber) {
                lastLabelPink = pinkHTML(lblStmt);
              }
              if (lblStmt < 0) {
                outputLine.append("<FONT COLOR=blue >");
                outputLine.append(tmpStr);
                outputLine.append("</FONT>");
                outputLine.append(lastLabelPink);
              } else {
                outputLine.append("<A HREF=\"");
                outputLine.append(tmpStr);
                outputLine.append(".html\">");
                outputLine.append(tmpStr);
                outputLine.append("</A>");
                outputLine.append(lastLabelPink);
              }
            }
          }
        }
      } else if (mode == 'm') {
        if (!processSymbols) io_.bug(2346);
        std::string texMath = asciiMathToTex(content, showStatement);
        if (!errorsOnly) {
          if (!htmlFlag) {
            outputLine.push_back('$');
            outputLine.append(edit(texMath, EditFlags::kDiscardTrailingBlanks));
            outputLine.push_back('$');
          } else {
            texMath = edit(texMath, EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks);
            if (altHtmlFlag) {
              outputLine.append("<SPAN ");
              outputLine.append(htmlFont);
              outputLine.push_back('>');
              outputLine.append(texMath);
              outputLine.append("</SPAN>");
            } else {
              outputLine.append(texMath);
            }
          }
        }
      }
    }

    if (!errorsOnly) {
      outputLine = edit(outputLine, EditFlags::kDiscardTrailingBlanks);

      if (htmlFlag) {
        if (outputLine.empty() && !preformattedMode && convertToHtml) {
          outputLine = "<P STYLE=\"margin-bottom:0em\">";
        }
        if (convertToHtml) {
          if (replaceFirstFrom(outputLine, 0, "<HTML>", "")) {
            preformattedMode = true;
          }
          if (replaceFirstFrom(outputLine, 0, "</HTML>", "")) {
            preformattedMode = false;
          }
        }
      } else {
        replaceAllInPlace(outputLine, "<PRE>", "\\begin{verbatim} ");
        replaceAllInPlace(outputLine, "</PRE>", "\\end{verbatim} ");
        replaceAllInPlace(outputLine, "<HTML>", "");
        replaceAllInPlace(outputLine, "</HTML>", "");
      }

      const long saveScreenWidth = io_.screenWidth;
      if (preformattedMode) io_.screenWidth = 50000;
      io_.printLongLine(outputLine, "", htmlFlag ? "\"" : "\\");
      io_.screenWidth = saveScreenWidth;
    }

    if (lastLineFlag) break;
  }

  if (!errorsOnly) {
    if (htmlFlag) {
      if (convertToHtml) {
        io_.printRaw("\n");
      } else if (!io_.printString.empty()) {
        const std::size_t n = io_.printString.size();
        if (io_.printString[n - 1] != '\n') {
          io_.printRaw("\n");
        } else if (n > 1 && io_.printString[n - 2] == '\n') {
          io_.printString.pop_back();
        }
      }
    } else if (oldTexFlag) {
      io_.printRaw("\n");
    }
  }

  io_.outputToString = false;
  if (!errorsOnly) {
    std::fwrite(io_.printString.data(), 1, io_.printString.size(), texFilePtr);
  }
  io_.printString.clear();
  return returnVal;
}

void TexHtmlRenderer::printTexLongMath(std::span<const TokenId> mathString,
                                       std::string_view startPrefix,
                                       std::string_view contPrefix,
                                       StmtId hypStmt,
                                       long indentationLevel) {
  if (!texDefsRead) return;
  io_.outputToString = true;

  std::string tex = asciiToTt(startPrefix);
  char refType = '?';
  const std::size_t dollarPos = startPrefix.find('$');
  if (dollarPos != std::string_view::npos && dollarPos + 1 < startPrefix.size()) {
    refType = startPrefix[dollarPos + 1];
  }

  std::string htmStep, htmStepTag, htmHyp, htmRef, htmLocLab;

  if (htmlFlag || !oldTexFlag) {
    if (!startPrefix.empty()) {
      std::string trimmed =
          edit(startPrefix, EditFlags::kDiscardLeadingBlanks | EditFlags::kReduceBlanks |
                                EditFlags::kDiscardTrailingBlanks);
      int field = 0;
      std::size_t p = 0;
      while (p < trimmed.size()) {
        const std::size_t sp = trimmed.find(' ', p);
        if (sp == std::string::npos) break;
        if (field > 3) io_.bug(2316);
        const std::string_view tok(trimmed.data() + p, sp - p);
        if (field == 0) htmStep.assign(tok);
        else if (field == 1) htmHyp.assign(tok);
        else if (field == 2) htmRef.assign(tok);
        else if (field == 3) htmLocLab.assign(tok);
        p = sp + 1;
        ++field;
      }

      if (field == 3 && !htmRef.empty() && htmRef[0] == '@') {
        htmLocLab = std::move(htmRef);
        htmRef = std::move(htmHyp);
        htmHyp.clear();
      }

      if (field < 3) {
        htmRef = std::move(htmHyp);
        htmHyp.clear();
        if (!htmlFlag && htmRef.find('=') != std::string::npos) {
          io_.bug(2342);
        }
      }
    }
  }

  std::string texLine;
  if (!htmlFlag) {
    if (oldTexFlag) {
      while (static_cast<long>(tex.size()) > kTrimThreshold) {
        const std::size_t bs = tex.rfind('\\');
        if (bs == std::string::npos) break;
        texLine.insert(0, "\\m{\\mbox{\\tt" + tex.substr(bs + 1) + "}}");
        tex.erase(bs);
      }
      io_.printLongLine("\\setbox\\startprefix=\\hbox{\\tt " + tex + "}", "", "\\");
      const std::string contTex = asciiToTt(contPrefix);
      io_.printLongLine("\\setbox\\contprefix=\\hbox{\\tt " + contTex + "}", "", "\\");
      io_.printRaw("\\startm\n");
    }
  } else if (!startPrefix.empty()) {
    if (htmHyp.empty()) htmHyp = "&nbsp;";
    htmStepTag = "<A NAME=\"" + htmStep + "\"></A>";

    if (htmHyp != "&nbsp;") {
      std::string linkedHyp;
      linkedHyp.reserve(htmHyp.size() * 4);
      std::size_t p = 0;
      while (p < htmHyp.size()) {
        const std::size_t comma = htmHyp.find(',', p);
        const std::size_t end = (comma == std::string::npos) ? htmHyp.size() : comma;
        const std::string_view part(htmHyp.data() + p, end - p);
        linkedHyp.append("<A HREF=\"#");
        linkedHyp.append(part);
        linkedHyp.append("\">");
        linkedHyp.append(part);
        linkedHyp.append("</A>");
        if (comma == std::string::npos) break;
        linkedHyp.append(", ");
        p = comma + 1;
      }
      htmHyp = std::move(linkedHyp);
    }

    if (refType == 'e' || refType == 'f') {
      io_.printLongLine("<TR ALIGN=LEFT><TD>" + htmStep + "</TD><TD>" + htmHyp + "</TD><TD>" +
                            htmRef + "</TD><TD>" + htmStepTag,
                        "", "\"");
    } else if (hypStmt <= 0) {
      io_.printLongLine("<TR ALIGN=LEFT><TD>" + htmStep + "</TD><TD>" + htmHyp +
                            "</TD><TD><A HREF=\"" + htmRef + ".html\">" + htmRef + "</A></TD><TD>" +
                            htmStepTag,
                        "", "\"");
    } else {
      const std::string pink = pinkHTML(hypStmt);
      std::string descr = edit(db_.getDescription(hypStmt),
                               EditFlags::kDiscardCtrl | EditFlags::kReduceBlanks);
      if (descr.size() > kMaxDescrLen) {
        std::size_t cut = kMaxDescrLen - 3;
        while (cut > 0 && descr[cut] != ' ') --cut;
        descr.resize(cut);
        descr.append("...");
      }
      for (char& c : descr) {
        if (c == '"') c = '\'';
      }
      io_.printLongLine("<TR ALIGN=LEFT><TD>" + htmStep + "</TD><TD>" + htmHyp +
                            "</TD><TD><A HREF=\"" + htmRef + ".html\" TITLE=\"" + descr + "\">" +
                            htmRef + "</A>" + pink + "</TD><TD>" + htmStepTag,
                        "", "\"");
    }

    std::string indentSpan;
    indentSpan.reserve(static_cast<std::size_t>(indentationLevel) * 2 + 32);
    indentSpan.append("<SPAN CLASS=i>");
    for (long i = 0; i < indentationLevel; ++i) indentSpan.append(". ");
    indentSpan.append(std::to_string(indentationLevel + kIndentationOffset));
    indentSpan.append("</SPAN>");
    io_.printLongLine(indentSpan, "", "\"");
  }

  texLine.append(getTexLongMath(mathString, hypStmt));

  if (!htmlFlag) {
    if (!oldTexFlag) {
      std::string texFull;
      texFull.reserve(texLine.size() + 128);
      texFull.append("  ");
      if (htmStep != "1") texFull.append("\\\\ ");
      texFull.append(htmStep);
      texFull.append(" && ");
      if (refType == 'e' || refType == 'f') {
        texFull.append(" & ");
        texFull.append(texLine);
        texFull.append("&\\text{Hyp~");
        const long dotPos = instr(1, htmRef, ".");
        texFull.append(rightView(htmRef, dotPos + 1));
        texFull.append("}\\notag%");
        texFull.append(htmRef);
      } else {
        if (!htmLocLab.empty()) {
          texFull.append(htmLocLab);
          texFull.append("\\ ");
        }
        texFull.append(" & ");
        texFull.append(texLine);
        texFull.append("&(");
        if (!htmRef.empty() && htmRef[0] != '@') {
          texFull.append("\\mbox{\\ref{eq:");
          texFull.append(htmRef);
          texFull.append("}}");
        } else {
          texFull.append(htmRef);
        }
        if (!htmHyp.empty()) {
          texFull.push_back(',');
          texFull.append(htmHyp);
        }
        texFull.append(")\\notag");
      }

      // Prevent line breaking inside unescaped { ... } scopes.
      long depth = 0;
      for (std::size_t j = 1; j < texFull.size(); ++j) {
        if (texFull[j] == '{' && texFull[j - 1] != '\\') ++depth;
        if (texFull[j] == '}' && texFull[j - 1] != '\\') --depth;
        if (texFull[j] == ' ' && depth > 0) texFull[j] = kQuotedSpace;
      }
      io_.printLongLine(texFull, "    \\notag \\\\ && & \\qquad ", " ");
    } else {
      io_.printLongLine(texLine, "", "\\");
      io_.printRaw("\\endm\n");
    }
  } else {
    texLine.append("</TD></TR>");
    io_.printLongLine(texLine, "", "\"");
  }

  io_.outputToString = false;
  std::fwrite(io_.printString.data(), 1, io_.printString.size(), texFilePtr);
  io_.printString.clear();
}

void TexHtmlRenderer::printTexTrailer(bool texTrailerFlag) {
  if (!texTrailerFlag) return;
  io_.outputToString = true;
  if (!htmlFlag) {
    io_.printString.clear();
    io_.printRaw("\\end{document}\n");
  } else {
    io_.printRaw("</TABLE></CENTER>\n");
    io_.printRaw("<TABLE BORDER=0 WIDTH=\"100%\">\n");
    io_.printRaw("<TR><TD WIDTH=\"25%\">&nbsp;</TD>\n");
    io_.printRaw("<TD ALIGN=CENTER VALIGN=BOTTOM>\n");
    io_.printRaw("<FONT SIZE=-2 FACE=sans-serif>\n");
    io_.printRaw("Copyright terms:\n");
    io_.printRaw("<A HREF=\"../copyright.html#pd\">Public domain</A>\n");
    io_.printRaw("</FONT></TD><TD ALIGN=RIGHT VALIGN=BOTTOM WIDTH=\"25%\">\n");
    io_.printRaw("<FONT SIZE=-2 FACE=sans-serif>\n");
    io_.printRaw("<A HREF=\"http://validator.w3.org/check?uri=referer\">\n");
    io_.printRaw("W3C validator</A>\n");
    io_.printRaw("</FONT></TD></TR></TABLE>\n");
    io_.printRaw("</BODY></HTML>\n");
  }
  io_.outputToString = false;
  std::fwrite(io_.printString.data(), 1, io_.printString.size(), texFilePtr);
  io_.printString.clear();
}

void TexHtmlRenderer::writeTheoremList(long theoremsPerPage, bool showLemmas, bool noVersioning) {
  const StmtId totalStmts = db_.numStatements;
  std::vector<StmtId> stmtNmbr(1, 0);  // 1-indexed
  stmtNmbr.reserve(static_cast<std::size_t>(totalStmts) + 1);
  for (StmtId s = 1; s <= totalStmts; ++s) {
    const char t = db_.statements[static_cast<std::size_t>(s)].type;
    if (t == kStmtA || t == kStmtP) {
      stmtNmbr.push_back(s);
    }
  }
  const long assertions = static_cast<long>(stmtNmbr.size()) - 1;
  if (assertions != db_.stmtMeta[static_cast<std::size_t>(totalStmts)].pinkNumber) {
    io_.bug(2328);
  }

  const std::size_t hdrSize = static_cast<std::size_t>(totalStmts) + 1;
  std::vector<std::string> hugeHdrs(hdrSize), bigHdrs(hdrSize), smallHdrs(hdrSize),
      tinyHdrs(hdrSize);
  std::vector<std::string> hugeComments(hdrSize), bigComments(hdrSize), smallComments(hdrSize),
      tinyComments(hdrSize);

  const long pages = ((assertions - 1) / theoremsPerPage) + 1;
  const std::string titleAbbrOnly = extractUpperAbbr(htmlTitle);

  for (long page = 0; page <= pages; ++page) {
    const std::string outputFileName =
        "mmtheorems" + ((page > 0) ? std::to_string(page) : std::string()) + ".html";
    io_.print("Creating %s\n", outputFileName.c_str());
    std::FILE* outFp = io_.fSafeOpen(outputFileName, "w", noVersioning);
    if (!outFp) return;

    io_.outputToString = true;
    io_.printRaw("<!DOCTYPE HTML PUBLIC \"-//W3C//DTD HTML 4.01 Transitional//EN\"\n");
    io_.printRaw("    \"http://www.w3.org/TR/html4/loose.dtd\">\n");
    io_.printRaw("<HTML LANG=\"EN-US\">\n");
    io_.printRaw("<HEAD>\n");
    io_.printRaw("<META HTTP-EQUIV=\"Content-Type\" CONTENT=\"text/html; charset=iso-8859-1\">\n");
    io_.printRaw("<META NAME=\"viewport\" CONTENT=\"width=device-width, initial-scale=1.0\">\n");
    io_.printRaw("<STYLE TYPE=\"text/css\">\n");
    io_.printRaw("<!--\n");
    io_.printRaw("img { margin-bottom: -4px }\n");
    io_.printRaw(".r { font-family: \"Arial Narrow\";\n");
    io_.printRaw("     font-size: x-small;\n");
    io_.printRaw("   }\n");
    io_.printRaw("-->\n");
    io_.printRaw("</STYLE>\n");
    io_.printLongLine(htmlCSS, "", " ");

    io_.printLongLine("<TITLE>" +
                          ((page == 0) ? std::string("TOC of Theorem List")
                                       : ("P. " + std::to_string(page) + " of Theorem List")) +
                          " - " + htmlTitle + "</TITLE>",
                      "", "\"");
    io_.printRaw("<LINK REL=\"shortcut icon\" HREF=\"favicon.ico\" TYPE=\"image/x-icon\">\n");
    io_.printRaw("<STYLE TYPE=\"text/css\">\n");
    io_.printRaw("<!--\n");
    io_.printRaw("img { margin-bottom: -4px }\n");
    io_.printRaw("-->\n");
    io_.printRaw("</STYLE>\n");
    io_.printRaw("</HEAD>\n");
    io_.printRaw("<BODY BGCOLOR=\"#FFFFFF\">\n");
    io_.printRaw("<TABLE BORDER=0 WIDTH=\"100%\"><TR>\n");
    io_.printRaw("<TD ALIGN=LEFT VALIGN=TOP WIDTH=\"25%\"\n");
    io_.printLongLine("ROWSPAN=2>" + htmlHome + "</TD>", "", "\"");
    io_.printLongLine("<TD NOWRAP ALIGN=CENTER ROWSPAN=2><FONT SIZE=\"+3\" COLOR=" +
                          std::string(GREEN_TITLE_COLOR) + "><B>" + htmlTitle +
                          "</B></FONT><BR><FONT SIZE=\"+2\" COLOR=" +
                          std::string(GREEN_TITLE_COLOR) + "><B>Theorem List (" +
                          ((page == 0) ? std::string("Table of Contents")
                                       : ("p. " + std::to_string(page) + " of " +
                                          std::to_string(pages))) +
                          ")</B></FONT>",
                      "", "\"");
    io_.printRaw("</TD><TD NOWRAP ALIGN=RIGHT VALIGN=TOP WIDTH=\"25%\"><FONT\n");
    io_.printRaw(" SIZE=-1 FACE=sans-serif>\n");

    const std::string prevNum =
        (page > 0) ? ((page - 1 > 0) ? std::to_string(page - 1) : std::string())
                   : ((pages > 0) ? std::to_string(pages) : std::string());
    const std::string nextNum =
        (page < pages) ? std::to_string(page + 1) : std::string();
    const std::string prevNextLinks =
        "<A HREF=\"mmtheorems" + prevNum + ".html\">" +
        ((page > 0) ? "&lt; Previous" : "&lt; Wrap") + "</A>&nbsp;&nbsp;" +
        "<A HREF=\"mmtheorems" + nextNum + ".html\">" +
        ((page < pages) ? "Next &gt;" : "Wrap &gt;") + "</A>";
    io_.printLongLine(prevNextLinks, " ", "\"");

    if (!htmlDir.empty()) {
      if (altHtmlFlag) {
        io_.printRaw("</FONT></TD></TR><TR><TD ALIGN=RIGHT><FONT FACE=sans-serif\n");
        io_.printRaw("SIZE=-2>Bad symbols? Try the\n");
        io_.print("<BR><A HREF=\"%s%s\">GIF\n", htmlDir.c_str(), outputFileName.c_str());
        io_.printRaw("version</A>.</FONT></TD>\n");
      } else {
        io_.printRaw("</FONT></TD></TR><TR><TD ALIGN=RIGHT><FONT FACE=sans-serif\n");
        io_.printRaw("SIZE=-2>Browser slow? Try the\n");
        io_.print("<BR><A HREF=\"%s%s\">Unicode\n", altHtmlDir.c_str(), outputFileName.c_str());
        io_.printRaw("version</A>.</FONT></TD>\n");
      }
    }

    io_.printRaw("<TR>\n");
    io_.printRaw("<TD COLSPAN=3 ALIGN=LEFT VALIGN=TOP><FONT SIZE=-2 FACE=sans-serif>\n");
    io_.printRaw("<BR>\n");
    io_.printRaw("<A HREF=\"../mm.html\">Mirrors</A>\n");
    io_.printRaw("&nbsp;&gt;&nbsp;<A HREF=\"../index.html\">\n");
    io_.printRaw("Metamath Home Page</A>\n");
    io_.print("&nbsp;&gt;&nbsp;<A HREF=\"%s\">\n", htmlBibliography.c_str());
    io_.print("%s Home Page</A>\n", titleAbbrOnly.c_str());
    if (page != 0) {
      io_.printRaw("&nbsp;&gt;&nbsp;<A HREF=\"mmtheorems.html\">\n");
      io_.printRaw("Theorem List Contents</A>\n");
    } else {
      io_.printRaw("&nbsp;&gt;&nbsp;\n");
      io_.printRaw("Theorem List Contents\n");
    }
    if (mathboxStmt < totalStmts + 1) {
      io_.printRaw("&nbsp;&gt;&nbsp;<A HREF=\"mmrecent.html\">\n");
      io_.printRaw("Recent Proofs</A>\n");
    }
    io_.print("&nbsp; &nbsp; &nbsp; <B><FONT COLOR=%.*s>\n",
              static_cast<int>(GREEN_TITLE_COLOR.size()), GREEN_TITLE_COLOR.data());
    io_.printRaw("This page:</FONT></B> \n");
    if (page == 0) {
      io_.printRaw("&nbsp;<A HREF=\"#mmdtoc\">Detailed Table of Contents</A>&nbsp;\n");
    }
    io_.printRaw("<A HREF=\"#mmpglst\">Page List</A>\n");
    io_.printRaw("</FONT>\n");
    io_.printRaw("</TD>\n");
    io_.printRaw("</TR></TABLE>\n");
    io_.printRaw("<HR NOSHADE SIZE=1>\n");

    std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
    io_.printString.clear();
    io_.outputToString = false;

    if (page == 0) {
      // Table of Contents: pass 1 = summary, pass 2 = detail.
      for (int passNumber = 1; passNumber <= 2; ++passNumber) {
        if (passNumber == 1) {
          std::fputs("<P><CENTER><B>Table of Contents Summary</B></CENTER>\n", outFp);
        } else {
          std::fputs("<P><CENTER><A NAME=\"mmdtoc\"></A><B>Detailed Table of Contents</B><BR>\n",
                     outFp);
          std::fputs("<B>(* means the section header has a description)</B></CENTER>\n", outFp);
        }

        long partCntr = 0, sectionCntr = 0, subsectionCntr = 0, subsubsectionCntr = 0;
        std::string hTitle, bTitle, sTitle, tTitle;
        std::string hCmt, bCmt, sCmt, tCmt;

        for (StmtId stmt = 1; stmt <= totalStmts; ++stmt) {
          const char st = db_.statements[static_cast<std::size_t>(stmt)].type;
          if (st != kStmtP && st != kStmtA) continue;
          bool anchorDone = false;
          getSectionHeadings(stmt, hTitle, bTitle, sTitle, tTitle,
                             hCmt, bCmt, sCmt, tCmt, false, false);
          if (hTitle.empty() && bTitle.empty() && sTitle.empty() && tTitle.empty()) continue;

          const auto& meta = db_.stmtMeta[static_cast<std::size_t>(stmt)];
          const long pnum = ((meta.pinkNumber - 1) / theoremsPerPage) + 1;
          const std::string thmLink =
              "mmtheorems" + std::to_string(pnum) + ".html#mm" + std::to_string(meta.pinkNumber);
          const std::string pink = pinkHTML(stmt);

          io_.outputToString = true;

          if (!hTitle.empty()) {
            ++partCntr;
            sectionCntr = subsectionCntr = subsubsectionCntr = 0;
            hTitle = "PART " + std::to_string(partCntr) + "&nbsp;&nbsp;" + hTitle;
            std::string marker, anchor;
            if (!hCmt.empty() && passNumber == 2) {
              marker = "*";
              if (!anchorDone) {
                anchor = "<A NAME=\"" + meta.labelName + "\"></A>&#8203;";
                anchorDone = true;
              }
            }
            std::string line;
            if (passNumber == 2) {
              line.append("<A NAME=\"dtl:" + std::to_string(partCntr) + "\"></A>&#8203;");
            }
            if (stmt == mathboxStmt && bTitle.empty() && passNumber == 1) {
              line.append("<A NAME=\"sandbox:bighdr\"></A>&#8203;");
            }
            line.append(anchor);
            line.append("<A HREF=\"");
            line.append((passNumber == 1) ? ("#dtl:" + std::to_string(partCntr)) : (thmLink + "h"));
            line.append("\"><B>");
            line.append(marker);
            line.append(hTitle);
            line.append("</B></A><BR>");
            io_.printLongLine(line, " ", "\"");
            if (passNumber == 2) {
              hugeHdrs[static_cast<std::size_t>(stmt)] = hTitle;
              hugeComments[static_cast<std::size_t>(stmt)] = hCmt;
            }
          }

          if (!bTitle.empty()) {
            ++sectionCntr;
            subsectionCntr = subsubsectionCntr = 0;
            bTitle = std::to_string(partCntr) + "." + std::to_string(sectionCntr) +
                     "&nbsp;&nbsp;" + bTitle;
            std::string marker, anchor;
            if (!bCmt.empty() && passNumber == 2) {
              marker = "*";
              if (!anchorDone) {
                anchor = "<A NAME=\"" + meta.labelName + "\"></A>&#8203;";
                anchorDone = true;
              }
            }
            std::string line = "&nbsp; &nbsp; &nbsp; ";
            if (passNumber == 2) {
              line.append("<A NAME=\"dtl:" + std::to_string(partCntr) + "." +
                          std::to_string(sectionCntr) + "\"></A>&#8203;");
            }
            if (stmt == mathboxStmt && passNumber == 1) {
              line.append("<A NAME=\"sandbox:bighdr\"></A>&#8203;");
            }
            line.append(anchor);
            line.append("<A HREF=\"");
            line.append((passNumber == 1)
                            ? ("#dtl:" + std::to_string(partCntr) + "." + std::to_string(sectionCntr))
                            : (thmLink + "b"));
            line.append("\"><B>");
            line.append(marker);
            line.append(bTitle);
            line.append("</B></A><BR>");
            io_.printLongLine(line, " ", "\"");
            if (passNumber == 2) {
              bigHdrs[static_cast<std::size_t>(stmt)] = bTitle;
              bigComments[static_cast<std::size_t>(stmt)] = bCmt;
            }
          }

          if (!sTitle.empty() && passNumber == 2) {
            ++subsectionCntr;
            subsubsectionCntr = 0;
            sTitle = std::to_string(partCntr) + "." + std::to_string(sectionCntr) + "." +
                     std::to_string(subsectionCntr) + "&nbsp;&nbsp;" + sTitle;
            std::string marker, anchor;
            if (!sCmt.empty()) {
              marker = "*";
              if (!anchorDone) {
                anchor = "<A NAME=\"" + meta.labelName + "\"></A>&#8203;";
                anchorDone = true;
              }
            }
            io_.printLongLine("&nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; " + anchor +
                                  "<A HREF=\"" + thmLink + "s\">" + marker + sTitle +
                                  "</A> &nbsp; <A HREF=\"" + meta.labelName + ".html\">" +
                                  meta.labelName + "</A>" + pink + "<BR>",
                              " ", "\"");
            smallHdrs[static_cast<std::size_t>(stmt)] = sTitle;
            smallComments[static_cast<std::size_t>(stmt)] = sCmt;
          }

          if (!tTitle.empty() && passNumber == 2) {
            ++subsubsectionCntr;
            tTitle = std::to_string(partCntr) + "." + std::to_string(sectionCntr) + "." +
                     std::to_string(subsectionCntr) + "." + std::to_string(subsubsectionCntr) +
                     "&nbsp;&nbsp;" + tTitle;
            std::string marker, anchor;
            if (!tCmt.empty()) {
              marker = "*";
              if (!anchorDone) {
                anchor = "<A NAME=\"" + meta.labelName + "\"></A> &#8203;";
                anchorDone = true;
              }
            }
            io_.printLongLine(
                "&nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; " + anchor +
                    "<A HREF=\"" + thmLink + "s\">" + marker + tTitle +
                    "</A> &nbsp; <A HREF=\"" + meta.labelName + ".html\">" + meta.labelName +
                    "</A>" + pink + "<BR>",
                " ", "\"");
            tinyHdrs[static_cast<std::size_t>(stmt)] = tTitle;
            tinyComments[static_cast<std::size_t>(stmt)] = tCmt;
          }

          std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
          io_.printString.clear();
          io_.outputToString = false;
        }
        std::fputs("<HR NOSHADE SIZE=1>\n", outFp);
      }
    } else {
      // Theorem list page (page >= 1).
      io_.outputToString = true;
      io_.printRaw("<A NAME=\"mmstmtlst\"></A>\n");
      if (extHtmlStmt < mathboxStmt) {
        io_.printRaw("<P>\n");
        io_.printRaw("<CENTER><TABLE CELLSPACING=0 CELLPADDING=5\n");
        io_.printRaw("SUMMARY=\"Color key\"><TR>\n\n");
        io_.printRaw("<TD>Color key:&nbsp;&nbsp;&nbsp;</TD>\n");
        io_.print("<TD BGCOLOR=%.*s NOWRAP><A\n",
                  static_cast<int>(MINT_BACKGROUND_COLOR.size()), MINT_BACKGROUND_COLOR.data());
        io_.printRaw("HREF=\"mmset.html\"><IMG SRC=\"mm.gif\" BORDER=0\n");
        io_.printRaw("ALT=\"Metamath Proof Explorer\" HEIGHT=32 WIDTH=32\n");
        io_.printRaw("ALIGN=MIDDLE> &nbsp;Metamath Proof Explorer</A>\n");
        const long extPink = db_.stmtMeta[static_cast<std::size_t>(extHtmlStmt)].pinkNumber;
        if (extPink <= 0) io_.bug(2332);
        io_.printLongLine("<BR>(" + pinkRangeHTML(stmtNmbr[1], stmtNmbr[static_cast<std::size_t>(extPink - 1)]) + ")",
                          " ", "\"");
        io_.printRaw("</TD>\n\n<TD WIDTH=10>&nbsp;</TD>\n\n");

        io_.print("<TD BGCOLOR=%.*s NOWRAP><A\n",
                  static_cast<int>(PURPLISH_BIBLIO_COLOR.size()), PURPLISH_BIBLIO_COLOR.data());
        io_.printRaw(" HREF=\"mmhil.html\"><IMG SRC=\"atomic.gif\"\n");
        io_.printRaw("BORDER=0 ALT=\"Hilbert Space Explorer\" HEIGHT=32 WIDTH=32 ALIGN=MIDDLE>\n");
        io_.printRaw("&nbsp;Hilbert Space Explorer</A>\n");
        const long mbPink = db_.stmtMeta[static_cast<std::size_t>(mathboxStmt)].pinkNumber;
        if (mbPink <= 0) io_.bug(2333);
        io_.printLongLine("<BR>(" + pinkRangeHTML(extHtmlStmt, stmtNmbr[static_cast<std::size_t>(mbPink - 1)]) + ")",
                          " ", "\"");
        io_.printRaw("</TD>\n\n<TD WIDTH=10>&nbsp;</TD>\n\n");

        io_.print("<TD BGCOLOR=%.*s NOWRAP><A\n",
                  static_cast<int>(SANDBOX_COLOR.size()), SANDBOX_COLOR.data());
        io_.printRaw(" HREF=\"mathbox.html\"><IMG SRC=\"_sandbox.gif\"\n");
        io_.printRaw("BORDER=0 ALT=\"Users' Mathboxes\" HEIGHT=32 WIDTH=32 ALIGN=MIDDLE>\n");
        io_.printRaw("&nbsp;Users' Mathboxes</A>\n");
        io_.printLongLine("<BR>(" + pinkRangeHTML(mathboxStmt, stmtNmbr[static_cast<std::size_t>(assertions)]) + ")",
                          " ", "\"");
        io_.printRaw("</TD>\n\n<TD WIDTH=10>&nbsp;</TD>\n\n");
        io_.printRaw("</TR></TABLE></CENTER>\n");
      }
      std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
      io_.printString.clear();

      io_.printRaw("\n<P><CENTER>\n");
      io_.print("<TABLE BORDER CELLSPACING=0 CELLPADDING=3 BGCOLOR=%.*s\n",
                static_cast<int>(MINT_BACKGROUND_COLOR.size()), MINT_BACKGROUND_COLOR.data());
      io_.print("SUMMARY=\"Theorem List for %s\">\n", htmlTitle.c_str());

      const long firstA = (page - 1) * theoremsPerPage + 1;
      const long lastA = std::min(page * theoremsPerPage, assertions);
      std::string p1 = pinkHTML(stmtNmbr[static_cast<std::size_t>(firstA)]);
      std::string p2 = pinkHTML(stmtNmbr[static_cast<std::size_t>(lastA)]);
      if (p1.size() >= PINK_NBSP.size()) p1.erase(0, PINK_NBSP.size());
      if (p2.size() >= PINK_NBSP.size()) p2.erase(0, PINK_NBSP.size());
      io_.printLongLine("<CAPTION><B>Theorem List for " + htmlTitle + " - </B>" + p1 +
                            "<B>-</B>" + p2 + " &nbsp; *Has distinct variable group(s)</CAPTION>",
                        " ", "\"");
      io_.printRaw("\n<TR><TH>Type</TH><TH>Label</TH><TH>Description</TH></TR>\n");
      io_.printRaw("<TR><TH COLSPAN=3>Statement</TH></TR>\n\n");
      io_.printRaw("<TR BGCOLOR=white><TD COLSPAN=3><FONT SIZE=-3>&nbsp;</FONT></TD></TR>\n\n");
      std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
      io_.printString.clear();
      io_.outputToString = false;

      auto emitSectionBanner = [&](StmtId s, const std::string& hdr, const std::string& cmt,
                                   const char* anchorSuffix, bool bigFont) {
        if (hdr.empty()) return;
        io_.outputToString = true;
        const long pink = db_.stmtMeta[static_cast<std::size_t>(s)].pinkNumber;
        const std::string tagOpen = bigFont ? "<FONT SIZE=\"+1\"><B>" : "<B>";
        const std::string tagClose = bigFont ? "</B></FONT>" : "</B>";
        io_.printLongLine("<TR BGCOLOR=\"#FFFFF2\"><TD COLSPAN=3><CENTER>" + tagOpen +
                              "<A NAME=\"mm" + std::to_string(pink) + anchorSuffix + "\"></A>" +
                              hdr + tagClose + "</CENTER>",
                          " ", "\"");
        if (!cmt.empty()) {
          io_.printRaw("<P STYLE=\"margin-bottom:0em\">\n");
          io_.outputToString = false;
          std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
          io_.printString.clear();
          showStatement = s;
          texFilePtr = outFp;
          printTexComment(cmt, false, kProcessEverything, true);
          texFilePtr = nullptr;
          io_.outputToString = true;
        }
        io_.printRaw("</TD></TR>\n");
        io_.printLongLine("<TR BGCOLOR=white><TD COLSPAN=3><FONT SIZE=-3>&nbsp;</FONT></TD></TR>",
                          " ", "\"");
        std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
        io_.printString.clear();
        io_.outputToString = false;
      };

      for (long a = firstA; a <= lastA; ++a) {
        const StmtId s = stmtNmbr[static_cast<std::size_t>(a)];
        const auto& meta = db_.stmtMeta[static_cast<std::size_t>(s)];
        const char st = db_.statements[static_cast<std::size_t>(s)].type;

        std::string typeLabel;
        if (st == kStmtP) typeLabel = "Theorem";
        else if (startsWith(meta.labelName, "ax-")) typeLabel = "<B><FONT COLOR=red>Axiom</FONT></B>";
        else if (startsWith(meta.labelName, "df-")) typeLabel = "<B><FONT COLOR=blue>Definition</FONT></B>";
        else typeLabel = "<B><FONT COLOR=\"#00CC00\">Syntax</FONT></B>";

        const std::string descr = db_.getDescription(s);
        const std::string pink = pinkHTML(s);

        std::fputc('\n', outFp);
        emitSectionBanner(s, hugeHdrs[static_cast<std::size_t>(s)],
                          hugeComments[static_cast<std::size_t>(s)], "h", true);
        emitSectionBanner(s, bigHdrs[static_cast<std::size_t>(s)],
                          bigComments[static_cast<std::size_t>(s)], "b", true);
        emitSectionBanner(s, smallHdrs[static_cast<std::size_t>(s)],
                          smallComments[static_cast<std::size_t>(s)], "s", false);
        emitSectionBanner(s, tinyHdrs[static_cast<std::size_t>(s)],
                          tinyComments[static_cast<std::size_t>(s)], "s", false);

        const std::string rowBg =
            (s < extHtmlStmt)
                ? std::string()
                : ((s < mathboxStmt) ? (" BGCOLOR=" + std::string(PURPLISH_BIBLIO_COLOR))
                                     : (" BGCOLOR=" + std::string(SANDBOX_COLOR)));

        io_.outputToString = true;
        io_.printLongLine("<TR" + rowBg + "><TD NOWRAP>" + typeLabel +
                              "</TD><TD ALIGN=CENTER><A HREF=\"" + meta.labelName + ".html\">" +
                              meta.labelName + "</A>" + pink +
                              (db_.statements[static_cast<std::size_t>(s)].reqDisjLen > 0 ? "*" : "") +
                              "</TD><TD ALIGN=LEFT><A NAME=\"" + meta.labelName + "\"></A>",
                          " ", "\"");
        std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
        io_.printString.clear();
        io_.outputToString = false;

        showStatement = s;
        texFilePtr = outFp;
        printTexComment(descr, false, kProcessEverything, true);
        texFilePtr = nullptr;

        const std::string hypAsrt = getTexOrHtmlHypAndAssertion(s);
        io_.outputToString = true;
        if (startsWith(descr, "Lemma for ") && !showLemmas) {
          io_.printRaw(" <I>[Auxiliary lemma - not displayed.]</I></TD></TR>\n");
        } else {
          io_.printLongLine("</TD></TR><TR" + rowBg + "><TD COLSPAN=3 ALIGN=CENTER>" + hypAsrt +
                                "</TD></TR>",
                            " ", "\"");
        }
        if (a != lastA) {
          io_.printLongLine("<TR BGCOLOR=white><TD COLSPAN=3><FONT SIZE=-3>&nbsp;</FONT></TD></TR>",
                            " ", "\"");
        }
        std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
        io_.printString.clear();
        io_.outputToString = false;
      }

      std::fputs("</TABLE></CENTER>\n\n", outFp);
    }

    // Page footer & page list.
    io_.outputToString = true;
    io_.printRaw("<TABLE BORDER=0 WIDTH=\"100%\">\n");
    io_.printRaw("  <TR>\n    <TD ALIGN=LEFT VALIGN=TOP WIDTH=\"25%\">\n      &nbsp;\n    </TD>\n");
    io_.printRaw("    <TD NOWRAP ALIGN=CENTER>&nbsp;</TD>\n");
    io_.printRaw("    <TD NOWRAP ALIGN=RIGHT VALIGN=TOP WIDTH=\"25%\"><FONT\n");
    io_.printRaw("      SIZE=-1 FACE=sans-serif>\n");
    io_.printLongLine("      " + prevNextLinks, " ", "\"");
    io_.printRaw("      </FONT></TD>\n  </TR>\n</TABLE>\n");
    io_.printRaw("<HR NOSHADE SIZE=1>\n");
    std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
    io_.printString.clear();
    io_.outputToString = false;

    std::fputs("<A NAME=\"mmpglst\"></A>\n<CENTER>\n<B>Page List</B>\n</CENTER>\n", outFp);
    std::fputs("Jump to page: \n", outFp);
    for (long p = 0; p <= pages; ++p) {
      std::string range;
      if (p > 0) {
        const long s1 = (p - 1) * theoremsPerPage + 1;
        const long s2 = (p < pages) ? (p * theoremsPerPage) : assertions;
        range = pinkRangeHTML(stmtNmbr[static_cast<std::size_t>(s1)],
                              stmtNmbr[static_cast<std::size_t>(s2)]);
      }
      std::string link;
      const std::string label = (p == 0) ? "Contents" : std::to_string(p);
      if (p == page) {
        link = label;
      } else {
        link = "<A HREF=\"mmtheorems" + ((p == 0) ? std::string() : std::to_string(p)) +
               ".html\">" + label + "</A>";
      }
      link.append(PINK_NBSP);
      link.append(range);
      std::fprintf(outFp, "%s\n", link.c_str());
    }

    io_.outputToString = true;
    io_.printRaw("<HR NOSHADE SIZE=1>\n");
    io_.printRaw("<TABLE BORDER=0 WIDTH=\"100%\">\n");
    io_.printRaw("  <TR>\n    <TD ALIGN=LEFT VALIGN=TOP WIDTH=\"25%\">\n      &nbsp;\n    </TD>\n");
    io_.printRaw("    <TD NOWRAP ALIGN=CENTER><FONT SIZE=-2\n      FACE=ARIAL>\n");
    io_.printRaw("Copyright terms:\n<A HREF=\"../copyright.html#pd\">Public domain</A>\n");
    io_.printRaw("      </FONT></TD>\n");
    io_.printRaw("    <TD NOWRAP ALIGN=RIGHT VALIGN=TOP WIDTH=\"25%\"><FONT\n");
    io_.printRaw("      SIZE=-1 FACE=sans-serif>\n");
    io_.printLongLine("      " + prevNextLinks, " ", "\"");
    io_.printRaw("      </FONT></TD>\n  </TR>\n</TABLE>\n");
    io_.printRaw("</BODY></HTML>\n");
    std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
    io_.printString.clear();
    io_.outputToString = false;

    std::fclose(outFp);
  }
}

bool TexHtmlRenderer::getSectionHeadings(StmtId stmt,
                                         std::string& hugeHdrTitle,
                                         std::string& bigHdrTitle,
                                         std::string& smallHdrTitle,
                                         std::string& tinyHdrTitle,
                                         std::string& hugeHdrComment,
                                         std::string& bigHdrComment,
                                         std::string& smallHdrComment,
                                         std::string& tinyHdrComment,
                                         bool fineResolution,
                                         bool fullComment) {
  const bool saveOutputToString = io_.outputToString;
  io_.outputToString = false;

  hugeHdrTitle.clear();
  bigHdrTitle.clear();
  smallHdrTitle.clear();
  tinyHdrTitle.clear();
  hugeHdrComment.clear();
  bigHdrComment.clear();
  smallHdrComment.clear();
  tinyHdrComment.clear();

  const auto& st = db_.statements[static_cast<std::size_t>(stmt)];
  const auto& meta = db_.stmtMeta[static_cast<std::size_t>(stmt)];
  if (!fineResolution && st.type != kStmtA && st.type != kStmtP) {
    io_.bug(2340);
  }

  const StmtId startStmt = fineResolution ? stmt : meta.headerStartStmt;
  if (startStmt == 0 || startStmt > stmt) io_.bug(2241);

  const auto& startSec = db_.stmtMeta[static_cast<std::size_t>(startStmt)].labelSection;
  const auto& endSec = meta.labelSection;
  std::string_view labelArea;
  if (!startSec.changed && !endSec.changed &&
      endSec.offset + endSec.length >= startSec.offset &&
      endSec.offset + endSec.length <= db_.sourceBuf.size()) {
    labelArea = std::string_view(db_.sourceBuf).substr(
        startSec.offset, (endSec.offset + endSec.length) - startSec.offset);
  } else {
    labelArea = endSec.view(db_.sourceBuf);
  }

  bool errorFound = false;
  if (labelArea.find("$(") == std::string_view::npos) {
    io_.outputToString = saveOutputToString;
    return false;
  }
  long scanPos = 0;

  auto extractLevel = [&](std::string_view decor, std::string_view pat1, std::string_view pat2,
                          std::string& outTitle, std::string& outComment) {
    long p = scanPos;
    long found = 0;
    while (true) {
      const long prev = p;
      p = instr(p + 1, labelArea, pat1);
      const long alt = instr(prev + 1, labelArea, pat2);
      if (alt > p) p = alt;
      if (p == 0) break;
      found = p;
    }
    if (found == 0) return;

    const long cmtStart = found;
    const long endLine1 = instr(found + 4, labelArea, "\n");
    const long endLine2 = instr(endLine1 + 1, labelArea, "\n");
    if (midView(labelArea, endLine2 + 1, 4) != decor) {
      io_.print("?Warning: missing closing \"%.*s\" decoration above statement \"%s\".\n",
                static_cast<int>(decor.size()), decor.data(), meta.labelName.c_str());
      errorFound = true;
    }
    long bodyStart = instr(endLine2 + 1, labelArea, "\n");
    while (bodyStart > 0 && static_cast<std::size_t>(bodyStart) < labelArea.size() &&
           labelArea[static_cast<std::size_t>(bodyStart)] == '\n') {
      ++bodyStart;
    }
    const long closePos = instr(bodyStart, labelArea, "$)");

    if (!fullComment) {
      outTitle = edit(sliceBetween(labelArea, endLine1 + 1, endLine2 - 1),
                      EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks);
      outComment = edit(sliceBetween(labelArea, bodyStart + 1, closePos - 2),
                        EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanksAndLF);
    } else {
      long wsStart = cmtStart - 1;
      while (wsStart > 0 &&
             (labelArea[static_cast<std::size_t>(wsStart - 1)] == ' ' ||
              labelArea[static_cast<std::size_t>(wsStart - 1)] == '\n')) {
        --wsStart;
      }
      outTitle = seg(labelArea, wsStart + 1, bodyStart);
      outComment = seg(labelArea, bodyStart + 1, closePos + 1);
    }
    scanPos = found;
  };

  extractLevel(kHugeDecoration, "$(\n####", "$( \n####", hugeHdrTitle, hugeHdrComment);
  extractLevel(kBigDecoration, "$(\n#*#*", "$( \n#*#*", bigHdrTitle, bigHdrComment);
  extractLevel(kSmallDecoration, "$(\n=-=-", "$( \n=-=-", smallHdrTitle, smallHdrComment);
  extractLevel(kTinyDecoration, "$(\n-.-.", "$( \n-.-.", tinyHdrTitle, tinyHdrComment);

  if (errorFound) {
    io_.printRaw("  (Note that section titles may not be longer than one line.)\n");
  }
  io_.outputToString = saveOutputToString;
  return errorFound;
}

std::string TexHtmlRenderer::pinkHTML(StmtId statemNum) const {
  const long statemMap =
      (statemNum > 0) ? db_.stmtMeta[static_cast<std::size_t>(statemNum)].pinkNumber : -1;
  const long maxPink = db_.stmtMeta[static_cast<std::size_t>(db_.numStatements)].pinkNumber;
  const std::string hex = spectrumToRGB(statemMap, maxPink);
  std::string out;
  out.reserve(64);
  out.append(PINK_NBSP);
  out.append("<SPAN CLASS=r STYLE=\"color:#");
  out.append(hex);
  out.append("\">");
  if (statemMap != -1) out.append(std::to_string(statemMap));
  else out.append("(future)");
  out.append("</SPAN>");
  return out;
}

std::string TexHtmlRenderer::pinkRangeHTML(StmtId statemNum1, StmtId statemNum2) const {
  std::string s1 = pinkHTML(statemNum1);
  std::string s2 = pinkHTML(statemNum2);
  if (s1.size() >= PINK_NBSP.size()) s1.erase(0, PINK_NBSP.size());
  if (s2.size() >= PINK_NBSP.size()) s2.erase(0, PINK_NBSP.size());
  std::string out;
  out.reserve(s1.size() + s2.size() + 1);
  out.append(s1);
  out.push_back('-');
  out.append(s2);
  return out;
}

std::string TexHtmlRenderer::spectrumToRGB(long color, long maxColor) const {
  if (color == -1) return "000000";
  if (color < 1 || color > maxColor) io_.bug(2327);

  const double fraction = static_cast<double>(color - 1) / static_cast<double>(maxColor);
  const long partition = static_cast<long>(kSpectrumPartitions * fraction);
  if (partition >= kSpectrumPartitions) io_.bug(2325);
  const double fracInPart =
      (fraction - static_cast<double>(partition) / kSpectrumPartitions) * kSpectrumPartitions;

  const auto p = static_cast<std::size_t>(partition);
  const long red = static_cast<long>(kRedRef[p] + fracInPart * (kRedRef[p + 1] - kRedRef[p]));
  const long green =
      static_cast<long>(kGreenRef[p] + fracInPart * (kGreenRef[p + 1] - kGreenRef[p]));
  const long blue = static_cast<long>(kBlueRef[p] + fracInPart * (kBlueRef[p + 1] - kBlueRef[p]));

  if (red < 0 || green < 0 || blue < 0 || red > 255 || green > 255 || blue > 255) {
    io_.print("%ld %ld %ld\n", red, green, blue);
    io_.bug(2323);
  }

  static constexpr char kHexDigits[16] = {
      '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'A', 'B', 'C', 'D', 'E', 'F'};
  char buf[6];
  buf[0] = kHexDigits[(red >> 4) & 0xF];
  buf[1] = kHexDigits[red & 0xF];
  buf[2] = kHexDigits[(green >> 4) & 0xF];
  buf[3] = kHexDigits[green & 0xF];
  buf[4] = kHexDigits[(blue >> 4) & 0xF];
  buf[5] = kHexDigits[blue & 0xF];
  return std::string(buf, 6);
}

std::string TexHtmlRenderer::getTexLongMath(std::span<const TokenId> mathString,
                                            StmtId statemNum) {
  if (!texDefsRead) io_.bug(2322);

  std::string texLine;
  texLine.reserve(mathString.size() * 12);
  std::string lastTex;

  auto tokAt = [&](std::size_t idx) -> std::string_view {
    return db_.mathTokens[static_cast<std::size_t>(mathString[idx])].tokenName;
  };

  std::string fallbackTex;
  for (std::size_t pos = 0; pos < mathString.size(); ++pos) {
    const std::string_view tex = tokenIdToTexView(mathString[pos], statemNum, fallbackTex);
    if (!htmlFlag) {
      const bool alphnew = !tex.empty() &&
                           std::isalpha(static_cast<unsigned char>(tex[0])) != 0;
      const bool unknownnew = startsWith(tex, "\\mathrm{");
      const bool alphold = !lastTex.empty() &&
                           std::isalpha(static_cast<unsigned char>(lastTex[0])) != 0;
      const bool unknownold = startsWith(lastTex, "\\mathrm{");
      if ((alphold || unknownold) && (alphnew || unknownnew)) {
        if (!oldTexFlag) {
          texLine.append("\\,");
          texLine.append(tex);
          texLine.push_back(' ');
        } else {
          texLine.append("\\m{\\,");
          texLine.append(tex);
          texLine.push_back('}');
        }
      } else {
        if (!oldTexFlag) {
          texLine.append(tex);
          texLine.push_back(' ');
        } else {
          texLine.append("\\m{");
          texLine.append(tex);
          texLine.push_back('}');
        }
      }
    } else {
      const std::string_view cur = tokAt(pos);
      if (pos >= 4) {
        const std::string_view m1 = tokAt(pos - 1);
        const std::string_view m2 = tokAt(pos - 2);
        const std::string_view m4 = tokAt(pos - 4);
        if (m2 == "e." &&
            (m4 == "E." || m4 == "A." || m4 == "prod_" || m4 == "E*" || m4 == "iota_" ||
             m4 == "Disj_" || m4 == "E!" || m4 == "sum_" || m4 == "X_" || m4 == "U_" ||
             m4 == "|^|_") &&
            cur != ")" && m1 != "(" && m1 != "U." && m1 != "|^|" && m1 != "{") {
          texLine.push_back(' ');
        }
      }
      if (pos >= 2 && isSingleAsciiLetter(cur) && isSingleAsciiLetter(tokAt(pos - 1))) {
        const std::string_view m2 = tokAt(pos - 2);
        if (m2 == "E." || m2 == "A." || m2 == "F/" || m2 == "E!" ||
            m2 == "ran" || m2 == "dom" || m2 == "E*") {
          texLine.push_back(' ');
        }
      }
      if (pos >= 1 && cur == "suc" && isSingleAsciiLetter(tokAt(pos - 1))) {
        texLine.push_back(' ');
      }
      if (pos >= 1 && cur == "-." && tokAt(pos - 1) != "(") {
        texLine.push_back(' ');
      }
      if (pos >= 4 && cur == "(" && tokAt(pos - 2) == "," && tokAt(pos - 4) == "Isom") {
        texLine.push_back(' ');
      }
      if (pos >= 1 && tokAt(pos - 1) == "}" && (cur == "(" || cur == "{")) {
        texLine.push_back(' ');
      }
      texLine.append(tex);
    }
    lastTex = std::move(tex);
  }

  texLine = edit(texLine, EditFlags::kDiscardLeadingBlanks | EditFlags::kReduceBlanks |
                              EditFlags::kDiscardTrailingBlanks);

  if (altHtmlFlag) {
    std::string wrapped;
    wrapped.reserve(texLine.size() + htmlFont.size() + 16);
    wrapped.append("<SPAN ");
    wrapped.append(htmlFont);
    wrapped.push_back('>');
    wrapped.append(texLine);
    wrapped.append("</SPAN>");
    return wrapped;
  }
  return texLine;
}

std::string TexHtmlRenderer::getTexOrHtmlHypAndAssertion(StmtId statemNum) {
  std::string out;
  int essHyps = 0;

  for (const StmtId hyp : db_.reqHypSpan(statemNum)) {
    if (db_.statements[static_cast<std::size_t>(hyp)].type != kStmtE) continue;
    ++essHyps;
    if (!out.empty()) {
      if (!htmlFlag) {
        out.append("\\quad\\&\\quad ");
      } else if (altHtmlFlag) {
        out.append("<SPAN ");
        out.append(htmlFont);
        out.append(">&nbsp;&nbsp;&nbsp; &amp;&nbsp;&nbsp;&nbsp;</SPAN>");
      } else {
        out.append(
            "&nbsp;&nbsp;&nbsp;<IMG SRC='amp.gif' WIDTH=12 HEIGHT=19 ALT='&amp;'"
            " ALIGN=TOP>&nbsp;&nbsp;&nbsp;");
      }
    }
    out.append(getTexLongMath(db_.mathSpan(hyp), statemNum));
  }

  if (essHyps > 0) {
    if (!htmlFlag) {
      out.append("\\quad\\Rightarrow\\quad ");
    } else if (altHtmlFlag) {
      out.append("&nbsp;&nbsp;&nbsp; <FONT FACE=sans-serif>&#8658;</FONT>&nbsp;&nbsp;&nbsp;");
    } else {
      out.append(
          "&nbsp;&nbsp;&nbsp;<IMG SRC='bigto.gif' WIDTH=15 HEIGHT=19 ALT='=&gt;'"
          " ALIGN=TOP>&nbsp;&nbsp;&nbsp;");
    }
  }

  out.append(getTexLongMath(db_.mathSpan(statemNum), statemNum));
  return out;
}

int TexHtmlRenderer::writeBibliography(const std::string& bibFile,
                                       std::string_view labelMatch,
                                       bool errorsOnly,
                                       bool fileCheck) {
  if (!fileCheck && !errorsOnly) io_.bug(2336);

  int warnFlag = 0;
  int errFlag = 0;
  std::FILE* list1Fp = nullptr;
  std::FILE* list2Fp = nullptr;
  const std::string backupFile = bibFile + "~1";

  if (fileCheck) {
    list1Fp = io_.fSafeOpen(bibFile, "r", false);
    if (!list1Fp) return 1;
    if (!errorsOnly) {
      std::fclose(list1Fp);
      list1Fp = nullptr;
      list2Fp = io_.fSafeOpen(bibFile, "w", false);
      if (!list2Fp) return 1;
      list1Fp = io_.fSafeOpen(backupFile, "r", false);
      if (!list1Fp) io_.bug(2337);
    }
  }

  if (!texDefsRead) {
    htmlFlag = true;
    if (readTexDefs(errorsOnly, fileCheck) == 2) {
      errFlag = 2;
    }
  }

  std::string lineBuf;
  if (!errFlag && fileCheck) {
    while (true) {
      if (!readLineFromFile(list1Fp, lineBuf)) {
        io_.print("?Error: Could not find \"<!-- #START# -->\" line in input file \"%s\".\n",
                  bibFile.c_str());
        errFlag = 2;
        break;
      }
      if (!errorsOnly) std::fprintf(list2Fp, "%s\n", lineBuf.c_str());
      if (lineBuf == "<!-- #START# -->") break;
    }
  }

  std::vector<std::string> entries;
  if (!errFlag) {
    const StmtId totalStmts = db_.numStatements;
    for (StmtId i = 1; i <= totalStmts; ++i) {
      const char st = db_.statements[static_cast<std::size_t>(i)].type;
      if (st != kStmtP && st != kStmtA) continue;
      const std::string& label = db_.stmtMeta[static_cast<std::size_t>(i)].labelName;
      if (!db_.matchesLabelList(label, labelMatch, '*', '?')) continue;
      if (label.find("NEW") != std::string::npos) continue;
      if (label.find("OLD") != std::string::npos) continue;

      std::string descr = db_.getDescription(i);
      if (descr.find('[') == std::string::npos) continue;
      for (char& c : descr) {
        if (c == '\n') c = ' ';
        if (c == '\r') io_.bug(2338);
      }
      descr = edit(descr, EditFlags::kDiscardLeadingBlanks | EditFlags::kReduceBlanks |
                              EditFlags::kDiscardTrailingBlanks);

      // Blank out math inside `...` to avoid false [ref] matches.
      bool inMath = false;
      for (std::size_t j = 0; j + 1 < descr.size(); ++j) {
        if (!inMath) {
          if (descr[j] == '`') inMath = true;
        } else if (descr[j] == '`') {
          if (descr[j + 1] == '`') {
            descr[j] = ' ';
            descr[j + 1] = ' ';
          } else {
            inMath = false;
          }
        } else {
          descr[j] = ' ';
        }
      }

      // Pad page numbers after " p. " to 4 digits and add "###" marker.
      std::size_t pScan = 0;
      while (true) {
        const std::size_t hit = descr.find(" p. ", pScan);
        if (hit == std::string::npos) break;
        const std::size_t numStart = hit + 4;
        std::size_t numEnd = numStart;
        while (numEnd < descr.size() &&
               std::isdigit(static_cast<unsigned char>(descr[numEnd]))) {
          ++numEnd;
        }
        const long digits = static_cast<long>(numEnd - numStart);
        const std::size_t pad = (digits < 4) ? static_cast<std::size_t>(4 - digits) : 0;
        if (pad > 0) descr.insert(hit + 3, pad, ' ');
        const std::size_t markPos = hit + 8;
        if (markPos <= descr.size()) {
          descr.insert(markPos, "###");
        } else {
          descr.append("###");
        }
        pScan = hit + 1;
      }

      std::string upper = edit(descr, EditFlags::kUpperCase);
      std::size_t bScan = 0;
      while (bScan < descr.size()) {
        const std::size_t openBr = descr.find('[', bScan);
        if (openBr == std::string::npos) break;
        const std::size_t closeBr = descr.find(']', openBr);
        if (closeBr == std::string::npos) break;

        if (descr.substr(openBr, closeBr - openBr + 1).find(' ') != std::string::npos) {
          bScan = openBr + 1;
          continue;
        }
        if (openBr + 1 < descr.size() && descr[openBr + 1] == '[') {
          bScan = openBr + 2;
          continue;
        }
        if (openBr + 1 >= descr.size() ||
            !std::isalnum(static_cast<unsigned char>(descr[openBr + 1]))) {
          bScan = openBr + 1;
          continue;
        }

        // Backtrack to rightmost bibliography keyword using first-byte bucket table.
        std::size_t kwPos = std::string::npos;
        const std::string_view uv(upper);
        for (std::size_t k = openBr; k-- > 0;) {
          const unsigned char ch = static_cast<unsigned char>(uv[k]);
          const uint8_t cnt = kBibKeywordBuckets.count[ch];
          if (cnt == 0) continue;
          const uint8_t stIdx = kBibKeywordBuckets.start[ch];
          const std::string_view tail = uv.substr(k);
          for (uint8_t bi = 0; bi < cnt; ++bi) {
            const std::string_view kw = kBibKeywords[kBibKeywordBuckets.indices[stIdx + bi]];
            if (startsWith(tail, kw)) {
              kwPos = k;
              break;
            }
          }
          if (kwPos != std::string::npos) break;
        }

        if (kwPos == std::string::npos) {
          io_.print("?Warning: Bibliography keyword missing in comment for \"%s\".\n",
                    label.c_str());
          io_.printRaw("    (See HELP WRITE BIBLIOGRAPHY for list of keywords.)\n");
          warnFlag = 1;
          bScan = openBr + 1;
          continue;
        }

        const std::size_t p = descr.find('[', kwPos);
        const std::size_t q = (p != std::string::npos) ? descr.find(']', p) : std::string::npos;
        if (q == std::string::npos) {
          io_.print("?Warning: Bibliography reference not found in HTML file in \"%s\".\n",
                    label.c_str());
          warnFlag = 1;
          bScan = openBr + 1;
          continue;
        }

        const std::size_t s = descr.find("###", q);
        if (s == std::string::npos) {
          io_.print("?Warning: No page number after [<author>] bib ref in \"%s\".\n",
                    label.c_str());
          warnFlag = 1;
          bScan = openBr + 1;
          continue;
        }
        if (errorsOnly) {
          bScan = openBr + 1;
          continue;
        }

        std::string refType = descr.substr(kwPos, p - kwPos);
        const std::string_view bibKey(descr.data() + p + 1, q - (p + 1));
        const std::string_view pageStr(descr.data() + q + 1, s - (q + 1));
        if (!refType.empty()) {
          refType[0] = static_cast<char>(std::toupper(static_cast<unsigned char>(refType[0])));
        }

        // Strip trailing " of " / " in " / " from " / " on ".
        for (std::size_t k = refType.size(); k-- > 0;) {
          const std::string_view tail(refType.data() + k, refType.size() - k);
          if (startsWith(tail, " of ") || startsWith(tail, " in ") ||
              startsWith(tail, " from ") || startsWith(tail, " on ")) {
            refType.resize(k);
            break;
          }
        }

        const std::string pink = pinkHTML(i);
        const std::size_t sortPad =
            (refType.size() < 20) ? (20 - refType.size()) : 0;
        const std::string& rowBibFile =
            (i < extHtmlStmt)
                ? htmlBibliography
                : ((i < mathboxStmt) ? extHtmlBibliography : htmlBibliography);

        std::string row;
        row.reserve(256 + refType.size() + bibKey.size() * 2 + label.size() * 4);
        row.append(bibKey);
        row.push_back(' ');
        row.append(pageStr);
        row.append(sortPad, ' ');
        row.append(refType);
        row.append("|||");
        row.append("<A HREF=\"");
        row.append(label);
        row.append(".html\">");
        row.append(label);
        row.append("</A>");
        row.append(pink);
        row.append("&&&");
        if (i < extHtmlStmt) {
          row.append("<TR>");
        } else if (i < mathboxStmt) {
          row.append("<TR BGCOLOR=");
          row.append(PURPLISH_BIBLIO_COLOR);
          row.push_back('>');
        } else {
          row.append("<TR BGCOLOR=");
          row.append(SANDBOX_COLOR);
          row.push_back('>');
        }
        row.append("<TD NOWRAP>[<A HREF=\"");
        row.append(rowBibFile);
        row.push_back('#');
        row.append(bibKey);
        row.append("\">");
        row.append(bibKey);
        row.append("</A>]");
        row.append(pageStr);
        row.append("</TD><TD>");
        row.append(refType);
        row.append("</TD><TD><A HREF=\"");
        row.append(label);
        row.append(".html\">");
        row.append(label);
        row.append("</A>");
        row.append(pink);
        entries.push_back(std::move(row));

        bScan = openBr + 1;
      }
    }

    if (!errorsOnly) {
      io_.print("%ld references were processed.\n", static_cast<long>(entries.size()));

      std::sort(entries.begin(), entries.end());

      // Combine duplicate references sharing the same key before "|||".
      std::string prevKey;
      for (std::size_t i = 0; i < entries.size(); ++i) {
        const std::size_t sep1 = entries[i].find("|||");
        const std::string curKey = entries[i].substr(0, sep1);
        if (i > 0 && curKey == prevKey) {
          const std::size_t sep2 = entries[i].find("&&&", sep1);
          const std::string href = entries[i].substr(sep1 + 3, sep2 - (sep1 + 3));
          entries[i] = entries[i - 1] + " &nbsp;" + href;
          entries[i - 1].clear();
        }
        prevKey = curKey;
      }
    }

    if (fileCheck && !errorsOnly) {
      long rowsWritten = 0;
      for (const auto& entry : entries) {
        const std::size_t sep2 = entry.find("&&&");
        if (sep2 == std::string::npos) continue;
        ++rowsWritten;
        const std::string row = edit(entry.substr(sep2 + 3), EditFlags::kReduceBlanks) +
                                "</TD></TR>";
        io_.printString.clear();
        io_.outputToString = true;
        io_.printLongLine(row, " ", "\"");
        io_.outputToString = false;
        std::fwrite(io_.printString.data(), 1, io_.printString.size(), list2Fp);
        io_.printString.clear();
      }

      // Discard input file through "<!-- #END# -->".
      while (true) {
        if (!readLineFromFile(list1Fp, lineBuf)) {
          io_.print("?Error: Could not find \"<!-- #END# -->\" line in input file \"%s\".\n",
                    bibFile.c_str());
          errFlag = 2;
          break;
        }
        if (lineBuf == "<!-- #END# -->") {
          std::fprintf(list2Fp, "%s\n", lineBuf.c_str());
          break;
        }
      }

      if (!errFlag) {
        while (readLineFromFile(list1Fp, lineBuf)) {
          if (startsWith(lineBuf, "This page was last updated on ")) {
            lineBuf = "This page was last updated on " + currentDate() + ".";
          }
          std::fprintf(list2Fp, "%s\n", lineBuf.c_str());
        }
        io_.print("%ld table rows were written.\n", rowsWritten);
      }
    } else if (fileCheck) {
      while (true) {
        if (!readLineFromFile(list1Fp, lineBuf)) {
          io_.print("?Error: Could not find \"<!-- #END# -->\" line in input file \"%s\".\n",
                    bibFile.c_str());
          errFlag = 2;
          break;
        }
        if (lineBuf == "<!-- #END# -->") break;
      }
    }
  }

  if (fileCheck) {
    if (list1Fp) std::fclose(list1Fp);
    if (!errorsOnly && list2Fp) {
      std::fclose(list2Fp);
      if (errFlag) {
        std::remove(bibFile.c_str());
        std::rename(backupFile.c_str(), bibFile.c_str());
        io_.print("?The file \"%s\" was not modified.\n", bibFile.c_str());
      }
    }
  }

  if (errFlag == 2) warnFlag = 2;
  return warnFlag;
}

bool TexHtmlRenderer::inDiffMathboxes(StmtId stmt1, StmtId stmt2) {
  const long mb1 = getMathboxNum(stmt1);
  const long mb2 = getMathboxNum(stmt2);
  if (mb1 == 0 || mb2 == 0) return false;
  return mb1 != mb2;
}

const std::string& TexHtmlRenderer::getMathboxUser(StmtId stmt) {
  static const std::string kEmpty;
  const long mb = getMathboxNum(stmt);
  if (mb == 0) return kEmpty;
  return mathboxUser[static_cast<std::size_t>(mb - 1)];
}

long TexHtmlRenderer::getMathboxNum(StmtId stmt) {
  assignMathboxInfo();
  const long n = static_cast<long>(mathboxStart.size());
  long mbox = 0;
  for (; mbox < n; ++mbox) {
    if (stmt < mathboxStart[static_cast<std::size_t>(mbox)]) break;
  }
  return mbox;
}

void TexHtmlRenderer::assignMathboxInfo() {
  if (mathboxStmt != 0) return;
  const StmtId found = db_.lookupLabel(kMbLabel);
  if (found == -1) {
    mathboxStmt = db_.numStatements + 1;
    mathboxStart.clear();
    mathboxEnd.clear();
    mathboxUser.clear();
  } else {
    mathboxStmt = found;
    getMathboxLoc(mathboxStart, mathboxEnd, mathboxUser);
  }
}

long TexHtmlRenderer::getMathboxLoc(std::vector<StmtId>& outStart,
                                    std::vector<StmtId>& outEnd,
                                    std::vector<std::string>& outUser) {
  if (mathboxStmt == 0) assignMathboxInfo();
  if (!outUser.empty()) io_.bug(2347);
  if (!outStart.empty()) io_.bug(2348);
  if (!outEnd.empty()) io_.bug(2349);

  const StmtId totalStmts = db_.numStatements;
  for (StmtId stmt = mathboxStmt + 1; stmt <= totalStmts; ++stmt) {
    const std::string_view comment =
        db_.stmtMeta[static_cast<std::size_t>(stmt)].labelSection.view(db_.sourceBuf);
    std::size_t found = std::string_view::npos;
    std::size_t p = 0;
    while (true) {
      const std::size_t q = comment.find(kMbTag, p);
      if (q == std::string_view::npos) break;
      found = q;
      p = q + 1;
    }
    if (found == std::string_view::npos) continue;

    const std::size_t nl = comment.find('\n', found);
    if (nl == std::string_view::npos) io_.bug(2350);
    const std::size_t userStart = found + kMbTag.size();
    outUser.emplace_back(comment.data() + userStart, nl - userStart);
    outStart.push_back(stmt);
  }

  const std::size_t count = outStart.size();
  if (count > 0) {
    outEnd.resize(count);
    for (std::size_t m = 0; m + 1 < count; ++m) {
      outEnd[m] = outStart[m + 1] - 1;
    }
    outEnd[count - 1] = totalStmts;
  }
  return static_cast<long>(count);
}

void TexHtmlRenderer::resetMathboxInfo() {
  mathboxStmt = 0;
  mathboxStart.clear();
  mathboxEnd.clear();
  mathboxUser.clear();
}

}  // namespace mm
