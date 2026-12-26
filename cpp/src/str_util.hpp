#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

namespace mm {

// Transparent hash & equality for zero-allocation string_view lookups
// in std::unordered_map<std::string, ...>.
struct StringHash {
  using is_transparent = void;
  std::size_t operator()(std::string_view sv) const noexcept {
    return std::hash<std::string_view>{}(sv);
  }
  std::size_t operator()(const std::string& s) const noexcept {
    return std::hash<std::string_view>{}(s);
  }
  std::size_t operator()(const char* s) const noexcept {
    return std::hash<std::string_view>{}(s);
  }
};

struct StringEq {
  using is_transparent = void;
  bool operator()(std::string_view a, std::string_view b) const noexcept {
    return a == b;
  }
};

// Bitflags matching VMS-BASIC edit() in src/mmvstr.c
namespace EditFlags {
constexpr long kClearParity = 1;
constexpr long kDiscardAllBlanks = 2;
constexpr long kDiscardCtrl = 4;
constexpr long kDiscardLeadingBlanks = 8;
constexpr long kReduceBlanks = 16;
constexpr long kUpperCase = 32;
constexpr long kBracketsToParens = 64;
constexpr long kDiscardTrailingBlanks = 128;
constexpr long kPreserveQuotes = 256;
constexpr long kLowerCase = 512;
constexpr long kTab = 1024;
constexpr long kUntab = 2048;
constexpr long kScreenGraphics = 4096;
constexpr long kDiscardCR = 8192;
constexpr long kDiscardTrailingBlanksAndLF = 16384;
}  // namespace EditFlags

// 1-based VMS-BASIC-compatible string helpers (exact parity with mmvstr.c).
std::string seg(std::string_view s, long start, long stop);
std::string mid(std::string_view s, long start, long length);
std::string left(std::string_view s, long n);
std::string right(std::string_view s, long n);

std::string_view segView(std::string_view s, long start, long stop) noexcept;
std::string_view midView(std::string_view s, long start, long length) noexcept;
std::string_view leftView(std::string_view s, long n) noexcept;
std::string_view rightView(std::string_view s, long n) noexcept;

std::string edit(std::string_view s, long control);
std::string strRepeat(long n, char c);
std::string space(long n);
std::string chr(long n);

// Returns 1-based position of first occurrence of match at/after start, or 0.
long instr(long start, std::string_view s, std::string_view match) noexcept;
// Returns 1-based position of last occurrence of match, or 0.
long rinstr(std::string_view s, std::string_view match) noexcept;

std::string xlate(std::string_view s, std::string_view table);
long asciiCode(std::string_view s) noexcept;
double val(std::string_view s) noexcept;
std::string formatNum(double f);
std::string formatInt(long long n);
std::string currentDate();
std::string currentTime();

std::string toLowerAscii(std::string_view s);
std::string toUpperAscii(std::string_view s);

// Comma-separated PROGRESS-style list helpers (1-based element indices).
std::string entry(long element, std::string_view list);
std::string_view entryView(long element, std::string_view list) noexcept;
long lookupEntry(std::string_view expr, std::string_view list) noexcept;
long numEntries(std::string_view list) noexcept;
long entryPosition(long element, std::string_view list) noexcept;

// Wildcard matching (0-or-more `wildCard`, single-char `oneCharWildCard`).
// For Metamath label matching with '*', use Database::matchesLabel / matchesLabelList.
bool wildcardMatch(std::string_view text, std::string_view pattern,
                   char wildCard = '*', char oneCharWildCard = '?') noexcept;

// Date parsing, formatting, and comparison (dd-mmm-yyyy).
bool parseDate(std::string_view dateStr, long& dd, long& mmm, long& yyyy) noexcept;
std::string buildDate(long dd, long mmm, long yyyy);
int compareDates(std::string_view date1, std::string_view date2) noexcept;

// Integer formatting helper compatible with printf("%s") / std::string assembly.
bool startsWith(std::string_view s, std::string_view prefix) noexcept;
bool endsWith(std::string_view s, std::string_view suffix) noexcept;

}  // namespace mm
