#include "str_util.hpp"

#include <algorithm>
#include <cstdio>
#include <ctime>

namespace mm {
namespace {

inline bool isBlank(char c) noexcept { return c == ' ' || c == '\t'; }
inline bool isBlankOrLF(char c) noexcept { return c == ' ' || c == '\t' || c == '\n'; }

constexpr std::string_view kMonths = "JanFebMarAprMayJunJulAugSepOctNovDec";

}  // namespace

std::string_view midView(std::string_view s, long start, long length) noexcept {
  if (start < 1) start = 1;
  if (length <= 0) return {};
  const long slen = static_cast<long>(s.size());
  if (start > slen) return {};
  const std::size_t off = static_cast<std::size_t>(start - 1);
  const std::size_t avail = s.size() - off;
  const std::size_t take = std::min(static_cast<std::size_t>(length), avail);
  return s.substr(off, take);
}

std::string_view segView(std::string_view s, long start, long stop) noexcept {
  if (start < 1) start = 1;
  if (stop < start) return {};
  return midView(s, start, stop - start + 1);
}

std::string_view leftView(std::string_view s, long n) noexcept {
  return midView(s, 1, n);
}

std::string_view rightView(std::string_view s, long n) noexcept {
  if (n < 1) n = 1;
  const long slen = static_cast<long>(s.size());
  if (n > slen) return {};
  return s.substr(static_cast<std::size_t>(n - 1));
}

std::string mid(std::string_view s, long start, long length) {
  return std::string(midView(s, start, length));
}

std::string seg(std::string_view s, long start, long stop) {
  return std::string(segView(s, start, stop));
}

std::string left(std::string_view s, long n) {
  return std::string(leftView(s, n));
}

std::string right(std::string_view s, long n) {
  return std::string(rightView(s, n));
}

std::string edit(std::string_view sin, long control) {
  const bool clearParity = (control & EditFlags::kClearParity) != 0;
  const bool allDiscard = (control & EditFlags::kDiscardAllBlanks) != 0;
  const bool discardCtrl = (control & EditFlags::kDiscardCtrl) != 0;
  const bool leadDiscard = (control & EditFlags::kDiscardLeadingBlanks) != 0;
  const bool reduceBlanks = (control & EditFlags::kReduceBlanks) != 0;
  const bool upperCase = (control & EditFlags::kUpperCase) != 0;
  const bool bracketFlag = (control & EditFlags::kBracketsToParens) != 0;
  const bool trailDiscard = (control & EditFlags::kDiscardTrailingBlanks) != 0;
  const bool trailDiscardLF = (control & EditFlags::kDiscardTrailingBlanksAndLF) != 0;
  const bool quoteFlag = (control & EditFlags::kPreserveQuotes) != 0;
  const bool lowerCase = (control & EditFlags::kLowerCase) != 0;
  const bool tabFlag = (control & EditFlags::kTab) != 0;
  const bool untabFlag = (control & EditFlags::kUntab) != 0;
  const bool screenFlag = (control & EditFlags::kScreenGraphics) != 0;
  const bool discardCR = (control & EditFlags::kDiscardCR) != 0;

  // Fast path: fold kReduceBlanks in-place and avoid extra allocation when unchanged.
  const std::size_t n = sin.size();
  if (reduceBlanks) {
    std::size_t start = 0;
    if (leadDiscard) {
      while (start < n && isBlank(sin[start])) ++start;
    }
    if (!clearParity && !allDiscard && !discardCtrl && !upperCase && !bracketFlag &&
        !quoteFlag && !lowerCase && !tabFlag && !untabFlag && !screenFlag && !discardCR) {
      std::size_t end = n;
      if (trailDiscard) {
        while (end > start && isBlank(sin[end - 1])) --end;
      }
      if (trailDiscardLF) {
        while (end > start && isBlankOrLF(sin[end - 1])) --end;
      }
      std::string out;
      out.reserve(end - start);
      bool prevBlank = false;
      for (std::size_t i = start; i < end; ++i) {
        const char c = sin[i];
        if (c == '\0') break;
        if (!isBlank(c)) {
          out.push_back(c);
          prevBlank = false;
        } else if (!prevBlank) {
          out.push_back(' ');
          prevBlank = true;
        }
      }
      if (trailDiscard) {
        while (!out.empty() && isBlank(out.back())) out.pop_back();
      }
      if (trailDiscardLF) {
        while (!out.empty() && isBlankOrLF(out.back())) out.pop_back();
      }
      return out;
    }
  } else if (!clearParity && !allDiscard && !discardCtrl && !bracketFlag &&
             !quoteFlag && !lowerCase && !tabFlag && !untabFlag && !screenFlag) {
    std::size_t start = 0;
    if (leadDiscard) {
      while (start < n && isBlank(sin[start])) ++start;
    }
    std::size_t end = n;
    bool needsChange = false;
    for (std::size_t i = start; i < n; ++i) {
      const char c = sin[i];
      if (c == '\0') {
        end = i;
        break;
      }
      if (discardCR && c == '\r') {
        needsChange = true;
        break;
      }
      if (upperCase && c >= 'a' && c <= 'z') {
        needsChange = true;
        break;
      }
    }
    if (!needsChange) {
      if (trailDiscard) {
        while (end > start && isBlank(sin[end - 1])) --end;
      }
      if (trailDiscardLF) {
        while (end > start && isBlankOrLF(sin[end - 1])) --end;
      }
      return std::string(sin.substr(start, end - start));
    }
  }

  // General path: match the exact semantics of mmvstr.c edit() without raw buffers
  // or fixed-size overflow hazards (safe even for many tabs / clear-parity tabs).
  std::string out;
  out.reserve(n);

  std::size_t i = 0;
  if (leadDiscard) {
    while (i < n && isBlank(sin[i])) ++i;
  }

  bool inQuote = false;
  for (; i < n; ++i) {
    char c = sin[i];
    if (c == '\0') break;  // match C-string termination semantics in mmvstr.c

    if (quoteFlag && (c == '"' || c == '\'')) {
      inQuote = !inQuote;
    }
    if (inQuote) {
      out.push_back(c);
      continue;
    }

    if (allDiscard && isBlank(c)) continue;
    if (clearParity) c = static_cast<char>(static_cast<unsigned char>(c) & 0x7Fu);
    if (c == '\0') continue;  // parity-cleared NUL would be dropped by compaction

    if (discardCtrl && (c == '\r' || c == '\n' || c == '\f' || c == '\033' || c == '\b')) {
      continue;
    }
    if (discardCR && c == '\r') continue;

    if (upperCase && c >= 'a' && c <= 'z') c = static_cast<char>(c - ('a' - 'A'));
    if (bracketFlag) {
      if (c == '[') c = '(';
      else if (c == ']') c = ')';
    }
    if (lowerCase && c >= 'A' && c <= 'Z') c = static_cast<char>(c + ('a' - 'A'));

    if (screenFlag) {
      const unsigned char g = static_cast<unsigned char>(c);
      if (g >= 234 && g <= 237) c = '+';
      else if (g == 241) c = '-';
      else if (g == 248 || g == 166) c = '|';
      else if (g == 218 || g == 217 || g == 191 || g == 192) c = '+';
      else if (g == 196) c = '-';
      else if (g == 179) c = '|';
    }

    out.push_back(c);
  }

  if (trailDiscard) {
    while (!out.empty() && isBlank(out.back())) out.pop_back();
  }
  if (trailDiscardLF) {
    while (!out.empty() && isBlankOrLF(out.back())) out.pop_back();
  }

  if (reduceBlanks) {
    std::size_t w = 0;
    bool prevBlank = false;
    for (std::size_t r = 0; r < out.size(); ++r) {
      const char c = out[r];
      if (!isBlank(c)) {
        out[w++] = c;
        prevBlank = false;
      } else if (!prevBlank) {
        out[w++] = ' ';
        prevBlank = true;
      }
    }
    out.resize(w);
  }

  // O(n) multi-line untab (matches mmvstr.c semantics including clear-parity '\211' -> '\t')
  if (untabFlag || tabFlag) {
    bool hasTab = (out.find('\t') != std::string::npos);
    if (hasTab) {
      std::string expanded;
      expanded.reserve(out.size() + 32);
      std::size_t col = 0;
      for (char c : out) {
        if (c == '\n') {
          expanded.push_back(c);
          col = 0;
        } else if (c == '\t') {
          const std::size_t spaces = 8 - (col & 7);
          expanded.append(spaces, ' ');
          col += spaces;
        } else {
          expanded.push_back(c);
          ++col;
        }
      }
      out = std::move(expanded);
    }
  }

  // Exact match to mmvstr.c tabbing loop (bounds-safe, single-line semantics)
  if (tabFlag) {
    const long k = static_cast<long>(out.size());
    for (long pos = 8; pos < k; pos += 8) {
      long j = pos;
      const long lim = pos - 2;
      while (j > pos - 8 && out[static_cast<std::size_t>(j - 1)] == ' ') --j;
      if (j <= lim) {
        out[static_cast<std::size_t>(j)] = '\t';
        j = pos;
        while (j - 1 > pos - 8 && out[static_cast<std::size_t>(j - 1)] == ' ') {
          out[static_cast<std::size_t>(j - 1)] = '\0';
          --j;
        }
      }
    }
    std::string compacted;
    compacted.reserve(out.size());
    for (char c : out) {
      if (c != '\0') compacted.push_back(c);
    }
    out = std::move(compacted);
  }

  return out;
}

std::string strRepeat(long n, char c) {
  if (n <= 0) return {};
  return std::string(static_cast<std::size_t>(n), c);
}

std::string space(long n) {
  return strRepeat(n, ' ');
}

std::string chr(long n) {
  return std::string(1, static_cast<char>(n & 0xFF));
}

long instr(long start, std::string_view s, std::string_view match) noexcept {
  if (start < 1) start = 1;
  const std::size_t off = static_cast<std::size_t>(start - 1);
  if (off > s.size()) return 0;
  if (match.empty()) return start;
  const std::size_t pos = s.find(match, off);
  return pos == std::string_view::npos ? 0 : static_cast<long>(pos) + 1;
}

long rinstr(std::string_view s, std::string_view match) noexcept {
  if (match.empty()) return static_cast<long>(s.size()) + 1;
  const std::size_t pos = s.rfind(match);
  return pos == std::string_view::npos ? 0 : static_cast<long>(pos) + 1;
}

std::string xlate(std::string_view s, std::string_view table) {
  std::string out;
  out.reserve(s.size());
  for (char c : s) {
    const std::size_t idx = static_cast<unsigned char>(c);
    if (idx < table.size() && table[idx] != '\0') {
      out.push_back(table[idx]);
    }
  }
  return out;
}

long asciiCode(std::string_view s) noexcept {
  return s.empty() ? 0 : static_cast<unsigned char>(s[0]);
}

double val(std::string_view s) noexcept {
  double v = 0.0;
  bool signFound = false;
  double power = 1.0;
  for (std::size_t idx = s.size(); idx > 0; --idx) {
    const char c = s[idx - 1];
    if (c == '.') {
      v /= power;
      power = 1.0;
    } else if (c == '-') {
      signFound = true;
    } else if (c >= '0' && c <= '9') {
      v += static_cast<double>(c - '0') * power;
      power *= 10.0;
    }
  }
  return signFound ? -v : v;
}

std::string formatNum(double f) {
  char buf[64];
  std::snprintf(buf, sizeof(buf), "%f", f);
  std::string s(buf);
  const std::size_t dot = s.find('.');
  if (dot != std::string::npos) {
    while (!s.empty() && s.back() == '0') s.pop_back();
    if (!s.empty() && s.back() == '.') s.pop_back();
  }
  return s;
}

std::string formatInt(long long n) {
  return std::to_string(n);
}

std::string currentDate() {
  static constexpr const char* kMonthNames[12] = {
      "Jan", "Feb", "Mar", "Apr", "May", "Jun",
      "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"};
  std::time_t now = std::time(nullptr);
  std::tm* tm = std::localtime(&now);
  char buf[32];
  std::snprintf(buf, sizeof(buf), "%d-%s-%04d",
                tm->tm_mday, kMonthNames[tm->tm_mon], tm->tm_year + 1900);
  return std::string(buf);
}

std::string currentTime() {
  std::time_t now = std::time(nullptr);
  std::tm* tm = std::localtime(&now);
  const char* ampm = (tm->tm_hour >= 12) ? "PM" : "AM";
  int hr = tm->tm_hour;
  if (hr > 12) hr -= 12;
  if (hr == 0) hr = 12;
  char buf[32];
  std::snprintf(buf, sizeof(buf), "%d:%02d %s", hr, tm->tm_min, ampm);
  return std::string(buf);
}

std::string toLowerAscii(std::string_view s) {
  std::string out(s);
  for (char& c : out) {
    if (c >= 'A' && c <= 'Z') c = static_cast<char>(c + ('a' - 'A'));
  }
  return out;
}

std::string toUpperAscii(std::string_view s) {
  std::string out(s);
  for (char& c : out) {
    if (c >= 'a' && c <= 'z') c = static_cast<char>(c - ('a' - 'A'));
  }
  return out;
}

std::string_view entryView(long element, std::string_view list) noexcept {
  if (element < 1) return {};
  long commaCount = 0;
  std::size_t start = 0;
  for (std::size_t i = 0; i < list.size(); ++i) {
    if (list[i] == ',') {
      ++commaCount;
      if (commaCount == element) {
        return list.substr(start, i - start);
      }
      start = i + 1;
    }
  }
  ++commaCount;
  if (element > commaCount) return {};
  return list.substr(start);
}

std::string entry(long element, std::string_view list) {
  return std::string(entryView(element, list));
}

long lookupEntry(std::string_view expr, std::string_view list) noexcept {
  long idx = 0;
  std::size_t start = 0;
  while (true) {
    ++idx;
    const std::size_t comma = list.find(',', start);
    if (comma == std::string_view::npos) {
      return (list.substr(start) == expr) ? idx : 0;
    }
    if (list.substr(start, comma - start) == expr) return idx;
    start = comma + 1;
  }
}

long numEntries(std::string_view list) noexcept {
  if (list.empty()) return 0;
  long count = 1;
  for (char c : list) {
    if (c == ',') ++count;
  }
  return count;
}

long entryPosition(long element, std::string_view list) noexcept {
  if (element < 1 || list.empty()) return 0;
  long commaCount = 0;
  std::size_t start = 0;
  for (std::size_t i = 0; i < list.size(); ++i) {
    if (list[i] == ',') {
      ++commaCount;
      if (commaCount == element) {
        return (start < list.size() && list[start] != ',') ? static_cast<long>(start) + 1 : 0;
      }
      start = i + 1;
    }
  }
  ++commaCount;
  if (element > commaCount) return 0;
  if (start >= list.size() || list[start] == ',') return 0;
  return static_cast<long>(start) + 1;
}

bool wildcardMatch(std::string_view text, std::string_view pattern,
                   char wildCard, char oneCharWildCard) noexcept {
  std::size_t ppos = 0;
  const std::size_t plen = pattern.size();
  const std::size_t tlen = text.size();

  while (ppos < plen && ppos < tlen &&
         (pattern[ppos] == text[ppos] || pattern[ppos] == oneCharWildCard)) {
    ++ppos;
  }
  if (ppos == plen) return ppos == tlen;
  if (pattern[ppos] != wildCard) return false;

  std::size_t tpos = ppos;
  std::size_t pctr = 0;
  std::size_t i = 0;
  while (true) {
    const std::size_t pi = ppos + 1 + i;
    if (pi == plen) return true;
    if (pattern[pi] == wildCard) {
      tpos += pctr + i;
      ppos = pi;
      i = 0;
      pctr = 0;
      continue;
    }
    const std::size_t ti = tpos + pctr + i;
    if (ti >= tlen) return false;
    if (pattern[pi] != text[ti] && pattern[pi] != oneCharWildCard) {
      ++pctr;
      i = 0;
      continue;
    }
    ++i;
  }
}

bool parseDate(std::string_view dateStr, long& dd, long& mmm, long& yyyy) noexcept {
  const long j1 = instr(1, dateStr, "-");
  dd = static_cast<long>(val(leftView(dateStr, j1 - 1)));
  const std::string_view mon = midView(dateStr, j1 + 1, 3);
  const long mpos = instr(1, kMonths, mon);
  mmm = mpos > 0 ? ((mpos - 1) / 3) + 1 : 0;
  const long j2 = instr(j1 + 1, dateStr, "-");
  yyyy = static_cast<long>(val(rightView(dateStr, j2 + 1)));
  if (yyyy < 100) {
    constexpr long kStartYear = 93;
    yyyy += (yyyy < kStartYear) ? 2000 : 1900;
  }
  return (dd < 1 || dd > 31 || mmm < 1 || mmm > 12);
}

std::string buildDate(long dd, long mmm, long yyyy) {
  std::string out;
  out.reserve(16);
  out += std::to_string(dd);
  out.push_back('-');
  out += midView(kMonths, mmm * 3 - 2, 3);
  out.push_back('-');
  out += std::to_string(yyyy);
  return out;
}

int compareDates(std::string_view date1, std::string_view date2) noexcept {
  if (date1.empty() || date2.empty()) {
    if (date1.empty() && date2.empty()) return 0;
    return date1.empty() ? -1 : 1;
  }
  long d1 = 0, m1 = 0, y1 = 0;
  long d2 = 0, m2 = 0, y2 = 0;
  (void)parseDate(date1, d1, m1, y1);
  (void)parseDate(date2, d2, m2, y2);
  const long dd1 = d1 + m1 * 32 + y1 * 500;
  const long dd2 = d2 + m2 * 32 + y2 * 500;
  if (dd1 < dd2) return -1;
  if (dd1 == dd2) return 0;
  return 1;
}

bool startsWith(std::string_view s, std::string_view prefix) noexcept {
  return s.size() >= prefix.size() && s.substr(0, prefix.size()) == prefix;
}

bool endsWith(std::string_view s, std::string_view suffix) noexcept {
  return s.size() >= suffix.size() && s.substr(s.size() - suffix.size()) == suffix;
}

}  // namespace mm
