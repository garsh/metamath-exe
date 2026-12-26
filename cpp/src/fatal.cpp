#include "fatal.hpp"

#include <climits>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <cstring>

namespace mm {
namespace {

constexpr char kNul = '\0';
constexpr char kLf = '\n';
constexpr char kPhPrefix = '%';
constexpr char kPhString = 's';
constexpr char kPhUnsigned = 'u';

struct FatalBuffer {
  char* begin;
  char* end;
  char text[kFatalMaxMsgSize + sizeof(MM_FATAL_ELLIPSIS)];
};

FatalBuffer g_buffer{};
const char* g_format = "";

void initBuffer(FatalBuffer* buf) noexcept {
  constexpr char kEllipsis[] = MM_FATAL_ELLIPSIS;
  buf->begin = buf->text;
  buf->end = buf->text + kFatalMaxMsgSize;
  std::memset(buf->begin, kNul, kFatalMaxMsgSize);
  std::memcpy(buf->end, kEllipsis, sizeof(kEllipsis));
}

inline bool isBufferEmpty(const FatalBuffer* buf) noexcept {
  return buf->begin == buf->text;
}

inline char getLastChar(const FatalBuffer* buf) noexcept {
  return isBufferEmpty(buf) ? kNul : *(buf->begin - 1);
}

inline bool isBufferOverflow(const FatalBuffer* buf) noexcept {
  return buf->begin == buf->end;
}

unsigned appendText(const char* source, bool isFormat, FatalBuffer* buf) noexcept {
  const char escape = isFormat ? kPhPrefix : kNul;
  const char* start = buf->begin;
  while (*source != kNul && *source != escape && !isBufferOverflow(buf)) {
    *buf->begin++ = *source++;
  }
  return static_cast<unsigned>(buf->begin - start);
}

const char* unsignedToString(unsigned value) noexcept {
  static char digits[(sizeof(value) * CHAR_BIT * 146) / 485 + 2];
  unsigned ofs = static_cast<unsigned>(sizeof(digits) - 1);
  digits[ofs] = kNul;
  if (value == 0) {
    digits[--ofs] = '0';
  } else {
    while (value != 0) {
      digits[--ofs] = static_cast<char>((value % 10) + '0');
      value /= 10;
    }
  }
  return digits + ofs;
}

bool checkOverflow() noexcept {
  const bool ovf = isBufferOverflow(&g_buffer);
  if (ovf) {
    g_format += std::strlen(g_format);
  }
  return !ovf;
}

void handleText() noexcept {
  g_format += appendText(g_format, true, &g_buffer);
  checkOverflow();
}

void handleSubstitution(va_list* args) noexcept {
  static const char kPercentLit[2] = {kPhPrefix, kNul};
  const char* arg = nullptr;
  int advance = 2;
  switch (*(g_format + 1)) {
    case kPhString:
      arg = va_arg(*args, const char*);
      break;
    case kPhUnsigned:
      arg = unsignedToString(va_arg(*args, unsigned));
      break;
    case kPhPrefix:
      arg = kPercentLit;
      break;
    default:
      arg = kPercentLit;
      advance = 1;
      break;
  }
  g_format += advance;
  if (arg != nullptr) {
    appendText(arg, false, &g_buffer);
    checkOverflow();
  }
}

void parse(va_list* args) noexcept {
  do {
    if (*g_format == kPhPrefix) {
      handleSubstitution(args);
    } else {
      handleText();
    }
  } while (*g_format != kNul);
  g_format = "";
}

void composeErrorAtVa(const char* file, unsigned line,
                      const char* msgWithPlaceholders, va_list* args) noexcept {
  FatalError::init();
  bool locationOk = true;
  if (file != nullptr && *file != kNul) {
    if (line > 0) {
      locationOk = FatalError::push("At %s:%u\n", file, line);
    } else {
      locationOk = FatalError::push("In file %s:\n", file);
    }
  } else if (line > 0) {
    locationOk = FatalError::push("In line %u:\n", line);
  }
  if (locationOk && msgWithPlaceholders != nullptr) {
    g_format = msgWithPlaceholders;
    parse(args);
  }
}

}  // namespace

void FatalError::init() noexcept {
  initBuffer(&g_buffer);
  g_format = "";
}

bool FatalError::push(const char* format, ...) noexcept {
  bool overflow = isBufferOverflow(&g_buffer);
  if (!overflow && format != nullptr) {
    va_list args;
    g_format = format;
    va_start(args, format);
    parse(&args);
    overflow = isBufferOverflow(&g_buffer);
    va_end(args);
  }
  return !overflow;
}

void FatalError::finishMessage() noexcept {
  if (!isBufferOverflow(&g_buffer) && !isBufferEmpty(&g_buffer) &&
      getLastChar(&g_buffer) != kLf) {
    (void)push("\n");
  }
}

[[noreturn]] void FatalError::printAndExit() noexcept {
  finishMessage();
  std::fputs(g_buffer.text, stderr);
  std::exit(EXIT_FAILURE);
}

[[noreturn]] void FatalError::exitAt(const char* file, unsigned line,
                                     const char* msgWithPlaceholders, ...) noexcept {
  va_list args;
  va_start(args, msgWithPlaceholders);
  composeErrorAtVa(file, line, msgWithPlaceholders, &args);
  va_end(args);
  printAndExit();
}

const char* FatalError::bufferText() noexcept { return g_buffer.text; }
bool FatalError::isOverflow() noexcept { return isBufferOverflow(&g_buffer); }
bool FatalError::isEmpty() noexcept { return isBufferEmpty(&g_buffer); }
char FatalError::lastChar() noexcept { return getLastChar(&g_buffer); }

void FatalError::composeAt(const char* file, unsigned line,
                           const char* msgWithPlaceholders, ...) noexcept {
  va_list args;
  va_start(args, msgWithPlaceholders);
  composeErrorAtVa(file, line, msgWithPlaceholders, &args);
  va_end(args);
}

#ifdef TEST_ENABLE
void FatalError::limitFreeBufferForTest(unsigned size) noexcept {
  initBuffer(&g_buffer);
  *g_buffer.begin++ = '$';
  g_buffer.end = g_buffer.begin + size;
  *g_buffer.end = '$';
  *(g_buffer.end + 1) = kNul;
}

void FatalError::corruptBufferForTest() noexcept {
  std::memset(&g_buffer, 'x', sizeof(g_buffer));
  g_format = nullptr;
}

bool FatalError::verifyInitForTest() noexcept {
  if (g_format == nullptr || *g_format != kNul) return false;
  if (g_buffer.begin != g_buffer.text) return false;
  std::size_t i = 0;
  for (; i < kFatalMaxMsgSize; ++i) {
    if (g_buffer.text[i] != kNul) return false;
  }
  if (g_buffer.end != g_buffer.text + i) return false;
  constexpr char kEllipsis[] = MM_FATAL_ELLIPSIS;
  for (std::size_t j = 0; kEllipsis[j] != kNul; ++i, ++j) {
    if (g_buffer.text[i] != kEllipsis[j]) return false;
  }
  return g_buffer.text[i] == kNul;
}

const char* FatalError::unsignedToStringForTest(unsigned value) noexcept {
  return unsignedToString(value);
}
#endif

}  // namespace mm
