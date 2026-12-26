#pragma once

#include <cstddef>
#include <cstdint>

namespace mm {

// Formats matching original src/mmdata.h and src/mmfatl.h
#define MM_BUG_CHECK_FORMAT "?BUG CHECK:  *** DETECTED BUG %d\n"
#define MM_BUG_CHECK_FATAL_FORMAT "?BUG CHECK:  *** DETECTED BUG %u\n"
#define MM_FATAL_ELLIPSIS "...\n"

#ifdef __FILE_NAME__
#define MM_FATAL_FILE __FILE_NAME__
#else
#define MM_FATAL_FILE __FILE__
#endif

constexpr std::size_t kFatalMaxMsgSize = 1024;

// Allocation-free fatal error formatter & reporter (modernized from mmfatl.c/h).
// Designed to remain safe even under heap exhaustion or corrupted program state.
class FatalError {
 public:
  static void init() noexcept;
  static bool push(const char* format, ...) noexcept
#if defined(__GNUC__)
      __attribute__((format(printf, 1, 2)))
#endif
      ;
  [[noreturn]] static void printAndExit() noexcept;
  [[noreturn]] static void exitAt(const char* file, unsigned line,
                                  const char* msgWithPlaceholders, ...) noexcept
#if defined(__GNUC__)
      __attribute__((format(printf, 3, 4)))
#endif
      ;

  // Exposed for unit testing without terminating the process.
  static const char* bufferText() noexcept;
  static bool isOverflow() noexcept;
  static bool isEmpty() noexcept;
  static char lastChar() noexcept;
  static void finishMessage() noexcept;
  static void composeAt(const char* file, unsigned line,
                        const char* msgWithPlaceholders, ...) noexcept
#if defined(__GNUC__)
      __attribute__((format(printf, 3, 4)))
#endif
      ;

#ifdef TEST_ENABLE
  static void limitFreeBufferForTest(unsigned size) noexcept;
  static void corruptBufferForTest() noexcept;
  static bool verifyInitForTest() noexcept;
  static const char* unsignedToStringForTest(unsigned value) noexcept;
#endif
};

}  // namespace mm
