package mm

import (
	"os"
)

// Constants matching src/mmfatl.h and cpp/src/fatal.hpp.
const (
	FatalBugCheckFormat = "?BUG CHECK:  *** DETECTED BUG %u\n"
	FatalEllipsis       = "...\n"
	FatalMaxMsgSize     = 1024
)

type fatalBuffer struct {
	begin int
	end   int
	text  [FatalMaxMsgSize + len(FatalEllipsis) + 1]byte
}

var (
	gFatalBuf    fatalBuffer
	gFatalFormat string
	gFatalPos    int
)

func fatalInitBuffer(buf *fatalBuffer) {
	buf.begin = 0
	buf.end = FatalMaxMsgSize
	for i := 0; i < FatalMaxMsgSize; i++ {
		buf.text[i] = 0
	}
	copy(buf.text[buf.end:], FatalEllipsis)
	buf.text[buf.end+len(FatalEllipsis)] = 0
}

func fatalIsBufferEmpty(buf *fatalBuffer) bool {
	return buf.begin == 0
}

func fatalGetLastChar(buf *fatalBuffer) byte {
	if fatalIsBufferEmpty(buf) {
		return 0
	}
	return buf.text[buf.begin-1]
}

func fatalIsBufferOverflow(buf *fatalBuffer) bool {
	return buf.begin == buf.end
}

func fatalAppendText(source string, isFormat bool, buf *fatalBuffer) int {
	start := buf.begin
	for i := 0; i < len(source) && !fatalIsBufferOverflow(buf); i++ {
		c := source[i]
		if c == 0 || (isFormat && c == '%') {
			return buf.begin - start
		}
		buf.text[buf.begin] = c
		buf.begin++
	}
	return buf.begin - start
}

func fatalUnsignedToString(value uint32) string {
	var digits [16]byte
	ofs := len(digits)
	if value == 0 {
		ofs--
		digits[ofs] = '0'
	} else {
		for value != 0 {
			ofs--
			digits[ofs] = byte((value % 10) + '0')
			value /= 10
		}
	}
	return string(digits[ofs:])
}

func fatalCheckOverflow() bool {
	ovf := fatalIsBufferOverflow(&gFatalBuf)
	if ovf {
		gFatalPos = len(gFatalFormat)
	}
	return !ovf
}

func fatalHandleText() {
	gFatalPos += fatalAppendText(gFatalFormat[gFatalPos:], true, &gFatalBuf)
	fatalCheckOverflow()
}

func fatalHandleSubstitution(args []any, argIdx *int) {
	advance := 2
	var arg string
	var spec byte
	if gFatalPos+1 < len(gFatalFormat) {
		spec = gFatalFormat[gFatalPos+1]
	}
	switch spec {
	case 's':
		if *argIdx < len(args) {
			if s, ok := args[*argIdx].(string); ok {
				arg = s
			}
			*argIdx++
		}
	case 'u':
		if *argIdx < len(args) {
			switch v := args[*argIdx].(type) {
			case uint32:
				arg = fatalUnsignedToString(v)
			case uint:
				arg = fatalUnsignedToString(uint32(v))
			case int:
				arg = fatalUnsignedToString(uint32(v))
			}
			*argIdx++
		}
	case '%':
		arg = "%"
	default:
		arg = "%"
		advance = 1
	}
	gFatalPos += advance
	if len(arg) > 0 {
		fatalAppendText(arg, false, &gFatalBuf)
		fatalCheckOverflow()
	}
}

func fatalParse(args []any) {
	argIdx := 0
	for gFatalPos < len(gFatalFormat) {
		if gFatalFormat[gFatalPos] == '%' {
			fatalHandleSubstitution(args, &argIdx)
		} else {
			fatalHandleText()
		}
	}
	gFatalFormat = ""
	gFatalPos = 0
}

// FatalInit resets the allocation-free fatal error buffer.
func FatalInit() {
	fatalInitBuffer(&gFatalBuf)
	gFatalFormat = ""
	gFatalPos = 0
}

// FatalPush appends formatted text (%s, %u, %%) to the fatal error buffer.
func FatalPush(format string, args ...any) bool {
	overflow := fatalIsBufferOverflow(&gFatalBuf)
	if !overflow && len(format) > 0 {
		gFatalFormat = format
		gFatalPos = 0
		fatalParse(args)
		overflow = fatalIsBufferOverflow(&gFatalBuf)
	}
	return !overflow
}

// FatalFinishMessage ensures a trailing newline if the buffer is non-empty and not overflowed.
func FatalFinishMessage() {
	if !fatalIsBufferOverflow(&gFatalBuf) && !fatalIsBufferEmpty(&gFatalBuf) &&
		fatalGetLastChar(&gFatalBuf) != '\n' {
		FatalPush("\n")
	}
}

// FatalBufferText returns the current NUL-terminated text in the fatal buffer.
func FatalBufferText() string {
	end := 0
	for end < len(gFatalBuf.text) && gFatalBuf.text[end] != 0 {
		end++
	}
	return string(gFatalBuf.text[:end])
}

// FatalIsOverflow reports whether the fatal buffer has overflowed.
func FatalIsOverflow() bool { return fatalIsBufferOverflow(&gFatalBuf) }

// FatalIsEmpty reports whether the fatal buffer is empty.
func FatalIsEmpty() bool { return fatalIsBufferEmpty(&gFatalBuf) }

// FatalLastChar returns the last byte in the fatal buffer, or 0 if empty.
func FatalLastChar() byte { return fatalGetLastChar(&gFatalBuf) }

// FatalComposeAt formats a location-prefixed error message into the fatal buffer.
func FatalComposeAt(file string, line uint32, msg string, args ...any) {
	FatalInit()
	locationOK := true
	if len(file) > 0 {
		if line > 0 {
			locationOK = FatalPush("At %s:%u\n", file, line)
		} else {
			locationOK = FatalPush("In file %s:\n", file)
		}
	} else if line > 0 {
		locationOK = FatalPush("In line %u:\n", line)
	}
	if locationOK && len(msg) > 0 {
		gFatalFormat = msg
		gFatalPos = 0
		fatalParse(args)
	}
}

// FatalPrintAndExit writes the fatal buffer to stderr and terminates with exit code 1.
func FatalPrintAndExit() {
	FatalFinishMessage()
	os.Stderr.WriteString(FatalBufferText())
	os.Exit(1)
}

// FatalExitAt composes a fatal message and exits with status 1.
func FatalExitAt(file string, line uint32, msg string, args ...any) {
	FatalComposeAt(file, line, msg, args...)
	FatalPrintAndExit()
}

// Test helpers mirroring cpp/src/fatal.cpp TEST_ENABLE methods.
func fatalLimitFreeBufferForTest(size uint32) {
	fatalInitBuffer(&gFatalBuf)
	gFatalBuf.text[gFatalBuf.begin] = '$'
	gFatalBuf.begin++
	gFatalBuf.end = gFatalBuf.begin + int(size)
	gFatalBuf.text[gFatalBuf.end] = '$'
	gFatalBuf.text[gFatalBuf.end+1] = 0
}

func fatalCorruptBufferForTest() {
	for i := range gFatalBuf.text {
		gFatalBuf.text[i] = 'x'
	}
	gFatalBuf.begin = 999
	gFatalBuf.end = 0
	gFatalFormat = "corrupt"
	gFatalPos = 5
}

func fatalVerifyInitForTest() bool {
	if gFatalFormat != "" || gFatalPos != 0 {
		return false
	}
	if gFatalBuf.begin != 0 {
		return false
	}
	i := 0
	for ; i < FatalMaxMsgSize; i++ {
		if gFatalBuf.text[i] != 0 {
			return false
		}
	}
	if gFatalBuf.end != i {
		return false
	}
	for j := 0; j < len(FatalEllipsis); j++ {
		if gFatalBuf.text[i] != FatalEllipsis[j] {
			return false
		}
		i++
	}
	return gFatalBuf.text[i] == 0
}
