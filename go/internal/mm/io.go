package mm

import (
	"bufio"
	"bytes"
	"fmt"
	"io"
	"os"
	"strings"
	"syscall"
	"unsafe"
)

const (
	DefaultScreenWidth   = 79
	DefaultScreenHeight  = 23
	MaxCommandFileNesting = 10
	QuotedSpace          = byte(3) // ETX placeholder preventing line break inside HTML attr quotes

	cmdBufferSize = 2000
	maxVersions   = 9
	stdoutBufSize = 64 * 1024
)

// Severity matches mm::Severity in cpp/src/io.hpp.
type Severity int

const (
	SeverityNotice Severity = iota
	SeverityWarning
	SeverityError
	SeverityFatal
)

// SubmitFrame tracks an open SUBMIT command file.
type SubmitFrame struct {
	File     *os.File
	Reader   *bufio.Reader
	FileName string
	Silent   bool
}

// ConsoleIO encapsulates Metamath console I/O, paging back-buffer, logging,
// SUBMIT stack, and safe file operations (modernized from cpp/src/io.cpp).
type ConsoleIO struct {
	ErrorCount int

	LogFileOpen bool
	LogFile     *os.File
	LogWriter   *bufio.Writer
	ListFile    *os.File
	ListWriter  *bufio.Writer
	ListMode    bool

	OutputToString bool
	PrintString    strings.Builder

	SubmitStack           []SubmitFrame
	CommandFileSilentFlag bool

	InputFile *os.File
	InputFn   string
	OutputFn  string

	ScreenWidth  int
	ScreenHeight int
	ScrollMode   bool // true = prompted scroll, false = continuous
	QuitPrint    bool

	CommandPrompt string

	stdout           *bufio.Writer
	stdin            *bufio.Reader
	printedLines     int
	localScrollMode  bool
	backBuffer       []strings.Builder
	backBufferPos    int // 1-based index into backBuffer, 0 = uninitialized
	backFromCmdInput bool
	tmpCounter       int
	prevRunTime      float64
	emitBuf          []byte
}

// NewConsoleIO initializes a ConsoleIO with buffered stdout/stdin.
func NewConsoleIO() *ConsoleIO {
	return &ConsoleIO{
		ScreenWidth:     DefaultScreenWidth,
		ScreenHeight:    DefaultScreenHeight,
		ScrollMode:      true,
		localScrollMode: true,
		CommandPrompt:   "MM> ",
		stdout:          bufio.NewWriterSize(os.Stdout, stdoutBufSize),
		stdin:           bufio.NewReaderSize(os.Stdin, 4096),
	}
}

// Flush flushes buffered stdout and log/list writers.
func (ioCtx *ConsoleIO) Flush() {
	if ioCtx.stdout != nil {
		_ = ioCtx.stdout.Flush()
	}
	if ioCtx.LogWriter != nil {
		_ = ioCtx.LogWriter.Flush()
	}
	if ioCtx.ListWriter != nil {
		_ = ioCtx.ListWriter.Flush()
	}
}

// Close flushes and closes any open log/submit files.
func (ioCtx *ConsoleIO) Close() {
	ioCtx.Flush()
	if ioCtx.LogFileOpen && ioCtx.LogFile != nil {
		_ = ioCtx.LogFile.Close()
		ioCtx.LogFile = nil
		ioCtx.LogWriter = nil
		ioCtx.LogFileOpen = false
	}
	for len(ioCtx.SubmitStack) > 0 {
		last := ioCtx.SubmitStack[len(ioCtx.SubmitStack)-1]
		if last.File != nil {
			_ = last.File.Close()
		}
		ioCtx.SubmitStack = ioCtx.SubmitStack[:len(ioCtx.SubmitStack)-1]
	}
}

func (ioCtx *ConsoleIO) ensureBackBufferInit() {
	if ioCtx.backBufferPos == 0 {
		ioCtx.backBuffer = make([]strings.Builder, 1)
		ioCtx.backBufferPos = 1
	}
}

// ClearBackBuffer resets paging back-buffer state.
func (ioCtx *ConsoleIO) ClearBackBuffer() {
	ioCtx.backBuffer = make([]strings.Builder, 1)
	ioCtx.backBufferPos = 1
}

func (ioCtx *ConsoleIO) readScrollAnswer() int {
	first, err := ioCtx.stdin.ReadByte()
	if err != nil {
		return -1
	}
	if first == '\n' {
		return '\n'
	}
	next, err := ioCtx.stdin.ReadByte()
	if err != nil {
		return -1
	}
	if next == '\n' {
		return int(first)
	}
	for next != '\n' {
		next, err = ioCtx.stdin.ReadByte()
		if err != nil {
			return -1
		}
	}
	return 0
}

func (ioCtx *ConsoleIO) runScrollPrompt(fromCmdInput bool) bool {
	ioCtx.Flush()
	for {
		bufLen := len(ioCtx.backBuffer)
		if fromCmdInput && ioCtx.backBufferPos == bufLen {
			break
		}
		if ioCtx.backBufferPos < 1 || ioCtx.backBufferPos > bufLen {
			fmt.Fprintf(ioCtx.stdout, "*** BUG #1502 %d\n", ioCtx.backBufferPos)
			ioCtx.Flush()
		}
		if ioCtx.backBufferPos == 1 {
			ioCtx.stdout.WriteString("Press <return> for more, Q <return> to quit, S <return> to scroll to end... ")
		} else {
			ioCtx.stdout.WriteString("Press <return> for more, Q <ret> quit, S <ret> scroll, B <ret> back up... ")
		}
		ioCtx.Flush()

		c := ioCtx.readScrollAnswer()
		if c < 0 {
			ioCtx.stdout.WriteByte('\n')
			ioCtx.Flush()
			if !fromCmdInput {
				ioCtx.QuitPrint = true
			}
			break
		}
		if c == '\n' {
			if ioCtx.backBufferPos == bufLen {
				break
			}
			ioCtx.backBufferPos++
			ioCtx.stdout.WriteString(ioCtx.backBuffer[ioCtx.backBufferPos-1].String())
			ioCtx.Flush()
			continue
		}
		if c != 0 {
			if c == 'q' || c == 'Q' {
				if !fromCmdInput {
					ioCtx.QuitPrint = true
				}
				break
			}
			if c == 's' || c == 'S' {
				for ioCtx.backBufferPos+1 <= bufLen {
					ioCtx.backBufferPos++
					ioCtx.stdout.WriteString(ioCtx.backBuffer[ioCtx.backBufferPos-1].String())
					ioCtx.Flush()
				}
				if !fromCmdInput {
					ioCtx.localScrollMode = false
				}
				break
			}
			if ioCtx.backBufferPos > 1 && (c == 'b' || c == 'B') {
				ioCtx.backBufferPos--
				ioCtx.stdout.WriteString(ioCtx.backBuffer[ioCtx.backBufferPos-1].String())
				ioCtx.Flush()
				continue
			}
			ioCtx.stdout.WriteByte(7)
			ioCtx.Flush()
		}
	}
	return !ioCtx.QuitPrint
}

func (ioCtx *ConsoleIO) checkScroll() bool {
	ioCtx.ensureBackBufferInit()
	needScroll := (!ioCtx.QuitPrint && len(ioCtx.SubmitStack) == 0 && ioCtx.ScrollMode &&
		ioCtx.localScrollMode && ioCtx.printedLines >= ioCtx.ScreenHeight && !ioCtx.OutputToString) ||
		ioCtx.backFromCmdInput
	if needScroll {
		ioCtx.runScrollPrompt(ioCtx.backFromCmdInput)
		if ioCtx.backFromCmdInput {
			return false
		}
		ioCtx.printedLines = 0
		if !ioCtx.QuitPrint {
			ioCtx.backBufferPos++
			ioCtx.backBuffer = append(ioCtx.backBuffer, strings.Builder{})
		}
	}
	if ioCtx.QuitPrint && !ioCtx.OutputToString {
		return false
	}
	return true
}

func (ioCtx *ConsoleIO) emitString(s string) bool {
	// Fast path: avoid copying unless QuotedSpace exists.
	if strings.IndexByte(s, QuotedSpace) >= 0 {
		ioCtx.emitBuf = append(ioCtx.emitBuf[:0], s...)
		for i := range ioCtx.emitBuf {
			if ioCtx.emitBuf[i] == QuotedSpace {
				ioCtx.emitBuf[i] = ' '
			}
		}
		s = string(ioCtx.emitBuf)
	}

	nlpos := strings.IndexByte(s, '\n')
	lineLen := len(s)
	if lineLen > ioCtx.ScreenWidth+1 && !ioCtx.OutputToString {
		if nlpos < 0 {
			ioCtx.PrintLongLine(s, "", "")
		} else {
			ioCtx.PrintLongLine(s[:len(s)-1], "", "")
		}
		return !ioCtx.QuitPrint
	}

	if !ioCtx.OutputToString && !ioCtx.CommandFileSilentFlag {
		ioCtx.stdout.WriteString(s)
		if nlpos >= 0 {
			ioCtx.printedLines++
			if !(ioCtx.ScrollMode && ioCtx.localScrollMode) {
				if ioCtx.printedLines > ioCtx.ScreenHeight {
					ioCtx.printedLines = 1
					ioCtx.backBufferPos++
					ioCtx.backBuffer = append(ioCtx.backBuffer, strings.Builder{})
				}
			}
		}
		if ioCtx.backBufferPos >= 1 && ioCtx.backBufferPos <= len(ioCtx.backBuffer) {
			ioCtx.backBuffer[ioCtx.backBufferPos-1].WriteString(s)
		}
	}

	if ioCtx.LogFileOpen && ioCtx.LogWriter != nil && !ioCtx.OutputToString {
		ioCtx.LogWriter.WriteString(s)
		_ = ioCtx.LogWriter.Flush()
	}
	if ioCtx.ListMode && ioCtx.ListWriter != nil && !ioCtx.OutputToString {
		ioCtx.ListWriter.WriteString("! ")
		ioCtx.ListWriter.WriteString(s)
		_ = ioCtx.ListWriter.Flush()
	}
	if ioCtx.OutputToString {
		ioCtx.PrintString.WriteString(s)
	}
	return !ioCtx.QuitPrint
}

// PrintRaw writes unformatted text directly (fast path avoiding fmt.Sprintf).
func (ioCtx *ConsoleIO) PrintRaw(text string) bool {
	if !ioCtx.checkScroll() {
		return !ioCtx.QuitPrint
	}
	return ioCtx.emitString(text)
}

// Print writes formatted output (equivalent to print2 in C / ConsoleIO::print in C++).
func (ioCtx *ConsoleIO) Print(format string, args ...any) bool {
	if !ioCtx.checkScroll() {
		return !ioCtx.QuitPrint
	}
	if len(args) == 0 {
		return ioCtx.emitString(format)
	}
	return ioCtx.emitString(fmt.Sprintf(format, args...))
}

// PrintLongLine wraps multi-line text to ScreenWidth matching cpp/src/io.cpp.
func (ioCtx *ConsoleIO) PrintLongLine(line, startNextLine, breakMatch string) {
	if len(line) == 0 {
		ioCtx.PrintRaw("\n")
		return
	}

	multiLine := line
	startNext := startNextLine
	brk := breakMatch

	treeIndent := false
	if len(brk) > 0 && brk[0] == 1 {
		treeIndent = true
		brk = " " + brk[1:]
	}

	if len(brk) > 0 && brk[0] == '"' {
		brk = " " + brk[1:]
		mb := []byte(multiLine)
		quoteMode := false
		for i := 0; i < len(mb); i++ {
			if mb[i] == '"' && i > 0 {
				if !quoteMode && mb[i-1] == '=' {
					quoteMode = true
				} else {
					quoteMode = false
				}
			}
			if mb[i] == ' ' && quoteMode {
				mb[i] = QuotedSpace
			}
		}
		multiLine = string(mb)
	}

	tildeFlag := false
	if len(startNext) > 0 && startNext[0] == '~' {
		tildeFlag = true
		startNext = " "
	}

	cursor := 0
	var outBuf []byte
	for cursor < len(multiLine) {
		nl := strings.IndexByte(multiLine[cursor:], '\n')
		var longLine string
		if nl >= 0 {
			longLine = multiLine[cursor : cursor+nl]
			cursor += nl + 1
		} else {
			longLine = multiLine[cursor:]
			cursor = len(multiLine)
		}

		savedWidth := ioCtx.ScreenWidth
		for {
			restarted := false
			firstLine := true
			startLen := len(startNext)
			if startLen > ioCtx.ScreenWidth-4 {
				startLen = ioCtx.ScreenWidth - 4
				if startLen < 0 {
					startLen = 0
				}
				startNext = startNext[:startLen]
			}

			brkBs := 0
			if len(brk) > 0 && brk[0] == '\\' {
				brkBs = 1
			}
			tildeSub := 0
			if tildeFlag {
				tildeSub = 1
			}

			for len(longLine)+condInt(firstLine, 0, startLen) > ioCtx.ScreenWidth-tildeSub-brkBs {
				p := ioCtx.ScreenWidth - tildeSub - brkBs + 1
				if !firstLine {
					p -= startLen
				}
				if p < 4 {
					FatalExitAt("io.go", 0, FatalBugCheckFormat+
						"*** FATAL ERROR ***  Line break position below 4\n", uint32(1524))
				}

				compressedMode := false
				if len(brk) > 0 && brk[0] == '&' {
					if (len(longLine) < 3 || Instr(p, Left(longLine, len(longLine)-3), " ") == 0) &&
						p-3 >= 0 && p-3 < len(longLine) && longLine[p-3] != ' ' {
						compressedMode = true
					} else if p-4 >= 0 && p-4 < len(longLine) && longLine[p-4] == ')' {
						compressedMode = true
					}
				}

				if !compressedMode && len(brk) > 0 {
					matchChars := brk
					if brk[0] == '\\' {
						matchChars = " "
					}
					for p > 0 && strings.IndexByte(matchChars, longLine[p-1]) < 0 {
						p--
					}
					if p <= 0 {
						ioCtx.ScreenWidth++
						restarted = true
						break
					}
				}

				if p <= 0 {
					p = ioCtx.ScreenWidth - tildeSub - brkBs + 1
					if !firstLine {
						p -= startLen
					}
					if p <= 0 {
						p = 1
					}
				}
				if p == 1 && len(longLine) > 0 && longLine[0] != ' ' {
					FatalExitAt("io.go", 0, FatalBugCheckFormat+
						"*** FATAL ERROR ***  Line break would not shorten the line\n", uint32(1516))
				}

				outBuf = outBuf[:0]
				if firstLine {
					firstLine = false
				} else {
					outBuf = append(outBuf, startNext...)
					if treeIndent && startLen+p-1 < ioCtx.ScreenWidth {
						for s := 0; s < ioCtx.ScreenWidth-startLen-p+1; s++ {
							outBuf = append(outBuf, ' ')
						}
					}
				}
				outBuf = append(outBuf, longLine[:p-1]...)
				if tildeFlag {
					outBuf = append(outBuf, '~')
				}
				outBuf = append(outBuf, '\n')
				ioCtx.PrintRaw(string(outBuf))

				if longLine[p-1] == ' ' && len(brk) > 0 {
					if p < len(longLine) && longLine[p] == ' ' {
						longLine = longLine[p+1:]
					} else {
						longLine = longLine[p:]
					}
				} else {
					longLine = longLine[p-1:]
				}
			}

			if restarted {
				continue
			}

			outBuf = outBuf[:0]
			if !firstLine {
				outBuf = append(outBuf, startNext...)
				if treeIndent {
					pad := ioCtx.ScreenWidth - startLen - len(longLine)
					for s := 0; s < pad; s++ {
						outBuf = append(outBuf, ' ')
					}
				}
			}
			outBuf = append(outBuf, longLine...)
			outBuf = append(outBuf, '\n')
			ioCtx.PrintRaw(string(outBuf))
			break
		}
		ioCtx.ScreenWidth = savedWidth
	}
}

func condInt(cond bool, a, b int) int {
	if cond {
		return a
	}
	return b
}

// readLineCStyle reads up to maxBytes-1 bytes stopping after '\n' or EOF, matching C fgets.
func readLineCStyle(r *bufio.Reader, maxBytes int) (line string, eof bool) {
	limit := maxBytes - 1
	buf := make([]byte, 0, 128)
	for len(buf) < limit {
		b, err := r.ReadByte()
		if err != nil {
			if len(buf) == 0 {
				return "", true
			}
			eof = true
			break
		}
		buf = append(buf, b)
		if b == '\n' {
			break
		}
	}
	// Truncate at first NUL byte matching strlen(buf) in C/C++.
	if nul := bytes.IndexByte(buf, 0); nul >= 0 {
		buf = buf[:nul]
	}
	return string(buf), eof
}

// CmdInput reads a line from r with optional prompt; ok=false on EOF.
func (ioCtx *ConsoleIO) CmdInput(r *bufio.Reader, ask string, hasAsk bool) (string, bool) {
	for {
		if hasAsk && !ioCtx.CommandFileSilentFlag {
			ioCtx.stdout.WriteString(ask)
			ioCtx.Flush()
		} else {
			ioCtx.Flush()
		}

		line, eof := readLineCStyle(r, cmdBufferSize)
		if eof && len(line) == 0 {
			return "", false
		}

		if len(line) == 0 {
			ioCtx.stdout.WriteString("***BUG #1507\n")
			ioCtx.Flush()
		} else if line[len(line)-1] != '\n' {
			if !eof {
				// Peek to distinguish exact EOF from line longer than cmdBufferSize.
				_, peekErr := r.Peek(1)
				if peekErr == nil {
					ioCtx.stdout.WriteString("***BUG #1525\n")
					ioCtx.Flush()
				}
			}
			line += "\n"
		}

		if len(line) > 0 && line[len(line)-1] == '\n' {
			line = line[:len(line)-1]
		} else if len(line) > 0 {
			ioCtx.stdout.WriteString("***BUG #1519\n")
			ioCtx.Flush()
		}

		if (line == "B" || line == "b") && len(ioCtx.backBuffer) > 1 && len(ioCtx.SubmitStack) == 0 &&
			ioCtx.ScrollMode && ioCtx.localScrollMode && !ioCtx.OutputToString {
			ioCtx.backBufferPos = len(ioCtx.backBuffer) - 1
			ioCtx.stdout.WriteString(ioCtx.backBuffer[ioCtx.backBufferPos-1].String())
			ioCtx.Flush()
			ioCtx.backFromCmdInput = true
			ioCtx.PrintRaw("")
			ioCtx.backFromCmdInput = false
		} else {
			if len(ioCtx.SubmitStack) > 0 {
				return line, true
			}
			if len(line) > 0 {
				return line, true
			}
			if hasAsk && ioCtx.CommandPrompt != ask {
				return line, true
			}
		}
	}
}

// CmdInput1 wraps prompt printing, EOF handling, logging, backBuffer reset, and SUBMIT EOF.
func (ioCtx *ConsoleIO) CmdInput1(ask string) string {
	ask1 := ask
	for len(ask1) > ioCtx.ScreenWidth {
		p := ioCtx.ScreenWidth - 1
		for p > 0 && ask1[p] != ' ' {
			p--
		}
		if p == 0 {
			p = ioCtx.ScreenWidth - 1
		}
		ioCtx.Print("%s\n", ask1[:p])
		ask1 = ask1[p:]
	}
	if len(ask1) > ioCtx.ScreenWidth-10 {
		p := ioCtx.ScreenWidth - 11
		for p > 0 && ask1[p] != ' ' {
			p--
		}
		if p > 0 {
			ioCtx.Print("%s\n", ask1[:p])
			ask1 = ask1[p:]
		}
	}

	ioCtx.printedLines = 0
	ioCtx.QuitPrint = false
	ioCtx.localScrollMode = true

	if len(ioCtx.SubmitStack) == 0 {
		line, ok := ioCtx.CmdInput(ioCtx.stdin, ask1, true)
		if !ok {
			if strings.HasPrefix(ask1, "Do") {
				line = "Y"
			} else {
				line = "EXIT"
			}
			ioCtx.stdout.WriteString(line)
			ioCtx.stdout.WriteByte('\n')
			ioCtx.Flush()
		}
		if ioCtx.LogFileOpen && ioCtx.LogWriter != nil {
			ioCtx.LogWriter.WriteString(ask1)
			ioCtx.LogWriter.WriteString(line)
			ioCtx.LogWriter.WriteByte('\n')
			_ = ioCtx.LogWriter.Flush()
		}
		ioCtx.ClearBackBuffer()
		ioCtx.backBuffer[0].WriteString(ask1)
		ioCtx.backBuffer[0].WriteString(line)
		ioCtx.backBuffer[0].WriteByte('\n')
		if ioCtx.ListMode && ioCtx.ListWriter != nil {
			ioCtx.ListWriter.WriteString("! ")
			ioCtx.ListWriter.WriteString(line)
			ioCtx.ListWriter.WriteByte('\n')
			_ = ioCtx.ListWriter.Flush()
		}
		return line
	}

	top := &ioCtx.SubmitStack[len(ioCtx.SubmitStack)-1]
	line, ok := ioCtx.CmdInput(top.Reader, "", false)
	if !ok {
		closedName := top.FileName
		if top.File != nil {
			_ = top.File.Close()
		}
		ioCtx.SubmitStack = ioCtx.SubmitStack[:len(ioCtx.SubmitStack)-1]
		ioCtx.Print("%s[End of command file \"%s\".]\n", ask1, closedName)
		if len(ioCtx.SubmitStack) == 0 {
			ioCtx.CommandFileSilentFlag = false
		} else {
			ioCtx.CommandFileSilentFlag = ioCtx.SubmitStack[len(ioCtx.SubmitStack)-1].Silent
		}
		return ""
	}

	line = Edit(line, EditDiscardCR)
	ioCtx.PrintRaw(ask1 + line + "\n")
	return line
}

// ErrorMessage formats and emits a Metamath diagnostic message.
func (ioCtx *ConsoleIO) ErrorMessage(
	line string, hasLine bool,
	lineNum, column, tokenLength int,
	errMsg string,
	fileName string, hasFileName bool,
	statementNum int,
	stmtLabel string,
	stmtType byte,
	severity Severity,
) {
	if hasLine && len(line) > 0 && line[len(line)-1] == '\n' {
		ioCtx.Bug(1509)
	}
	if hasFileName {
		ioCtx.PrintRaw("\n")
	}

	var sb strings.Builder
	switch severity {
	case SeverityNotice:
		sb.WriteString("?Notice")
	case SeverityWarning:
		sb.WriteString("?Warning")
	case SeverityError:
		sb.WriteString("?Error")
	case SeverityFatal:
		sb.WriteString("?Fatal error")
	}
	if lineNum != 0 {
		sb.WriteString(" on line ")
		sb.WriteString(FormatInt(int64(lineNum)))
		if hasFileName {
			sb.WriteString(" of file \"")
			sb.WriteString(fileName)
			sb.WriteByte('"')
		}
	} else if hasFileName {
		sb.WriteString(" in file \"")
		sb.WriteString(fileName)
		sb.WriteByte('"')
	}
	if statementNum != 0 {
		sb.WriteString(" at statement ")
		sb.WriteString(FormatInt(int64(statementNum)))
		if len(stmtLabel) > 0 {
			sb.WriteString(", label \"")
			sb.WriteString(stmtLabel)
			sb.WriteByte('"')
		}
		sb.WriteString(", type \"$")
		sb.WriteByte(stmtType)
		sb.WriteByte('"')
	}
	sb.WriteByte(':')
	ioCtx.PrintLongLine(sb.String(), "", " ")

	if hasLine {
		ioCtx.PrintLongLine(line, "", "")
		if column > 0 && tokenLength > 0 {
			ptr := make([]byte, 0, column+tokenLength)
			for j := 0; j < column-1; j++ {
				if j < len(line) && line[j] == '\t' {
					ptr = append(ptr, '\t')
				} else {
					ptr = append(ptr, ' ')
				}
			}
			for j := 0; j < tokenLength; j++ {
				ptr = append(ptr, '^')
			}
			ioCtx.PrintLongLine(string(ptr), "", "")
		}
	}
	ioCtx.PrintLongLine(errMsg, "", " ")
	if severity == SeverityError {
		ioCtx.ErrorCount++
	}
	if severity == SeverityFatal {
		ioCtx.PrintRaw("Aborting Metamath.\n")
		ioCtx.Flush()
		os.Exit(1)
	}
}

func fileExistsReadable(fileName string) bool {
	f, err := os.Open(fileName)
	if err != nil {
		return false
	}
	_ = f.Close()
	return true
}

// FSafeOpen opens a file with ~1..~9 backup versioning. Mode: "r", "w", or "d".
func (ioCtx *ConsoleIO) FSafeOpen(fileName, mode string, noVersioning bool) *os.File {
	if mode == "r" {
		f, err := os.Open(fileName)
		if err != nil {
			ioCtx.Print("?Sorry, couldn't open the file \"%s\".\n", fileName)
			return nil
		}
		return f
	}
	if mode == "w" || mode == "d" {
		if !noVersioning && fileExistsReadable(fileName) {
			prefix := fileName + "~"
			bak1 := prefix + "1"
			if fileExistsReadable(bak1) {
				lastVer := 0
				for v := 1; v <= maxVersions; v++ {
					if !fileExistsReadable(prefix + FormatInt(int64(v))) {
						break
					}
					lastVer = v
				}
				if lastVer == maxVersions {
					maxName := prefix + FormatInt(int64(maxVersions))
					if fileExistsReadable(maxName) {
						_ = os.Remove(maxName)
					}
					lastVer--
				}
				for v := lastVer; v >= 1; v-- {
					oldName := prefix + FormatInt(int64(v))
					if !fileExistsReadable(oldName) {
						continue
					}
					newName := prefix + FormatInt(int64(v+1))
					_ = os.Rename(oldName, newName)
				}
			}
			_ = os.Rename(fileName, bak1)
		}
		if mode == "w" {
			f, err := os.Create(fileName)
			if err != nil {
				ioCtx.Print("?Sorry, couldn't open the file \"%s\".\n", fileName)
				return nil
			}
			return f
		}
		if noVersioning {
			if err := os.Remove(fileName); err != nil {
				ioCtx.Print("?Sorry, couldn't delete the file \"%s\".\n", fileName)
			}
		}
		return nil
	}
	ioCtx.Bug(1510)
	return nil
}

// FSafeRename safely renames oldFileName to newFileName with backup of destination.
func (ioCtx *ConsoleIO) FSafeRename(oldFileName, newFileName string) int {
	errCode := 0
	f := ioCtx.FSafeOpen(newFileName, "w", false)
	if f == nil {
		errCode = -1
	}
	if errCode == 0 {
		if err := f.Close(); err != nil {
			ioCtx.Print("?Empty \"%s\" couldn't be closed.\n", newFileName)
			errCode = -1
		}
	}
	if errCode == 0 {
		if err := os.Remove(newFileName); err != nil {
			ioCtx.Print("?Empty \"%s\" couldn't be deleted.\n", newFileName)
			errCode = -1
		}
	}
	if errCode == 0 {
		if err := os.Rename(oldFileName, newFileName); err != nil {
			ioCtx.Print("?Rename of \"%s\" to \"%s\" failed.\n", oldFileName, newFileName)
			errCode = -1
		}
	}
	if errCode != 0 {
		ioCtx.Print("?Sorry, couldn't rename the file \"%s\" to \"%s\".\n", oldFileName, newFileName)
		ioCtx.Print("\"%s\" may be empty; try recovering from \"%s\".\n", newFileName, oldFileName)
	}
	return errCode
}

// GetTmpName finds an unused <prefix><n>.tmp filename.
func (ioCtx *ConsoleIO) GetTmpName(filePrefix string) string {
	for {
		ioCtx.tmpCounter++
		fname := filePrefix + FormatInt(int64(ioCtx.tmpCounter)) + ".tmp"
		if !fileExistsReadable(fname) {
			return fname
		}
		if ioCtx.tmpCounter > 1000 {
			ioCtx.Print("?Warning: too many %snnn.tmp files - will reuse %s\n", filePrefix, fname)
			return fname
		}
	}
}

// bytesToStringZeroCopy converts a byte slice to a string without copying.
// The caller MUST NOT mutate buf after calling this function.
func bytesToStringZeroCopy(buf []byte) string {
	if len(buf) == 0 {
		return ""
	}
	return unsafe.String(unsafe.SliceData(buf), len(buf))
}

// ReadFileToString reads an entire file, handling UTF-16LE ASCII subset, NUL rejection,
// CR cleanup, and incomplete last-line warning. Returns (content, ok).
func (ioCtx *ConsoleIO) ReadFileToString(fileName string, verbose bool) (string, bool) {
	f, err := os.Open(fileName)
	if err != nil {
		if verbose {
			ioCtx.Print("?Sorry, couldn't open the file \"%s\".\n", fileName)
		}
		return "", false
	}
	defer f.Close()

	info, err := f.Stat()
	if err != nil || info.IsDir() {
		if verbose {
			ioCtx.Print("?Sorry, \"%s\" doesn't seem to be a regular file.\n", fileName)
		}
		return "", false
	}

	var content []byte
	if info.Mode().IsRegular() && info.Size() >= 0 {
		size := info.Size()
		content = make([]byte, 0, size+1)
		buf := make([]byte, size)
		n, rerr := io.ReadFull(f, buf)
		if rerr != nil && rerr != io.EOF && rerr != io.ErrUnexpectedEOF {
			ioCtx.PrintRaw("Note:  This bug will occur if there is a disk file read error.\n")
			ioCtx.Bug(1513)
			return "", false
		}
		content = buf[:n]
	} else {
		var rerr error
		content, rerr = io.ReadAll(f)
		if rerr != nil {
			if verbose {
				ioCtx.Print("?Sorry, \"%s\" doesn't seem to be a regular file.\n", fileName)
			}
			return "", false
		}
	}

	// Check UTF-16LE ASCII subset.
	if len(content) > 1 && content[0] == 0xFF && content[1] == 0xFE {
		if (len(content) & 1) != 0 {
			if verbose {
				ioCtx.Print("?Sorry, there are an odd number of characters (%d) in Unicode file \"%s\".\n",
					len(content), fileName)
			}
			return "", false
		}
		ascii := make([]byte, 0, len(content)/2)
		for j := 2; j < len(content); j += 2 {
			if content[j+1] != 0 {
				if verbose {
					code := int(content[j]) + int(content[j+1])*256
					ioCtx.Print("?Sorry, the Unicode file \"%s\" has a non-ASCII \ncharacter code %d at byte %d.\n",
						fileName, code, j)
				}
				return "", false
			}
			if content[j] == 0 {
				if verbose {
					ioCtx.Print("?Sorry, the Unicode file \"%s\" has a NUL character at byte %d.\n",
						fileName, j)
				}
				return "", false
			}
			if content[j] != '\r' {
				ascii = append(ascii, content[j])
			}
		}
		content = ascii
	}

	nulHit := bytes.IndexByte(content, 0)
	crHit := bytes.IndexByte(content, '\r')

	if nulHit >= 0 && (crHit < 0 || nulHit < crHit) {
		if verbose {
			ioCtx.Print("?Sorry, the file \"%s\" has a NUL character at byte %d.\n",
				fileName, nulHit+1)
		}
		return "", false
	}

	if crHit >= 0 {
		if verbose {
			ioCtx.Print("?Warning: the file \"%s\" has carriage-returns.  Cleaning them up...\n", fileName)
		}
		cleaned := make([]byte, 0, len(content))
		for j := 0; j < len(content); j++ {
			c := content[j]
			if c == 0 {
				if verbose {
					ioCtx.Print("?Sorry, the file \"%s\" has a NUL character at byte %d.\n",
						fileName, j+1)
				}
				return "", false
			}
			if c == '\r' {
				if j+1 < len(content) && content[j+1] == '\n' {
					continue
				}
				cleaned = append(cleaned, '\n')
			} else {
				cleaned = append(cleaned, c)
			}
		}
		content = cleaned
	}

	if len(content) == 0 || content[len(content)-1] != '\n' {
		if verbose {
			ioCtx.Print("?Warning: the last line in file \"%s\" is incomplete.\n", fileName)
		}
		content = append(content, '\n')
	}

	return bytesToStringZeroCopy(content), true
}

// Bug emits a Metamath bug check message and prompts when interactive.
func (ioCtx *ConsoleIO) Bug(bugNum int) {
	ioCtx.Print("?BUG CHECK:  *** DETECTED BUG %d\n", bugNum)
	ioCtx.PrintLongLine("If you believe this is a bug in Metamath, please report it.", "", " ")
	if len(ioCtx.SubmitStack) == 0 {
		ans := ioCtx.CmdInput1("Do you want to continue (Y/N) <N>? ")
		if len(ans) > 0 && (ans[0] == 'Y' || ans[0] == 'y') {
			return
		}
	}
	ioCtx.Flush()
	os.Exit(1)
}

// GetRunTime returns total process CPU seconds and seconds since previous call.
func (ioCtx *ConsoleIO) GetRunTime() (total, sinceLast float64) {
	var ru syscall.Rusage
	if err := syscall.Getrusage(syscall.RUSAGE_SELF, &ru); err != nil {
		return 0, 0
	}
	now := float64(ru.Utime.Sec) + float64(ru.Utime.Usec)*1e-6 +
		float64(ru.Stime.Sec) + float64(ru.Stime.Usec)*1e-6
	sinceLast = now - ioCtx.prevRunTime
	ioCtx.prevRunTime = now
	return now, sinceLast
}
