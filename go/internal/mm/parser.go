package mm

import (
	"bufio"
	"bytes"
	"math"
	"os"
	"runtime"
	"slices"
	"strings"
	"sync"
)

var (
	illegalLabelTable [256]bool
	isGraphTable      [256]bool
)

func init() {
	for i := 0; i < 256; i++ {
		alphaNum := (i >= 'a' && i <= 'z') || (i >= 'A' && i <= 'Z') || (i >= '0' && i <= '9')
		illegalLabelTable[i] = !alphaNum
	}
	illegalLabelTable['-'] = false
	illegalLabelTable['_'] = false
	illegalLabelTable['.'] = false
	for i := 33; i <= 126; i++ {
		isGraphTable[i] = true
	}
}

const (
	openingPunct     = "(['\""
	closingPunct     = ".,;)?!:]'\""
	sentenceEndPunct = ")'\""
	ascii4           = byte(4)
)

func saturatingMulAdd(x, y, z int64) int64 {
	if x > math.MaxInt64/y {
		return math.MaxInt64
	}
	x *= y
	if x > math.MaxInt64-z {
		return math.MaxInt64
	}
	return x + z
}

// IsIllegalLabelChar reports whether c is illegal in a Metamath label.
func IsIllegalLabelChar(c byte) bool {
	return illegalLabelTable[c]
}

// WhiteSpaceLen returns leading whitespace/comment length in s.
func WhiteSpaceLen(s string) int {
	i := 0
	n := len(s)
	for i < n {
		c := s[i]
		if c == '$' && i+1 < n && s[i+1] == '(' {
			closeIdx := strings.Index(s[i+2:], "$)")
			if closeIdx < 0 {
				return n
			}
			i += 2 + closeIdx + 2
		} else if c == 0 || isGraphTable[c] {
			return i
		} else {
			i++
		}
	}
	return n
}

// RawWhiteSpaceLen returns leading whitespace length ignoring comments.
func RawWhiteSpaceLen(s string) int {
	i := 0
	n := len(s)
	for i < n {
		c := s[i]
		if c == 0 || isGraphTable[c] {
			break
		}
		i++
	}
	return i
}

// TokenLen returns length of the math/label token at the start of s (allowing $0..$9 dummy vars).
func TokenLen(s string) int {
	i := 0
	n := len(s)
	for i < n {
		c := s[i]
		if c == '$' {
			if i+1 < n && s[i+1] >= '0' && s[i+1] <= '9' {
				i += 2
				continue
			}
			return i
		}
		if !isGraphTable[c] {
			return i
		}
		i++
	}
	return n
}

// RawTokenLen returns length of consecutive graphic ASCII bytes.
func RawTokenLen(s string) int {
	i := 0
	n := len(s)
	for i < n {
		if !isGraphTable[s[i]] {
			return i
		}
		i++
	}
	return n
}

// ProofTokenLen returns length of a proof token at the start of s.
func ProofTokenLen(s string) int {
	if len(s) == 0 {
		return 0
	}
	c0 := s[0]
	if c0 == ':' || c0 == '?' || c0 == '(' || c0 == ')' || c0 == '=' {
		return 1
	}
	i := 0
	n := len(s)
	for i < n {
		c := s[i]
		if c == '$' || !isGraphTable[c] || c == ':' || c == '?' || c == '(' || c == ')' || c == '=' {
			return i
		}
		i++
	}
	return n
}

// CountLines counts '\n' bytes stopping at NUL if present.
func CountLines(s string) int {
	lines := 0
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '\n' {
			lines++
		} else if c == 0 {
			break
		}
	}
	return lines
}

// InclusionInfo mirrors mm::InclusionInfo in cpp/src/parser.hpp.
type InclusionInfo struct {
	CmdPos1  int // 1-based
	CmdPos2  int // 1-based
	EndPos1  int // 1-based
	EndPos2  int // 1-based
	CmdType  byte
	FileName string
}

// Parser implements Metamath source reading, lexing, parsing, and writing.
type Parser struct {
	db                  *Database
	io                  *ConsoleIO
	potentialStatements int
	previousType        byte
	dollarDpos          int
	// scratchA/B are reused by outputStatement so rewrap does not allocate
	// a fresh buffer for every statement. string() copies before reuse.
	scratchA []byte
	scratchB []byte
}

func NewParser(db *Database, ioCtx *ConsoleIO) *Parser {
	return &Parser{
		db:           db,
		io:           ioCtx,
		previousType: StmtIllegal,
	}
}

func (p *Parser) GetFileAndLineNum(offset int) (fileName string, lineNum int) {
	if len(p.db.IncludeCalls) < 2 || int64(offset) >= p.db.IncludeCalls[1].CurrentOffset {
		return "", 0
	}
	off := int64(offset)
	smallestOffset := off
	smallestIdx := 0
	for i := range p.db.IncludeCalls {
		co := p.db.IncludeCalls[i].CurrentOffset
		if co <= off && (off-co) <= smallestOffset {
			smallestOffset = off - co
			smallestIdx = i
		}
	}
	start := int(p.db.IncludeCalls[smallestIdx].CurrentOffset)
	lineNum = int(p.db.IncludeCalls[smallestIdx].CurrentLine) +
		CountLines(p.db.SourceBuf[start:start+int(smallestOffset)])
	return p.db.IncludeCalls[smallestIdx].SourceFn, lineNum
}

func (p *Parser) AssignStmtFileAndLineNum(stmtNum StmtId) {
	m := &p.db.StmtMeta[stmtNum]
	if m.LineNum > 0 {
		return
	}
	if m.LineNum < 0 {
		p.io.Bug(1766)
	}
	fn, ln := p.GetFileAndLineNum(m.StatementOffset)
	m.FileName = fn
	m.LineNum = int64(ln)
}

func (p *Parser) RawSourceError(offset, tokLen int, errMsg string) {
	buf := p.db.SourceBuf
	if offset > len(buf) {
		offset = len(buf)
	}
	fileName, lineNum := p.GetFileAndLineNum(offset)

	startLine := offset
	for startLine > 0 && (startLine == len(buf) || buf[startLine] != '\n') {
		startLine--
	}
	if startLine < len(buf) && buf[startLine] == '\n' && startLine != offset {
		startLine++
	}
	endLine := offset
	for endLine < len(buf) && buf[endLine] != '\n' && buf[endLine] != 0 {
		endLine++
	}
	errLine := buf[startLine:endLine]
	p.io.ErrorMessage(errLine, true, lineNum, offset-startLine+1, tokLen,
		errMsg, fileName, true, 0, "", StmtIllegal, SeverityError)
	p.io.PrintRaw("\n")
}

func (p *Parser) SourceError(offset, tokLen int, stmtNum StmtId, errMsg string,
	inChangedSection bool, changedBuf string) {
	buf := p.db.SourceBuf
	if inChangedSection {
		buf = changedBuf
	}
	if offset > len(buf) {
		offset = len(buf)
	}
	var fileName string
	var lineNum int
	if stmtNum != 0 && !inChangedSection {
		fileName, lineNum = p.GetFileAndLineNum(offset)
	}

	startLine := offset
	if lineNum != 0 && offset > 0 {
		startLine = offset - 1
	}
	for startLine > 0 && (startLine >= len(buf) || buf[startLine] != '\n') {
		startLine--
	}
	if startLine < len(buf) && buf[startLine] == '\n' {
		startLine++
	}
	if startLine > len(buf) {
		startLine = len(buf)
	}
	endLine := offset
	for endLine < len(buf) && buf[endLine] != '\n' && buf[endLine] != 0 {
		endLine++
	}
	if endLine < startLine {
		endLine = startLine
	}
	errLine := buf[startLine:endLine]

	var stmtLabel string
	stmtType := StmtIllegal
	if stmtNum != 0 {
		stmtLabel = p.db.StmtMeta[stmtNum].LabelName
		stmtType = p.db.Statements[stmtNum].Type
	}
	p.io.ErrorMessage(errLine, true, lineNum, offset-startLine+1, tokLen,
		errMsg, fileName, lineNum != 0, int(stmtNum), stmtLabel, stmtType, SeverityError)
}

func (p *Parser) MathTokenError(tokenIdx int, tokenList []TokenId, stmtNum StmtId, errMsg string) {
	mathSec := &p.db.StmtMeta[stmtNum].MathSection
	sec := mathSec.View(p.db.SourceBuf)
	pos := WhiteSpaceLen(sec)
	for i := 0; i < tokenIdx; i++ {
		pos += len(p.db.MathTokens[tokenList[i]].TokenName)
		if pos < len(sec) {
			pos += WhiteSpaceLen(sec[pos:])
		}
	}
	tokLen := len(p.db.MathTokens[tokenList[tokenIdx]].TokenName)
	if mathSec.Changed {
		p.SourceError(pos, tokLen, stmtNum, errMsg, true, sec)
	} else {
		p.SourceError(mathSec.Offset+pos, tokLen, stmtNum, errMsg, false, "")
	}
}

func (p *Parser) GetNextInclusion(fileBuf string, startOffset int) InclusionInfo {
	var info InclusionInfo
	lookForEnd := false
	pos := startOffset
	n := len(fileBuf)

	for {
		idx := -1
		if pos < n {
			idx = strings.IndexByte(fileBuf[pos:], '$')
		}
		if idx < 0 {
			if lookForEnd {
				info.CmdType = 'E'
				info.EndPos1 = 0
				info.EndPos2 = 0
			} else {
				info.CmdType = 'N'
				info.CmdPos1, info.CmdPos2, info.EndPos1, info.EndPos2 = 0, 0, 0, 0
				info.FileName = ""
			}
			return info
		}
		pos += idx
		if pos > 0 && !isAsciiSpace(fileBuf[pos-1]) {
			pos++
			continue
		}
		j := RawTokenLen(fileBuf[pos:])
		if j == 0 {
			pos++
			continue
		}

		if j >= 2 && fileBuf[pos+1] == '[' {
			if !lookForEnd {
				info.CmdPos1 = pos + 1
				pos += j
				pos += WhiteSpaceLen(fileBuf[pos:])
				j = RawTokenLen(fileBuf[pos:])
				info.FileName = fileBuf[pos : pos+j]
				pos += j
				pos += WhiteSpaceLen(fileBuf[pos:])
				j = RawTokenLen(fileBuf[pos:])
				if j == 2 && fileBuf[pos:pos+2] == "$]" {
					info.CmdPos2 = pos + j + 1
					info.EndPos1 = 0
					info.EndPos2 = 0
					info.CmdType = 'I'
					return info
				}
				p.io.Print("?Missing \"$]\" after \"$[ %s\"\n", info.FileName)
				pos += j
				continue
			}
			pos += j
			continue
		} else if j >= 2 && fileBuf[pos+1] == '(' {
			if !lookForEnd {
				info.CmdPos1 = pos + 1
			} else {
				info.EndPos1 = pos + 1
			}
			pos += j
			pos += RawWhiteSpaceLen(fileBuf[pos:])
			j = RawTokenLen(fileBuf[pos:])
			kind := byte('?')
			kw := fileBuf[pos : pos+j]
			if kw == "Begin" && !lookForEnd {
				kind = 'B'
			} else if kw == "Skip" && !lookForEnd {
				kind = 'S'
			} else if kw == "End" && lookForEnd {
				kind = 'E'
			}
			if kind != '?' {
				pos += j
				pos += RawWhiteSpaceLen(fileBuf[pos:])
				j = RawTokenLen(fileBuf[pos:])
				if j == 2 && fileBuf[pos:pos+2] == "$[" {
					pos += j
					pos += RawWhiteSpaceLen(fileBuf[pos:])
					j = RawTokenLen(fileBuf[pos:])
					fn := fileBuf[pos : pos+j]
					fnOK := true
					if !lookForEnd {
						info.FileName = fn
					} else if fn != info.FileName {
						fnOK = false
					}
					if fnOK {
						pos += j
						pos += RawWhiteSpaceLen(fileBuf[pos:])
						j = RawTokenLen(fileBuf[pos:])
						if j == 2 && fileBuf[pos:pos+2] == "$]" {
							pos += j
							pos += RawWhiteSpaceLen(fileBuf[pos:])
							j = RawTokenLen(fileBuf[pos:])
							if j == 2 && fileBuf[pos:pos+2] == "$)" {
								pos += j
								if !lookForEnd {
									info.CmdPos2 = pos + 1
									if kind == 'B' {
										info.CmdPos2++
									}
									if kind == 'S' {
										info.CmdType = 'S'
										info.EndPos1 = 0
										info.EndPos2 = 0
										return info
									}
									lookForEnd = true
									continue
								}
								info.CmdType = 'B'
								info.EndPos2 = pos + 1
								return info
							}
						}
					}
				}
			}
			closeIdx := strings.Index(fileBuf[pos:], "$)")
			if closeIdx < 0 {
				p.io.PrintRaw("?End of comment not found\n")
				pos = n
			} else {
				pos += closeIdx + 2
			}
			continue
		}
		pos += j
	}
}

func (p *Parser) readInclude(fileBuf string, fileBufOffset int, sourceFileName, rootDir string,
	parentLineNum int, errorFlag *bool) string {
	newBuf := fileBuf
	startOffset := 0

	for {
		inc := p.GetNextInclusion(newBuf, startOffset)
		if inc.CmdType == 'N' {
			break
		}
		if inc.CmdType == 'E' {
			p.io.PrintRaw("?Error: \"$( Begin $[...\" without matching \"$( End $[...\"\n")
			startOffset = inc.CmdPos2
			*errorFlag = true
			continue
		}

		enterIdx := len(p.db.IncludeCalls)
		p.db.IncludeCalls = append(p.db.IncludeCalls, IncludeCall{}, IncludeCall{})
		p.db.IncludeCalls[enterIdx].PushOrPop = false
		p.db.IncludeCalls[enterIdx].IncludedFn = inc.FileName
		p.db.IncludeCalls[enterIdx+1].PushOrPop = true
		p.db.IncludeCalls[enterIdx+1].IncludedFn = sourceFileName

		alreadyIdx := -1
		for i := 0; i < enterIdx; i++ {
			if !p.db.IncludeCalls[i].PushOrPop && p.db.IncludeCalls[i].IncludedFn == inc.FileName {
				alreadyIdx = i
				break
			}
		}

		var inclPrefix, inclSuffix, inclSource string
		newInclSize := 0
		p1 := inc.CmdPos1 - 1

		if alreadyIdx == -1 {
			if inc.CmdType == 'B' {
				p2 := inc.CmdPos2 - 1
				e1 := inc.EndPos1 - 1
				e2 := inc.EndPos2 - 1
				inclPrefix = newBuf[p1:p2]
				inclSuffix = newBuf[e1:e2]
				tmpSource := newBuf[p2:e1]

				befLine := parentLineNum + CountLines(newBuf[startOffset:p2])
				p.db.IncludeCalls[enterIdx].CurrentLine = int64(befLine - 1)
				aftLine := befLine + CountLines(newBuf[p2:e2]) + 1
				p.db.IncludeCalls[enterIdx+1].CurrentLine = int64(aftLine - 1)
				parentLineNum = aftLine

				inclSource = p.readInclude(tmpSource, fileBufOffset+p1+len(inclPrefix),
					sourceFileName, rootDir, befLine, errorFlag)
				newInclSize = len(inclPrefix) + len(inclSource) + len(inclSuffix)
				startOffset = p1 + newInclSize
			} else { // 'I' or 'S'
				fullIncludeFn := rootDir + inc.FileName
				tmpSource, ok := p.io.ReadFileToString(fullIncludeFn, inc.CmdType == 'S')
				if !ok {
					p.io.Print("?Error: file \"%s\" (included in \"%s\") could not be read\n",
						fullIncludeFn, sourceFileName)
					*errorFlag = true
				} else if inc.CmdType == 'I' {
					p.io.Print("Reading included file \"%s\"... %d bytes\n", fullIncludeFn, len(tmpSource))
				}

				inclPrefix = "$( Begin $[ " + inc.FileName + " $] $)\n"
				inclSuffix = "$( End $[ " + inc.FileName + " $] $)"

				p2 := inc.CmdPos2 - 1
				befLine := parentLineNum + CountLines(newBuf[startOffset:p1])
				p.db.IncludeCalls[enterIdx].CurrentLine = 0
				aftLine := befLine + CountLines(newBuf[p1:p2])
				p.db.IncludeCalls[enterIdx+1].CurrentLine = int64(aftLine)
				parentLineNum = aftLine

				inclSource = p.readInclude(tmpSource, fileBufOffset+p1+len(inclPrefix),
					inc.FileName, rootDir, 1, errorFlag)
				replacement := inclPrefix + inclSource + inclSuffix
				newInclSize = len(replacement)
				newBuf = newBuf[:p1] + replacement + newBuf[p2:]
				startOffset = p1 + newInclSize
			}
		} else {
			if inc.CmdType == 'B' {
				p2 := inc.CmdPos2 - 1
				e1 := inc.EndPos1 - 1
				e2 := inc.EndPos2 - 1
				oldSrc := p.db.IncludeCalls[alreadyIdx].CurrentIncludeSource
				curSrc := newBuf[p2:e1]
				if curSrc != oldSrc {
					p.io.Print("?Warning: \"$( Begin $[...\" source, with %d characters, mismatches\n", len(curSrc))
					p.io.Print("  earlier inclusion, with %d characters.\n", len(oldSrc))
				}
				inclPrefix = "$( Skip $[ " + inc.FileName + " $] $)"
				befLine := parentLineNum + CountLines(newBuf[startOffset:p2])
				p.db.IncludeCalls[enterIdx].CurrentLine = int64(befLine)
				aftLine := befLine + CountLines(newBuf[p2:e2])
				p.db.IncludeCalls[enterIdx+1].CurrentLine = int64(aftLine)
				parentLineNum = aftLine
				newInclSize = len(inclPrefix)
				newBuf = newBuf[:p1] + inclPrefix + newBuf[e2:]
				startOffset = p1 + newInclSize
			} else if inc.CmdType == 'I' {
				p2 := inc.CmdPos2 - 1
				inclPrefix = "$( Skip $[ " + inc.FileName + " $] $)"
				befLine := parentLineNum + CountLines(newBuf[startOffset:p1])
				p.db.IncludeCalls[enterIdx].CurrentLine = int64(befLine)
				aftLine := befLine + CountLines(newBuf[p1:p2])
				p.db.IncludeCalls[enterIdx+1].CurrentLine = int64(aftLine)
				parentLineNum = aftLine
				newInclSize = len(inclPrefix)
				newBuf = newBuf[:p1] + inclPrefix + newBuf[p2:]
				startOffset = p1 + newInclSize
			} else { // 'S'
				p2 := inc.CmdPos2 - 1
				befLine := parentLineNum + CountLines(newBuf[startOffset:p1])
				p.db.IncludeCalls[enterIdx].CurrentLine = int64(befLine)
				aftLine := befLine + CountLines(newBuf[p1:p2])
				p.db.IncludeCalls[enterIdx+1].CurrentLine = int64(aftLine - 1)
				parentLineNum = aftLine
				newInclSize = p2 - p1
				startOffset = p2
			}
		}

		curOff := int64(fileBufOffset + p1 + len(inclPrefix))
		if curOff > 0 && inc.CmdType != 'S' {
			curOff--
		}
		p.db.IncludeCalls[enterIdx].CurrentOffset = curOff
		if alreadyIdx >= 0 || inc.CmdType == 'B' {
			p.db.IncludeCalls[enterIdx].SourceFn = sourceFileName
		} else {
			p.db.IncludeCalls[enterIdx].SourceFn = inc.FileName
		}
		p.db.IncludeCalls[enterIdx].CurrentIncludeLength = int64(len(inclSource))

		p.db.IncludeCalls[enterIdx+1].SourceFn = sourceFileName
		p.db.IncludeCalls[enterIdx+1].CurrentOffset = int64(fileBufOffset + p1 + newInclSize)
		p.db.IncludeCalls[enterIdx+1].CurrentIncludeLength = 0
	}

	return newBuf
}

func (p *Parser) ReadSourceAndIncludes(inputFn, rootDir string) (string, bool) {
	fullInputFn := rootDir + inputFn
	fileBuf, ok := p.io.ReadFileToString(fullInputFn, true)
	errorFlag := false
	if !ok {
		p.io.Print("?Error: file \"%s\" could not be read\n", fullInputFn)
		errorFlag = true
	} else {
		p.io.Print("Reading source file \"%s\"... %d bytes\n", fullInputFn, len(fileBuf))
	}

	p.db.IncludeCalls = []IncludeCall{
		{
			PushOrPop:            false,
			SourceFn:             inputFn,
			IncludedFn:           inputFn,
			CurrentOffset:        0,
			CurrentLine:          1,
			CurrentIncludeLength: int64(len(fileBuf)),
		},
		{
			PushOrPop:   true,
			CurrentLine: -1,
		},
	}

	expanded := p.readInclude(fileBuf, 0, inputFn, rootDir, 1, &errorFlag)
	p.db.IncludeCalls[1].CurrentOffset = int64(len(expanded))
	if errorFlag {
		p.db.IncludeCalls = nil
		return "", false
	}
	return expanded, true
}

func (p *Parser) ReadRawSource() bool {
	buf := p.db.SourceBuf
	n := len(buf)
	p.potentialStatements = 0
	insideComment := false
	insideInclude := false

	i := 0
	for i < n {
		c := buf[i]
		if c != '$' {
			if !isGraphTable[c] && !isAsciiSpace(c) {
				p.RawSourceError(i, 1, "Illegal character (ASCII code "+FormatInt(int64(c))+" decimal).")
			}
			i++
			continue
		}
		if i > 0 && isGraphTable[buf[i-1]] {
			if !insideComment || (i+1 < n && buf[i+1] == ')') {
				p.RawSourceError(i, 2, "A keyword must be preceded by white space.")
			}
		}
		i++
		if i < n {
			kw := buf[i]
			if i+1 < n && isGraphTable[buf[i+1]] {
				if !insideComment || kw == ')' {
					p.RawSourceError(i+1, 1, "A keyword must be followed by white space.")
				}
			}
			if kw == '(' {
				if insideComment {
					p.RawSourceError(i-1, 2, "Nested comments are not allowed.")
				}
				insideComment = true
				continue
			}
			if kw == ')' {
				if !insideComment {
					p.RawSourceError(i-1, 2, "A comment terminator was found outside of a comment.")
				}
				insideComment = false
				continue
			}
			if insideComment {
				continue
			}
			if kw == '[' {
				if insideInclude {
					p.RawSourceError(i-1, 2, "Nested include statements are not allowed.")
				} else {
					p.RawSourceError(i-1, 2, "\"$[\" is unterminated or has ill-formed \"$]\".")
				}
			} else if kw == ']' {
				if !insideInclude {
					p.RawSourceError(i-1, 2, "A \"$[\" is required before \"$]\".")
				} else {
					p.io.Bug(1759)
				}
			} else if kw == '{' || kw == '}' || kw == '.' {
				p.potentialStatements++
			}
		}
	}

	if insideComment {
		off := 0
		if n > 0 {
			off = n - 1
		}
		p.RawSourceError(off, 2, "The last comment in the file is incomplete.  \"$)\" was expected.")
	} else if insideInclude {
		off := 0
		if n > 0 {
			off = n - 1
		}
		p.RawSourceError(off, 2, "The last include statement in the file is incomplete.  \"$]\" was expected.")
	}

	p.io.Print("%d bytes were read into the source buffer.\n", n)
	return true
}

func (p *Parser) ParseKeywords() {
	capStmts := p.potentialStatements + 4
	p.db.Statements = make([]Statement, 1, capStmts)
	p.db.StmtMeta = make([]StatementMeta, 1, capStmts)
	p.db.StmtMeta[0].LabelName = "(N/A)"
	p.db.NumStatements = 0

	buf := p.db.SourceBuf
	n := len(buf)
	mode := 0 // 0=label, 1=math, 2=proof
	insideComment := false
	stmtType := byte(0)
	startSection := 0
	dollarACount := 0
	dollarPCount := 0

	i := 0
	for i < n {
		idx := strings.IndexByte(buf[i:], '$')
		if idx < 0 {
			break
		}
		i += idx + 1
		if i >= n {
			break
		}
		kw := buf[i]
		if kw == '(' {
			insideComment = true
			continue
		}
		if kw == ')' {
			insideComment = false
			continue
		}
		if insideComment {
			continue
		}

		switch kw {
		case 'c', 'v', 'e', 'f', 'd', 'a', 'p', '{', '}':
			if mode != 0 {
				msg := "Expected \"$=\" here."
				if mode == 2 || stmtType != StmtP {
					msg = "Expected \"$.\" here."
				}
				p.SourceError(i-1, 2, p.db.NumStatements, msg, false, "")
				continue
			}
			stmtType = kw
			if stmtType == StmtA {
				dollarACount++
			}
			if stmtType == StmtP {
				dollarPCount++
			}
			p.db.NumStatements++
			p.db.Statements = append(p.db.Statements, Statement{Type: stmtType})
			p.db.StmtMeta = append(p.db.StmtMeta, StatementMeta{
				LabelSection:    SectionSlice{Offset: startSection, Length: (i - 1) - startSection},
				StatementOffset: i - 1,
			})
			startSection = i + 1
			if stmtType != StmtLb && stmtType != StmtRb {
				mode = 1
			}
		default:
			if mode == 0 {
				p.SourceError(i-1, 2, p.db.NumStatements,
					"Expected \"$c\", \"$v\", \"$e\", \"$f\", \"$d\", \"$a\", \"$p\", \"${\", or \"$}\" here.", false, "")
				continue
			}
			if mode == 1 {
				if stmtType == StmtP && kw != '=' {
					p.SourceError(i-1, 2, p.db.NumStatements, "Expected \"$=\" here.", false, "")
					if kw == '.' {
						mode = 2
					} else {
						continue
					}
				}
				if stmtType != StmtP && kw != '.' {
					p.SourceError(i-1, 2, p.db.NumStatements, "Expected \"$.\" here.", false, "")
					continue
				}
				meta := &p.db.StmtMeta[p.db.NumStatements]
				meta.MathSection.Offset = startSection
				if i-1 >= startSection {
					meta.MathSection.Length = (i - 1) - startSection
				}
				startSection = i + 1
				if stmtType == StmtP && mode != 2 {
					mode = 2
				} else {
					mode = 0
				}
				continue
			}
			if mode == 2 {
				if kw != '.' {
					p.SourceError(i-1, 2, p.db.NumStatements, "Expected \"$.\" here.", false, "")
					continue
				}
				meta := &p.db.StmtMeta[p.db.NumStatements]
				meta.ProofSection.Offset = startSection
				if i-1 >= startSection {
					meta.ProofSection.Length = (i - 1) - startSection
				}
				startSection = i + 1
				mode = 0
				continue
			}
		}
	}

	if mode != 0 {
		off := 0
		if n > 0 {
			off = n - 1
		}
		p.SourceError(off, 2, p.db.NumStatements, "Expected \"$.\" here (last line of file).", false, "")
		if p.db.NumStatements > 0 {
			startSection = p.db.StmtMeta[p.db.NumStatements].LabelSection.Offset
			p.db.Statements = p.db.Statements[:len(p.db.Statements)-1]
			p.db.StmtMeta = p.db.StmtMeta[:len(p.db.StmtMeta)-1]
			p.db.NumStatements--
		}
	}

	p.io.Print("The source has %d statements; %d are $a and %d are $p.\n",
		p.db.NumStatements, dollarACount, dollarPCount)

	// Dummy EOF statement at [NumStatements + 1].
	eofLen := 0
	if n >= startSection {
		eofLen = n - startSection
	}
	eofOff := 0
	if n > 0 {
		eofOff = n - 1
	}
	p.db.Statements = append(p.db.Statements, Statement{Type: StmtIllegal})
	p.db.StmtMeta = append(p.db.StmtMeta, StatementMeta{
		LabelSection:    SectionSlice{Offset: startSection, Length: eofLen},
		StatementOffset: eofOff,
	})

	pink := int32(0)
	lastAP := StmtId(0)
	for i := StmtId(1); i <= p.db.NumStatements; i++ {
		t := p.db.Statements[i].Type
		if t == StmtA || t == StmtP {
			p.db.StmtMeta[i].HeaderStartStmt = lastAP + 1
			lastAP = i
			pink++
			p.db.StmtMeta[i].PinkNumber = pink
		}
	}
	if p.db.NumStatements >= 1 {
		p.db.StmtMeta[p.db.NumStatements].PinkNumber = pink
	}
}

func (p *Parser) ParseLabels() {
	estAll := int(p.db.NumStatements)/2 + 16
	p.db.AllLabelMap = make(map[string]StmtId, estAll)
	p.db.DupAssertionLabelMap = make(map[string]StmtId)
	p.db.HasDuplicateLabels = false

	buf := p.db.SourceBuf
	for stmt := StmtId(1); stmt <= p.db.NumStatements; stmt++ {
		stmtType := p.db.Statements[stmt].Type
		meta := &p.db.StmtMeta[stmt]
		sec := meta.LabelSection.View(buf)
		pos := WhiteSpaceLen(sec)
		tlen := TokenLen(sec[pos:])

		if tlen > 0 {
			for k := 0; k < tlen; k++ {
				if illegalLabelTable[sec[pos+k]] {
					p.SourceError(meta.LabelSection.Offset+pos+k, 1, stmt,
						"Only letters, digits, \"_\", \"-\", and \".\" are allowed in labels.", false, "")
					break
				}
			}
			if stmtType == StmtD || stmtType == StmtRb || stmtType == StmtLb ||
				stmtType == StmtV || stmtType == StmtC {
				p.SourceError(meta.LabelSection.Offset+pos, tlen, stmt,
					"A label isn't allowed for this statement type.", false, "")
			}
			label := sec[pos : pos+tlen]
			meta.LabelName = label
			if prev, exists := p.db.AllLabelMap[label]; exists {
				p.db.HasDuplicateLabels = true
				p.SourceError(meta.LabelSection.Offset+pos, tlen, stmt,
					"This label is declared more than once.  All labels must be unique.", false, "")
				if stmtType == StmtA || stmtType == StmtP {
					pt := p.db.Statements[prev].Type
					if pt != StmtA && pt != StmtP {
						if _, dexists := p.db.DupAssertionLabelMap[label]; !dexists {
							p.db.DupAssertionLabelMap[label] = stmt
						}
					}
				}
			} else {
				p.db.AllLabelMap[label] = stmt
			}

			pos += tlen
			pos += WhiteSpaceLen(sec[pos:])
			extra := TokenLen(sec[pos:])
			if extra > 0 {
				p.SourceError(meta.LabelSection.Offset+pos, extra, stmt,
					"A statement may have only one label.", false, "")
			}
		} else if stmtType == StmtE || stmtType == StmtF || stmtType == StmtA || stmtType == StmtP {
			p.SourceError(meta.LabelSection.Offset+pos, 2, stmt,
				"A label is required for this statement type.", false, "")
		}
	}

	lastMeta := &p.db.StmtMeta[p.db.NumStatements+1]
	tail := lastMeta.LabelSection.View(buf)
	ws := WhiteSpaceLen(tail)
	extra := TokenLen(tail[ws:])
	if extra > 0 {
		p.SourceError(lastMeta.LabelSection.Offset+ws, extra, 0,
			"There should be no tokens after the last statement.", false, "")
	}
}

func (p *Parser) ParseMathDecl() {
	potentialSymbols := 0
	for stmt := StmtId(1); stmt <= p.db.NumStatements; stmt++ {
		t := p.db.Statements[stmt].Type
		if t == StmtC || t == StmtV {
			potentialSymbols += p.db.StmtMeta[stmt].MathSection.Length
		}
	}
	p.db.MathTokens = make([]MathToken, 0, potentialSymbols/2+128)
	p.db.MathTokenFirst = make(map[string]TokenId, potentialSymbols/2+64)
	p.db.MathTokenMulti = make(map[TokenId][]TokenId)
	p.db.NumMathTokens = 0
	p.db.MaxSymbolLen = 0

	var tmpMath []TokenId
	buf := p.db.SourceBuf

	for stmt := StmtId(1); stmt <= p.db.NumStatements; stmt++ {
		t := p.db.Statements[stmt].Type
		if t != StmtC && t != StmtV {
			continue
		}
		meta := &p.db.StmtMeta[stmt]
		sec := meta.MathSection.View(buf)
		pos := 0
		tmpMath = tmpMath[:0]

		for {
			pos += WhiteSpaceLen(sec[pos:])
			tlen := TokenLen(sec[pos:])
			if tlen == 0 {
				break
			}
			tid := p.db.NumMathTokens
			p.db.NumMathTokens++
			tokName := sec[pos : pos+tlen]
			tokType := TokVar
			if t == StmtC {
				tokType = TokCon
			}
			tok := MathToken{
				TokenName:    tokName,
				TokenType:    tokType,
				Statement:    stmt,
				EndStatement: p.db.NumStatements,
			}
			if tlen > p.db.MaxSymbolLen {
				p.db.MaxSymbolLen = tlen
			}
			if firstID, exists := p.db.MathTokenFirst[tokName]; !exists {
				p.db.MathTokenFirst[tokName] = tid
			} else {
				vec := p.db.MathTokenMulti[firstID]
				if len(vec) == 0 {
					vec = append(vec, firstID)
				}
				vec = append(vec, tid)
				p.db.MathTokenMulti[firstID] = vec
			}
			p.db.MathTokens = append(p.db.MathTokens, tok)
			tmpMath = append(tmpMath, tid)
			pos += tlen
		}

		p.db.SetMathString(stmt, tmpMath)
		if len(tmpMath) == 0 {
			p.SourceError(meta.MathSection.Offset+pos, 2, stmt,
				"At least one math symbol should be declared.", false, "")
		}
	}

	// Reserve "$|$" boundary token at index NumMathTokens.
	p.db.MathTokens = append(p.db.MathTokens, MathToken{
		TokenName:    "$|$",
		TokenType:    TokCon,
		EndStatement: p.db.NumStatements,
	})

	p.db.SymbolLenExists = make([]byte, p.db.MaxSymbolLen+1)
	p.db.TokenIsVar = make([]byte, int(p.db.NumMathTokens)+1)
	for i := TokenId(0); i < p.db.NumMathTokens; i++ {
		mt := &p.db.MathTokens[i]
		p.db.SymbolLenExists[len(mt.TokenName)] = 1
		if mt.TokenType == TokVar {
			p.db.TokenIsVar[i] = 1
		}
	}

	// Check for labels colliding with math tokens.
	for i := TokenId(0); i < p.db.NumMathTokens; i++ {
		tok := &p.db.MathTokens[i]
		coll := p.db.LookupAnyLabel(tok.TokenName)
		if coll > 0 {
			cm := &p.db.StmtMeta[coll]
			lsec := cm.LabelSection.View(buf)
			ws := WhiteSpaceLen(lsec)
			tl := TokenLen(lsec[ws:])
			p.AssignStmtFileAndLineNum(coll)
			p.AssignStmtFileAndLineNum(tok.Statement)
			tm := &p.db.StmtMeta[tok.Statement]
			p.SourceError(cm.LabelSection.Offset+ws, tl, coll,
				"This label has the same name as the math token declared on line "+
					FormatInt(tm.LineNum)+" of file \""+tm.FileName+"\".", false, "")
		}
	}
}

func (p *Parser) ParseStatements(minSubstLenZero *bool) {
	p.db.DummyVarBase = p.db.NumMathTokens
	p.db.CurrentScope = 0
	beginScopeStmt := StmtId(0)
	undeclErrorCount := 0

	type activeSym struct {
		tokenNum TokenId
		scope    int32
		tmpFlag  byte
	}
	type activeHyp struct {
		stmtNum StmtId
		vars    []TokenId
		scope   int32
	}
	type activeDisj struct {
		a, b    TokenId
		stmtNum StmtId
		scope   int32
	}

	var activeConsts, activeVars []activeSym
	var activeEHyps, activeFHyps []activeHyp
	var activeDisjs []activeDisj

	varStackIdx := make([]int32, int(p.db.NumMathTokens)+128)
	for i := range varStackIdx {
		varStackIdx[i] = -1
	}

	type activeFEntry struct {
		varTok   TokenId
		prevStmt StmtId
		scope    int32
	}
	activeFForVar := make([]StmtId, int(p.db.NumMathTokens)+128)
	var activeFEntries []activeFEntry
	malformedActiveFCount := 0

	var singleCharTok [128]TokenId
	for i := range singleCharTok {
		singleCharTok[i] = -1
	}
	noMultiToks := len(p.db.MathTokenMulti) == 0
	if noMultiToks {
		for tid := TokenId(0); tid < p.db.NumMathTokens; tid++ {
			nm := p.db.MathTokens[tid].TokenName
			if len(nm) == 1 && nm[0] < 128 {
				singleCharTok[nm[0]] = tid
			}
		}
	}

	p.db.AllFStmts = nil
	p.db.AllVDecls = nil

	var wrkMath, reqVars, reqDisjA, reqDisjB, optDisjA, optDisjB []TokenId
	var reqHyps, reqFHyps, optHyps, reqDisjStmt, optDisjStmt []StmtId

	// Pre-size pools conservatively to reduce growth copies on large databases.
	if p.db.NumStatements > 1000 {
		if cap(p.db.MathPool) < int(p.db.NumStatements)*12 {
			grown := make([]TokenId, len(p.db.MathPool), int(p.db.NumStatements)*12)
			copy(grown, p.db.MathPool)
			p.db.MathPool = grown
		}
		if cap(p.db.ReqHypPool) < int(p.db.NumStatements)*4 {
			grown := make([]StmtId, len(p.db.ReqHypPool), int(p.db.NumStatements)*4)
			copy(grown, p.db.ReqHypPool)
			p.db.ReqHypPool = grown
		}
		if cap(p.db.ReqVarPool) < int(p.db.NumStatements)*2 {
			grown := make([]TokenId, len(p.db.ReqVarPool), int(p.db.NumStatements)*2)
			copy(grown, p.db.ReqVarPool)
			p.db.ReqVarPool = grown
		}
	}

	buf := p.db.SourceBuf

	for stmt := StmtId(1); stmt <= p.db.NumStatements; stmt++ {
		st := &p.db.Statements[stmt]
		meta := &p.db.StmtMeta[stmt]
		st.BeginScopeStmt = beginScopeStmt
		st.EndScopeStmt = 0
		st.Scope = p.db.CurrentScope
		stmtType := st.Type

		switch stmtType {
		case StmtLb:
			p.db.CurrentScope++
			if p.db.CurrentScope > 32000 {
				FatalExitAt("parser.go", 0, "Out of memory: #16 (more than 32000 \"${\"s)\n")
			}
			beginScopeStmt = stmt

		case StmtRb:
			for len(activeConsts) > 0 && activeConsts[len(activeConsts)-1].scope >= p.db.CurrentScope {
				tid := activeConsts[len(activeConsts)-1].tokenNum
				p.db.MathTokens[tid].Active = false
				p.db.MathTokens[tid].EndStatement = stmt
				activeConsts = activeConsts[:len(activeConsts)-1]
			}
			for len(activeVars) > 0 && activeVars[len(activeVars)-1].scope >= p.db.CurrentScope {
				tid := activeVars[len(activeVars)-1].tokenNum
				p.db.MathTokens[tid].Active = false
				p.db.MathTokens[tid].EndStatement = stmt
				if int(tid) < len(varStackIdx) {
					varStackIdx[tid] = -1
				}
				activeVars = activeVars[:len(activeVars)-1]
			}
			for len(activeEHyps) > 0 && activeEHyps[len(activeEHyps)-1].scope >= p.db.CurrentScope {
				activeEHyps = activeEHyps[:len(activeEHyps)-1]
			}
			for len(activeFHyps) > 0 && activeFHyps[len(activeFHyps)-1].scope >= p.db.CurrentScope {
				activeFHyps = activeFHyps[:len(activeFHyps)-1]
			}
			for len(activeFEntries) > 0 && activeFEntries[len(activeFEntries)-1].scope >= p.db.CurrentScope {
				fe := activeFEntries[len(activeFEntries)-1]
				activeFEntries = activeFEntries[:len(activeFEntries)-1]
				if fe.varTok < 0 {
					malformedActiveFCount--
				} else if int(fe.varTok) < len(activeFForVar) {
					activeFForVar[fe.varTok] = fe.prevStmt
				}
			}
			for len(activeDisjs) > 0 && activeDisjs[len(activeDisjs)-1].scope >= p.db.CurrentScope {
				activeDisjs = activeDisjs[:len(activeDisjs)-1]
			}
			p.db.CurrentScope--
			if p.db.CurrentScope < 0 {
				p.SourceError(meta.LabelSection.Offset+meta.LabelSection.Length, 2, stmt,
					"Too many \"$}\"s at this point.", false, "")
			}
			if beginScopeStmt > 0 {
				p.db.Statements[beginScopeStmt].EndScopeStmt = stmt
				beginScopeStmt = p.db.Statements[beginScopeStmt].BeginScopeStmt
			}

		case StmtC, StmtV:
			if stmtType == StmtC && p.db.CurrentScope > 0 {
				p.SourceError(meta.LabelSection.Offset+meta.LabelSection.Length, 2, stmt,
					"A \"$c\" constant declaration may occur in the outermost scope only.", false, "")
			}
			mspan := p.db.MathSpan(stmt)
			for i, tid := range mspan {
				tok := &p.db.MathTokens[tid]
				if firstID, ok := p.db.MathTokenFirst[tok.TokenName]; ok {
					if multi, hasMulti := p.db.MathTokenMulti[firstID]; hasMulti {
						hasCon, hasVar := false, false
						for _, other := range multi {
							ot := &p.db.MathTokens[other]
							if ot.Active && ot.Scope <= p.db.CurrentScope {
								p.MathTokenError(i, mspan, stmt, "This symbol has already been declared in this scope.")
							}
							if ot.TokenType == TokCon {
								hasCon = true
							}
							if ot.TokenType == TokVar {
								hasVar = true
							}
						}
						if (hasCon && tok.TokenType == TokVar) || (hasVar && tok.TokenType == TokCon) {
							p.MathTokenError(i, mspan, stmt, "A symbol may not be both a constant and a variable.")
						}
					}
				}
				tok.Active = true
				tok.Scope = p.db.CurrentScope
				if stmtType == StmtV {
					if int(tid) >= len(varStackIdx) {
						grown := make([]int32, int(tid)+64)
						for k := range grown {
							grown[k] = -1
						}
						copy(grown, varStackIdx)
						varStackIdx = grown
					}
					varStackIdx[tid] = int32(len(activeVars))
					tok.Tmp = int32(len(activeVars))
					activeVars = append(activeVars, activeSym{tid, p.db.CurrentScope, 0})
					p.db.AllVDecls = append(p.db.AllVDecls, VarDeclEntry{
						TokenNum:       tid,
						DeclStmt:       stmt,
						BeginScopeStmt: beginScopeStmt,
					})
				} else {
					activeConsts = append(activeConsts, activeSym{tid, p.db.CurrentScope, 0})
				}
			}

		case StmtD, StmtF, StmtE, StmtA, StmtP:
			wrkMath = wrkMath[:0]
			sec := meta.MathSection.View(buf)
			pos := 0
			for {
				pos += WhiteSpaceLen(sec[pos:])
				origLen := TokenLen(sec[pos:])
				if origLen == 0 {
					break
				}
				tokStr := sec[pos : pos+origLen]
				tid := TokenId(-1)
				found := false

				if origLen <= p.db.MaxSymbolLen && p.db.SymbolLenExists[origLen] != 0 {
					fastTid := TokenId(-1)
					if noMultiToks && origLen == 1 && tokStr[0] < 128 {
						fastTid = singleCharTok[tokStr[0]]
					}
					if fastTid >= 0 {
						found = true
						tid = fastTid
						if !p.db.MathTokens[tid].Active {
							p.SourceError(meta.MathSection.Offset+pos, origLen, stmt,
								"This math symbol is not active (i.e. was not declared in this scope).", false, "")
							if len(activeVars) == 0 {
								activeVars = append(activeVars, activeSym{tid, p.db.CurrentScope, 0})
							}
							p.db.MathTokens[tid].Tmp = 0
							if int(tid) >= len(varStackIdx) {
								grown := make([]int32, int(tid)+64)
								for k := range grown {
									grown[k] = -1
								}
								copy(grown, varStackIdx)
								varStackIdx = grown
							}
							if varStackIdx[tid] < 0 {
								varStackIdx[tid] = 0
							}
						}
					} else if !noMultiToks || origLen != 1 || tokStr[0] >= 128 {
						if firstID, ok := p.db.MathTokenFirst[tokStr]; ok {
							found = true
							var multi []TokenId
							hasMulti := false
							if !noMultiToks {
								multi, hasMulti = p.db.MathTokenMulti[firstID]
							}
							if !hasMulti {
								tid = firstID
								if !p.db.MathTokens[tid].Active {
									p.SourceError(meta.MathSection.Offset+pos, origLen, stmt,
										"This math symbol is not active (i.e. was not declared in this scope).", false, "")
									if len(activeVars) == 0 {
										activeVars = append(activeVars, activeSym{tid, p.db.CurrentScope, 0})
									}
									p.db.MathTokens[tid].Tmp = 0
									if int(tid) >= len(varStackIdx) {
										grown := make([]int32, int(tid)+64)
										for k := range grown {
											grown[k] = -1
										}
										copy(grown, varStackIdx)
										varStackIdx = grown
									}
									if varStackIdx[tid] < 0 {
										varStackIdx[tid] = 0
									}
								}
							} else {
								maxScope := int32(-1)
								for _, cand := range multi {
									ct := &p.db.MathTokens[cand]
									if ct.Active && ct.Scope > maxScope {
										tid = cand
										maxScope = ct.Scope
										if maxScope == p.db.CurrentScope {
											break
										}
									}
								}
								if maxScope == -1 {
									tid = firstID
									p.SourceError(meta.MathSection.Offset+pos, origLen, stmt,
										"This math symbol is not active (i.e. was not declared in this scope).", false, "")
									if len(activeVars) == 0 {
										activeVars = append(activeVars, activeSym{tid, p.db.CurrentScope, 0})
									}
									p.db.MathTokens[tid].Tmp = 0
								}
							}
						}
					}
				}

				if !found {
					p.SourceError(meta.MathSection.Offset+pos, origLen, stmt,
						"This math symbol was not declared (with a \"$c\" or \"$v\" statement).", false, "")
					undeclErrorCount++
					tid = p.db.NumMathTokens + TokenId(undeclErrorCount)
					p.db.DummyVarBase = tid
					if int(tid) >= len(p.db.MathTokens) {
						grown := make([]MathToken, int(tid)+2)
						copy(grown, p.db.MathTokens)
						p.db.MathTokens = grown
					}
					p.db.MathTokens[tid] = MathToken{
						TokenName:    tokStr,
						TokenType:    TokVar,
						Active:       false,
						Scope:        0,
						Tmp:          0,
						Statement:    0,
						EndStatement: p.db.NumStatements,
					}
					if len(activeVars) == 0 {
						activeVars = append(activeVars, activeSym{tid, p.db.CurrentScope, 0})
					}
					if int(tid) >= len(varStackIdx) {
						grown := make([]int32, int(tid)+64)
						copy(grown, varStackIdx)
						varStackIdx = grown
					}
				}

				if p.db.MathTokens[tid].TokenType == TokVar && !p.db.MathTokens[tid].Active {
					st.HasVarWithoutHyp = true
				}

				if stmtType == StmtD {
					if p.db.MathTokens[tid].TokenType == TokCon {
						p.SourceError(meta.MathSection.Offset+pos, origLen, stmt,
							"Constant symbols are not allowed in a \"$d\" statement.", false, "")
					}
				} else {
					if len(wrkMath) == 0 {
						if p.db.MathTokens[tid].TokenType != TokCon {
							p.SourceError(meta.MathSection.Offset+pos, origLen, stmt,
								"The first symbol must be a constant in a \"$"+string(stmtType)+"\" statement.", false, "")
						}
					} else if stmtType == StmtF {
						if len(wrkMath) == 1 && p.db.MathTokens[tid].TokenType == TokCon {
							p.SourceError(meta.MathSection.Offset+pos, origLen, stmt,
								"The second symbol must be a variable in a \"$f\" statement.", false, "")
						} else if len(wrkMath) == 2 {
							p.SourceError(meta.MathSection.Offset+pos, origLen, stmt,
								"There cannot be more than two symbols in a \"$f\" statement.", false, "")
						}
					}
				}

				wrkMath = append(wrkMath, tid)
				pos += origLen
			}

			if stmtType == StmtD {
				if len(wrkMath) < 2 {
					p.SourceError(meta.MathSection.Offset+pos, 2, stmt,
						"A \"$d\" statement requires at least two variable symbols.", false, "")
				}
			} else {
				if len(wrkMath) == 0 {
					p.SourceError(meta.MathSection.Offset+pos, 2, stmt,
						"This statement type requires at least one math symbol.", false, "")
					wrkMath = append(wrkMath, p.db.NumMathTokens)
				} else if stmtType == StmtF && len(wrkMath) < 2 {
					p.SourceError(meta.MathSection.Offset+pos, 2, stmt,
						"A \"$f\" statement requires two math symbols.", false, "")
				}
			}
			p.db.SetMathString(stmt, wrkMath)

		default:
			p.io.Bug(1707)
		}

		// Build hypothesis, variable, and disjoint stacks.
		if stmtType == StmtD {
			mspan := p.db.MathSpan(stmt)
			for i := 0; i+1 < len(mspan); i++ {
				pv := mspan[i]
				for j := i + 1; j < len(mspan); j++ {
					m := pv
					n := mspan[j]
					if m == n {
						p.MathTokenError(j, mspan, stmt, "All variables in a \"$d\" statement must be unique.")
						break
					}
					if m > n {
						m, n = n, m
					}
					dup := false
					for _, d := range activeDisjs {
						if d.a == m && d.b == n {
							dup = true
							break
						}
					}
					if !dup {
						activeDisjs = append(activeDisjs, activeDisj{m, n, stmt, p.db.CurrentScope})
					}
				}
			}
		} else if stmtType == StmtF || stmtType == StmtE {
			mspan := p.db.MathSpan(stmt)
			h := activeHyp{stmtNum: stmt, scope: p.db.CurrentScope}
			for _, tid := range mspan {
				if p.db.MathTokens[tid].TokenType == TokVar {
					sidx := p.db.MathTokens[tid].Tmp
					if activeVars[sidx].tmpFlag == 0 {
						h.vars = append(h.vars, tid)
						activeVars[sidx].tmpFlag = 1
					}
				}
			}
			for _, tid := range h.vars {
				activeVars[p.db.MathTokens[tid].Tmp].tmpFlag = 0
			}
			if stmtType == StmtE {
				activeEHyps = append(activeEHyps, h)
			} else {
				p.db.AllFStmts = append(p.db.AllFStmts, stmt)
				isSimpleF := len(mspan) == 2 &&
					p.db.MathTokens[mspan[0]].TokenType == TokCon &&
					p.db.MathTokens[mspan[1]].TokenType == TokVar
				if isSimpleF {
					v := mspan[1]
					if int(v) >= len(activeFForVar) {
						grown := make([]StmtId, int(v)+64)
						copy(grown, activeFForVar)
						activeFForVar = grown
					}
					if activeFForVar[v] == 0 {
						activeFEntries = append(activeFEntries, activeFEntry{v, 0, p.db.CurrentScope})
						activeFForVar[v] = stmt
					} else {
						malformedActiveFCount++
						activeFEntries = append(activeFEntries, activeFEntry{-1, 0, p.db.CurrentScope})
					}
				} else {
					malformedActiveFCount++
					activeFEntries = append(activeFEntries, activeFEntry{-1, 0, p.db.CurrentScope})
				}
				activeFHyps = append(activeFHyps, h)
			}
		} else if stmtType == StmtA || stmtType == StmtP {
			reqVars = reqVars[:0]
			reqHyps = reqHyps[:0]
			optHyps = optHyps[:0]

			mspan := p.db.MathSpan(stmt)
			for _, tid := range mspan {
				if p.db.MathTokens[tid].TokenType == TokVar {
					sidx := p.db.MathTokens[tid].Tmp
					if activeVars[sidx].tmpFlag == 0 {
						reqVars = append(reqVars, tid)
						activeVars[sidx].tmpFlag = 2
					}
				}
			}
			for _, eh := range activeEHyps {
				reqHyps = append(reqHyps, eh.stmtNum)
				for _, tid := range eh.vars {
					sidx := p.db.MathTokens[tid].Tmp
					if activeVars[sidx].tmpFlag == 0 {
						reqVars = append(reqVars, tid)
					}
					activeVars[sidx].tmpFlag = 1
				}
			}
			p.db.SetReqVarList(stmt, reqVars)

			eCount := len(reqHyps)
			fastSimpleF := malformedActiveFCount == 0 && undeclErrorCount == 0
			if fastSimpleF {
				reqFHyps = reqFHyps[:0]
				for _, v := range reqVars {
					fhStmt := StmtId(0)
					if int(v) < len(activeFForVar) {
						fhStmt = activeFForVar[v]
					}
					if fhStmt != 0 {
						reqFHyps = append(reqFHyps, fhStmt)
						activeVars[p.db.MathTokens[v].Tmp].tmpFlag = 1
					}
				}
				slices.Sort(reqFHyps)
				reqHyps = append(reqHyps, reqFHyps...)
			} else {
				for _, fh := range activeFHyps {
					if len(fh.vars) == 0 {
						reqHyps = append(reqHyps, fh.stmtNum)
						continue
					}
					firstV := fh.vars[0]
					reqFlag := activeVars[p.db.MathTokens[firstV].Tmp].tmpFlag
					if reqFlag != 0 {
						reqHyps = append(reqHyps, fh.stmtNum)
						reqFlag = 1
						activeVars[p.db.MathTokens[firstV].Tmp].tmpFlag = 1
					} else {
						optHyps = append(optHyps, fh.stmtNum)
					}
					for j := 1; j < len(fh.vars); j++ {
						v := fh.vars[j]
						sidx := p.db.MathTokens[v].Tmp
						if activeVars[sidx].tmpFlag == 2 {
							activeVars[sidx].tmpFlag = 1
						}
						if reqFlag != activeVars[sidx].tmpFlag {
							fspan := p.db.MathSpan(fh.stmtNum)
							mpos := ElementIn(1, fspan, v)
							idx := 0
							if mpos > 0 {
								idx = mpos - 1
							}
							msg := "This variable occurs in statement " + FormatInt(int64(stmt)) +
								" (label \"" + meta.LabelName + "\") or statement " + FormatInt(int64(stmt)) +
								"'s \"$e\" hypotheses, whereas variable \"" + p.db.MathTokens[firstV].TokenName +
								"\" does NOT occur.  A \"$f\" hypothesis may not contain such a mixture of variables."
							if reqFlag != 0 {
								msg = "This variable does not occur in statement " + FormatInt(int64(stmt)) +
									" (label \"" + meta.LabelName + "\") or statement " + FormatInt(int64(stmt)) +
									"'s \"$e\" hypotheses, whereas variable \"" + p.db.MathTokens[firstV].TokenName +
									"\" DOES occur.  A \"$f\" hypothesis may not contain such a mixture of variables."
							}
							p.MathTokenError(idx, fspan, fh.stmtNum, msg)
							break
						}
					}
				}
			}

			// Verify all vars in assertion appeared in some hypothesis.
			if !fastSimpleF || len(reqFHyps) != len(reqVars) {
				for j, tid := range mspan {
					if p.db.MathTokens[tid].TokenType == TokVar {
						sidx := p.db.MathTokens[tid].Tmp
						if activeVars[sidx].tmpFlag == 2 {
							p.MathTokenError(j, mspan, stmt,
								"This variable does not occur in any active \"$e\" or \"$f\" hypothesis.  "+
									"All variables in \"$a\" and \"$p\" statements must appear in at least one such hypothesis.")
							activeVars[sidx].tmpFlag = 1
							st.HasVarWithoutHyp = true
						}
					}
				}
			}

			if eCount > 0 && len(reqHyps) > eCount {
				slices.Sort(reqHyps)
			}
			p.db.SetReqHypList(stmt, reqHyps)
			st.NumReqFHyps = uint32(len(reqHyps) - eCount)

			reqDisjA, reqDisjB, reqDisjStmt = reqDisjA[:0], reqDisjB[:0], reqDisjStmt[:0]
			optDisjA, optDisjB, optDisjStmt = optDisjA[:0], optDisjB[:0], optDisjStmt[:0]
			for _, d := range activeDisjs {
				reqA := activeVars[p.db.MathTokens[d.a].Tmp].tmpFlag != 0
				reqB := activeVars[p.db.MathTokens[d.b].Tmp].tmpFlag != 0
				if reqA && reqB {
					reqDisjA = append(reqDisjA, d.a)
					reqDisjB = append(reqDisjB, d.b)
					reqDisjStmt = append(reqDisjStmt, d.stmtNum)
				} else if stmtType == StmtP {
					optDisjA = append(optDisjA, d.a)
					optDisjB = append(optDisjB, d.b)
					optDisjStmt = append(optDisjStmt, d.stmtNum)
				}
			}
			p.db.SetReqDisjVars(stmt, reqDisjA, reqDisjB, reqDisjStmt)
			if stmtType == StmtP {
				meta.OptDisjVarsA = slices.Clone(optDisjA)
				meta.OptDisjVarsB = slices.Clone(optDisjB)
				meta.OptDisjVarsStmt = slices.Clone(optDisjStmt)
			}

			// Reset tmpFlag in O(reqVars).
			for _, v := range reqVars {
				activeVars[p.db.MathTokens[v].Tmp].tmpFlag = 0
			}

			if stmtType == StmtA && !*minSubstLenZero && len(mspan) == 1 && mspan[0] != p.db.NumMathTokens {
				*minSubstLenZero = true
				p.db.HasEmptySubst = true
				p.io.PrintLongLine("SET EMPTY_SUBSTITUTION was turned ON (allowed) for this database.", "    ", " ")
			}

			allVarsHaveSimpleF := !st.HasVarWithoutHyp
			if !(fastSimpleF && len(reqFHyps) == len(reqVars)) {
				for i := 0; i <= len(reqHyps); i++ {
					m := stmt
					if i < len(reqHyps) {
						m = reqHyps[i]
					}
					ms := &p.db.Statements[m]
					mm := &p.db.StmtMeta[m]
					mhSpan := p.db.MathSpan(m)
					if ms.Type != StmtF {
						for _, tid := range mhSpan {
							if p.db.MathTokens[tid].TokenType == TokCon {
								continue
							}
							foundF := false
							for k := 0; k < i; k++ {
								nStmt := reqHyps[k]
								if p.db.Statements[nStmt].Type != StmtF {
									continue
								}
								nSpan := p.db.MathSpan(nStmt)
								if len(nSpan) == 2 && nSpan[1] == tid {
									foundF = true
									break
								}
							}
							if !foundF {
								allVarsHaveSimpleF = false
								p.SourceError(mm.MathSection.Offset, 0, m,
									"The variable \""+p.db.MathTokens[tid].TokenName+
										"\" does not appear in an active \"$f\" statement.", false, "")
							}
						}
					} else {
						if len(mhSpan) != 2 {
							allVarsHaveSimpleF = false
							continue
						}
						tid := mhSpan[1]
						for k := 0; k < i; k++ {
							nStmt := reqHyps[k]
							if p.db.Statements[nStmt].Type != StmtF {
								continue
							}
							nSpan := p.db.MathSpan(nStmt)
							if len(nSpan) == 2 && nSpan[1] == tid {
								allVarsHaveSimpleF = false
								p.AssignStmtFileAndLineNum(nStmt)
								nm := &p.db.StmtMeta[nStmt]
								p.SourceError(mm.MathSection.Offset, 0, m,
									"The variable \""+p.db.MathTokens[tid].TokenName+
										"\" already appears in the earlier active \"$f\" statement \""+
										nm.LabelName+"\" on line "+FormatInt(nm.LineNum)+
										" in file \""+nm.FileName+"\".", false, "")
								break
							}
						}
					}
				}
			}
			st.CanFastVerify = allVarsHaveSimpleF && st.NumReqFHyps == st.ReqVarLen
		}
	}

	if p.db.CurrentScope > 0 {
		lastMeta := &p.db.StmtMeta[p.db.NumStatements]
		msg := FormatInt(int64(p.db.CurrentScope)) + " \"$}\"s are missing at the end of the file."
		if p.db.CurrentScope == 1 {
			msg = "A \"$}\" is missing at the end of the file."
		}
		p.SourceError(lastMeta.LabelSection.Offset+lastMeta.LabelSection.Length, 2, 0, msg, false, "")
	}

	if undeclErrorCount > 0 {
		p.db.DummyVarBase++
		if int(p.db.DummyVarBase) >= len(p.db.MathTokens) {
			grown := make([]MathToken, int(p.db.DummyVarBase)+1)
			copy(grown, p.db.MathTokens)
			p.db.MathTokens = grown
		}
		p.db.MathTokens[p.db.DummyVarBase] = MathToken{
			TokenName:    "$|$",
			TokenType:    TokCon,
			EndStatement: p.db.NumStatements,
		}
	}
}

func (p *Parser) ReadDatabase(inputFn, rootDir string, minSubstLenZero *bool) bool {
	expanded, ok := p.ReadSourceAndIncludes(inputFn, rootDir)
	if !ok {
		return false
	}
	p.db.SourceBuf = expanded
	p.ReadRawSource()
	p.ParseKeywords()
	p.ParseLabels()
	p.ParseMathDecl()
	p.ParseStatements(minSubstLenZero)
	p.db.SourceHasBeenRead = true
	p.db.SourceChanged = false
	return true
}

func (p *Parser) ShortDumpRPNStack(changedBuf string) string {
	wp := &p.db.WrkProof
	if wp.RpnStackPtr == 0 {
		return "RPN stack is empty"
	}
	var sb strings.Builder
	for i := 0; i < wp.RpnStackPtr; i++ {
		k := wp.RpnStack[i]
		sp := wp.StepSpans[k]
		tok := sp.Literal
		if tok == "" {
			src := p.db.SourceBuf
			if sp.IsChangedSection {
				src = changedBuf
			}
			if sp.Offset <= len(src) {
				end := sp.Offset + sp.Length
				if end > len(src) {
					end = len(src)
				}
				tok = src[sp.Offset:end]
			}
		}
		if i > 0 {
			if wp.RpnStackPtr == 2 && i == 1 {
				sb.WriteString(" and  ")
			} else if wp.RpnStackPtr > 2 && i+1 == wp.RpnStackPtr {
				sb.WriteString(", and  ")
			} else {
				sb.WriteString(", ")
			}
		}
		sb.WriteByte('"')
		sb.WriteString(tok)
		sb.WriteString("\" (step ")
		sb.WriteString(FormatInt(int64(k + 1)))
		sb.WriteByte(')')
	}
	if wp.RpnStackPtr == 1 {
		return "RPN stack contains one entry, " + sb.String()
	}
	return "RPN stack contains " + FormatInt(int64(wp.RpnStackPtr)) + " entries: " + sb.String()
}

func (p *Parser) ParseProof(statemNum StmtId) byte {
	wp := &p.db.WrkProof
	if statemNum < 1 || statemNum > p.db.NumStatements || p.db.Statements[statemNum].Type != StmtP {
		p.io.Bug(1723)
		wp.ErrorSeverity = 4
		return 4
	}
	meta := &p.db.StmtMeta[statemNum]
	psec := &meta.ProofSection
	sec := psec.View(p.db.SourceBuf)
	if len(sec) == 0 && !psec.Changed && psec.Offset == 0 {
		wp.ErrorSeverity = 4
		return 4
	}

	pos := WhiteSpaceLen(sec)
	if pos < len(sec) && sec[pos] == '(' {
		wp.ErrorSeverity = p.ParseCompressedProof(statemNum)
		return wp.ErrorSeverity
	}

	wp.ClearForProof()
	returnFlag := byte(0)
	errAt := func(relPos, tlen int, msg string) {
		if psec.Changed {
			p.SourceError(relPos, tlen, statemNum, msg, true, sec)
		} else {
			p.SourceError(psec.Offset+relPos, tlen, statemNum, msg, false, "")
		}
	}

	for pos < len(sec) {
		tlen := ProofTokenLen(sec[pos:])
		if tlen == 0 {
			break
		}
		wp.TokenSpans = append(wp.TokenSpans, TokenSpan{Offset: pos, Length: tlen, IsChangedSection: psec.Changed})
		pos += tlen
		if pos < len(sec) {
			pos += WhiteSpaceLen(sec[pos:])
		}
	}
	wp.NumTokens = len(wp.TokenSpans)

	if wp.NumTokens == 0 {
		if wp.ErrorCount == 0 {
			errAt(pos, 2, "The proof is empty.  If you don't know the proof, make it a \"?\".")
		}
		wp.ErrorCount++
		if returnFlag < 1 {
			returnFlag = 1
		}
		wp.TokenSpans = append(wp.TokenSpans, TokenSpan{Offset: 0, Length: 1, IsChangedSection: psec.Changed, Literal: "?"})
		wp.NumTokens = 1
	}

	for _, h := range p.db.GetOptHypList(statemNum) {
		wp.HypAndLocMap[p.db.StmtMeta[h].LabelName] = h
	}
	for _, h := range p.db.ReqHypSpan(statemNum) {
		wp.HypAndLocMap[p.db.StmtMeta[h].LabelName] = h
	}

	tokText := func(sp TokenSpan) string {
		if sp.Literal != "" {
			return sp.Literal
		}
		return sec[sp.Offset : sp.Offset+sp.Length]
	}

	if tokText(wp.TokenSpans[0])[0] == ':' {
		if wp.ErrorCount == 0 {
			errAt(wp.TokenSpans[0].Offset, 1, "The colon at proof step 1 must be preceded by a local label.")
		}
		if returnFlag < 2 {
			returnFlag = 2
		}
		wp.TokenSpans[0].Literal = "?"
		wp.ErrorCount++
	}
	if wp.NumTokens > 0 && tokText(wp.TokenSpans[wp.NumTokens-1])[0] == ':' {
		if wp.ErrorCount == 0 {
			errAt(wp.TokenSpans[wp.NumTokens-1].Offset, 1, "The colon in the last proof step must be followed by a label.")
		}
		if returnFlag < 2 {
			returnFlag = 2
		}
		wp.ErrorCount++
		wp.NumTokens--
		wp.TokenSpans = wp.TokenSpans[:wp.NumTokens]
	}

	explicitTargets := false
	labelFlag := false
	for tok := 0; tok < wp.NumTokens; tok++ {
		tv := tokText(wp.TokenSpans[tok])
		if tok+2 < wp.NumTokens && tokText(wp.TokenSpans[tok+1])[0] == '=' {
			explicitTargets = true
			continue
		}
		if tv[0] == '=' {
			continue
		}
		if tv[0] != ':' {
			wp.StepSpans = append(wp.StepSpans, wp.TokenSpans[tok])
			wp.LocalLabelFlag = append(wp.LocalLabelFlag, labelFlag)
			labelFlag = false
			continue
		}

		labelFlag = true
		wp.StepSpans = wp.StepSpans[:len(wp.StepSpans)-1]
		wp.LocalLabelFlag = wp.LocalLabelFlag[:len(wp.LocalLabelFlag)-1]
		lspan := wp.TokenSpans[tok-1]
		lname := tokText(lspan)
		nextStep := len(wp.StepSpans)

		for j := 0; j < len(lname); j++ {
			if illegalLabelTable[lname[j]] {
				if wp.ErrorCount == 0 {
					errAt(lspan.Offset+j, 1,
						"The local label at proof step "+FormatInt(int64(nextStep+1))+
							" is incorrect.  Only letters, digits, \"_\", \"-\", and \".\" are allowed in local labels.")
				}
				if returnFlag < 2 {
					returnFlag = 2
				}
				wp.ErrorCount++
			}
		}

		existingAssertion := p.db.LookupLabel(lname)
		if existingAssertion > 0 && existingAssertion <= statemNum {
			if wp.ErrorCount == 0 {
				p.AssignStmtFileAndLineNum(existingAssertion)
				em := &p.db.StmtMeta[existingAssertion]
				errAt(lspan.Offset, lspan.Length,
					"The local label at proof step "+FormatInt(int64(nextStep+1))+
						" is the same as the label of statement "+FormatInt(int64(existingAssertion))+
						" at line "+FormatInt(em.LineNum)+" in file \""+em.FileName+
						"\".  Local labels must be different from active statement labels.")
			}
			wp.ErrorCount++
			if returnFlag < 2 {
				returnFlag = 2
			}
		}

		if prev, exists := wp.HypAndLocMap[lname]; exists {
			if prev > 0 {
				if wp.ErrorCount == 0 {
					p.AssignStmtFileAndLineNum(prev)
					em := &p.db.StmtMeta[prev]
					errAt(lspan.Offset, lspan.Length,
						"The local label at proof step "+FormatInt(int64(nextStep+1))+
							" is the same as the label of statement "+FormatInt(int64(prev))+
							" at line "+FormatInt(em.LineNum)+" in file \""+em.FileName+
							"\".  Local labels must be different from active statement labels.")
				}
			} else {
				prevStep := int(-1000 - prev)
				if wp.ErrorCount == 0 {
					errAt(lspan.Offset, lspan.Length,
						"The local label at proof step "+FormatInt(int64(nextStep+1))+
							" is the same as the one declared at step "+FormatInt(int64(prevStep+1))+".")
				}
			}
			wp.ErrorCount++
			if returnFlag < 2 {
				returnFlag = 2
			}
		} else {
			wp.HypAndLocMap[lname] = -StmtId(nextStep) - 1000
		}
	}

	wp.NumSteps = len(wp.StepSpans)

	var targetLabels []string
	targetsComplete := false
	if explicitTargets {
		targetLabels = make([]string, wp.NumSteps)
		targetsComplete = true
		step := 0
		for tok := 0; tok+2 < wp.NumTokens; tok++ {
			if tokText(wp.TokenSpans[tok+1])[0] == '=' {
				if step >= wp.NumSteps {
					if wp.ErrorCount == 0 {
						errAt(wp.TokenSpans[tok].Offset, wp.TokenSpans[tok].Length,
							"There are more target labels than proof steps.")
					}
					wp.ErrorCount++
					if returnFlag < 2 {
						returnFlag = 2
					}
					break
				}
				targetLabels[step] = tokText(wp.TokenSpans[tok])
				if wp.TokenSpans[tok+2].Offset != wp.StepSpans[step].Offset {
					if wp.ErrorCount == 0 {
						errAt(wp.TokenSpans[tok].Offset, wp.TokenSpans[tok].Length,
							"The target label for step "+FormatInt(int64(step+1))+
								" is not assigned to that step.  (Check for missing or extra \"=\".)")
					}
					wp.ErrorCount++
					if returnFlag < 2 {
						returnFlag = 2
					}
				}
				step++
			}
		}
		if step != wp.NumSteps {
			if wp.ErrorCount == 0 {
				last := wp.TokenSpans[wp.NumTokens-1]
				errAt(last.Offset, last.Length,
					"There are "+FormatInt(int64(wp.NumSteps))+" proof steps but only "+
						FormatInt(int64(step))+" target labels.")
			}
			wp.ErrorCount++
			if returnFlag < 2 {
				returnFlag = 2
			}
			targetsComplete = false
		}
	}

	if cap(wp.ProofString) < wp.NumSteps {
		wp.ProofString = make(ProofString, wp.NumSteps)
	} else {
		wp.ProofString = wp.ProofString[:wp.NumSteps]
	}
	if cap(wp.RpnStack) < wp.NumSteps+4 {
		wp.RpnStack = make([]int, wp.NumSteps+4)
	} else {
		wp.RpnStack = wp.RpnStack[:wp.NumSteps+4]
	}
	var oldStepNums []int
	if explicitTargets {
		oldStepNums = make([]int, wp.NumSteps)
		for i := 0; i < wp.NumSteps; i++ {
			oldStepNums[i] = i
		}
	}

	formatDump := func() string {
		if wp.RpnStackPtr == 0 {
			return "RPN stack is empty"
		}
		var sb strings.Builder
		for i := 0; i < wp.RpnStackPtr; i++ {
			k := wp.RpnStack[i]
			if i > 0 {
				if wp.RpnStackPtr == 2 && i == 1 {
					sb.WriteString(" and  ")
				} else if wp.RpnStackPtr > 2 && i+1 == wp.RpnStackPtr {
					sb.WriteString(", and  ")
				} else {
					sb.WriteString(", ")
				}
			}
			sb.WriteByte('"')
			sb.WriteString(tokText(wp.StepSpans[k]))
			sb.WriteString("\" (step ")
			sb.WriteString(FormatInt(int64(k + 1)))
			sb.WriteByte(')')
		}
		if wp.RpnStackPtr == 1 {
			return "RPN stack contains only one entry, " + sb.String()
		}
		return "RPN stack contains only " + FormatInt(int64(wp.RpnStackPtr)) + " entries: " + sb.String()
	}

	for step := 0; step < wp.NumSteps; step++ {
		sp := wp.StepSpans[step]
		tv := tokText(sp)
		if tv[0] == '?' {
			if returnFlag < 1 {
				returnFlag = 1
			}
			wp.ProofString[step] = ProofUnknown
			wp.RpnStack[wp.RpnStackPtr] = step
			wp.RpnStackPtr++
			continue
		}
		if j, ok := wp.HypAndLocMap[tv]; ok {
			wp.ProofString[step] = j
			wp.RpnStack[wp.RpnStackPtr] = step
			wp.RpnStackPtr++
			if j < 0 {
				ref := int(-1000 - j)
				if ref > step {
					if wp.ErrorCount == 0 {
						errAt(sp.Offset, sp.Length,
							"Proof step "+FormatInt(int64(step+1))+
								" references a local label before it is declared.")
					}
					wp.ProofString[step] = ProofUnknown
					wp.ErrorCount++
					if returnFlag < 2 {
						returnFlag = 2
					}
				}
				if wp.LocalLabelFlag[step] {
					if wp.ErrorCount == 0 {
						errAt(sp.Offset, sp.Length,
							"The local label reference at proof step "+FormatInt(int64(step+1))+
								" declares a local label.  Only \"$a\" and \"$p\" statement labels may have local label declarations.")
					}
					wp.ErrorCount++
					if returnFlag < 2 {
						returnFlag = 2
					}
				}
			} else if wp.LocalLabelFlag[step] {
				if wp.ErrorCount == 0 {
					errAt(sp.Offset, sp.Length,
						"The hypothesis reference at proof step "+FormatInt(int64(step+1))+
							" declares a local label.  Only \"$a\" and \"$p\" statement labels may have local label declarations.")
				}
				wp.ErrorCount++
				if returnFlag < 2 {
					returnFlag = 2
				}
			}
			continue
		}

		j := p.db.LookupLabel(tv)
		if j < 0 {
			if wp.ErrorCount == 0 {
				errAt(sp.Offset, sp.Length,
					"The token at proof step "+FormatInt(int64(step+1))+
						" is not an active statement label or a local label.")
			}
			wp.ErrorCount++
			wp.ProofString[step] = ProofUnknown
			wp.RpnStack[wp.RpnStackPtr] = step
			wp.RpnStackPtr++
			if returnFlag < 2 {
				returnFlag = 2
			}
			continue
		}
		wp.ProofString[step] = j
		if j >= statemNum {
			if wp.ErrorCount == 0 {
				if j == statemNum {
					errAt(sp.Offset, sp.Length,
						"The label at proof step "+FormatInt(int64(step+1))+
							" is the label of this statement.  A statement may not be used to prove itself.")
				} else {
					p.AssignStmtFileAndLineNum(j)
					fm := &p.db.StmtMeta[j]
					errAt(sp.Offset, sp.Length,
						"The label \""+fm.LabelName+"\" at proof step "+FormatInt(int64(step+1))+
							" is the label of a future statement (at line "+FormatInt(fm.LineNum)+
							" in file "+fm.FileName+").  Only local labels or previous, active statements may be referenced.")
				}
			}
			wp.ErrorCount++
			if returnFlag < 2 {
				returnFlag = 2
			}
		}

		numReqHyp := int(p.db.Statements[j].ReqHypLen)
		if wp.RpnStackPtr < numReqHyp {
			if wp.ErrorCount == 0 {
				hypStr := FormatInt(int64(numReqHyp)) + " hypotheses"
				if numReqHyp == 1 {
					hypStr = "a hypothesis"
				}
				errAt(sp.Offset, sp.Length,
					"At proof step "+FormatInt(int64(step+1))+", statement \""+
						p.db.StmtMeta[j].LabelName+"\" requires "+hypStr+" but the "+formatDump()+".")
			}
			wp.ErrorCount++
			wp.ProofString[step] = ProofUnknown
			wp.RpnStack[wp.RpnStackPtr] = step
			wp.RpnStackPtr++
			if returnFlag < 3 {
				returnFlag = 3
			}
			continue
		}

		if explicitTargets && targetsComplete {
			reqHyps := p.db.ReqHypSpan(j)
			conclLen := p.db.GetSubproofLen(wp.ProofString[:step+1], step, p.io)
			hypSubs := make([]ProofString, numReqHyp)
			hypOlds := make([][]int, numReqHyp)
			hypEndSteps := make([]int, numReqHyp)

			for i := 0; i < numReqHyp; i++ {
				hs := wp.RpnStack[wp.RpnStackPtr-numReqHyp+i]
				hypEndSteps[i] = hs
				hlen := p.db.GetSubproofLen(wp.ProofString[:hs+1], hs, p.io)
				hstart := hs + 1 - hlen
				hypSubs[i] = slices.Clone(wp.ProofString[hstart : hs+1])
				hypOlds[i] = slices.Clone(oldStepNums[hstart : hs+1])
			}

			var rearranged ProofString
			var rearrangedOld []int
			allMatched := true
			for i := 0; i < numReqHyp; i++ {
				expectedName := p.db.StmtMeta[reqHyps[i]].LabelName
				foundIdx := -1
				for k := 0; k < numReqHyp; k++ {
					if targetLabels[hypEndSteps[k]] == expectedName {
						foundIdx = k
						break
					}
				}
				if foundIdx < 0 {
					if wp.ErrorCount == 0 {
						errAt(sp.Offset, 1,
							"The target labels for the hypotheses for step "+FormatInt(int64(step+1))+
								" do not match hypothesis \""+expectedName+
								"\" of the assertion \""+p.db.StmtMeta[j].LabelName+
								"\" in step "+FormatInt(int64(step+1))+".")
					}
					wp.ErrorCount++
					if returnFlag < 2 {
						returnFlag = 2
					}
					allMatched = false
					break
				}
				rearranged = append(rearranged, hypSubs[foundIdx]...)
				rearrangedOld = append(rearrangedOld, hypOlds[foundIdx]...)
			}
			if allMatched && len(rearranged) == conclLen-1 {
				dstStart := step + 1 - conclLen
				copy(wp.ProofString[dstStart:], rearranged)
				copy(oldStepNums[dstStart:], rearrangedOld)
			}
		}

		wp.RpnStackPtr -= numReqHyp
		wp.RpnStack[wp.RpnStackPtr] = step
		wp.RpnStackPtr++
	}

	if wp.RpnStackPtr != 1 {
		if wp.ErrorCount == 0 && wp.NumSteps > 0 {
			last := wp.StepSpans[wp.NumSteps-1]
			dump := formatDump()
			dump = strings.Replace(dump, "contains only ", "contains ", 1)
			errAt(last.Offset, last.Length,
				"After proof step "+FormatInt(int64(wp.NumSteps))+" (the last step), the "+
					dump+".  It should contain exactly one entry.")
		}
		wp.ErrorCount++
		if returnFlag < 3 {
			returnFlag = 3
		}
	}

	if explicitTargets && targetsComplete {
		for step := 0; step < wp.NumSteps; step++ {
			k := wp.ProofString[step]
			if k <= -1000 {
				orig := int(-1000 - k)
				if orig < wp.NumSteps && oldStepNums[orig] != orig {
					for m := 0; m < wp.NumSteps; m++ {
						if oldStepNums[m] == orig {
							wp.ProofString[step] = -1000 - StmtId(m)
							break
						}
					}
				}
			}
		}
		moved := true
		for moved {
			moved = false
			for step := 0; step < wp.NumSteps; step++ {
				val := wp.ProofString[step]
				if val <= -1000 {
					k := int(-1000 - val)
					if k > step && k < wp.NumSteps {
						m := p.db.GetSubproofLen(wp.ProofString[:k+1], k, p.io)
						next := make(ProofString, 0, wp.NumSteps)
						next = append(next, wp.ProofString[:step]...)
						next = append(next, wp.ProofString[k+1-m:k+1]...)
						next = append(next, wp.ProofString[step+1:k+1-m]...)
						next = append(next, val)
						next = append(next, wp.ProofString[k+1:]...)
						for i := 0; i < wp.NumSteps; i++ {
							if next[i] <= -1000 {
								j := int(-1000 - next[i])
								if j > step && j <= k-m {
									j += m - 1
								} else if j > k-m && j <= k {
									j += step + m - 1 - k
								}
								next[i] = StmtId(-j - 1000)
							}
						}
						wp.ProofString = next
						moved = true
						break
					}
				}
			}
		}
	}

	if !psec.Changed {
		for i := range wp.StepSpans {
			if wp.StepSpans[i].Literal == "" {
				wp.StepSpans[i].Offset += psec.Offset
			}
		}
	}
	wp.ErrorSeverity = returnFlag
	return returnFlag
}

func (p *Parser) ParseCompressedProof(statemNum StmtId) byte {
	wp := &p.db.WrkProof
	meta := &p.db.StmtMeta[statemNum]
	psec := &meta.ProofSection
	sec := psec.View(p.db.SourceBuf)

	wp.ClearForProof()
	returnFlag := byte(0)
	errAt := func(relPos, tlen int, msg string) {
		if psec.Changed {
			p.SourceError(relPos, tlen, statemNum, msg, true, sec)
		} else {
			p.SourceError(psec.Offset+relPos, tlen, statemNum, msg, false, "")
		}
	}

	pos := WhiteSpaceLen(sec)
	if pos >= len(sec) || sec[pos] != '(' {
		p.io.Bug(1712)
		wp.ErrorSeverity = 3
		return 3
	}
	pos++

	// LabelSpans is reset by ClearForProof and reused so each proof does not
	// allocate its own TokenSpan buffer.
	for {
		if pos < len(sec) {
			pos += WhiteSpaceLen(sec[pos:])
		}
		tlen := ProofTokenLen(sec[pos:])
		if tlen == 0 {
			if wp.ErrorCount == 0 {
				errAt(pos, 2, "A \")\" which ends the label list is not present.")
			}
			wp.ErrorCount++
			if returnFlag < 3 {
				returnFlag = 3
			}
			break
		}
		if sec[pos] == ')' {
			pos++
			break
		}
		wp.LabelSpans = append(wp.LabelSpans, TokenSpan{Offset: pos, Length: tlen, IsChangedSection: psec.Changed})
		pos += tlen
	}
	labelSpans := wp.LabelSpans

	startProofPos := pos
	reqHyps := p.db.ReqHypSpan(statemNum)
	useDirectLookup := !p.db.HasDuplicateLabels
	if !useDirectLookup {
		for _, h := range p.db.GetOptHypList(statemNum) {
			wp.HypAndLocMap[p.db.StmtMeta[h].LabelName] = h
		}
		for _, h := range reqHyps {
			wp.HypAndLocMap[p.db.StmtMeta[h].LabelName] = -1000 - h
		}
	}

	needMap := len(reqHyps) + len(labelSpans) + 64
	if cap(wp.CompressedPfLabelMap) < needMap {
		wp.CompressedPfLabelMap = make([]StmtId, len(reqHyps), needMap)
	} else {
		wp.CompressedPfLabelMap = wp.CompressedPfLabelMap[:len(reqHyps)]
	}
	copy(wp.CompressedPfLabelMap, reqHyps)

	for i, sp := range labelSpans {
		tv := sec[sp.Offset : sp.Offset+sp.Length]
		var j StmtId
		if useDirectLookup {
			j = p.db.LookupAnyLabel(tv)
			if j < 0 {
				if wp.ErrorCount == 0 {
					errAt(sp.Offset, sp.Length, "This token is not the label of an assertion or optional hypothesis.")
				}
				wp.ErrorCount++
				wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, ProofUnknown)
				if returnFlag < 2 {
					returnFlag = 2
				}
				continue
			}
			jt := p.db.Statements[j].Type
			if jt == StmtF || jt == StmtE {
				if slices.Contains(reqHyps, j) {
					if wp.ErrorCount == 0 {
						errAt(sp.Offset, sp.Length, "Required hypotheses may not be explicitly declared.")
					}
					wp.ErrorCount++
					if returnFlag < 1 {
						returnFlag = 1
					}
					wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, j)
					continue
				}
				if jt == StmtF && p.db.IsStmtActiveAt(j, statemNum) {
					wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, j)
					continue
				}
				if wp.ErrorCount == 0 {
					errAt(sp.Offset, sp.Length, "This token is not the label of an assertion or optional hypothesis.")
				}
				wp.ErrorCount++
				wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, ProofUnknown)
				if returnFlag < 2 {
					returnFlag = 2
				}
				continue
			}
		} else {
			if h, ok := wp.HypAndLocMap[tv]; ok {
				if h < 0 {
					h = -1000 - h
					if wp.ErrorCount == 0 {
						errAt(sp.Offset, sp.Length, "Required hypotheses may not be explicitly declared.")
					}
					wp.ErrorCount++
					if returnFlag < 1 {
						returnFlag = 1
					}
				}
				wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, h)
				continue
			}
			j = p.db.LookupLabel(tv)
			if j < 0 {
				if wp.ErrorCount == 0 {
					errAt(sp.Offset, sp.Length, "This token is not the label of an assertion or optional hypothesis.")
				}
				wp.ErrorCount++
				wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, ProofUnknown)
				if returnFlag < 2 {
					returnFlag = 2
				}
				continue
			}
		}
		wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, j)
		if j >= statemNum {
			if wp.ErrorCount == 0 {
				if j == statemNum {
					errAt(sp.Offset, sp.Length,
						"The label at proof step "+FormatInt(int64(i+1))+
							" is the label of this statement.  A statement may not be used to prove itself.")
				} else {
					p.AssignStmtFileAndLineNum(j)
					fm := &p.db.StmtMeta[j]
					errAt(sp.Offset, sp.Length,
						"The label \""+fm.LabelName+"\" at proof step "+FormatInt(int64(i+1))+
							" is the label of a future statement (at line "+FormatInt(fm.LineNum)+
							" in file "+fm.FileName+").  Only previous statements may be referenced.")
				}
			}
			wp.ErrorCount++
			if returnFlag < 2 {
				returnFlag = 2
			}
		}
	}

	code := sec[startProofPos:]
	buggyAlgo := false
	if strings.Contains(code, "UV") && !strings.Contains(code, "UU") {
		buggyAlgo = true
		p.io.Print("?Warning: the proof of \"%s\" uses obsolete compression.\n", meta.LabelName)
		p.io.PrintRaw(" Please SAVE PROOF * / COMPRESSED to reformat your proofs.\n")
	}

	if cap(wp.ProofString) < len(code)+4 {
		wp.ProofString = make(ProofString, 0, len(code)+4)
	}
	if cap(wp.RpnStack) < len(code)+4 {
		wp.RpnStack = make([]int, 0, len(code)+4)
	}
	if cap(wp.StepSpans) < len(code)+4 {
		wp.StepSpans = make([]TokenSpan, 0, len(code)+4)
	}

	labelMapIndex := int64(0)
	labelStart := startProofPos
	pos = startProofPos
	n := len(sec)

	for pos < n {
		ch := sec[pos]
		if ch >= 'A' && ch <= 'T' {
			if labelMapIndex == 0 {
				labelStart = pos
			}
			tokLenVal := pos - labelStart + 1
			labelMapIndex = saturatingMulAdd(labelMapIndex, 20, int64(ch-'A'))
			if labelMapIndex >= int64(len(wp.CompressedPfLabelMap)) {
				if wp.ErrorCount == 0 {
					valStr := FormatInt(labelMapIndex)
					if labelMapIndex == math.MaxInt64 {
						valStr = "too large to represent"
					}
					errAt(labelStart, tokLenVal,
						"This compressed label reference is outside the range of the label list.  "+
							"The compressed label value is "+valStr+
							" but the largest label defined is "+
							FormatInt(int64(len(wp.CompressedPfLabelMap)-1))+".")
				}
				wp.ErrorCount++
				if returnFlag < 2 {
					returnFlag = 2
				}
				labelMapIndex = 0
			}

			stmt := ProofUnknown
			if len(wp.CompressedPfLabelMap) > 0 {
				stmt = wp.CompressedPfLabelMap[labelMapIndex]
			}
			curStep := len(wp.ProofString)
			off := psec.Offset + labelStart
			if psec.Changed {
				off = labelStart
			}
			wp.StepSpans = append(wp.StepSpans, TokenSpan{Offset: off, Length: tokLenVal, IsChangedSection: psec.Changed})
			wp.ProofString = append(wp.ProofString, stmt)

			isLeaf := stmt < 0
			if !isLeaf {
				t := p.db.Statements[stmt].Type
				if t != StmtA && t != StmtP {
					isLeaf = true
				}
			}
			if isLeaf {
				wp.RpnStack = append(wp.RpnStack, curStep)
			} else {
				numReq := int(p.db.Statements[stmt].ReqHypLen)
				if len(wp.RpnStack) < numReq {
					if wp.ErrorCount == 0 {
						saved := wp.RpnStackPtr
						wp.RpnStackPtr = len(wp.RpnStack)
						changedBuf := ""
						if psec.Changed {
							changedBuf = sec
						}
						dump := p.ShortDumpRPNStack(changedBuf)
						wp.RpnStackPtr = saved
						hypStr := FormatInt(int64(numReq)) + " hypotheses"
						if numReq == 1 {
							hypStr = "a hypothesis"
						}
						errAt(pos, tokLenVal,
							"At proof step "+FormatInt(int64(curStep+1))+", statement \""+
								p.db.StmtMeta[stmt].LabelName+"\" requires "+hypStr+" but the "+dump+".")
					}
					wp.ErrorCount++
					wp.ProofString[curStep] = ProofUnknown
					wp.RpnStack = append(wp.RpnStack, curStep)
					if returnFlag < 3 {
						returnFlag = 3
					}
					labelMapIndex = 0
					pos++
					continue
				}
				wp.RpnStack = wp.RpnStack[:len(wp.RpnStack)-numReq]
				wp.RpnStack = append(wp.RpnStack, curStep)
			}
			labelMapIndex = 0
		} else if ch >= 'U' && ch <= 'Y' {
			if labelMapIndex == 0 {
				labelMapIndex = int64(ch-'U') + 1
				labelStart = pos
			} else {
				labelMapIndex = saturatingMulAdd(labelMapIndex, 5, int64(ch-'U')+1)
				if buggyAlgo && labelMapIndex != math.MaxInt64 {
					labelMapIndex--
				}
			}
		} else if ch == 'Z' {
			if labelMapIndex != 0 {
				if wp.ErrorCount == 0 {
					errAt(pos, 1, "A compressed label character was expected here.")
				}
				wp.ErrorCount++
				if returnFlag < 2 {
					returnFlag = 2
				}
				labelMapIndex = 0
			}
			if len(wp.ProofString) == 0 {
				wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, ProofUnknown)
				if wp.ErrorCount == 0 {
					errAt(pos, 1, "A local label character must occur after a proof step.")
				}
				wp.ErrorCount++
				if returnFlag < 2 {
					returnFlag = 2
				}
			} else {
				last := wp.ProofString[len(wp.ProofString)-1]
				wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, -1000-StmtId(len(wp.ProofString)-1))
				isLeaf := last < 0
				if !isLeaf {
					t := p.db.Statements[last].Type
					if t != StmtA && t != StmtP {
						isLeaf = true
					}
				}
				if isLeaf {
					if wp.ErrorCount == 0 {
						errAt(pos, 1,
							"The hypothesis or local label reference at proof step "+
								FormatInt(int64(len(wp.ProofString)))+
								" declares a local label.  Only \"$a\" and \"$p\" statement labels may have local label declarations.")
					}
					wp.ErrorCount++
					if returnFlag < 2 {
						returnFlag = 2
					}
				}
			}
		} else if isAsciiSpace(ch) {
			// skip
		} else if ch == '$' {
			if pos+1 < n && sec[pos+1] == '.' {
				break
			} else if pos+1 < n && sec[pos+1] == '(' {
				pos += WhiteSpaceLen(sec[pos:])
				continue
			} else {
				if wp.ErrorCount == 0 {
					errAt(pos+1, 1, "Expected \".\" or \"(\" here.")
				}
				wp.ErrorCount++
				if returnFlag < 2 {
					returnFlag = 2
				}
			}
		} else if ch == '?' {
			if labelMapIndex != 0 {
				if wp.ErrorCount == 0 {
					errAt(pos, 1, "A compressed label character was expected here.")
				}
				wp.ErrorCount++
				if returnFlag < 2 {
					returnFlag = 2
				}
				labelMapIndex = 0
			}
			if returnFlag < 1 {
				returnFlag = 1
			}
			curStep := len(wp.ProofString)
			off := psec.Offset + pos
			if psec.Changed {
				off = pos
			}
			wp.StepSpans = append(wp.StepSpans, TokenSpan{Offset: off, Length: 1, IsChangedSection: psec.Changed})
			wp.ProofString = append(wp.ProofString, ProofUnknown)
			wp.RpnStack = append(wp.RpnStack, curStep)
		} else {
			if wp.ErrorCount == 0 {
				errAt(pos, 1, "This character is not legal in a compressed proof.")
			}
			wp.ErrorCount++
			if returnFlag < 2 {
				returnFlag = 2
			}
		}
		pos++
	}

	if labelMapIndex != 0 {
		if wp.ErrorCount == 0 {
			errAt(pos, 1, "A compressed label character was expected here.")
		}
		wp.ErrorCount++
		if returnFlag < 2 {
			returnFlag = 2
		}
	}

	if len(wp.ProofString) == 0 {
		if wp.ErrorCount == 0 {
			errAt(pos, 2, "The proof is empty.  If you don't know the proof, make it a \"?\".")
		}
		wp.ErrorCount++
		off := psec.Offset + pos
		if psec.Changed {
			off = pos
		}
		wp.StepSpans = append(wp.StepSpans, TokenSpan{Offset: off, Length: 1, IsChangedSection: psec.Changed, Literal: "?"})
		wp.ProofString = append(wp.ProofString, ProofUnknown)
		wp.RpnStack = append(wp.RpnStack, 0)
		if returnFlag < 1 {
			returnFlag = 1
		}
	}

	wp.NumSteps = len(wp.ProofString)
	wp.RpnStackPtr = len(wp.RpnStack)

	if wp.RpnStackPtr != 1 {
		if wp.ErrorCount == 0 {
			last := wp.StepSpans[len(wp.StepSpans)-1]
			changedBuf := ""
			if psec.Changed {
				changedBuf = sec
			}
			dump := p.ShortDumpRPNStack(changedBuf)
			relOff := last.Offset - psec.Offset
			if psec.Changed {
				relOff = last.Offset
			}
			errAt(relOff, last.Length,
				"After proof step "+FormatInt(int64(wp.NumSteps))+" (the last step), the "+
					dump+".  It should contain exactly one entry.")
		}
		wp.ErrorCount++
		if returnFlag < 3 {
			returnFlag = 3
		}
	}

	wp.ErrorSeverity = returnFlag
	return returnFlag
}

// ParseCompressedProofFast is a read-only zero-span fast path for parallel verification.
// Returns true iff statemNum has a clean compressed proof (no errors, '?', or obsolete UV).
func (p *Parser) ParseCompressedProofFast(statemNum StmtId, wp *WorkingProof) bool {
	if p.db.HasDuplicateLabels {
		return false
	}
	if statemNum < 1 || statemNum > p.db.NumStatements {
		return false
	}
	if p.db.Statements[statemNum].Type != StmtP {
		return false
	}

	psec := &p.db.StmtMeta[statemNum].ProofSection
	sec := psec.View(p.db.SourceBuf)
	n := len(sec)
	pos := WhiteSpaceLen(sec)
	if pos >= n || sec[pos] != '(' {
		return false
	}
	pos++

	wp.NumTokens = 0
	wp.NumSteps = 0
	wp.RpnStackPtr = 0
	wp.ErrorCount = 0
	wp.ErrorSeverity = 0
	wp.ProofString = wp.ProofString[:0]
	wp.CompressedPfLabelMap = wp.CompressedPfLabelMap[:0]

	reqHyps := p.db.ReqHypSpan(statemNum)
	if cap(wp.CompressedPfLabelMap) < len(reqHyps)+64 {
		wp.CompressedPfLabelMap = make([]StmtId, len(reqHyps), len(reqHyps)+64)
	} else {
		wp.CompressedPfLabelMap = wp.CompressedPfLabelMap[:len(reqHyps)]
	}
	copy(wp.CompressedPfLabelMap, reqHyps)

	stmts := p.db.Statements
	for {
		if pos < n {
			pos += WhiteSpaceLen(sec[pos:])
		}
		tlen := ProofTokenLen(sec[pos:])
		if tlen == 0 {
			return false
		}
		if sec[pos] == ')' {
			pos++
			break
		}
		tv := sec[pos : pos+tlen]
		pos += tlen

		j := p.db.LookupAnyLabel(tv)
		if j < 0 {
			return false
		}
		jt := stmts[j].Type
		if jt == StmtF || jt == StmtE {
			if slices.Contains(reqHyps, j) {
				return false
			}
			if jt != StmtF || !p.db.IsStmtActiveAt(j, statemNum) {
				return false
			}
		} else if j >= statemNum {
			return false
		}
		wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, j)
	}

	code := sec[pos:]
	if strings.Contains(code, "UV") && !strings.Contains(code, "UU") {
		return false
	}
	if cap(wp.ProofString) < len(code)+4 {
		wp.ProofString = make(ProofString, 0, len(code)+4)
	}

	labelMapIndex := int64(0)
	rpnDepth := 0
	for pos < n {
		ch := sec[pos]
		if ch >= 'A' && ch <= 'T' {
			labelMapIndex = saturatingMulAdd(labelMapIndex, 20, int64(ch-'A'))
			if labelMapIndex < 0 || labelMapIndex >= int64(len(wp.CompressedPfLabelMap)) {
				return false
			}
			stmt := wp.CompressedPfLabelMap[labelMapIndex]
			wp.ProofString = append(wp.ProofString, stmt)
			if stmt < 0 {
				if stmt > -1000 {
					return false
				}
				rpnDepth++
			} else {
				st := &stmts[stmt]
				if st.Type == StmtA || st.Type == StmtP {
					numReq := int(st.ReqHypLen)
					if rpnDepth < numReq {
						return false
					}
					rpnDepth = rpnDepth - numReq + 1
				} else {
					rpnDepth++
				}
			}
			labelMapIndex = 0
		} else if ch >= 'U' && ch <= 'Y' {
			if labelMapIndex == 0 {
				labelMapIndex = int64(ch-'U') + 1
			} else {
				labelMapIndex = saturatingMulAdd(labelMapIndex, 5, int64(ch-'U')+1)
				if labelMapIndex == math.MaxInt64 {
					return false
				}
			}
		} else if ch == 'Z' {
			if labelMapIndex != 0 || len(wp.ProofString) == 0 {
				return false
			}
			last := wp.ProofString[len(wp.ProofString)-1]
			if last < 0 {
				return false
			}
			t := stmts[last].Type
			if t != StmtA && t != StmtP {
				return false
			}
			wp.CompressedPfLabelMap = append(wp.CompressedPfLabelMap, -1000-StmtId(len(wp.ProofString)-1))
		} else if isAsciiSpace(ch) {
			// skip
		} else if ch == '$' {
			if pos+1 < n && sec[pos+1] == '.' {
				break
			} else if pos+1 < n && sec[pos+1] == '(' {
				pos += WhiteSpaceLen(sec[pos:])
				continue
			} else {
				return false
			}
		} else {
			return false
		}
		pos++
	}
	if labelMapIndex != 0 || len(wp.ProofString) == 0 || rpnDepth != 1 {
		return false
	}
	wp.NumSteps = len(wp.ProofString)
	return true
}

func (p *Parser) GetProof(statemNum StmtId, printFlag bool) ProofString {
	p.ParseProof(statemNum)
	if p.db.WrkProof.ErrorSeverity > 1 {
		if printFlag {
			p.io.PrintRaw("The starting proof has a severe error.  It will not be used.\n")
		}
		return ProofString{ProofUnknown}
	}
	return slices.Clone(p.db.WrkProof.ProofString)
}

func (p *Parser) ParseMathTokens(userText string, statemNum StmtId) MathString {
	var result MathString
	if p.db.NumMathTokens == 0 {
		p.io.Bug(1717)
		return result
	}
	for i := TokenId(0); i < p.db.NumMathTokens; i++ {
		tok := &p.db.MathTokens[i]
		tok.Active = tok.Statement <= statemNum && tok.EndStatement >= statemNum
	}
	targetScope := p.db.Statements[statemNum].Scope
	text := "\n" + userText
	pos := 0
	errCount := 0

	for pos < len(text) {
		pos += WhiteSpaceLen(text[pos:])
		origLen := TokenLen(text[pos:])
		if origLen == 0 {
			break
		}
		rem := origLen
		for rem > 0 {
			tryLen := rem
			if tryLen > p.db.MaxSymbolLen {
				tryLen = p.db.MaxSymbolLen
			}
			matched := false
			hadErr := false
			tid := TokenId(-1)

			for ; tryLen > 0; tryLen-- {
				if p.db.SymbolLenExists[tryLen] == 0 {
					continue
				}
				trial := text[pos : pos+tryLen]
				firstID, ok := p.db.MathTokenFirst[trial]
				if !ok {
					continue
				}
				if multi, hasMulti := p.db.MathTokenMulti[firstID]; !hasMulti {
					tid = firstID
					if !p.db.MathTokens[tid].Active {
						errCount++
						if errCount <= 1 {
							p.SourceError(pos, tryLen, 0,
								"This math symbol is not active (i.e. was not declared in this scope).", true, text)
						}
						hadErr = true
					}
				} else {
					maxSc := int32(-1)
					for _, cand := range multi {
						ct := &p.db.MathTokens[cand]
						if ct.Active && ct.Scope > maxSc {
							tid = cand
							maxSc = ct.Scope
							if maxSc == targetScope {
								break
							}
						}
					}
					if maxSc == -1 {
						errCount++
						if errCount <= 1 {
							p.SourceError(pos, tryLen, 0,
								"This math symbol is not active (i.e. was not declared in this scope).", true, text)
						}
						hadErr = true
					}
				}
				matched = true
				break
			}

			if !matched && text[pos] == '$' {
				k := 1
				for k < rem && text[pos+k] >= '0' && text[pos+k] <= '9' {
					k++
				}
				if k > 1 {
					tryLen = k
					dnum := TokenId(Val(text[pos+1 : pos+k]))
					tid = p.db.DummyVarBase + dnum
					if dnum > p.db.DummyVars {
						p.db.DeclareDummyVars(dnum - p.db.DummyVars)
					}
					matched = true
				}
			}

			if !matched {
				tryLen = rem
				errCount++
				if errCount <= 1 {
					p.SourceError(pos, tryLen, 0,
						"This math symbol was not declared (with a \"$c\" or \"$v\" statement).", true, text)
				}
				hadErr = true
			}

			if !hadErr {
				result = append(result, tid)
			}
			pos += tryLen
			rem -= tryLen
		}
	}
	return result
}

func (p *Parser) RewrapComment(commentIn string) string {
	// Pass 1: Surround backquotes with space (except `` escapes and _ / - after closing `).
	out := make([]byte, 0, len(commentIn)+64)
	n0 := len(commentIn)
	if n0 > 2 {
		out = append(out, commentIn[:2]...)
	} else {
		out = append(out, commentIn...)
	}
	mathmode := false
	for i := 2; i < n0; i++ {
		c := commentIn[i]
		if c == '`' {
			mathmode = !mathmode
			adjTick := (i > 0 && commentIn[i-1] == '`') || (i+1 < n0 && commentIn[i+1] == '`')
			if adjTick {
				out = append(out, '`')
				continue
			}
			if len(out) > 0 && out[len(out)-1] != ' ' {
				out = append(out, ' ')
			}
			out = append(out, '`')
			if i+1 < n0 && commentIn[i+1] != ' ' && commentIn[i+1] != '\n' {
				if mathmode || (commentIn[i+1] != '_' && commentIn[i+1] != '-') {
					out = append(out, ' ')
				}
			}
		} else {
			out = append(out, c)
		}
	}
	b := out

	// Pass 2: Surround ~ with space when comment has no math symbols.
	if len(b) > 1 && !slices.Contains(b[1:], '`') {
		tmp := make([]byte, 0, len(b)+16)
		if len(b) > 2 {
			tmp = append(tmp, b[:2]...)
		} else {
			tmp = append(tmp, b...)
		}
		for i := 2; i < len(b); i++ {
			c := b[i]
			if c == '~' {
				adjTilde := (i > 0 && b[i-1] == '~') || (i+1 < len(b) && b[i+1] == '~')
				if adjTilde {
					tmp = append(tmp, '~')
					continue
				}
				if len(tmp) > 0 && tmp[len(tmp)-1] != ' ' {
					tmp = append(tmp, ' ')
				}
				tmp = append(tmp, '~')
				if i+1 < len(b) && b[i+1] != ' ' {
					tmp = append(tmp, ' ')
				}
			} else {
				tmp = append(tmp, c)
			}
		}
		b = tmp
	}

	for i := 2; i+2 < len(b); i++ {
		if b[i] == '\n' && b[i-1] != '\n' && b[i+1] != '\n' {
			b[i] = ' '
		}
	}
	comment := Edit(string(b), EditReduceBlanks)
	b = []byte(comment)

	if len(b) >= 4 {
		if b[len(b)-3] != ' ' {
			p.io.Bug(1730)
		} else {
			end := len(b) - 3
			for end > 0 && (b[end-1] == ' ' || b[end-1] == '\n') {
				end--
			}
			if end < len(b)-3 {
				t0, t1, t2 := b[len(b)-3], b[len(b)-2], b[len(b)-1]
				b = append(b[:end], t0, t1, t2)
			}
		}
	}

	if len(b) >= 4 && b[len(b)-4] >= 'a' && b[len(b)-4] <= 'z' {
		b = append(b, 0)
		copy(b[len(b)-3:], b[len(b)-4:len(b)-1])
		b[len(b)-4] = '.'
	}

	mathmode = false
	for i := 3; i+2 < len(b); i++ {
		if b[i] == '`' {
			mathmode = !mathmode
		}
		if mathmode && b[i] == ' ' {
			b[i] = ascii4
		}
	}

	pMarkup := p.db.ProofDiscouragedMarkup
	if pMarkup == "" {
		pMarkup = ProofDiscouragedMarkup
	}
	uMarkup := p.db.UsageDiscouragedMarkup
	if uMarkup == "" {
		uMarkup = UsageDiscouragedMarkup
	}
	protectMarkup := func(tag []byte) {
		if len(tag) == 0 {
			return
		}
		if idx := bytes.Index(b, tag); idx >= 0 {
			for j := idx + 1; j < idx+len(tag)-1; j++ {
				if b[j] == ' ' {
					b[j] = ascii4
				}
			}
		}
	}
	protectMarkup([]byte(pMarkup))
	protectMarkup([]byte(uMarkup))

	// Linear pass: double spaces after end of sentence / colon.
	{
		tmp := make([]byte, 0, len(b)+16)
		n := len(b)
		for i := 0; i < n; i++ {
			c := b[i]
			tmp = append(tmp, c)
			if i >= 2 && (c == '.' || c == '?' || c == '!' || c == ':') {
				if c == '.' && b[i-1] >= 'A' && b[i-1] <= 'Z' {
					continue
				}
				sp := i + 1
				if sp < n && strings.IndexByte(sentenceEndPunct, b[sp]) >= 0 {
					tmp = append(tmp, b[sp])
					sp++
					i++
				}
				if sp < n && b[sp] == ' ' && sp+1 < n {
					next := b[sp+1]
					if (next >= 'A' && next <= 'Z') || strings.IndexByte(openingPunct, next) >= 0 {
						tmp = append(tmp, ' ', ' ')
						i = sp
					}
				}
			}
		}
		b = tmp
	}

	tmpl := make([]byte, len(b))
	for i := range tmpl {
		tmpl[i] = ' '
	}
	for i := 3; i+2 < len(b); i++ {
		if b[i] == ' ' {
			if b[i-1] == '~' && b[i-2] != '~' {
				tmpl[i] = ascii4
			} else if (b[i-2] == ' ' || strings.IndexByte(openingPunct, b[i-2]) >= 0) &&
				strings.IndexByte(openingPunct, b[i-1]) >= 0 {
				tmpl[i] = ascii4
			} else if (b[i+2] == ' ' || b[i+2] == '\n' || b[i+2] == ascii4 || strings.IndexByte(closingPunct, b[i+2]) >= 0) &&
				strings.IndexByte(closingPunct, b[i+1]) >= 0 {
				tmpl[i] = ascii4
			} else if b[i-3] == ' ' && b[i-2] == 'p' && b[i-1] == '.' {
				tmpl[i] = ascii4
			}
		}
	}
	if len(b) >= 3 {
		tmpl[len(b)-3] = ascii4
	}
	for i := 3; i+2 < len(b); i++ {
		if tmpl[i] == ascii4 {
			b[i] = ascii4
		}
	}
	return string(b)
}

func (p *Parser) scratchBuf(slot, n int) []byte {
	buf := &p.scratchA
	if slot != 0 {
		buf = &p.scratchB
	}
	if cap(*buf) < n {
		*buf = make([]byte, 0, n)
	}
	return (*buf)[:0]
}

func (p *Parser) OutputStatement(stmt StmtId, reformatFlag int) string {
	return p.outputStatement(stmt, reformatFlag, true, "")
}

func (p *Parser) outputStatement(stmt StmtId, reformatFlag int, wantText bool, prewrappedComment string) string {
	if stmt == 1 {
		p.previousType = StmtIllegal
		p.dollarDpos = 0
	}
	st := &p.db.Statements[stmt]
	meta := &p.db.StmtMeta[stmt]

	labelSection := meta.LabelSection.View(p.db.SourceBuf)
	if stmt == p.db.NumStatements+1 {
		return labelSection
	}
	mathSection := meta.MathSection.View(p.db.SourceBuf)
	proofSection := meta.ProofSection.View(p.db.SourceBuf)
	labelSave := labelSection
	mathSave := mathSection

	if reformatFlag > 0 {
		const indentFirst = 2
		const indentIncr = 2
		indent := indentFirst + indentIncr*int(st.Scope)
		if st.Type == StmtRb {
			indent -= indentIncr
		}
		if strings.IndexByte(labelSection, '\t') >= 0 {
			labelSection = Edit(labelSection, EditUntab)
		}
		if strings.IndexByte(mathSection, '\t') >= 0 {
			mathSection = Edit(mathSection, EditUntab)
		}

		// Strip trailing spaces before '\n' in linear time.
		{
			cleaned := p.scratchBuf(0, len(labelSection))
			for i := 0; i < len(labelSection); i++ {
				c := labelSection[i]
				if c == '\n' {
					for len(cleaned) > 0 && cleaned[len(cleaned)-1] == ' ' {
						cleaned = cleaned[:len(cleaned)-1]
					}
				}
				cleaned = append(cleaned, c)
			}
			// Collapse 4+ consecutive newlines to 3.
			collapsed := p.scratchBuf(1, len(cleaned))
			nlRun := 0
			for _, c := range cleaned {
				if c == '\n' {
					nlRun++
					if nlRun <= 3 {
						collapsed = append(collapsed, c)
					}
				} else {
					nlRun = 0
					collapsed = append(collapsed, c)
				}
			}
			labelSection = string(collapsed)
		}

		if st.Type == StmtLb || st.Type == StmtRb || st.Type == StmtV || st.Type == StmtC || st.Type == StmtD {
			end := len(labelSection)
			for end > 0 && (labelSection[end-1] == ' ' || labelSection[end-1] == '\t') {
				end--
			}
			labelSection = labelSection[:end]
			if len(labelSection) > 0 && labelSection[len(labelSection)-1] != '\n' {
				labelSection += "\n"
			}
			if st.Type == StmtLb && p.previousType == StmtRb {
				if labelSection == "" {
					labelSection = "\n\n"
				} else if !strings.Contains(labelSection, "\n\n") {
					labelSection += "\n"
				}
			}
			if labelSection == "" {
				labelSection = "  "
			} else {
				labelSection += Space(indent)
			}
			if st.Type == StmtD {
				mathSection = Edit(mathSection, EditReduceBlanks)
				onlyWs := true
				for i := 0; i < len(labelSection); i++ {
					c := labelSection[i]
					if c != ' ' && c != '\t' && c != '\n' {
						onlyWs = false
						break
					}
				}
				if onlyWs && p.previousType == StmtD && p.dollarDpos+2+len(mathSection)+4 <= p.io.ScreenWidth {
					labelSection = "  "
					p.dollarDpos += 2 + len(mathSection) + 4
				} else if onlyWs && p.previousType == StmtD {
					p.dollarDpos = indent + len(mathSection) + 4
					labelSection = "\n" + Space(indent)
				} else {
					p.dollarDpos = indent + len(mathSection) + 4
				}
			}
		} else if st.Type == StmtA || st.Type == StmtP {
			cStart := Rinstr(labelSection, "$(")
			cEnd := Rinstr(labelSection, "$)") + 1
			if cEnd < cStart {
				p.io.PrintRaw("?Make sure syntax passes before running / REWRAP.\n")
				p.io.Bug(1725)
			}
			comment := "$( PLEASE PUT DESCRIPTION HERE. $)"
			if cStart != 0 {
				comment = Seg(labelSection, cStart, cEnd)
			}
			if cStart > 1 {
				labelSection = labelSection[:cStart-1]
			} else {
				labelSection = ""
			}
			pos := Rinstr(labelSection, "\n")
			if p.previousType == StmtE && pos == 2 && len(labelSection) > 0 && labelSection[0] == '\n' {
				labelSection = labelSection[1:]
				pos = 1
			}
			if pos == 0 && stmt > 1 {
				labelSection = Edit(labelSection, EditDiscardTrailingBlanks) + "\n"
				pos = len(labelSection)
			}
			nowrapHtml := strings.Contains(comment, "<HTML>")
			if !nowrapHtml {
				labelSection = labelSection[:pos]
				if prewrappedComment != "" {
					comment = prewrappedComment
				} else {
					if reformatFlag == 2 {
						comment = p.RewrapComment(comment)
					}
					padStr := Space(indent + 3)
					indented := p.scratchBuf(0, len(comment)+len(padStr)*(strings.Count(comment, "\n")+1)+8)
					for i := 0; i < len(comment); i++ {
						indented = append(indented, comment[i])
						if comment[i] == '\n' {
							k := i + 1
							for k < len(comment) && comment[k] == ' ' {
								k++
							}
							if k < len(comment) && comment[k] != '\n' {
								indented = append(indented, padStr...)
							}
							i = k - 1
						}
					}
					comment = string(indented)

					if p.io.OutputToString {
						p.io.Bug(1726)
					}
					p.io.OutputToString = true
					p.io.PrintString.Reset()
					p.io.PrintLongLine(Space(indent)+comment, padStr, " ")
					comment = p.io.PrintString.String()
					p.io.PrintString.Reset()
					p.io.OutputToString = false

					if len(comment) >= 5 && strings.IndexByte(comment[2:len(comment)-2], ascii4) >= 0 {
						cb := []byte(comment)
						for i := 2; i+2 < len(cb); i++ {
							if cb[i] == ascii4 {
								cb[i] = ' '
							}
						}
						comment = string(cb)
					}
				}
			} else {
				comment += "\n"
			}

			cleaned := p.scratchBuf(0, len(comment))
			for i := 0; i < len(comment); i++ {
				c := comment[i]
				if c == '\n' {
					for len(cleaned) > 0 && cleaned[len(cleaned)-1] == ' ' {
						cleaned = cleaned[:len(cleaned)-1]
					}
				}
				cleaned = append(cleaned, c)
			}
			labelSection += string(cleaned) + Space(indent) + meta.LabelName + " "
		} else if st.Type == StmtE || st.Type == StmtF {
			pos := Rinstr(labelSection, meta.LabelName)
			if pos > 0 {
				labelSection = labelSection[:pos-1]
			}
			pos = Rinstr(labelSection, "\n")
			if pos == 0 && stmt > 1 {
				labelSection = Edit(labelSection, EditDiscardTrailingBlanks) + "\n"
				pos = len(labelSection)
			}
			labelSection = labelSection[:pos]
			if (p.previousType == StmtD || p.previousType == StmtE) && !strings.Contains(labelSection, "$(") {
				labelSection = "\n"
			}
			labelSection += Space(indent) + meta.LabelName + " "
		}

		// Reformat mathSection in linear time.
		{
			mclean := p.scratchBuf(0, len(mathSection))
			for i := 0; i < len(mathSection); i++ {
				c := mathSection[i]
				if c == '\n' && len(mclean) > 0 && mclean[len(mclean)-1] == '\n' {
					continue
				}
				if c == ' ' && len(mclean) > 0 && mclean[len(mclean)-1] == ' ' {
					atLineStart := true
					for k := len(mclean); k > 0; k-- {
						if mclean[k-1] == '\n' {
							break
						}
						if mclean[k-1] != ' ' {
							atLineStart = false
							break
						}
					}
					if !atLineStart {
						continue
					}
				}
				mclean = append(mclean, c)
			}
			mathSection = string(mclean)
		}

		if st.Type != StmtD {
			p.dollarDpos = 0
		}
		p.previousType = st.Type
	}

	if labelSection != labelSave {
		meta.LabelSection.SetOwned(labelSection)
	}
	if mathSection != mathSave {
		meta.MathSection.SetOwned(mathSection)
	}
	if !wantText {
		return ""
	}
	var sb strings.Builder
	sb.Grow(len(labelSection) + len(mathSection) + len(proofSection) + 8)
	sb.WriteString(labelSection)
	sb.WriteByte('$')
	sb.WriteByte(st.Type)
	if meta.MathSection.Length != 0 {
		sb.WriteString(mathSection)
		if st.Type == StmtP {
			sb.WriteString("$=")
			sb.WriteString(proofSection)
		}
		sb.WriteString("$.")
	}
	return sb.String()
}

func (p *Parser) ReformatAll(reformatFlag int) {
	if reformatFlag <= 0 {
		return
	}
	total := p.db.NumStatements
	curStmt := StmtId(1)
	if reformatFlag == 2 {
		if p.db.ProofDiscouragedMarkup == "" {
			p.db.ProofDiscouragedMarkup = ProofDiscouragedMarkup
			p.db.UsageDiscouragedMarkup = UsageDiscouragedMarkup
		}
		apStmts := make([]StmtId, 0, int(total)/4)
		for i := StmtId(1); i <= total; i++ {
			t := p.db.Statements[i].Type
			if t == StmtA || t == StmtP {
				apStmts = append(apStmts, i)
			}
		}
		numWorkers := runtime.GOMAXPROCS(0)
		if numWorkers > 8 {
			numWorkers = 8
		}
		if numWorkers > 1 && len(apStmts) >= 128 {
			const windowSize = 1024
			nW := (len(apStmts) + 63) / 64
			if nW > numWorkers {
				nW = numWorkers
			}
			winBuf := [2][]string{
				make([]string, windowSize),
				make([]string, windowSize),
			}
			type rewrapJob struct {
				wStart int
				wLen   int
				bufIdx int
				wi     int
			}
			jobs := make(chan rewrapJob, nW)
			var wg sync.WaitGroup
			var poolWg sync.WaitGroup
			poolWg.Add(nW)
			for w := 0; w < nW; w++ {
				go func() {
					defer poolWg.Done()
					tmpIo := &ConsoleIO{
						ScreenWidth:    p.io.ScreenWidth,
						OutputToString: true,
					}
					tmpParser := NewParser(p.db, tmpIo)
					for job := range jobs {
						tBeg := (job.wi * job.wLen) / nW
						tEnd := ((job.wi + 1) * job.wLen) / nW
						curWin := winBuf[job.bufIdx]
						for slot := tBeg; slot < tEnd; slot++ {
							curWin[slot] = ""
							stmt := apStmts[job.wStart+slot]
							st := &p.db.Statements[stmt]
							meta := &p.db.StmtMeta[stmt]
							indent := 2 + 2*int(st.Scope)
							lv := meta.LabelSection.View(p.db.SourceBuf)
							if strings.IndexByte(lv, '\t') >= 0 {
								lv = Edit(lv, EditUntab)
							}
							cleaned := tmpParser.scratchBuf(0, len(lv))
							nlRun := 0
							for i := 0; i < len(lv); i++ {
								c := lv[i]
								if c == '\n' {
									for len(cleaned) > 0 && cleaned[len(cleaned)-1] == ' ' {
										cleaned = cleaned[:len(cleaned)-1]
									}
									nlRun++
									if nlRun <= 3 {
										cleaned = append(cleaned, c)
									}
								} else {
									nlRun = 0
									cleaned = append(cleaned, c)
								}
							}
							ls := string(cleaned)
							cStart := Rinstr(ls, "$(")
							cEnd := Rinstr(ls, "$)") + 1
							if cEnd < cStart {
								continue
							}
							comment := "$( PLEASE PUT DESCRIPTION HERE. $)"
							if cStart != 0 {
								comment = Seg(ls, cStart, cEnd)
							}
							if strings.Contains(comment, "<HTML>") {
								continue
							}
							comment = tmpParser.RewrapComment(comment)
							padStr := Space(indent + 3)
							indented := tmpParser.scratchBuf(1, len(comment)+len(padStr)*(strings.Count(comment, "\n")+1)+8)
							for i := 0; i < len(comment); i++ {
								indented = append(indented, comment[i])
								if comment[i] == '\n' {
									k := i + 1
									for k < len(comment) && comment[k] == ' ' {
										k++
									}
									if k < len(comment) && comment[k] != '\n' {
										indented = append(indented, padStr...)
									}
									i = k - 1
								}
							}
							tmpIo.PrintString.Reset()
							tmpIo.PrintLongLine(Space(indent)+string(indented), padStr, " ")
							comment = tmpIo.PrintString.String()
							tmpIo.PrintString.Reset()
							if len(comment) >= 5 && strings.IndexByte(comment[2:len(comment)-2], ascii4) >= 0 {
								cb := []byte(comment)
								for i := 2; i+2 < len(cb); i++ {
									if cb[i] == ascii4 {
										cb[i] = ' '
									}
								}
								comment = string(cb)
							}
							curWin[slot] = comment
						}
						wg.Done()
					}
				}()
			}

			launch := func(start, length, bufIdx int) {
				wg.Add(nW)
				for wi := 0; wi < nW; wi++ {
					jobs <- rewrapJob{wStart: start, wLen: length, bufIdx: bufIdx, wi: wi}
				}
			}
			firstLen := windowSize
			if firstLen > len(apStmts) {
				firstLen = len(apStmts)
			}
			launch(0, firstLen, 0)

			apPos := 0
			for w, wStart := 0, 0; wStart < len(apStmts); w, wStart = w+1, wStart+windowSize {
				wEnd := wStart + windowSize
				if wEnd > len(apStmts) {
					wEnd = len(apStmts)
				}
				curBuf := w & 1
				wg.Wait()
				if wEnd < len(apStmts) {
					nextLen := windowSize
					if nextLen > len(apStmts)-wEnd {
						nextLen = len(apStmts) - wEnd
					}
					launch(wEnd, nextLen, 1-curBuf)
				}
				endStmt := apStmts[wEnd-1]
				curWin := winBuf[curBuf]
				for ; curStmt <= endStmt; curStmt++ {
					pw := ""
					if apPos < wEnd && curStmt == apStmts[apPos] {
						slot := apPos - wStart
						pw = curWin[slot]
						curWin[slot] = ""
						apPos++
					}
					_ = p.outputStatement(curStmt, reformatFlag, false, pw)
				}
			}
			close(jobs)
			poolWg.Wait()
		}
	}
	for ; curStmt <= total+1; curStmt++ {
		_ = p.outputStatement(curStmt, reformatFlag, false, "")
	}
}

func (p *Parser) WriteSourceToWriter(w *bufio.Writer) bool {
	sawInclude := len(p.db.IncludeCalls) > 1
	src := p.db.SourceBuf
	for stmt := StmtId(1); stmt <= p.db.NumStatements+1; stmt++ {
		st := &p.db.Statements[stmt]
		m := &p.db.StmtMeta[stmt]
		lv := m.LabelSection.View(src)
		if lv != "" {
			if !sawInclude && strings.Contains(lv, "$[") {
				sawInclude = true
			}
			_, _ = w.WriteString(lv)
		}
		if st.Type == StmtIllegal {
			continue
		}
		_ = w.WriteByte('$')
		_ = w.WriteByte(st.Type)
		if st.Type == StmtLb || st.Type == StmtRb {
			continue
		}
		if mv := m.MathSection.View(src); mv != "" {
			_, _ = w.WriteString(mv)
		}
		if st.Type == StmtP {
			_, _ = w.WriteString("$=")
			if pv := m.ProofSection.View(src); pv != "" {
				_, _ = w.WriteString(pv)
			}
		}
		_, _ = w.WriteString("$.")
	}
	return sawInclude
}

func (p *Parser) WriteSourceToBuffer() string {
	total := 0
	for stmt := StmtId(1); stmt <= p.db.NumStatements+1; stmt++ {
		st := &p.db.Statements[stmt]
		m := &p.db.StmtMeta[stmt]
		total += m.LabelSection.Length + m.MathSection.Length + m.ProofSection.Length
		if st.Type == StmtLb || st.Type == StmtRb {
			total += 2
		} else if st.Type == StmtP {
			total += 6
		} else if st.Type != StmtIllegal {
			total += 4
		}
	}

	buf := make([]byte, 0, total)
	src := p.db.SourceBuf
	for stmt := StmtId(1); stmt <= p.db.NumStatements+1; stmt++ {
		st := &p.db.Statements[stmt]
		m := &p.db.StmtMeta[stmt]
		buf = append(buf, m.LabelSection.View(src)...)
		if st.Type == StmtIllegal {
			continue
		}
		buf = append(buf, '$', st.Type)
		if st.Type == StmtLb || st.Type == StmtRb {
			continue
		}
		buf = append(buf, m.MathSection.View(src)...)
		if st.Type == StmtP {
			buf = append(buf, '$', '=')
			buf = append(buf, m.ProofSection.View(src)...)
		}
		buf = append(buf, '$', '.')
	}
	return bytesToStringZeroCopy(buf)
}

func (p *Parser) WriteSplitSource(fileBuf *string, fileName, rootDir, outputFn string,
	noVersioning, noDelete bool) {
	startOffset := 0
	fileNameWithPath := rootDir + fileName

	for {
		inc := p.GetNextInclusion(*fileBuf, startOffset)
		if inc.CmdType == 'N' {
			writeFlag := fileName == outputFn
			if !writeFlag {
				existing, ok := p.io.ReadFileToString(fileNameWithPath, false)
				if !ok {
					bak := fileNameWithPath + "~1"
					existingBak, bakOK := p.io.ReadFileToString(bak, false)
					if !bakOK || existingBak != *fileBuf {
						writeFlag = true
					} else {
						p.io.Print("Recovering \"%s\" from \"%s\"...\n", fileNameWithPath, bak)
						_ = os.Rename(bak, fileNameWithPath)
					}
				} else if existing != *fileBuf {
					writeFlag = true
				} else {
					p.io.Print("Content of \"%s\" did not change.\n", fileNameWithPath)
				}
			}
			if writeFlag {
				f := p.io.FSafeOpen(fileNameWithPath, "w", false)
				if f == nil {
					p.io.Print("?Error: couldn't create the file \"%s\"\n", fileNameWithPath)
					p.io.PrintRaw("  Make sure any directories needed have been created.\n")
					p.io.PrintRaw("  Try WRITE SOURCE without / SPLIT to recover your work.\n")
				} else {
					p.io.Print("Writing \"%s\"...\n", fileNameWithPath)
					_, _ = f.WriteString(*fileBuf)
					_ = f.Close()
				}
			}
			break
		} else if inc.CmdType == 'S' {
			repl := "$[ " + inc.FileName + " $]"
			p1 := inc.CmdPos1 - 1
			p2 := inc.CmdPos2 - 1
			*fileBuf = (*fileBuf)[:p1] + repl + (*fileBuf)[p2:]
			startOffset = p1 + len(repl)
		} else if inc.CmdType == 'B' {
			repl := "$[ " + inc.FileName + " $]"
			p1 := inc.CmdPos1 - 1
			p2 := inc.CmdPos2 - 1
			e1 := inc.EndPos1 - 1
			e2 := inc.EndPos2 - 1
			includeBuf := (*fileBuf)[p2:e1]
			*fileBuf = (*fileBuf)[:p1] + repl + (*fileBuf)[e2:]
			startOffset = p1 + len(repl)
			p.WriteSplitSource(&includeBuf, inc.FileName, rootDir, outputFn, noVersioning, noDelete)
		} else if inc.CmdType == 'E' {
			p.io.Print("?Unterminated \"$( Begin $[...\" inclusion markup in \"%s\".", fileNameWithPath)
			startOffset = inc.CmdPos2 - 1
		} else {
			p.io.Bug(1753)
			break
		}
	}
}

func (p *Parser) DeleteSplits(fileBuf, rootDir string, noVersioning bool) {
	startOffset := 0
	for {
		inc := p.GetNextInclusion(fileBuf, startOffset)
		if inc.CmdType == 'B' {
			path := rootDir + inc.FileName
			if fileExistsReadable(path) {
				if noVersioning {
					p.io.Print("Deleting \"%s\"...\n", path)
				} else {
					p.io.Print("Renaming \"%s\" to \"%s~1\"...\n", path, path)
				}
				_ = p.io.FSafeOpen(path, "d", noVersioning)
			}
			startOffset = inc.CmdPos2 - 1
		} else if inc.CmdType == 'N' {
			break
		} else if inc.CmdType == 'S' || inc.CmdType == 'E' {
			startOffset = inc.CmdPos2 - 1
		} else {
			p.io.Bug(1755)
			break
		}
	}
}
