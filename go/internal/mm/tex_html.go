package mm

import (
	"bufio"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"
)

// Colors for HTML pages (matching src/mmwtex.h / cpp/src/tex_html.hpp).
const (
	GreenTitleColor     = "\"#006633\""
	MintBackgroundColor = "\"#EEFFFA\""
	PinkNumberColor     = "\"#FA8072\""
	PurplishBiblioColor = "\"#FAEEFF\""
	SandboxColor        = "\"#FFFFD9\""
	PinkNBSP            = "&nbsp;"
)

// Action bit flags for PrintTexComment() (matching src/mmwtex.h / cpp/src/tex_html.hpp).
const (
	HtmlErrorsOnly            int = 1
	HtmlProcessSymbols        int = 2
	HtmlProcessLabels         int = 4
	HtmlAddColoredLabelNumber int = 8
	HtmlProcessBibrefs        int = 16
	HtmlProcessUnderscores    int = 32
	HtmlConvertToHtml         int = 64
	HtmlMetamathComment       int = 128
	HtmlProcessEverything         = HtmlProcessSymbols | HtmlProcessLabels |
		HtmlAddColoredLabelNumber | HtmlProcessBibrefs |
		HtmlProcessUnderscores | HtmlConvertToHtml | HtmlMetamathComment
)

const (
	texDollarSubst       byte = 2
	texOpeningPunct           = "(['\""
	texClosingPunct           = ".,;)?!:]'\"_-"
	texIndentationOffset      = 1
	texTrimThreshold          = 60
	texMaxDescrLen            = 87
	texMbLabel                = "mathbox"
	texMbTag                  = "Mathbox for "
	texWriterBufSize          = 32 * 1024
)

// Exact keyword list matching src/mmwtex.c / cpp/src/tex_html.cpp readTexDefs().
const texDefKeywords = "latexdef,htmldef,htmlvarcolor,htmltitle,htmlhome" +
	",althtmldef,exthtmltitle,exthtmlhome,exthtmllabel,htmldir" +
	",althtmldir,htmlbibliography,exthtmlbibliography" +
	",htmlcss,htmlfont,htmlexturl"

const (
	texCmdUnknown int = iota
	texCmdLatexDef
	texCmdHtmlDef
	texCmdHtmlVarColor
	texCmdHtmlTitle
	texCmdHtmlHome
	texCmdAltHtmlDef
	texCmdExtHtmlTitle
	texCmdExtHtmlHome
	texCmdExtHtmlLabel
	texCmdHtmlDir
	texCmdAltHtmlDir
	texCmdHtmlBibliography
	texCmdExtHtmlBibliography
	texCmdHtmlCss
	texCmdHtmlFont
	texCmdHtmlExtUrl
)

// Bibliography keyword table matching src/mmwtex.c (first 5 most frequent, then alphabetical).
var bibKeywords = [43]string{
	"THEOREM", "EQUATION", "DEFINITION", "LEMMA", "EXERCISE",
	"AXIOM", "CHAPTER", "CLAIM", "COMPARE", "CONCLUSION",
	"CONDITION", "CONJECTURE", "COROLLARY", "CRITERIA", "CRITERION",
	"EXAMPLE", "FACT", "FIGURE", "INTRODUCTION", "ITEM",
	"LEMMAS", "LINE", "LINES", "NOTATION", "NOTE",
	"OBSERVATION", "PARAGRAPH", "PART", "POSTULATE", "PROBLEM",
	"PROOF", "PROPERTY", "PROPOSITION", "REMARK", "RESULT",
	"RULE", "SCHEME", "SCOLIA", "SCOLION", "SECTION",
	"STATEMENT", "SUBSECTION", "TABLE",
}

var bibKeywordBuckets [256][]string

func init() {
	for _, kw := range bibKeywords {
		c := kw[0]
		bibKeywordBuckets[c] = append(bibKeywordBuckets[c], kw)
	}
}

// Precomputed RGB reference table matching PARTITIONS=28 in src/mmwtex.c.
const spectrumPartitions = 28

var spectrumRedRef = [spectrumPartitions + 1]float64{
	251, 247, 238, 222, 203, 178, 154, 127, 110, 86,
	60, 30, 0, 0, 0, 0, 0, 0, 3, 71,
	110, 137, 169, 186, 204, 213, 221, 233, 239,
}

var spectrumGreenRef = [spectrumPartitions + 1]float64{
	0, 12, 44, 71, 89, 108, 122, 131, 136, 141,
	144, 147, 148, 145, 145, 143, 140, 133, 127, 119,
	109, 99, 78, 57, 33, 16, 0, 0, 0,
}

var spectrumBlueRef = [spectrumPartitions + 1]float64{
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	0, 0, 22, 61, 94, 127, 164, 218, 255, 255,
	255, 255, 255, 255, 249, 235, 222, 172, 132,
}

func isAsciiPunct(b byte) bool {
	return isGraphTable[b] && !isAsciiAlnum(b)
}

func isSymDefCmd(cmd int) bool {
	return cmd == texCmdLatexDef || cmd == texCmdHtmlDef || cmd == texCmdAltHtmlDef
}

// unescapeDoubledQuote unescapes doubled quote characters matching outer quote q in linear time.
func unescapeDoubledQuote(s string, q byte) string {
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); i++ {
		c := s[i]
		b.WriteByte(c)
		if c == q && i+1 < len(s) && s[i+1] == q {
			i++
		}
	}
	return b.String()
}

func extractUpperAbbr(title string) string {
	var b strings.Builder
	for i := 0; i < len(title); i++ {
		c := title[i]
		if c >= 'A' && c <= 'Z' {
			b.WriteByte(c)
		}
	}
	return b.String()
}

// readLineFromReader reads a single line without length limit, stripping trailing '\n' (matching linput).
func readLineFromReader(r *bufio.Reader) (string, bool) {
	line, err := r.ReadString('\n')
	if err != nil {
		if len(line) == 0 {
			return "", false
		}
		if err == io.EOF {
			return line, true
		}
		return line, true
	}
	if len(line) > 0 && line[len(line)-1] == '\n' {
		line = line[:len(line)-1]
	}
	return line, true
}

func isSingleAsciiLetter(s string) bool {
	return len(s) == 1 && isAsciiAlpha(s[0])
}

// replaceFirstFrom replaces the first occurrence of from starting at start (0-based).
func replaceFirstFrom(s string, start int, from, to string) (string, bool) {
	if start < 0 {
		start = 0
	}
	if start > len(s) {
		return s, false
	}
	pos := strings.Index(s[start:], from)
	if pos < 0 {
		return s, false
	}
	idx := start + pos
	return s[:idx] + to + s[idx+len(from):], true
}

// inHtmlTagRange checks if 1-based pos1 lies inside the first <HTML>...</HTML> block.
func inHtmlTagRange(s string, pos1 int) bool {
	openPos := Instr(1, s, "<HTML>")
	closePos := Instr(1, s, "</HTML>")
	return pos1 > openPos && pos1 < closePos
}

// TexDefWhiteSpaceLen skips whitespace and /* ... */ comments in $t definitions.
func TexDefWhiteSpaceLen(s string) int {
	i := 0
	n := len(s)
	for i < n {
		ch := s[i]
		if isAsciiAlnum(ch) {
			return i
		}
		if ch == '/' && i+1 < n && s[i+1] == '*' {
			closeIdx := strings.Index(s[i+2:], "*/")
			if closeIdx < 0 {
				return n
			}
			i = i + 2 + closeIdx + 2
			continue
		}
		if isGraphTable[ch] {
			return i
		}
		i++
	}
	return i
}

// TexDefTokenLen returns the length of the next token in a $t definition comment.
func TexDefTokenLen(s string) int {
	if len(s) == 0 {
		return 0
	}
	n := len(s)
	first := s[0]
	if first == '"' || first == '\'' {
		q := first
		i := 1
		for i < n {
			nextRel := strings.IndexByte(s[i:], q)
			if nextRel < 0 {
				return n
			}
			next := i + nextRel
			if next+1 < n && s[next+1] == q {
				i = next + 2
				continue
			}
			return next + 1
		}
		return n
	}
	if isAsciiPunct(first) {
		return 1
	}
	i := 0
	for i < n && isAsciiAlnum(s[i]) {
		i++
	}
	return i
}

// TexHtmlRenderer encapsulates Metamath's TeX, HTML, ALT_HTML, bibliography,
// theorem list, section heading, and mathbox rendering state and logic.
type TexHtmlRenderer struct {
	OldTexFlag  bool
	HtmlFlag    bool
	AltHtmlFlag bool
	TexDefsRead bool

	TexFileOpen bool
	TexFile     *os.File
	TexWriter   *bufio.Writer
	TexFileName string

	ShowStatement StmtId

	ExtHtmlStmt      StmtId
	ExtHtmlLabel     string
	ExtHtmlTitle     string
	ExtHtmlTitleAbbr string
	ExtHtmlHome      string
	ExtHtmlHomeHREF  string
	ExtHtmlHomeIMG   string

	HtmlVarColor        string
	HtmlHome            string
	HtmlHomeHREF        string
	HtmlHomeIMG         string
	HtmlBibliography    string
	ExtHtmlBibliography string
	HtmlCSS             string
	HtmlFont            string
	HtmlExtUrl          string
	HtmlTitle           string
	HtmlTitleAbbr       string
	HtmlDir             string
	AltHtmlDir          string

	SandboxHome      string
	SandboxHomeHREF  string
	SandboxHomeIMG   string
	SandboxTitle     string
	SandboxTitleAbbr string

	MathboxStmt  StmtId
	MathboxStart []StmtId
	MathboxEnd   []StmtId
	MathboxUser  []string

	HtmlBibTags    string
	ExtHtmlBibTags string

	GetBibExtraFn func(StmtId) string

	db     *Database
	parser *Parser
	io     *ConsoleIO

	saveHtmlFlag    int
	saveAltHtmlFlag int

	texDefs     map[string]string
	htmlDefs    map[string]string
	altHtmlDefs map[string]string

	texDefsByTok     []string
	htmlDefsByTok    []string
	altHtmlDefsByTok []string
}

// NewTexHtmlRenderer creates a new TexHtmlRenderer bound to db, parser, and ioCtx.
func NewTexHtmlRenderer(db *Database, parser *Parser, ioCtx *ConsoleIO) *TexHtmlRenderer {
	return &TexHtmlRenderer{
		db:              db,
		parser:          parser,
		io:              ioCtx,
		saveHtmlFlag:    -1,
		saveAltHtmlFlag: 1,
		texDefs:         make(map[string]string),
		htmlDefs:        make(map[string]string),
		altHtmlDefs:     make(map[string]string),
	}
}

// SetTexFile sets the active output file and wraps it with a 32 KiB bufio.Writer.
// Passing nil clears both TexFile and TexWriter.
func (r *TexHtmlRenderer) SetTexFile(f *os.File) {
	r.TexFile = f
	if f == nil {
		r.TexWriter = nil
		return
	}
	r.TexWriter = bufio.NewWriterSize(f, texWriterBufSize)
}

// FlushTex flushes any buffered output in TexWriter.
func (r *TexHtmlRenderer) FlushTex() {
	if r.TexWriter != nil {
		_ = r.TexWriter.Flush()
	}
}

// CloseTex flushes and closes TexFile, resetting TexFile, TexWriter, and TexFileOpen.
func (r *TexHtmlRenderer) CloseTex() {
	r.FlushTex()
	if r.TexFile != nil {
		_ = r.TexFile.Close()
	}
	r.TexFile = nil
	r.TexWriter = nil
	r.TexFileOpen = false
}

func (r *TexHtmlRenderer) writeTex(s string) {
	if r.TexWriter != nil {
		_, _ = r.TexWriter.WriteString(s)
	} else if r.TexFile != nil {
		_, _ = r.TexFile.WriteString(s)
	}
}

func (r *TexHtmlRenderer) writeTexf(format string, args ...any) {
	if r.TexWriter != nil {
		_, _ = fmt.Fprintf(r.TexWriter, format, args...)
	} else if r.TexFile != nil {
		_, _ = fmt.Fprintf(r.TexFile, format, args...)
	}
}

// TexDefs returns the LaTeX $t symbol definition map.
func (r *TexHtmlRenderer) TexDefs() map[string]string { return r.texDefs }

// HtmlDefs returns the HTML (GIF) $t symbol definition map.
func (r *TexHtmlRenderer) HtmlDefs() map[string]string { return r.htmlDefs }

// AltHtmlDefs returns the ALT_HTML (Unicode) $t symbol definition map.
func (r *TexHtmlRenderer) AltHtmlDefs() map[string]string { return r.altHtmlDefs }

func (r *TexHtmlRenderer) activeDefs() map[string]string {
	if !r.HtmlFlag {
		return r.texDefs
	}
	if r.AltHtmlFlag {
		return r.altHtmlDefs
	}
	return r.htmlDefs
}

// EraseTexDefs clears all $t definitions and derived HTML fields.
func (r *TexHtmlRenderer) EraseTexDefs() {
	r.TexDefsRead = false
	clear(r.texDefs)
	clear(r.htmlDefs)
	clear(r.altHtmlDefs)
	r.texDefsByTok = nil
	r.htmlDefsByTok = nil
	r.altHtmlDefsByTok = nil

	r.HtmlTitle = ""
	r.HtmlTitleAbbr = ""
	r.HtmlHome = ""
	r.HtmlHomeHREF = ""
	r.HtmlHomeIMG = ""
	r.HtmlCSS = ""
	r.HtmlFont = ""
	r.HtmlVarColor = ""
	r.HtmlExtUrl = ""
	r.HtmlBibliography = ""
	r.ExtHtmlLabel = ""
	r.ExtHtmlTitle = ""
	r.ExtHtmlTitleAbbr = ""
	r.ExtHtmlHome = ""
	r.ExtHtmlHomeHREF = ""
	r.ExtHtmlHomeIMG = ""
	r.ExtHtmlBibliography = ""
	r.HtmlDir = ""
	r.AltHtmlDir = ""
	r.SandboxHome = ""
	r.SandboxHomeHREF = ""
	r.SandboxHomeIMG = ""
	r.SandboxTitle = ""
	r.SandboxTitleAbbr = ""
	r.HtmlBibTags = ""
	r.ExtHtmlBibTags = ""
}

// ReadTexDefs reads and parses the database's $t comment.
// Returns 0 = OK, 1 = warnings only, 2 = severe error.
func (r *TexHtmlRenderer) ReadTexDefs(errorsOnly, gifCheck bool) int {
	curHtml := 0
	if r.HtmlFlag {
		curHtml = 1
	}
	curAlt := 0
	if r.AltHtmlFlag {
		curAlt = 1
	}

	if r.saveHtmlFlag != curHtml || r.saveAltHtmlFlag != curAlt || !r.TexDefsRead {
		r.EraseTexDefs()
		r.saveHtmlFlag = curHtml
		r.saveAltHtmlFlag = curAlt
		if !r.HtmlFlag && r.AltHtmlFlag {
			r.io.Bug(2301)
		}
	} else {
		return 0
	}

	// Default values overridden by $t directives if present.
	r.HtmlTitle = "Metamath Test Page"
	r.HtmlHome = "<A HREF=\"mmset.html\"><FONT SIZE=-2 FACE=sans-serif>" +
		"<IMG SRC=\"mm.gif\" BORDER=0 ALT=" +
		"\"Home\" HEIGHT=32 WIDTH=32 ALIGN=MIDDLE STYLE=\"margin-bottom:0px\">" +
		"Home</FONT></A>"

	if !errorsOnly {
		r.io.Print("Reading definitions from $t statement of %s...\n", r.io.InputFn)
	}

	// Locate the single comment containing $t across statements 1..NumStatements+1.
	var fileBuf string
	foundDollarT := false
	dollarTOffset := 0

	totalStmts := r.db.NumStatements
	for i := StmtId(1); i <= totalStmts+1; i++ {
		sec := &r.db.StmtMeta[i].LabelSection
		sv := sec.View(r.db.SourceBuf)
		if strings.Contains(sv, "$t") {
			if foundDollarT {
				r.io.Print("?Error: There are two comments containing a $t keyword in \"%s\".\n",
					r.io.InputFn)
				return 2
			}
			foundDollarT = true
			fileBuf = sv
			dollarTOffset = sec.Offset
		}
	}

	tPos := strings.Index(fileBuf, "$t")
	if !foundDollarT || tPos < 0 {
		r.io.Print("?Error: There is no $t command in the file \"%s\".\n", r.io.InputFn)
		r.io.PrintRaw("The file should have exactly one comment of the form $(...$t...$) with\n")
		r.io.PrintRaw("the LaTeX and HTML definitions between $t and $).\n")
		return 2
	}

	startIdx := tPos + 2
	endRel := strings.Index(fileBuf[startIdx:], "$)")
	if endRel < 0 {
		r.io.Print("?Error: There is no $) comment closure after the $t keyword in \"%s\".\n",
			r.io.InputFn)
		return 2
	}
	endIdx := startIdx + endRel

	if strings.Contains(fileBuf[endIdx:], "$t") {
		r.io.Print("?Error: There are two comments containing a $t keyword in \"%s\".\n",
			r.io.InputFn)
		return 2
	}

	body := fileBuf[startIdx:endIdx]
	pos := 0

	type singleLineErr struct {
		offset int
		length int
	}
	var singleLineErrors []singleLineErr

	type defEntry struct {
		name  string
		equiv string
	}
	var activeList []defEntry
	numSymbs := 0

	for pos < len(body) {
		pos += TexDefWhiteSpaceLen(body[pos:])
		tokLen := TexDefTokenLen(body[pos:])
		if tokLen == 0 {
			break
		}

		cmdStr := body[pos : pos+tokLen]
		cmd := LookupEntry(cmdStr, texDefKeywords)
		if cmd == texCmdUnknown {
			r.parser.RawSourceError(
				dollarTOffset+startIdx+pos,
				tokLen,
				"Expected \"latexdef\", \"htmldef\", \"htmlvarcolor\","+
					" \"htmltitle\", \"htmlhome\", \"althtmldef\","+
					" \"exthtmltitle\", \"exthtmlhome\", \"exthtmllabel\","+
					" \"htmldir\", \"althtmldir\","+
					" \"htmlbibliography\", \"exthtmlbibliography\","+
					" \"htmlcss\", \"htmlfont\","+
					" or \"htmlexturl\" here.")
			return 2
		}
		pos += tokLen

		var symName string
		if isSymDefCmd(cmd) {
			pos += TexDefWhiteSpaceLen(body[pos:])
			tokLen = TexDefTokenLen(body[pos:])
			if tokLen == 0 || (body[pos] != '"' && body[pos] != '\'') {
				errPos := pos
				errLen := tokLen
				if tokLen == 0 {
					if errPos > 0 {
						errPos--
					}
					errLen = 1
				}
				r.parser.RawSourceError(dollarTOffset+startIdx+errPos, errLen,
					"Expected a quoted string here.")
				return 2
			}
			q := body[pos]
			var raw string
			if tokLen >= 2 {
				raw = body[pos+1 : pos+tokLen-1]
			}
			symName = unescapeDoubledQuote(raw, q)
			pos += tokLen

			// Expect "as".
			pos += TexDefWhiteSpaceLen(body[pos:])
			tokLen = TexDefTokenLen(body[pos:])
			if tokLen == 0 || body[pos:pos+tokLen] != "as" {
				errPos := pos
				errLen := tokLen
				if tokLen == 0 {
					if errPos > 0 {
						errPos--
					}
					errLen = 1
				}
				r.parser.RawSourceError(dollarTOffset+startIdx+errPos, errLen,
					"Expected the keyword \"as\" here.")
				return 2
			}
			pos += tokLen
		}

		// Parse "<string>" + "<string>" + ... ;
		var valueBuf strings.Builder
		for {
			pos += TexDefWhiteSpaceLen(body[pos:])
			tokLen = TexDefTokenLen(body[pos:])
			if tokLen == 0 || (body[pos] != '"' && body[pos] != '\'') {
				errPos := pos
				errLen := tokLen
				if tokLen == 0 {
					if errPos > 0 {
						errPos--
					}
					errLen = 1
				}
				r.parser.RawSourceError(dollarTOffset+startIdx+errPos, errLen,
					"Expected a quoted string here.")
				return 2
			}
			q := body[pos]
			var raw string
			if tokLen >= 2 {
				raw = body[pos+1 : pos+tokLen-1]
			}
			part := unescapeDoubledQuote(raw, q)
			if nlPos := strings.IndexByte(part, '\n'); nlPos >= 0 {
				singleLineErrors = append(singleLineErrors, singleLineErr{
					offset: dollarTOffset + startIdx + pos,
					length: nlPos + 1,
				})
			}
			valueBuf.WriteString(part)
			pos += tokLen

			pos += TexDefWhiteSpaceLen(body[pos:])
			tokLen = TexDefTokenLen(body[pos:])
			if tokLen != 1 || (body[pos] != '+' && body[pos] != ';') {
				errPos := pos
				errLen := tokLen
				if tokLen == 0 {
					if errPos > 0 {
						errPos--
					}
					errLen = 1
				}
				r.parser.RawSourceError(dollarTOffset+startIdx+errPos, errLen,
					"Expected \"+\" or \";\" here.")
				return 2
			}
			delim := body[pos]
			pos += tokLen
			if delim == ';' {
				break
			}
		}
		value := valueBuf.String()

		isActiveMode := (cmd == texCmdLatexDef && !r.HtmlFlag) ||
			(cmd == texCmdHtmlDef && r.HtmlFlag && !r.AltHtmlFlag) ||
			(cmd == texCmdAltHtmlDef && r.HtmlFlag && r.AltHtmlFlag)

		switch cmd {
		case texCmdLatexDef:
			r.texDefs[symName] = value
		case texCmdHtmlDef:
			r.htmlDefs[symName] = value
		case texCmdAltHtmlDef:
			r.altHtmlDefs[symName] = value
		case texCmdHtmlVarColor:
			r.HtmlVarColor += " &nbsp;" + value
		case texCmdHtmlTitle:
			r.HtmlTitle = value
		case texCmdHtmlHome:
			r.HtmlHome = value
		case texCmdExtHtmlTitle:
			r.ExtHtmlTitle = value
		case texCmdExtHtmlHome:
			r.ExtHtmlHome = value
		case texCmdExtHtmlLabel:
			r.ExtHtmlLabel = value
		case texCmdHtmlDir:
			r.HtmlDir = value
		case texCmdAltHtmlDir:
			r.AltHtmlDir = value
		case texCmdHtmlBibliography:
			r.HtmlBibliography = value
		case texCmdExtHtmlBibliography:
			r.ExtHtmlBibliography = value
		case texCmdHtmlCss:
			r.HtmlCSS = strings.ReplaceAll(value, "\\n", "\n")
		case texCmdHtmlFont:
			r.HtmlFont = value
		case texCmdHtmlExtUrl:
			r.HtmlExtUrl = value
		}

		if isActiveMode {
			activeList = append(activeList, defEntry{name: symName, equiv: value})
			numSymbs++
		}
	}

	if !errorsOnly {
		r.io.Print("%d typesetting statements were read from \"%s\".\n", numSymbs, r.io.InputFn)
	}

	// Report any multi-line string errors collected during parsing (matches pass-2 order).
	for _, e := range singleLineErrors {
		r.parser.RawSourceError(e.offset, e.length, "String should be on a single line.")
	}

	// Sort active definitions by token name to match C warning order.
	slices.SortFunc(activeList, func(a, b defEntry) int {
		return strings.Compare(a.name, b.name)
	})

	defKind := "a latexdef"
	if r.HtmlFlag {
		if r.AltHtmlFlag {
			defKind = "an althtmldef"
		} else {
			defKind = "an htmldef"
		}
	}
	warningFound := false

	// Duplicate definitions check.
	for i := 1; i < len(activeList); i++ {
		if activeList[i].name == activeList[i-1].name {
			msg := "?Warning: Token " + activeList[i].name +
				" is defined more than once in " + defKind + " statement."
			r.io.PrintLongLine(msg, "", " ")
			warningFound = true
		}
	}

	// Check all definitions correspond to a declared $v or $c math token.
	for _, entry := range activeList {
		idx, ok := r.db.MathTokenFirst[entry.name]
		if !ok || idx >= r.db.NumMathTokens {
			msg := "?Warning: The token \"" + entry.name +
				"\", which was defined in " + defKind +
				" statement, was not declared in any $v or $c statement."
			r.io.PrintLongLine(msg, "", " ")
			warningFound = true
		}
	}

	// Check all declared math tokens have typesetting definitions.
	curMap := r.activeDefs()
	for i := TokenId(0); i < r.db.NumMathTokens; i++ {
		tokName := r.db.MathTokens[i].TokenName
		if _, ok := curMap[tokName]; !ok {
			msg := "?Warning: The token \"" + tokName +
				"\", which was defined in a $v or $c statement, was not declared in " +
				defKind + " statement."
			r.io.PrintLongLine(msg, "", " ")
			warningFound = true
		}
	}

	// Check that all GIFs/PNGs referenced in IMG SRC=... exist.
	if r.HtmlFlag {
		for _, entry := range activeList {
			equiv := entry.equiv
			k := 0
			for {
				jRel := strings.Index(equiv[k:], "IMG SRC=")
				if jRel < 0 {
					break
				}
				j := k + jRel
				if j+8 >= len(equiv) {
					break
				}
				quote := equiv[j+8]
				endRel := strings.IndexByte(equiv[j+9:], quote)
				if endRel < 0 {
					break
				}
				imgName := equiv[j+9 : j+9+endRel]
				k = j + 9 + endRel + 1
				if gifCheck {
					tmpFp, err := os.Open(imgName)
					if err != nil {
						msg := "?Warning: The file \"" + imgName +
							"\", which is referenced in an htmldef statement, was not found."
						r.io.PrintLongLine(msg, "", " ")
						warningFound = true
					} else {
						_ = tmpFp.Close()
					}
				}
			}
		}
	}

	// Look up extended database start label.
	if r.ExtHtmlLabel != "" {
		found := r.db.LookupAnyLabel(r.ExtHtmlLabel)
		if found < 1 {
			found = totalStmts + 1
			r.io.PrintLongLine(
				"?Warning: There is no statement with label \""+r.ExtHtmlLabel+
					"\" (specified by exthtmllabel in the database source $t comment).  "+
					"Use SHOW LABELS for a list of valid labels.",
				"", " ")
			warningFound = true
		}
		r.ExtHtmlStmt = found
	} else {
		r.ExtHtmlStmt = totalStmts + 1
	}

	r.AssignMathboxInfo()
	if r.ExtHtmlStmt == totalStmts+1 {
		r.ExtHtmlStmt = r.MathboxStmt
	}

	r.SandboxHome = "<A HREF=\"mmtheorems.html#sandbox:bighdr\">" +
		"<FONT SIZE=-2 FACE=sans-serif>" +
		"<IMG SRC=\"_sandbox.gif\" BORDER=0 ALT=" +
		"\"Table of Contents\" HEIGHT=32 WIDTH=32 ALIGN=MIDDLE>" +
		"Table of Contents</FONT></A>"
	r.SandboxHomeHREF = "mmtheorems.html#sandbox:bighdr"
	r.SandboxHomeIMG = "_sandbox.gif"
	r.SandboxTitleAbbr = "Users' Mathboxes"
	r.SandboxTitle = "Users' Mathboxes"

	// Extract derived variables from HtmlHome.
	p1 := Instr(1, r.HtmlHome, "HREF=\"") + 5
	if p1 == 5 {
		r.io.PrintLongLine("?Warning: In the $t comment, htmlhome has no 'HREF=\"'.", "", " ")
		warningFound = true
	}
	p2 := Instr(p1+1, r.HtmlHome, "\"")
	r.HtmlHomeHREF = Seg(r.HtmlHome, p1+1, p2-1)

	p1 = Instr(1, r.HtmlHome, "IMG SRC=\"") + 8
	if p1 == 8 {
		r.io.PrintLongLine("?Warning: In the $t comment, htmlhome has no 'IMG SRC=\"'.", "", " ")
		warningFound = true
	}
	p2 = Instr(p1+1, r.HtmlHome, "\"")
	r.HtmlHomeIMG = Seg(r.HtmlHome, p1+1, p2-1)

	r.HtmlTitleAbbr = extractUpperAbbr(r.HtmlTitle) + " Home"

	if r.ExtHtmlStmt < totalStmts+1 && r.ExtHtmlStmt != r.MathboxStmt {
		p1 = Instr(1, r.ExtHtmlHome, "HREF=\"") + 5
		if p1 == 5 {
			r.io.PrintLongLine("?Warning: In the $t comment, exthtmlhome has no 'HREF=\"'.", "", " ")
			warningFound = true
		}
		p2 = Instr(p1+1, r.ExtHtmlHome, "\"")
		r.ExtHtmlHomeHREF = Seg(r.ExtHtmlHome, p1+1, p2-1)

		p1 = Instr(1, r.ExtHtmlHome, "IMG SRC=\"") + 8
		if p1 == 8 {
			r.io.PrintLongLine("?Warning: In the $t comment, exthtmlhome has no 'IMG SRC=\"'.", "", " ")
			warningFound = true
		}
		p2 = Instr(p1+1, r.ExtHtmlHome, "\"")
		r.ExtHtmlHomeIMG = Seg(r.ExtHtmlHome, p1+1, p2-1)

		r.ExtHtmlTitleAbbr = extractUpperAbbr(r.ExtHtmlTitle) + " Home"
	}

	// Build O(1) TokenId -> definition slice for the active $t map.
	buildByTok := func(defs map[string]string) []string {
		out := make([]string, r.db.NumMathTokens)
		for tid := TokenId(0); tid < r.db.NumMathTokens; tid++ {
			if v, ok := defs[r.db.MathTokens[tid].TokenName]; ok {
				out[tid] = v
			}
		}
		return out
	}
	if !r.HtmlFlag {
		r.texDefsByTok = buildByTok(r.texDefs)
	} else if r.AltHtmlFlag {
		r.altHtmlDefsByTok = buildByTok(r.altHtmlDefs)
	} else {
		r.htmlDefsByTok = buildByTok(r.htmlDefs)
	}

	r.TexDefsRead = true
	if warningFound {
		return 1
	}
	return 0
}

// AsciiToTt converts ASCII to \tt LaTeX or HTML-escaped text (caller wraps in {\tt } for TeX).
func (r *TexHtmlRenderer) AsciiToTt(s string) string {
	if r.HtmlFlag && strings.IndexAny(s, "<>\"") < 0 {
		return s
	}
	var out strings.Builder
	out.Grow(len(s) + len(s)/4)
	if !r.HtmlFlag {
		for i := 0; i < len(s); i++ {
			c := s[i]
			switch c {
			case ' ', '$', '%', '#', '{', '}', '&':
				out.WriteByte('\\')
				out.WriteByte(c)
			case '^':
				out.WriteString("\\^{ }")
			case '\\', '|', '<', '>', '"', '~', '_':
				out.WriteString("\\char`\\")
				out.WriteByte(c)
			default:
				out.WriteByte(c)
			}
		}
	} else {
		for i := 0; i < len(s); i++ {
			c := s[i]
			if c == '<' {
				if strings.HasPrefix(s[i:], "<HTML>") {
					out.WriteString("<HTML>")
					if i+6 < len(s) {
						out.WriteByte(s[i+6])
					}
					i += 6
					continue
				}
				if strings.HasPrefix(s[i:], "</HTML>") {
					out.WriteString("</HTML>")
					if i+7 < len(s) {
						out.WriteByte(s[i+7])
					}
					i += 7
					continue
				}
				out.WriteString("&lt;")
			} else if c == '>' {
				out.WriteString("&gt;")
			} else if c == '"' {
				out.WriteString("&quot;")
			} else {
				out.WriteByte(c)
			}
		}
	}
	return out.String()
}

func (r *TexHtmlRenderer) tokenIdToTex(tokId TokenId, statemNum StmtId) string {
	var byTok []string
	if !r.HtmlFlag {
		byTok = r.texDefsByTok
	} else if r.AltHtmlFlag {
		byTok = r.altHtmlDefsByTok
	} else {
		byTok = r.htmlDefsByTok
	}
	if tokId >= 0 && int(tokId) < len(byTok) {
		if v := byTok[tokId]; v != "" {
			return v
		}
	}
	return r.TokenToTex(r.db.MathTokens[tokId].TokenName, statemNum)
}

// TokenToTex converts a single math symbol token to its LaTeX/HTML/ALT_HTML equivalent.
func (r *TexHtmlRenderer) TokenToTex(mtoken string, statemNum StmtId) string {
	if !r.TexDefsRead {
		r.io.Bug(2320)
	}

	defs := r.activeDefs()
	if val, ok := defs[mtoken]; ok {
		return val
	}

	// Warn user (bypassing OutputToString).
	saveOutputToString := r.io.OutputToString
	r.io.OutputToString = false
	if statemNum < 0 || statemNum > r.db.NumStatements {
		r.io.Bug(2331)
	}
	if statemNum > 0 {
		msg := "?Warning: In the comment for statement \"" +
			r.db.StmtMeta[statemNum].LabelName +
			"\", math symbol token \"" + mtoken +
			"\" does not have a LaTeX and/or an HTML definition."
		r.io.PrintLongLine(msg, "", " ")
	} else {
		msg := "?Warning: Math symbol token \"" + mtoken +
			"\" does not have a LaTeX and/or an HTML definition."
		r.io.PrintLongLine(msg, "", " ")
	}
	r.io.OutputToString = saveOutputToString

	// Built-in fallback conversion.
	src := mtoken
	if len(src) >= 2 && src[0] == '~' && isAsciiAlpha(src[1]) {
		src = src[1:]
	}

	var tex strings.Builder
	tex.Grow(len(src)*2 + 12)
	if !r.HtmlFlag {
		tex.WriteString("\\mathrm{")
	}
	for i := 0; i < len(src); i++ {
		c := src[i]
		if isAsciiPunct(c) {
			esc := r.AsciiToTt(src[i : i+1])
			if !r.HtmlFlag {
				tex.WriteString("{\\tt ")
				tex.WriteString(esc)
				tex.WriteByte('}')
			} else {
				tex.WriteString(esc)
			}
		} else {
			tex.WriteByte(c)
		}
	}
	if !r.HtmlFlag {
		tex.WriteByte('}')
	}
	return tex.String()
}

// AsciiMathToTex converts a whitespace-separated math comment section to TeX or HTML.
func (r *TexHtmlRenderer) AsciiMathToTex(mathComment string, statemNum StmtId) string {
	var texLine strings.Builder
	texLine.Grow(len(mathComment) * 2)
	var lastTex string
	pos := 0

	for pos < len(mathComment) {
		pos += WhiteSpaceLen(mathComment[pos:])
		length := TokenLen(mathComment[pos:])
		if length == 0 {
			break
		}

		tok := mathComment[pos : pos+length]
		pos += length

		tex := r.TokenToTex(tok, statemNum)
		if !r.HtmlFlag {
			alphnew := len(tex) > 0 && isAsciiAlpha(tex[0])
			unknownnew := strings.HasPrefix(tex, "\\mathrm{")
			alphold := len(lastTex) > 0 && isAsciiAlpha(lastTex[0])
			// Preserve exact C behavior (checks tex for unknownold).
			unknownold := strings.HasPrefix(tex, "\\mathrm{")
			if (alphold || unknownold) && (alphnew || unknownnew) {
				texLine.WriteString("\\,")
			}
			texLine.WriteString(tex)
			texLine.WriteByte(' ')
		} else {
			texLine.WriteString(tex)
		}
		lastTex = tex
	}
	return texLine.String()
}

// GetCommentModeSection extracts the next comment mode section ($l, $m, $n with texDollarSubst prefix).
// Sets mode to 0 when end of string is reached; advances *src.
func (r *TexHtmlRenderer) GetCommentModeSection(src *string) (section string, mode byte) {
	if !r.io.OutputToString {
		r.io.Bug(2319)
	}

	s := *src
	if len(s) == 0 {
		return "", 0
	}

	addMode := false
	if s[0] != texDollarSubst {
		mode = 'n'
		addMode = true
	} else if len(s) >= 2 {
		switch s[1] {
		case 'l', 'm', 'n':
			mode = s[1]
		case ')':
			r.io.Bug(2317)
			return "", 0
		default:
			mode = 'n'
		}
	} else {
		mode = 'n'
	}

	p := 1
	for p < len(s) {
		if s[p] == texDollarSubst && p+1 < len(s) {
			next := s[p+1]
			if next == 'l' || next == 'm' || next == 'n' || next == ')' {
				if next == ')' {
					r.io.Bug(2318)
				}
				break
			}
		}
		p++
	}

	if addMode {
		var b strings.Builder
		b.Grow(p + 2)
		b.WriteByte(texDollarSubst)
		b.WriteByte('n')
		b.WriteString(s[:p])
		section = b.String()
	} else {
		section = s[:p]
	}
	*src = s[p:]
	return section, mode
}

// PrintTexHeader outputs LaTeX or HTML page header to TexFile/TexWriter.
func (r *TexHtmlRenderer) PrintTexHeader(texHeaderFlag bool) {
	if r.ReadTexDefs(false, true) == 2 {
		r.io.PrintRaw("?There was an error in the $t comment's LaTeX/HTML definitions.\n")
		return
	}

	r.io.OutputToString = true

	if !r.HtmlFlag {
		r.io.Print("%% This LaTeX file was created by Metamath on %s %s.\n",
			CurrentDate(), CurrentTime())

		if texHeaderFlag && !r.OldTexFlag {
			r.io.PrintRaw("\\documentclass{article}\n")
			r.io.PrintRaw("\\usepackage{amssymb} % amssymb must be loaded before phonetic\n")
			r.io.PrintRaw("\\usepackage{phonetic} % for \\riota\n")
			r.io.PrintRaw("\\usepackage{mathrsfs} % for \\mathscr\n")
			r.io.PrintRaw("\\usepackage{mathtools} % loads package amsmath\n")
			r.io.PrintRaw("\\usepackage{amsthm} % amsthm must be loaded after amsmath\n")
			r.io.PrintRaw("\\theoremstyle{plain}\n")
			r.io.PrintRaw("\\newtheorem{theorem}{Theorem}[section]\n")
			r.io.PrintRaw("\\newtheorem{definition}[theorem]{Definition}\n")
			r.io.PrintRaw("\\newtheorem{lemma}[theorem]{Lemma}\n")
			r.io.PrintRaw("\\newtheorem{axiom}{Axiom}\n")
			r.io.PrintRaw("\\allowdisplaybreaks[1] % Allow page breaks in {align}\n")
			r.io.PrintRaw("\\usepackage[plainpages=false,pdfpagelabels]{hyperref}\n")
			r.io.PrintRaw("\\hypersetup{colorlinks} % Get rid of boxes around links\n")
			r.io.PrintRaw("\\begin{document}\n")
			r.io.PrintRaw("\n")
		}

		if texHeaderFlag && r.OldTexFlag {
			r.io.PrintRaw("\\documentclass[leqno]{article}\n")
			r.io.PrintRaw("\\usepackage{amssymb} % amssymb must be loaded before phonetic\n")
			r.io.PrintRaw("\\usepackage{phonetic} % for \\riota\n")
			r.io.PrintRaw("\\usepackage{mathrsfs} % for \\mathscr\n")
			r.io.PrintRaw("\\usepackage{mathtools} % loads package amsmath\n")
			r.io.PrintRaw("\\raggedbottom\n")
			r.io.PrintRaw("\\raggedright\n")
			r.io.PrintRaw("%\\title{Your title here}\n")
			r.io.PrintRaw("%\\author{Your name here}\n")
			r.io.PrintRaw("\\begin{document}\n")
			r.io.PrintRaw("%\\maketitle\n")
			r.io.PrintRaw("\\newbox\\mlinebox\n")
			r.io.PrintRaw("\\newbox\\mtrialbox\n")
			r.io.PrintRaw("\\newbox\\startprefix  % Prefix for first line of a formula\n")
			r.io.PrintRaw("\\newbox\\contprefix  % Prefix for continuation line of a formula\n")
			r.io.PrintRaw("\\def\\startm{  % Initialize formula line\n")
			r.io.PrintRaw("  \\setbox\\mlinebox=\\hbox{\\unhcopy\\startprefix}\n")
			r.io.PrintRaw("}\n")
			r.io.PrintRaw("\\def\\m#1{  % Add a symbol to the formula\n")
			r.io.PrintRaw("  \\setbox\\mtrialbox=\\hbox{\\unhcopy\\mlinebox $\\,#1$}\n")
			r.io.PrintRaw("  \\ifdim\\wd\\mtrialbox>\\hsize\n")
			r.io.PrintRaw("    \\box\\mlinebox\n")
			r.io.PrintRaw("    \\setbox\\mlinebox=\\hbox{\\unhcopy\\contprefix $\\,#1$}\n")
			r.io.PrintRaw("  \\else\n")
			r.io.PrintRaw("    \\setbox\\mlinebox=\\hbox{\\unhbox\\mtrialbox}\n")
			r.io.PrintRaw("  \\fi\n")
			r.io.PrintRaw("}\n")
			r.io.PrintRaw("\\def\\endm{  % Output the last line of a formula\n")
			r.io.PrintRaw("  \\box\\mlinebox\n")
			r.io.PrintRaw("}\n")
		}
	} else {
		r.io.PrintRaw("<!DOCTYPE HTML PUBLIC \"-//W3C//DTD HTML 4.01 Transitional//EN\"\n")
		r.io.PrintRaw("    \"http://www.w3.org/TR/html4/loose.dtd\">\n")
		r.io.PrintRaw("<HTML LANG=\"EN-US\">\n")
		r.io.PrintRaw("<HEAD>\n")
		r.io.PrintRaw("<META HTTP-EQUIV=\"Content-Type\" CONTENT=\"text/html; charset=iso-8859-1\">\n")
		r.io.PrintRaw("<META NAME=\"viewport\" CONTENT=\"width=device-width, initial-scale=1.0\">\n")

		r.io.PrintRaw("<STYLE TYPE=\"text/css\">\n")
		r.io.PrintRaw("<!--\n")
		r.io.PrintRaw("img { margin-bottom: -4px }\n")
		r.io.PrintRaw(".r { font-family: \"Arial Narrow\";\n")
		r.io.PrintRaw("     font-size: x-small;\n")
		r.io.PrintRaw("   }\n")
		r.io.PrintRaw(".i { font-family: \"Arial Narrow\";\n")
		r.io.PrintRaw("     font-size: x-small;\n")
		r.io.PrintRaw("     color: gray;\n")
		r.io.PrintRaw("   }\n")
		r.io.PrintRaw("-->\n")
		r.io.PrintRaw("</STYLE>\n")
		r.io.PrintLongLine(r.HtmlCSS, "", " ")

		pageBase := Left(r.TexFileName, len(r.TexFileName)-5)
		var localSandboxTitle string

		if r.ShowStatement < r.ExtHtmlStmt {
			r.io.PrintRaw("<TITLE>")
			r.io.PrintRaw(pageBase)
			r.io.PrintRaw(" - ")
			r.io.PrintRaw(r.HtmlTitle)
			r.io.PrintRaw("</TITLE>\n")
		} else if r.ShowStatement < r.MathboxStmt {
			r.io.PrintRaw("<TITLE>")
			r.io.PrintRaw(pageBase)
			r.io.PrintRaw(" - ")
			r.io.PrintRaw(r.ExtHtmlTitle)
			r.io.PrintRaw("</TITLE>\n")
		} else {
			var bigHdr string
			for i := r.ShowStatement; i > r.MathboxStmt; i-- {
				t := r.db.Statements[i].Type
				if t == StmtA || t == StmtP {
					_, bigHdr, _, _, _, _, _, _, _ = r.GetSectionHeadings(i, false, false)
					if len(bigHdr) > 0 {
						break
					}
				}
			}
			if len(bigHdr) > 0 {
				localSandboxTitle = bigHdr
			} else {
				localSandboxTitle = r.SandboxTitle
			}
			r.io.PrintLongLine("<TITLE>"+pageBase+" - "+localSandboxTitle+"</TITLE>", "", "\"")
		}

		r.io.PrintRaw("<LINK REL=\"shortcut icon\" HREF=\"favicon.ico\" TYPE=\"image/x-icon\">\n")
		r.io.PrintRaw("</HEAD>\n")
		r.io.PrintRaw("<BODY BGCOLOR=\"#FFFFFF\">\n")
		r.io.PrintRaw("<TABLE BORDER=0 CELLSPACING=0 CELLPADDING=0 WIDTH=\"100%\">\n")
		r.io.PrintRaw("  <TR>\n")
		r.io.PrintRaw("    <TD ALIGN=LEFT VALIGN=TOP WIDTH=\"25%\"><A HREF=\n")

		var homeHref, homeImg, titleAbbr, pageTitle string
		if r.ShowStatement < r.ExtHtmlStmt {
			homeHref = r.HtmlHomeHREF
			homeImg = r.HtmlHomeIMG
			titleAbbr = r.HtmlTitleAbbr
			pageTitle = r.HtmlTitle
		} else if r.ShowStatement < r.MathboxStmt {
			homeHref = r.ExtHtmlHomeHREF
			homeImg = r.ExtHtmlHomeIMG
			titleAbbr = r.ExtHtmlTitleAbbr
			pageTitle = r.ExtHtmlTitle
		} else {
			homeHref = r.SandboxHomeHREF
			homeImg = r.SandboxHomeIMG
			titleAbbr = r.SandboxTitleAbbr
			pageTitle = localSandboxTitle
		}

		r.io.Print("    \"%s\"><IMG SRC=\"%s\"\n", homeHref, homeImg)
		r.io.PrintRaw("      BORDER=0\n")
		r.io.Print("      ALT=\"%s\"\n", titleAbbr)
		r.io.Print("      TITLE=\"%s\"\n", titleAbbr)
		r.io.PrintRaw("      HEIGHT=32 WIDTH=32 ALIGN=TOP STYLE=\"margin-bottom:0px\"></A>\n")
		r.io.PrintRaw("    </TD>\n")
		r.io.Print("    <TD ALIGN=CENTER COLSPAN=2 VALIGN=TOP><FONT SIZE=\"+3\" COLOR=%s><B>\n", GreenTitleColor)
		r.io.Print("%s\n", pageTitle)
		r.io.PrintRaw("      </B></FONT></TD>\n")

		if texHeaderFlag {
			r.io.PrintRaw("    <TD ALIGN=RIGHT VALIGN=TOP WIDTH=\"25%\">\n")
			r.io.PrintRaw("      <FONT SIZE=-1 FACE=sans-serif>\n")

			totalStmts := r.db.NumStatements
			var prevStmt StmtId
			wrapped := false
			for i := r.ShowStatement - 1; i >= 1; i-- {
				t := r.db.Statements[i].Type
				if t == StmtP || t == StmtA {
					prevStmt = i
					break
				}
			}
			if prevStmt == 0 {
				wrapped = true
				for i := totalStmts; i >= 1; i-- {
					t := r.db.Statements[i].Type
					if t == StmtP || t == StmtA {
						prevStmt = i
						break
					}
				}
			}
			if prevStmt == 0 {
				r.io.Bug(2314)
			}
			r.io.Print("      <A HREF=\"%s.html\">\n", r.db.StmtMeta[prevStmt].LabelName)
			if !wrapped {
				r.io.PrintRaw("      &lt; Previous</A>&nbsp;&nbsp;\n")
			} else {
				r.io.PrintRaw("      &lt; Wrap</A>&nbsp;&nbsp;\n")
			}

			var nextStmt StmtId
			wrapped = false
			for i := r.ShowStatement + 1; i <= totalStmts; i++ {
				t := r.db.Statements[i].Type
				if t == StmtP || t == StmtA {
					nextStmt = i
					break
				}
			}
			if nextStmt == 0 {
				wrapped = true
				for i := StmtId(1); i <= totalStmts; i++ {
					t := r.db.Statements[i].Type
					if t == StmtP || t == StmtA {
						nextStmt = i
						break
					}
				}
			}
			if nextStmt == 0 {
				r.io.Bug(2315)
			}
			nextLabel := "Next &gt;"
			if wrapped {
				nextLabel = "Wrap &gt;"
			}
			r.io.Print("      <A HREF=\"%s.html\">%s</A>\n", r.db.StmtMeta[nextStmt].LabelName, nextLabel)

			r.io.PrintRaw("      </FONT><FONT FACE=sans-serif SIZE=-2>\n")
			curMeta := &r.db.StmtMeta[r.ShowStatement]
			pageNum := ((int64(curMeta.PinkNumber) - 1) / 100) + 1
			r.io.PrintLongLine("      <BR><A HREF=\"mmtheorems"+FormatInt(pageNum)+
				".html#"+curMeta.LabelName+"\">Nearby theorems</A>", " ", " ")
			r.io.PrintRaw("      </FONT>\n")
			r.io.PrintRaw("    </TD>\n")
			r.io.PrintRaw("  </TR>\n")
			r.io.PrintRaw("  <TR>\n")
			r.io.PrintRaw("    <TD COLSPAN=2 ALIGN=LEFT VALIGN=TOP><FONT SIZE=-2\n")
			r.io.PrintRaw("      FACE=sans-serif>\n")
			r.io.PrintRaw("      <A HREF=\"../mm.html\">Mirrors</A>&nbsp; &gt;\n")
			r.io.PrintRaw("      &nbsp;<A HREF=\"../index.html\">Home</A>&nbsp; &gt;\n")
			bcHref := r.HtmlHomeHREF
			bcAbbr := r.HtmlTitleAbbr
			if r.ShowStatement >= r.ExtHtmlStmt && r.ShowStatement < r.MathboxStmt {
				bcHref = r.ExtHtmlHomeHREF
				bcAbbr = r.ExtHtmlTitleAbbr
			}
			r.io.Print("      &nbsp;<A HREF=\"%s\">%s</A>&nbsp; &gt;\n", bcHref, bcAbbr)
			r.io.PrintRaw("      &nbsp;<A HREF=\"mmtheorems.html\">Th. List</A>&nbsp; &gt;\n")
			if r.ShowStatement >= r.MathboxStmt {
				r.io.PrintRaw("      &nbsp;<A HREF=\"mmtheorems.html#sandbox:bighdr\">\n")
				r.io.PrintRaw("      Mathboxes</A>&nbsp; &gt;\n")
			}
			r.io.Print("      &nbsp;%s\n", pageBase)
			r.io.PrintRaw("      </FONT>\n")
			r.io.PrintRaw("    </TD>\n")
			r.io.PrintRaw("    <TD COLSPAN=2 ALIGN=RIGHT VALIGN=TOP>\n")
			r.io.PrintRaw("      <FONT SIZE=-2 FACE=sans-serif>\n")

			extUrl := strings.ReplaceAll(r.HtmlExtUrl, "*", curMeta.LabelName)
			r.io.PrintLongLine(extUrl, "", " ")

			if r.HtmlDir != "" {
				if r.AltHtmlFlag {
					r.io.Print("      <A HREF=\"%s%s\">GIF version</A>\n", r.HtmlDir, r.TexFileName)
				} else {
					r.io.Print("      <A HREF=\"%s%s\">Unicode version</A>\n", r.AltHtmlDir, r.TexFileName)
				}
			}
		} else {
			r.io.PrintRaw("      <TD ALIGN=RIGHT VALIGN=TOP\n")
			r.io.PrintRaw("       ><FONT FACE=sans-serif SIZE=-2>\n")
			if r.HtmlDir != "" {
				r.io.PrintRaw("\n")
				if r.AltHtmlFlag {
					r.io.PrintRaw("This is the Unicode version.<BR>\n")
					r.io.Print("<A HREF=\"%s%s\">Change to GIF version</A>\n", r.HtmlDir, r.TexFileName)
				} else {
					r.io.PrintRaw("This is the GIF version.<BR>\n")
					r.io.Print("<A HREF=\"%s%s\">Change to Unicode version</A>\n", r.AltHtmlDir, r.TexFileName)
				}
			} else {
				r.io.PrintRaw("&nbsp;\n")
			}
		}

		r.io.PrintRaw("      </FONT>\n")
		r.io.PrintRaw("    </TD>\n")
		r.io.PrintRaw("  </TR>\n")
		r.io.PrintRaw("</TABLE>\n")
		r.io.PrintRaw("<HR NOSHADE SIZE=1>\n")
	}

	r.writeTex(r.io.PrintString.String())
	r.io.PrintString.Reset()
	r.io.OutputToString = false
}

// PrintTexComment renders an embedded comment to TexFile/TexWriter (or validates only if HtmlErrorsOnly).
// Returns true if any error or warning was reported.
// FastCheckTexComment is a thread-safe zero-alloc validator for VerifyMarkup (errorsOnly, !fileCheck, HTML mode).
// Returns true only when guaranteed warning-free; returns false to replay via PrintTexComment.
func (r *TexHtmlRenderer) FastCheckTexComment(cmt string) bool {
	if !r.TexDefsRead || !r.HtmlFlag {
		return false
	}
	if strings.IndexByte(cmt, '<') >= 0 ||
		strings.Contains(cmt, "$)") ||
		strings.IndexByte(cmt, texDollarSubst) >= 0 {
		return false
	}
	defs := r.activeDefs()
	n := len(cmt)
	inMath := false
	i := 0
	for i < n {
		c := cmt[i]
		if inMath {
			if c == '`' {
				if i+1 < n && cmt[i+1] == '`' {
					return false
				}
				inMath = false
				i++
				continue
			}
			for i < n && isAsciiSpace(cmt[i]) {
				i++
			}
			if i >= n {
				break
			}
			if cmt[i] == '`' {
				continue
			}
			tokStart := i
			for i < n && !isAsciiSpace(cmt[i]) && cmt[i] != '`' {
				i++
			}
			if _, ok := defs[cmt[tokStart:i]]; !ok {
				return false
			}
			continue
		}
		if c == '`' {
			if i+1 < n && cmt[i+1] == '`' {
				i += 2
				continue
			}
			inMath = true
			i++
			continue
		}
		if c == '[' {
			if i+1 < n && cmt[i+1] == '[' {
				i += 2
				continue
			}
			if closeRel := strings.IndexByte(cmt[i+1:], ']'); closeRel >= 0 {
				inside := cmt[i : i+1+closeRel+1]
				if strings.IndexAny(inside, " \n\r\t\f") < 0 {
					i = i + 1 + closeRel + 1
					continue
				}
			}
			i++
			continue
		}
		if c == '~' {
			if i+1 < n && cmt[i+1] == '~' {
				i += 2
				continue
			}
			i++
			for i < n && isAsciiSpace(cmt[i]) {
				i++
			}
			lStart := i
			for i < n && !isAsciiSpace(cmt[i]) {
				if cmt[i] == '~' || cmt[i] == '`' {
					return false
				}
				i++
			}
			lbl := cmt[lStart:i]
			if lbl == "" || strings.IndexAny(lbl, "<>\"_&[") >= 0 {
				return false
			}
			if strings.HasPrefix(lbl, "http://") || strings.HasPrefix(lbl, "https://") || strings.HasPrefix(lbl, "mm") {
				continue
			}
			if r.db.LookupLabel(lbl) < 0 {
				return false
			}
			continue
		}
		i++
	}
	return !inMath
}

func (r *TexHtmlRenderer) PrintTexComment(commentPtr string, htmlCenterFlag bool, actionBits int, fileCheck bool) bool {
	errorsOnly := (actionBits & HtmlErrorsOnly) != 0
	processSymbols := (actionBits & HtmlProcessSymbols) != 0
	processLabels := (actionBits & HtmlProcessLabels) != 0
	addColoredLabelNumber := (actionBits & HtmlAddColoredLabelNumber) != 0
	processBibrefs := (actionBits & HtmlProcessBibrefs) != 0
	processUnderscores := (actionBits & HtmlProcessUnderscores) != 0
	convertToHtml := (actionBits & HtmlConvertToHtml) != 0
	metamathComment := (actionBits & HtmlMetamathComment) != 0

	if r.io.OutputToString {
		r.io.Bug(2309)
	}
	if !errorsOnly && r.TexFile == nil && r.TexWriter == nil {
		r.io.Bug(2321)
	}
	if !r.TexDefsRead {
		return false
	}

	var cmt string
	if metamathComment {
		if endPos := strings.Index(commentPtr, "$)"); endPos >= 0 {
			cmt = commentPtr[:endPos]
		} else {
			cmt = commentPtr
		}
	} else {
		cmt = commentPtr
	}

	cmtMasked := cmt
	preformattedMode := false
	returnVal := false

	var curStmtLabel string
	if r.ShowStatement >= 0 && r.ShowStatement <= r.db.NumStatements {
		curStmtLabel = r.db.StmtMeta[r.ShowStatement].LabelName
	}

	// Phase 1: HTML entity escaping (skipping math inside `...`).
	if r.HtmlFlag {
		if convertToHtml {
			preformattedMode = strings.Contains(cmt, "<HTML>")
		} else {
			preformattedMode = true
		}

		mode := 1 // 1 normal, -1 math
		var newCmt, newMasked strings.Builder
		newCmt.Grow(len(cmt) + 32)
		newMasked.Grow(len(cmt) + 32)

		start := 0
		n := len(cmt)
		for start < n {
			scan := start
			tickPos := -1
			for scan < n {
				hitRel := strings.IndexByte(cmt[scan:], '`')
				if hitRel < 0 {
					break
				}
				hit := scan + hitRel
				if hit+1 < n && cmt[hit+1] == '`' {
					scan = hit + 2
					continue
				}
				tickPos = hit
				break
			}
			end := n
			if tickPos >= 0 {
				end = tickPos + 1
			}
			slice := cmt[start:end]
			if mode == 1 && !preformattedMode {
				esc := r.AsciiToTt(slice)
				newCmt.WriteString(esc)
				newMasked.WriteString(esc)
			} else {
				newCmt.WriteString(slice)
				if mode == -1 {
					if tickPos >= 0 {
						newMasked.WriteString(Space(tickPos - start))
						newMasked.WriteByte(cmtMasked[tickPos])
					} else {
						newMasked.WriteString(Space(end - start))
					}
				} else {
					newMasked.WriteString(cmtMasked[start:end])
				}
			}
			start = end
			mode = -mode
		}
		cmt = newCmt.String()
		cmtMasked = newMasked.String()

		if htmlCenterFlag {
			const openTag = "<CENTER><TABLE><TR><TD ALIGN=LEFT><B>Description: </B>"
			const closeTag = "</TD></TR></TABLE></CENTER>"
			cmt = openTag + cmt + closeTag
			cmtMasked = openTag + cmtMasked + closeTag
		}

		// Mask '_' inside ~label so it won't become a subscript.
		if strings.IndexByte(cmtMasked, '~') >= 0 {
			mb := []byte(cmtMasked)
			p := 0
			mn := len(mb)
			for p < mn {
				tildeRel := strings.IndexByte(string(mb[p:]), '~')
				if tildeRel < 0 {
					break
				}
				tilde := p + tildeRel
				if tilde+1 < mn && mb[tilde+1] == '~' {
					p = tilde + 2
					continue
				}
				p = tilde + 1
				for p < mn && isAsciiSpace(mb[p]) {
					p++
				}
				for p < mn && !isAsciiSpace(mb[p]) {
					if mb[p] == '_' {
						mb[p] = '?'
					}
					p++
				}
			}
			cmtMasked = string(mb)
		}
	}

	// Phase 2: LaTeX '$' escaping.
	if !r.HtmlFlag {
		var newCmt, newMasked strings.Builder
		newCmt.Grow(len(cmt) + 16)
		newMasked.Grow(len(cmtMasked) + 16)
		openHtml := Instr(1, cmt, "<HTML>")
		closeHtml := Instr(1, cmt, "</HTML>")
		for i := 0; i < len(cmt); i++ {
			if cmt[i] == '$' {
				pos1 := i + 1
				if !(pos1 > openHtml && pos1 < closeHtml) {
					newCmt.WriteString("\\$")
					newMasked.WriteString("\\$")
					continue
				}
			}
			newCmt.WriteByte(cmt[i])
			newMasked.WriteByte(cmtMasked[i])
		}
		cmt = newCmt.String()
		cmtMasked = newMasked.String()
	}

	// Phase 3: Remaining LaTeX special chars.
	if !r.HtmlFlag {
		bracePos := strings.Index(cmt, "} ")
		startIdx := 0
		if bracePos >= 0 {
			startIdx = bracePos + 1
		}
		var newCmt, newMasked strings.Builder
		newCmt.Grow(len(cmt) + 32)
		newMasked.Grow(len(cmtMasked) + 32)
		newCmt.WriteString(cmt[:startIdx])
		newMasked.WriteString(cmtMasked[:startIdx])
		tmpMath := false
		for i := startIdx; i < len(cmt); i++ {
			ch := cmt[i]
			if ch == '`' {
				tmpMath = !tmpMath
			}
			if tmpMath || (i > 0 && ch == '_' && cmt[i-1] == '$') {
				newCmt.WriteByte(ch)
				newMasked.WriteByte(cmtMasked[i])
				continue
			}
			switch ch {
			case '|':
				ch = '/'
			case '<':
				ch = '{'
			case '>':
				ch = '}'
			case '_':
				ch = '-'
			}
			if strings.IndexByte("%#{}&^|<>_", ch) >= 0 {
				esc := r.AsciiToTt(string([]byte{ch}))
				newCmt.WriteString(esc)
				newMasked.WriteString(esc)
			} else {
				newCmt.WriteByte(ch)
				newMasked.WriteByte(cmtMasked[i])
			}
		}
		cmt = newCmt.String()
		cmtMasked = newMasked.String()
	}

	// Phase 4: HTML underscore handling (_italic_, a_sub, __ literal).
	if r.HtmlFlag && processUnderscores {
		pos0 := 0
		for pos0 < len(cmtMasked) {
			hitRel := strings.IndexByte(cmtMasked[pos0:], '_')
			if hitRel < 0 {
				break
			}
			hit := pos0 + hitRel
			pos1 := hit + 1

			if inHtmlTagRange(cmt, pos1) {
				pos0 = hit + 1
				continue
			}

			// Check token start for URL/mm prefix.
			ws := hit
			for ws > 0 && !isAsciiSpace(cmt[ws]) {
				ws--
			}
			tokStart := ws
			if isAsciiSpace(cmt[ws]) {
				tokStart = ws + 1
			}
			tokPrefix := cmt[tokStart:]
			if strings.HasPrefix(tokPrefix, "http://") ||
				strings.HasPrefix(tokPrefix, "https://") ||
				strings.HasPrefix(tokPrefix, "mm") {
				pos0 = hit + 1
				continue
			}

			// Double-underscore escape "__" -> "_".
			if hit+1 < len(cmt) && cmt[hit+1] == '_' {
				cmt = cmt[:hit+1] + cmt[hit+2:]
				cmtMasked = cmtMasked[:hit+1] + cmtMasked[hit+2:]
				pos0 = hit + 1
				continue
			}

			// Check subscript <nonws>_<nonws>.
			if hit > 0 &&
				!isAsciiSpace(cmt[hit-1]) &&
				strings.IndexByte(texOpeningPunct, cmt[hit-1]) < 0 {
				if hit+1 < len(cmt) &&
					!isAsciiSpace(cmt[hit+1]) &&
					strings.IndexByte(texClosingPunct, cmt[hit+1]) < 0 {
					endSub := hit + 1
					for endSub < len(cmt) {
						c := cmt[endSub]
						if isAsciiSpace(c) ||
							strings.IndexByte(texOpeningPunct, c) >= 0 ||
							strings.IndexByte(texClosingPunct, c) >= 0 {
							break
						}
						endSub++
					}
					const subOpen = "<SUB><FONT SIZE=\"-1\">"
					const subClose = "</FONT></SUB>"
					sub := cmt[hit+1 : endSub]
					subM := cmtMasked[hit+1 : endSub]
					cmt = cmt[:hit] + subOpen + sub + subClose + cmt[endSub:]
					cmtMasked = cmtMasked[:hit] + subOpen + subM + subClose + cmtMasked[endSub:]
					pos0 = hit + len(subOpen) + len(sub) + len(subClose)
					continue
				}
				pos0 = hit + 1
				continue
			}

			// Check italic _alphanum...alphanum_.
			if hit+1 >= len(cmt) || !isAsciiAlnum(cmt[hit+1]) {
				pos0 = hit + 1
				continue
			}
			closeRel := strings.IndexByte(cmtMasked[hit+1:], '_')
			if closeRel < 0 {
				break
			}
			closeHit := hit + 1 + closeRel
			if closeHit == 0 || !isAsciiAlnum(cmt[closeHit-1]) {
				pos0 = hit + 1
				continue
			}
			if closeHit+1 < len(cmt) && isAsciiAlnum(cmt[closeHit+1]) {
				pos0 = hit + 1
				continue
			}
			inner := cmt[hit+1 : closeHit]
			innerM := cmtMasked[hit+1 : closeHit]
			cmt = cmt[:hit] + "<I>" + inner + "</I>" + cmt[closeHit+1:]
			cmtMasked = cmtMasked[:hit] + "<I>" + innerM + "</I>" + cmtMasked[closeHit+1:]
			pos0 = hit + 3 + len(inner) + 4
		}
	}

	// Phase 5: Opening double quote -> ```` (becomes `` after math escape pass) for LaTeX.
	if !r.HtmlFlag {
		leftQuote := true
		var newCmt, newMasked strings.Builder
		newCmt.Grow(len(cmt) + 16)
		newMasked.Grow(len(cmtMasked) + 16)
		for i := 0; i < len(cmt); i++ {
			if cmtMasked[i] == '"' {
				if leftQuote {
					newCmt.WriteString("````")
					newMasked.WriteString("````")
				} else {
					newCmt.WriteByte(cmt[i])
					newMasked.WriteByte(cmtMasked[i])
				}
				leftQuote = !leftQuote
			} else {
				newCmt.WriteByte(cmt[i])
				newMasked.WriteByte(cmtMasked[i])
			}
		}
		cmt = newCmt.String()
		cmtMasked = newMasked.String()
	}

	// Phase 6: Bibliography hyperlinks in HTML mode.
	if r.HtmlFlag && processBibrefs {
		storedTags := &r.HtmlBibTags
		bibFileName := r.HtmlBibliography
		if r.ShowStatement >= r.ExtHtmlStmt && r.ShowStatement < r.MathboxStmt {
			storedTags = &r.ExtHtmlBibTags
			bibFileName = r.ExtHtmlBibliography
		}

		pos0 := 0
		for pos0 < len(cmtMasked) {
			openRel := strings.IndexByte(cmtMasked[pos0:], '[')
			if openRel < 0 {
				break
			}
			openBr := pos0 + openRel

			// Escape double "[[" -> "[".
			if openBr+1 < len(cmtMasked) && cmtMasked[openBr+1] == '[' {
				cmt = cmt[:openBr] + cmt[openBr+1:]
				cmtMasked = cmtMasked[:openBr] + cmtMasked[openBr+1:]
				pos0 = openBr + 1
				continue
			}

			closeRel := strings.IndexByte(cmtMasked[openBr+1:], ']')
			if closeRel < 0 {
				break
			}
			closeBr := openBr + 1 + closeRel

			bibTag := cmtMasked[openBr : closeBr+1]
			if indexFirstByteOf(bibTag, " \n\r\t\f") >= 0 {
				pos0 = openBr + 1
				continue
			}

			if fileCheck && *storedTags == "" {
				var contents string
				ok := false
				if bibFileName != "" {
					if !errorsOnly {
						r.io.Print("Reading HTML bibliographic tags from file \"%s\"...\n", bibFileName)
					}
					contents, ok = r.io.ReadFileToString(bibFileName, false)
				}
				if !ok {
					if bibFileName != "" {
						r.io.PrintLongLine(
							"?Warning: Couldn't open or read the file \""+bibFileName+
								"\".  The bibliographic hyperlinks will not be checked for correctness."+
								"  The first one is \""+bibTag+
								"\" in the comment for statement \""+curStmtLabel+"\".",
							"", " ")
					} else {
						r.io.PrintLongLine(
							"?Warning: There is no bibliography, so bibliographic hyperlinks will not be"+
								" checked for correctness.  The first one is \""+bibTag+
								"\" in the comment for statement \""+curStmtLabel+"\".",
							"", " ")
					}
					returnVal = true
					*storedTags = "?"
				} else {
					compact := Edit(contents, EditDiscardAllBlanks)
					compactUpper := Edit(compact, EditUpperCase)
					seen := make(map[string]struct{})
					var tagsBuf strings.Builder
					hp := 0
					for {
						hitRel := strings.Index(compactUpper[hp:], "<ANAME=")
						if hitRel < 0 {
							break
						}
						hit := hp + hitRel
						nameStart := hit + 7
						if nameStart < len(compact) &&
							(compact[nameStart] == '\'' || compact[nameStart] == '"') {
							nameStart++
						}
						gtRel := strings.IndexByte(compact[nameStart:], '>')
						if gtRel < 0 {
							break
						}
						gtPos := nameStart + gtRel
						nameEnd := gtPos
						if nameEnd > nameStart &&
							(compact[nameEnd-1] == '\'' || compact[nameEnd-1] == '"') {
							nameEnd--
						}
						hp = gtPos + 1
						if nameEnd <= nameStart {
							continue
						}
						tagName := compact[nameStart:nameEnd]
						bracketed := "[" + tagName + "]"
						if _, dup := seen[bracketed]; dup {
							r.io.PrintLongLine(
								"?Error: There two occurrences of bibliographic reference \""+
									tagName+"\" in the file \""+bibFileName+"\".",
								"", " ")
							returnVal = true
						} else {
							seen[bracketed] = struct{}{}
						}
						tagsBuf.WriteString(bracketed)
					}
					if tagsBuf.Len() == 0 {
						*storedTags = "["
					} else {
						*storedTags = tagsBuf.String()
					}
				}
			}

			tagInner := bibTag[1 : len(bibTag)-1]
			if len(*storedTags) > 0 && (*storedTags)[0] == '[' {
				if !strings.Contains(*storedTags, bibTag) {
					r.io.PrintLongLine(
						"?Error: The bibliographic reference \""+bibTag+
							"\" in statement \""+curStmtLabel+
							"\" was not found as an <A NAME=\""+tagInner+
							"\"></A> anchor in the file \""+bibFileName+"\".",
						"", " ")
					returnVal = true
				}
			}

			var repBuf strings.Builder
			repBuf.Grow(len(bibFileName) + len(tagInner)*2 + 24)
			repBuf.WriteString("[<A HREF=\"")
			repBuf.WriteString(bibFileName)
			repBuf.WriteByte('#')
			repBuf.WriteString(tagInner)
			repBuf.WriteString("\">")
			repBuf.WriteString(tagInner)
			repBuf.WriteString("</A>]")
			replacement := repBuf.String()

			cmt = cmt[:openBr] + replacement + cmt[closeBr+1:]
			cmtMasked = cmtMasked[:openBr] + replacement + cmtMasked[closeBr+1:]
			pos0 = openBr + len(replacement)
		}
	}

	if len(cmt) != len(cmtMasked) {
		r.io.Bug(2334)
	}

	// Phase 7: Convert `...` and ~label into texDollarSubst m/l/n markers in linear time.
	{
		mode := byte('n')
		n := len(cmt)
		buf := make([]byte, 0, n+64)
		stripTrailingOpenSpace := func(allowBracket bool) {
			bl := len(buf)
			if bl >= 2 && buf[bl-1] == ' ' &&
				(buf[bl-2] == '(' || (allowBracket && buf[bl-2] == '[')) {
				buf = buf[:bl-1]
			} else if !allowBracket && bl >= 8 && buf[bl-1] == ' ' &&
				string(buf[bl-7:bl]) == "&quot; " {
				prev := buf[bl-8]
				if prev == '(' || prev == ' ' {
					buf = buf[:bl-1]
				}
			}
		}

		for i := 0; i < n; i++ {
			ch := cmt[i]

			if ch == '`' {
				if i+1 < n && cmt[i+1] == '`' {
					if processSymbols {
						buf = append(buf, '`')
						i++
						continue
					}
					buf = append(buf, '`')
					continue
				}
				if mode != 'm' {
					mode = 'm'
				} else {
					mode = 'n'
				}
				if processSymbols {
					if mode == 'm' {
						stripTrailingOpenSpace(false)
					}
					buf = append(buf, texDollarSubst, mode)
					if mode == 'n' {
						if i+2 < n && cmt[i+1] == ' ' &&
							strings.IndexByte(texClosingPunct, cmt[i+2]) >= 0 {
							i++
						} else if i+8 < n && cmt[i+1:i+8] == " &quot;" &&
							strings.IndexByte(texClosingPunct, cmt[i+8]) >= 0 {
							i++
						}
					}
				} else {
					buf = append(buf, '`')
				}
				continue
			}

			if ch == '~' && mode != 'm' {
				if (i+1 < n && cmt[i+1] == '~') || !processLabels {
					if processLabels {
						buf = append(buf, '~')
						i++
						continue
					}
					buf = append(buf, '~')
					continue
				}
				if mode != 'l' {
					mode = 'l'
					stripTrailingOpenSpace(true)
					buf = append(buf, texDollarSubst, 'l')
					for i+1 < n && isAsciiSpace(cmt[i+1]) {
						i++
					}
				} else {
					r.io.OutputToString = false
					r.io.PrintLongLine(
						"?Warning: There is a \"~\" inside of a label in the comment of statement \""+
							curStmtLabel+
							"\".  Use \"~~\" to escape \"~\" in an http reference.",
						"", " ")
					returnVal = true
					r.io.OutputToString = true
					mode = 'n'
					stripTrailingOpenSpace(true)
					buf = append(buf, texDollarSubst, 'n')
				}
				continue
			}

			if !processLabels && mode == 'l' {
				r.io.Bug(2344)
			}

			if (isAsciiSpace(ch) || ch == '<') && mode == 'l' {
				mode = 'n'
				buf = append(buf, texDollarSubst, 'n')
				if ch == ' ' && i+1 < n && strings.IndexByte(texClosingPunct, cmt[i+1]) >= 0 {
					continue
				}
				buf = append(buf, ch)
				continue
			}

			buf = append(buf, ch)
		}
		cmt = string(buf)
	}

	// Phase 8: Put <HTML> and </HTML> at beginning of line (when convertToHtml).
	if convertToHtml {
		ensureOwnLine := func(tag string) {
			searchPos := 0
			for {
				hitRel := strings.Index(cmt[searchPos:], tag)
				if hitRel < 0 {
					break
				}
				hit := searchPos + hitRel
				atLineStart := true
				back := hit
				for back > 0 {
					back--
					if cmt[back] == '\n' {
						break
					}
					if cmt[back] != ' ' && cmt[back] != '\t' && cmt[back] != '\r' && cmt[back] != '\f' {
						atLineStart = false
						break
					}
				}
				if hit == 0 || atLineStart {
					searchPos = hit + 1
					continue
				}
				cmt = cmt[:hit] + "\n" + cmt[hit:]
				searchPos = hit + 2
			}
		}
		ensureOwnLine("<HTML>")
		ensureOwnLine("</HTML>")
	}

	// Phase 9: Emit lines.
	r.io.OutputToString = true

	cmtPos := 0
	cmtLen := len(cmt)
	// Mirror C's `tmp` variable lifetime across `case 'l'` iterations (tests/underscores.html relies on this).
	var lastLabelPink string

	for {
		lineStart := cmtPos
		textMode := true
		lastLineFlag := false
		for {
			if cmtPos >= cmtLen {
				lastLineFlag = true
				break
			}
			if cmt[cmtPos] == '\n' && textMode {
				break
			}
			if cmt[cmtPos] == texDollarSubst && cmtPos+1 < cmtLen {
				if cmt[cmtPos+1] == ')' {
					r.io.Bug(2312)
					lastLineFlag = true
					break
				}
				cmtPos++
				if cmt[cmtPos] == 'm' || cmt[cmtPos] == 'l' {
					textMode = false
				}
				if cmt[cmtPos] == 'n' {
					textMode = true
				}
			}
			cmtPos++
		}

		sourceLine := cmt[lineStart:cmtPos]
		if cmtPos < cmtLen {
			cmtPos++
		}

		// Convert sections of sourceLine.
		var outputBuf strings.Builder
		outputBuf.Grow(len(sourceLine) + 32)
		src := sourceLine

		for {
			modeSection, mode := r.GetCommentModeSection(&src)
			if mode == 0 {
				break
			}
			var content string
			if len(modeSection) >= 2 {
				content = modeSection[2:]
			}

			switch mode {
			case 'n':
				if !errorsOnly {
					outputBuf.WriteString(content)
				}
			case 'l':
				if !processLabels {
					r.io.Bug(2345)
				}
				labelTrim := Edit(content, EditDiscardLeadingBlanks|EditDiscardTrailingBlanks|EditReduceBlanks)
				tmpStr := r.AsciiToTt(labelTrim)
				if tmpStr == "" {
					r.io.OutputToString = false
					r.io.PrintLongLine(
						"?Error: There is a \"~\" with no label in the comment of statement \""+
							curStmtLabel+
							"\".  Check that \"`\" inside of a math symbol is escaped with \"``\".",
						"", " ")
					returnVal = true
					r.io.OutputToString = true
				}

				if strings.HasPrefix(tmpStr, "http://") ||
					strings.HasPrefix(tmpStr, "https://") ||
					strings.HasPrefix(tmpStr, "mm") {
					if !errorsOnly {
						if r.HtmlFlag {
							outputBuf.WriteString("<A HREF=\"")
							outputBuf.WriteString(tmpStr)
							outputBuf.WriteString("\">")
							outputBuf.WriteString(tmpStr)
							outputBuf.WriteString("</A>")
							outputBuf.WriteString(lastLabelPink)
						} else {
							if tildeEsc := strings.Index(tmpStr, "\\char`\\~"); tildeEsc >= 0 {
								tmpStr = tmpStr[:tildeEsc] + tmpStr[tildeEsc+7:] // keep trailing '~'
							}
							outputBuf.WriteString("\\url{")
							outputBuf.WriteString(tmpStr)
							outputBuf.WriteByte('}')
							outputBuf.WriteString(lastLabelPink)
						}
					}
				} else {
					lblStmt := r.db.LookupLabel(tmpStr)
					if lblStmt < 0 {
						r.io.OutputToString = false
						r.io.PrintLongLine(
							"?Warning: The label token \""+tmpStr+
								"\" (referenced in comment of statement \""+curStmtLabel+
								"\") is not a $a or $p statement label.",
							"", " ")
						r.io.OutputToString = true
						returnVal = true
					}
					if !errorsOnly {
						if !r.HtmlFlag {
							outputBuf.WriteString("{\\tt ")
							outputBuf.WriteString(tmpStr)
							outputBuf.WriteByte('}')
						} else {
							lastLabelPink = ""
							if addColoredLabelNumber {
								lastLabelPink = r.PinkHTML(lblStmt)
							}
							if lblStmt < 0 {
								outputBuf.WriteString("<FONT COLOR=blue >")
								outputBuf.WriteString(tmpStr)
								outputBuf.WriteString("</FONT>")
								outputBuf.WriteString(lastLabelPink)
							} else {
								outputBuf.WriteString("<A HREF=\"")
								outputBuf.WriteString(tmpStr)
								outputBuf.WriteString(".html\">")
								outputBuf.WriteString(tmpStr)
								outputBuf.WriteString("</A>")
								outputBuf.WriteString(lastLabelPink)
							}
						}
					}
				}
			case 'm':
				if !processSymbols {
					r.io.Bug(2346)
				}
				texMath := r.AsciiMathToTex(content, r.ShowStatement)
				if !errorsOnly {
					if !r.HtmlFlag {
						outputBuf.WriteByte('$')
						outputBuf.WriteString(Edit(texMath, EditDiscardTrailingBlanks))
						outputBuf.WriteByte('$')
					} else {
						texMath = Edit(texMath, EditDiscardLeadingBlanks|EditDiscardTrailingBlanks)
						if r.AltHtmlFlag {
							outputBuf.WriteString("<SPAN ")
							outputBuf.WriteString(r.HtmlFont)
							outputBuf.WriteByte('>')
							outputBuf.WriteString(texMath)
							outputBuf.WriteString("</SPAN>")
						} else {
							outputBuf.WriteString(texMath)
						}
					}
				}
			}
		}

		if !errorsOnly {
			outputLine := Edit(outputBuf.String(), EditDiscardTrailingBlanks)

			if r.HtmlFlag {
				if outputLine == "" && !preformattedMode && convertToHtml {
					outputLine = "<P STYLE=\"margin-bottom:0em\">"
				}
				if convertToHtml {
					var found bool
					outputLine, found = replaceFirstFrom(outputLine, 0, "<HTML>", "")
					if found {
						preformattedMode = true
					}
					outputLine, found = replaceFirstFrom(outputLine, 0, "</HTML>", "")
					if found {
						preformattedMode = false
					}
				}
			} else {
				outputLine = strings.ReplaceAll(outputLine, "<PRE>", "\\begin{verbatim} ")
				outputLine = strings.ReplaceAll(outputLine, "</PRE>", "\\end{verbatim} ")
				outputLine = strings.ReplaceAll(outputLine, "<HTML>", "")
				outputLine = strings.ReplaceAll(outputLine, "</HTML>", "")
			}

			saveScreenWidth := r.io.ScreenWidth
			if preformattedMode {
				r.io.ScreenWidth = 50000
			}
			brk := "\\"
			if r.HtmlFlag {
				brk = "\""
			}
			r.io.PrintLongLine(outputLine, "", brk)
			r.io.ScreenWidth = saveScreenWidth
		}

		if lastLineFlag {
			break
		}
	}

	if !errorsOnly {
		if r.HtmlFlag {
			if convertToHtml {
				r.io.PrintRaw("\n")
			} else if r.io.PrintString.Len() > 0 {
				s := r.io.PrintString.String()
				n := len(s)
				if s[n-1] != '\n' {
					r.io.PrintRaw("\n")
				} else if n > 1 && s[n-2] == '\n' {
					r.io.PrintString.Reset()
					r.io.PrintString.WriteString(s[:n-1])
				}
			}
		} else if r.OldTexFlag {
			r.io.PrintRaw("\n")
		}
	}

	r.io.OutputToString = false
	if !errorsOnly {
		r.writeTex(r.io.PrintString.String())
	}
	r.io.PrintString.Reset()
	return returnVal
}

// PrintTexLongMath renders a long math expression / proof step to TexFile/TexWriter.
func (r *TexHtmlRenderer) PrintTexLongMath(mathString []TokenId, startPrefix, contPrefix string, hypStmt StmtId, indentationLevel int) {
	if !r.TexDefsRead {
		return
	}
	r.io.OutputToString = true

	tex := r.AsciiToTt(startPrefix)
	refType := byte('?')
	if dollarPos := strings.IndexByte(startPrefix, '$'); dollarPos >= 0 && dollarPos+1 < len(startPrefix) {
		refType = startPrefix[dollarPos+1]
	}

	var htmStep, htmStepTag, htmHyp, htmRef, htmLocLab string

	if r.HtmlFlag || !r.OldTexFlag {
		if startPrefix != "" {
			trimmed := Edit(startPrefix, EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks)
			field := 0
			p := 0
			for p < len(trimmed) {
				spRel := strings.IndexByte(trimmed[p:], ' ')
				if spRel < 0 {
					break
				}
				sp := p + spRel
				if field > 3 {
					r.io.Bug(2316)
				}
				tok := trimmed[p:sp]
				switch field {
				case 0:
					htmStep = tok
				case 1:
					htmHyp = tok
				case 2:
					htmRef = tok
				case 3:
					htmLocLab = tok
				}
				p = sp + 1
				field++
			}

			if field == 3 && len(htmRef) > 0 && htmRef[0] == '@' {
				htmLocLab = htmRef
				htmRef = htmHyp
				htmHyp = ""
			}

			if field < 3 {
				htmRef = htmHyp
				htmHyp = ""
				if !r.HtmlFlag && strings.IndexByte(htmRef, '=') >= 0 {
					r.io.Bug(2342)
				}
			}
		}
	}

	var texLine string
	if !r.HtmlFlag {
		if r.OldTexFlag {
			for len(tex) > texTrimThreshold {
				bs := strings.LastIndexByte(tex, '\\')
				if bs < 0 {
					break
				}
				texLine = "\\m{\\mbox{\\tt" + tex[bs+1:] + "}}" + texLine
				tex = tex[:bs]
			}
			r.io.PrintLongLine("\\setbox\\startprefix=\\hbox{\\tt "+tex+"}", "", "\\")
			contTex := r.AsciiToTt(contPrefix)
			r.io.PrintLongLine("\\setbox\\contprefix=\\hbox{\\tt "+contTex+"}", "", "\\")
			r.io.PrintRaw("\\startm\n")
		}
	} else if startPrefix != "" {
		if htmHyp == "" {
			htmHyp = "&nbsp;"
		}
		htmStepTag = "<A NAME=\"" + htmStep + "\"></A>"

		if htmHyp != "&nbsp;" {
			var linkedHyp strings.Builder
			linkedHyp.Grow(len(htmHyp) * 4)
			p := 0
			for p < len(htmHyp) {
				commaRel := strings.IndexByte(htmHyp[p:], ',')
				end := len(htmHyp)
				if commaRel >= 0 {
					end = p + commaRel
				}
				part := htmHyp[p:end]
				linkedHyp.WriteString("<A HREF=\"#")
				linkedHyp.WriteString(part)
				linkedHyp.WriteString("\">")
				linkedHyp.WriteString(part)
				linkedHyp.WriteString("</A>")
				if commaRel < 0 {
					break
				}
				linkedHyp.WriteString(", ")
				p = end + 1
			}
			htmHyp = linkedHyp.String()
		}

		if refType == 'e' || refType == 'f' {
			r.io.PrintLongLine("<TR ALIGN=LEFT><TD>"+htmStep+"</TD><TD>"+htmHyp+"</TD><TD>"+
				htmRef+"</TD><TD>"+htmStepTag, "", "\"")
		} else if hypStmt <= 0 {
			r.io.PrintLongLine("<TR ALIGN=LEFT><TD>"+htmStep+"</TD><TD>"+htmHyp+
				"</TD><TD><A HREF=\""+htmRef+".html\">"+htmRef+"</A></TD><TD>"+htmStepTag, "", "\"")
		} else {
			pink := r.PinkHTML(hypStmt)
			descr := Edit(r.db.GetDescription(hypStmt), EditDiscardCtrl|EditReduceBlanks)
			if len(descr) > texMaxDescrLen {
				cut := texMaxDescrLen - 3
				for cut > 0 && descr[cut] != ' ' {
					cut--
				}
				descr = descr[:cut] + "..."
			}
			if strings.IndexByte(descr, '"') >= 0 {
				descr = strings.ReplaceAll(descr, "\"", "'")
			}
			r.io.PrintLongLine("<TR ALIGN=LEFT><TD>"+htmStep+"</TD><TD>"+htmHyp+
				"</TD><TD><A HREF=\""+htmRef+".html\" TITLE=\""+descr+"\">"+
				htmRef+"</A>"+pink+"</TD><TD>"+htmStepTag, "", "\"")
		}

		var indentSpan strings.Builder
		indentSpan.Grow(indentationLevel*2 + 32)
		indentSpan.WriteString("<SPAN CLASS=i>")
		for i := 0; i < indentationLevel; i++ {
			indentSpan.WriteString(". ")
		}
		indentSpan.WriteString(FormatInt(int64(indentationLevel + texIndentationOffset)))
		indentSpan.WriteString("</SPAN>")
		r.io.PrintLongLine(indentSpan.String(), "", "\"")
	}

	texLine += r.GetTexLongMath(mathString, hypStmt)

	if !r.HtmlFlag {
		if !r.OldTexFlag {
			var texFullBuf strings.Builder
			texFullBuf.Grow(len(texLine) + 128)
			texFullBuf.WriteString("  ")
			if htmStep != "1" {
				texFullBuf.WriteString("\\\\ ")
			}
			texFullBuf.WriteString(htmStep)
			texFullBuf.WriteString(" && ")
			if refType == 'e' || refType == 'f' {
				texFullBuf.WriteString(" & ")
				texFullBuf.WriteString(texLine)
				texFullBuf.WriteString("&\\text{Hyp~")
				dotPos := Instr(1, htmRef, ".")
				texFullBuf.WriteString(Right(htmRef, dotPos+1))
				texFullBuf.WriteString("}\\notag%")
				texFullBuf.WriteString(htmRef)
			} else {
				if htmLocLab != "" {
					texFullBuf.WriteString(htmLocLab)
					texFullBuf.WriteString("\\ ")
				}
				texFullBuf.WriteString(" & ")
				texFullBuf.WriteString(texLine)
				texFullBuf.WriteString("&(")
				if len(htmRef) > 0 && htmRef[0] != '@' {
					texFullBuf.WriteString("\\mbox{\\ref{eq:")
					texFullBuf.WriteString(htmRef)
					texFullBuf.WriteString("}}")
				} else {
					texFullBuf.WriteString(htmRef)
				}
				if htmHyp != "" {
					texFullBuf.WriteByte(',')
					texFullBuf.WriteString(htmHyp)
				}
				texFullBuf.WriteString(")\\notag")
			}

			// Prevent line breaking inside unescaped { ... } scopes.
			tb := []byte(texFullBuf.String())
			depth := 0
			for j := 1; j < len(tb); j++ {
				if tb[j] == '{' && tb[j-1] != '\\' {
					depth++
				}
				if tb[j] == '}' && tb[j-1] != '\\' {
					depth--
				}
				if tb[j] == ' ' && depth > 0 {
					tb[j] = QuotedSpace
				}
			}
			r.io.PrintLongLine(string(tb), "    \\notag \\\\ && & \\qquad ", " ")
		} else {
			r.io.PrintLongLine(texLine, "", "\\")
			r.io.PrintRaw("\\endm\n")
		}
	} else {
		texLine += "</TD></TR>"
		r.io.PrintLongLine(texLine, "", "\"")
	}

	r.io.OutputToString = false
	r.writeTex(r.io.PrintString.String())
	r.io.PrintString.Reset()
}

// PrintTexTrailer outputs LaTeX or HTML page trailer to TexFile/TexWriter and flushes.
func (r *TexHtmlRenderer) PrintTexTrailer(texTrailerFlag bool) {
	if !texTrailerFlag {
		return
	}
	r.io.OutputToString = true
	if !r.HtmlFlag {
		r.io.PrintString.Reset()
		r.io.PrintRaw("\\end{document}\n")
	} else {
		r.io.PrintRaw("</TABLE></CENTER>\n")
		r.io.PrintRaw("<TABLE BORDER=0 WIDTH=\"100%\">\n")
		r.io.PrintRaw("<TR><TD WIDTH=\"25%\">&nbsp;</TD>\n")
		r.io.PrintRaw("<TD ALIGN=CENTER VALIGN=BOTTOM>\n")
		r.io.PrintRaw("<FONT SIZE=-2 FACE=sans-serif>\n")
		r.io.PrintRaw("Copyright terms:\n")
		r.io.PrintRaw("<A HREF=\"../copyright.html#pd\">Public domain</A>\n")
		r.io.PrintRaw("</FONT></TD><TD ALIGN=RIGHT VALIGN=BOTTOM WIDTH=\"25%\">\n")
		r.io.PrintRaw("<FONT SIZE=-2 FACE=sans-serif>\n")
		r.io.PrintRaw("<A HREF=\"http://validator.w3.org/check?uri=referer\">\n")
		r.io.PrintRaw("W3C validator</A>\n")
		r.io.PrintRaw("</FONT></TD></TR></TABLE>\n")
		r.io.PrintRaw("</BODY></HTML>\n")
	}
	r.io.OutputToString = false
	r.writeTex(r.io.PrintString.String())
	r.io.PrintString.Reset()
	r.FlushTex()
}

// WriteTheoremList implements the WRITE THEOREM_LIST / THEOREMS_PER_PAGE command.
func (r *TexHtmlRenderer) WriteTheoremList(theoremsPerPage int, showLemmas, noVersioning bool) {
	totalStmts := r.db.NumStatements
	stmtNmbr := make([]StmtId, 1, totalStmts+1) // 1-indexed
	for s := StmtId(1); s <= totalStmts; s++ {
		t := r.db.Statements[s].Type
		if t == StmtA || t == StmtP {
			stmtNmbr = append(stmtNmbr, s)
		}
	}
	assertions := len(stmtNmbr) - 1
	if assertions != int(r.db.StmtMeta[totalStmts].PinkNumber) {
		r.io.Bug(2328)
	}

	hdrSize := int(totalStmts) + 1
	hugeHdrs := make([]string, hdrSize)
	bigHdrs := make([]string, hdrSize)
	smallHdrs := make([]string, hdrSize)
	tinyHdrs := make([]string, hdrSize)
	hugeComments := make([]string, hdrSize)
	bigComments := make([]string, hdrSize)
	smallComments := make([]string, hdrSize)
	tinyComments := make([]string, hdrSize)

	pages := ((assertions - 1) / theoremsPerPage) + 1
	titleAbbrOnly := extractUpperAbbr(r.HtmlTitle)

	for page := 0; page <= pages; page++ {
		pageSuffix := ""
		if page > 0 {
			pageSuffix = FormatInt(int64(page))
		}
		outputFileName := "mmtheorems" + pageSuffix + ".html"
		r.io.Print("Creating %s\n", outputFileName)
		outFp := r.io.FSafeOpen(outputFileName, "w", noVersioning)
		if outFp == nil {
			return
		}
		outBw := bufio.NewWriterSize(outFp, texWriterBufSize)

		r.io.OutputToString = true
		r.io.PrintRaw("<!DOCTYPE HTML PUBLIC \"-//W3C//DTD HTML 4.01 Transitional//EN\"\n")
		r.io.PrintRaw("    \"http://www.w3.org/TR/html4/loose.dtd\">\n")
		r.io.PrintRaw("<HTML LANG=\"EN-US\">\n")
		r.io.PrintRaw("<HEAD>\n")
		r.io.PrintRaw("<META HTTP-EQUIV=\"Content-Type\" CONTENT=\"text/html; charset=iso-8859-1\">\n")
		r.io.PrintRaw("<META NAME=\"viewport\" CONTENT=\"width=device-width, initial-scale=1.0\">\n")
		r.io.PrintRaw("<STYLE TYPE=\"text/css\">\n")
		r.io.PrintRaw("<!--\n")
		r.io.PrintRaw("img { margin-bottom: -4px }\n")
		r.io.PrintRaw(".r { font-family: \"Arial Narrow\";\n")
		r.io.PrintRaw("     font-size: x-small;\n")
		r.io.PrintRaw("   }\n")
		r.io.PrintRaw("-->\n")
		r.io.PrintRaw("</STYLE>\n")
		r.io.PrintLongLine(r.HtmlCSS, "", " ")

		titlePage := "TOC of Theorem List"
		bannerSub := "Table of Contents"
		if page > 0 {
			titlePage = "P. " + FormatInt(int64(page)) + " of Theorem List"
			bannerSub = "p. " + FormatInt(int64(page)) + " of " + FormatInt(int64(pages))
		}
		r.io.PrintLongLine("<TITLE>"+titlePage+" - "+r.HtmlTitle+"</TITLE>", "", "\"")
		r.io.PrintRaw("<LINK REL=\"shortcut icon\" HREF=\"favicon.ico\" TYPE=\"image/x-icon\">\n")
		r.io.PrintRaw("<STYLE TYPE=\"text/css\">\n")
		r.io.PrintRaw("<!--\n")
		r.io.PrintRaw("img { margin-bottom: -4px }\n")
		r.io.PrintRaw("-->\n")
		r.io.PrintRaw("</STYLE>\n")
		r.io.PrintRaw("</HEAD>\n")
		r.io.PrintRaw("<BODY BGCOLOR=\"#FFFFFF\">\n")
		r.io.PrintRaw("<TABLE BORDER=0 WIDTH=\"100%\"><TR>\n")
		r.io.PrintRaw("<TD ALIGN=LEFT VALIGN=TOP WIDTH=\"25%\"\n")
		r.io.PrintLongLine("ROWSPAN=2>"+r.HtmlHome+"</TD>", "", "\"")
		r.io.PrintLongLine("<TD NOWRAP ALIGN=CENTER ROWSPAN=2><FONT SIZE=\"+3\" COLOR="+
			GreenTitleColor+"><B>"+r.HtmlTitle+
			"</B></FONT><BR><FONT SIZE=\"+2\" COLOR="+
			GreenTitleColor+"><B>Theorem List ("+bannerSub+")</B></FONT>", "", "\"")
		r.io.PrintRaw("</TD><TD NOWRAP ALIGN=RIGHT VALIGN=TOP WIDTH=\"25%\"><FONT\n")
		r.io.PrintRaw(" SIZE=-1 FACE=sans-serif>\n")

		var prevNum string
		if page > 0 {
			if page-1 > 0 {
				prevNum = FormatInt(int64(page - 1))
			}
		} else if pages > 0 {
			prevNum = FormatInt(int64(pages))
		}
		var nextNum string
		if page < pages {
			nextNum = FormatInt(int64(page + 1))
		}
		prevText := "&lt; Wrap"
		if page > 0 {
			prevText = "&lt; Previous"
		}
		nextText := "Wrap &gt;"
		if page < pages {
			nextText = "Next &gt;"
		}
		prevNextLinks := "<A HREF=\"mmtheorems" + prevNum + ".html\">" + prevText +
			"</A>&nbsp;&nbsp;<A HREF=\"mmtheorems" + nextNum + ".html\">" + nextText + "</A>"
		r.io.PrintLongLine(prevNextLinks, " ", "\"")

		if r.HtmlDir != "" {
			if r.AltHtmlFlag {
				r.io.PrintRaw("</FONT></TD></TR><TR><TD ALIGN=RIGHT><FONT FACE=sans-serif\n")
				r.io.PrintRaw("SIZE=-2>Bad symbols? Try the\n")
				r.io.Print("<BR><A HREF=\"%s%s\">GIF\n", r.HtmlDir, outputFileName)
				r.io.PrintRaw("version</A>.</FONT></TD>\n")
			} else {
				r.io.PrintRaw("</FONT></TD></TR><TR><TD ALIGN=RIGHT><FONT FACE=sans-serif\n")
				r.io.PrintRaw("SIZE=-2>Browser slow? Try the\n")
				r.io.Print("<BR><A HREF=\"%s%s\">Unicode\n", r.AltHtmlDir, outputFileName)
				r.io.PrintRaw("version</A>.</FONT></TD>\n")
			}
		}

		r.io.PrintRaw("<TR>\n")
		r.io.PrintRaw("<TD COLSPAN=3 ALIGN=LEFT VALIGN=TOP><FONT SIZE=-2 FACE=sans-serif>\n")
		r.io.PrintRaw("<BR>\n")
		r.io.PrintRaw("<A HREF=\"../mm.html\">Mirrors</A>\n")
		r.io.PrintRaw("&nbsp;&gt;&nbsp;<A HREF=\"../index.html\">\n")
		r.io.PrintRaw("Metamath Home Page</A>\n")
		r.io.Print("&nbsp;&gt;&nbsp;<A HREF=\"%s\">\n", r.HtmlBibliography)
		r.io.Print("%s Home Page</A>\n", titleAbbrOnly)
		if page != 0 {
			r.io.PrintRaw("&nbsp;&gt;&nbsp;<A HREF=\"mmtheorems.html\">\n")
			r.io.PrintRaw("Theorem List Contents</A>\n")
		} else {
			r.io.PrintRaw("&nbsp;&gt;&nbsp;\n")
			r.io.PrintRaw("Theorem List Contents\n")
		}
		if r.MathboxStmt < totalStmts+1 {
			r.io.PrintRaw("&nbsp;&gt;&nbsp;<A HREF=\"mmrecent.html\">\n")
			r.io.PrintRaw("Recent Proofs</A>\n")
		}
		r.io.Print("&nbsp; &nbsp; &nbsp; <B><FONT COLOR=%s>\n", GreenTitleColor)
		r.io.PrintRaw("This page:</FONT></B> \n")
		if page == 0 {
			r.io.PrintRaw("&nbsp;<A HREF=\"#mmdtoc\">Detailed Table of Contents</A>&nbsp;\n")
		}
		r.io.PrintRaw("<A HREF=\"#mmpglst\">Page List</A>\n")
		r.io.PrintRaw("</FONT>\n")
		r.io.PrintRaw("</TD>\n")
		r.io.PrintRaw("</TR></TABLE>\n")
		r.io.PrintRaw("<HR NOSHADE SIZE=1>\n")

		_, _ = outBw.WriteString(r.io.PrintString.String())
		r.io.PrintString.Reset()
		r.io.OutputToString = false

		if page == 0 {
			// Table of Contents: pass 1 = summary, pass 2 = detail.
			for passNumber := 1; passNumber <= 2; passNumber++ {
				if passNumber == 1 {
					_, _ = outBw.WriteString("<P><CENTER><B>Table of Contents Summary</B></CENTER>\n")
				} else {
					_, _ = outBw.WriteString("<P><CENTER><A NAME=\"mmdtoc\"></A><B>Detailed Table of Contents</B><BR>\n")
					_, _ = outBw.WriteString("<B>(* means the section header has a description)</B></CENTER>\n")
				}

				partCntr := 0
				sectionCntr := 0
				subsectionCntr := 0
				subsubsectionCntr := 0

				for stmt := StmtId(1); stmt <= totalStmts; stmt++ {
					st := r.db.Statements[stmt].Type
					if st != StmtP && st != StmtA {
						continue
					}
					anchorDone := false
					hTitle, bTitle, sTitle, tTitle, hCmt, bCmt, sCmt, tCmt, _ :=
						r.GetSectionHeadings(stmt, false, false)
					if hTitle == "" && bTitle == "" && sTitle == "" && tTitle == "" {
						continue
					}

					meta := &r.db.StmtMeta[stmt]
					pnum := ((int(meta.PinkNumber) - 1) / theoremsPerPage) + 1
					thmLink := "mmtheorems" + FormatInt(int64(pnum)) + ".html#mm" + FormatInt(int64(meta.PinkNumber))
					pink := r.PinkHTML(stmt)

					r.io.OutputToString = true

					if hTitle != "" {
						partCntr++
						sectionCntr = 0
						subsectionCntr = 0
						subsubsectionCntr = 0
						partStr := FormatInt(int64(partCntr))
						hTitle = "PART " + partStr + "&nbsp;&nbsp;" + hTitle
						var marker, anchor string
						if hCmt != "" && passNumber == 2 {
							marker = "*"
							if !anchorDone {
								anchor = "<A NAME=\"" + meta.LabelName + "\"></A>&#8203;"
								anchorDone = true
							}
						}
						var line strings.Builder
						if passNumber == 2 {
							line.WriteString("<A NAME=\"dtl:" + partStr + "\"></A>&#8203;")
						}
						if stmt == r.MathboxStmt && bTitle == "" && passNumber == 1 {
							line.WriteString("<A NAME=\"sandbox:bighdr\"></A>&#8203;")
						}
						line.WriteString(anchor)
						line.WriteString("<A HREF=\"")
						if passNumber == 1 {
							line.WriteString("#dtl:" + partStr)
						} else {
							line.WriteString(thmLink + "h")
						}
						line.WriteString("\"><B>")
						line.WriteString(marker)
						line.WriteString(hTitle)
						line.WriteString("</B></A><BR>")
						r.io.PrintLongLine(line.String(), " ", "\"")
						if passNumber == 2 {
							hugeHdrs[stmt] = hTitle
							hugeComments[stmt] = hCmt
						}
					}

					if bTitle != "" {
						sectionCntr++
						subsectionCntr = 0
						subsubsectionCntr = 0
						secID := FormatInt(int64(partCntr)) + "." + FormatInt(int64(sectionCntr))
						bTitle = secID + "&nbsp;&nbsp;" + bTitle
						var marker, anchor string
						if bCmt != "" && passNumber == 2 {
							marker = "*"
							if !anchorDone {
								anchor = "<A NAME=\"" + meta.LabelName + "\"></A>&#8203;"
								anchorDone = true
							}
						}
						var line strings.Builder
						line.WriteString("&nbsp; &nbsp; &nbsp; ")
						if passNumber == 2 {
							line.WriteString("<A NAME=\"dtl:" + secID + "\"></A>&#8203;")
						}
						if stmt == r.MathboxStmt && passNumber == 1 {
							line.WriteString("<A NAME=\"sandbox:bighdr\"></A>&#8203;")
						}
						line.WriteString(anchor)
						line.WriteString("<A HREF=\"")
						if passNumber == 1 {
							line.WriteString("#dtl:" + secID)
						} else {
							line.WriteString(thmLink + "b")
						}
						line.WriteString("\"><B>")
						line.WriteString(marker)
						line.WriteString(bTitle)
						line.WriteString("</B></A><BR>")
						r.io.PrintLongLine(line.String(), " ", "\"")
						if passNumber == 2 {
							bigHdrs[stmt] = bTitle
							bigComments[stmt] = bCmt
						}
					}

					if sTitle != "" && passNumber == 2 {
						subsectionCntr++
						subsubsectionCntr = 0
						sTitle = FormatInt(int64(partCntr)) + "." + FormatInt(int64(sectionCntr)) + "." +
							FormatInt(int64(subsectionCntr)) + "&nbsp;&nbsp;" + sTitle
						var marker, anchor string
						if sCmt != "" {
							marker = "*"
							if !anchorDone {
								anchor = "<A NAME=\"" + meta.LabelName + "\"></A>&#8203;"
								anchorDone = true
							}
						}
						r.io.PrintLongLine("&nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; "+anchor+
							"<A HREF=\""+thmLink+"s\">"+marker+sTitle+
							"</A> &nbsp; <A HREF=\""+meta.LabelName+".html\">"+
							meta.LabelName+"</A>"+pink+"<BR>", " ", "\"")
						smallHdrs[stmt] = sTitle
						smallComments[stmt] = sCmt
					}

					if tTitle != "" && passNumber == 2 {
						subsubsectionCntr++
						tTitle = FormatInt(int64(partCntr)) + "." + FormatInt(int64(sectionCntr)) + "." +
							FormatInt(int64(subsectionCntr)) + "." + FormatInt(int64(subsubsectionCntr)) +
							"&nbsp;&nbsp;" + tTitle
						var marker, anchor string
						if tCmt != "" {
							marker = "*"
							if !anchorDone {
								anchor = "<A NAME=\"" + meta.LabelName + "\"></A> &#8203;"
								anchorDone = true
							}
						}
						r.io.PrintLongLine("&nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; &nbsp; "+anchor+
							"<A HREF=\""+thmLink+"s\">"+marker+tTitle+
							"</A> &nbsp; <A HREF=\""+meta.LabelName+".html\">"+meta.LabelName+
							"</A>"+pink+"<BR>", " ", "\"")
						tinyHdrs[stmt] = tTitle
						tinyComments[stmt] = tCmt
					}

					_, _ = outBw.WriteString(r.io.PrintString.String())
					r.io.PrintString.Reset()
					r.io.OutputToString = false
				}
				_, _ = outBw.WriteString("<HR NOSHADE SIZE=1>\n")
			}
		} else {
			// Theorem list page (page >= 1).
			r.io.OutputToString = true
			r.io.PrintRaw("<A NAME=\"mmstmtlst\"></A>\n")
			if r.ExtHtmlStmt < r.MathboxStmt {
				r.io.PrintRaw("<P>\n")
				r.io.PrintRaw("<CENTER><TABLE CELLSPACING=0 CELLPADDING=5\n")
				r.io.PrintRaw("SUMMARY=\"Color key\"><TR>\n\n")
				r.io.PrintRaw("<TD>Color key:&nbsp;&nbsp;&nbsp;</TD>\n")
				r.io.Print("<TD BGCOLOR=%s NOWRAP><A\n", MintBackgroundColor)
				r.io.PrintRaw("HREF=\"mmset.html\"><IMG SRC=\"mm.gif\" BORDER=0\n")
				r.io.PrintRaw("ALT=\"Metamath Proof Explorer\" HEIGHT=32 WIDTH=32\n")
				r.io.PrintRaw("ALIGN=MIDDLE> &nbsp;Metamath Proof Explorer</A>\n")
				extPink := int(r.db.StmtMeta[r.ExtHtmlStmt].PinkNumber)
				if extPink <= 0 {
					r.io.Bug(2332)
				}
				r.io.PrintLongLine("<BR>("+r.PinkRangeHTML(stmtNmbr[1], stmtNmbr[extPink-1])+")", " ", "\"")
				r.io.PrintRaw("</TD>\n\n<TD WIDTH=10>&nbsp;</TD>\n\n")

				r.io.Print("<TD BGCOLOR=%s NOWRAP><A\n", PurplishBiblioColor)
				r.io.PrintRaw(" HREF=\"mmhil.html\"><IMG SRC=\"atomic.gif\"\n")
				r.io.PrintRaw("BORDER=0 ALT=\"Hilbert Space Explorer\" HEIGHT=32 WIDTH=32 ALIGN=MIDDLE>\n")
				r.io.PrintRaw("&nbsp;Hilbert Space Explorer</A>\n")
				mbPink := int(r.db.StmtMeta[r.MathboxStmt].PinkNumber)
				if mbPink <= 0 {
					r.io.Bug(2333)
				}
				r.io.PrintLongLine("<BR>("+r.PinkRangeHTML(r.ExtHtmlStmt, stmtNmbr[mbPink-1])+")", " ", "\"")
				r.io.PrintRaw("</TD>\n\n<TD WIDTH=10>&nbsp;</TD>\n\n")

				r.io.Print("<TD BGCOLOR=%s NOWRAP><A\n", SandboxColor)
				r.io.PrintRaw(" HREF=\"mathbox.html\"><IMG SRC=\"_sandbox.gif\"\n")
				r.io.PrintRaw("BORDER=0 ALT=\"Users' Mathboxes\" HEIGHT=32 WIDTH=32 ALIGN=MIDDLE>\n")
				r.io.PrintRaw("&nbsp;Users' Mathboxes</A>\n")
				r.io.PrintLongLine("<BR>("+r.PinkRangeHTML(r.MathboxStmt, stmtNmbr[assertions])+")", " ", "\"")
				r.io.PrintRaw("</TD>\n\n<TD WIDTH=10>&nbsp;</TD>\n\n")
				r.io.PrintRaw("</TR></TABLE></CENTER>\n")
			}
			_, _ = outBw.WriteString(r.io.PrintString.String())
			r.io.PrintString.Reset()

			r.io.PrintRaw("\n<P><CENTER>\n")
			r.io.Print("<TABLE BORDER CELLSPACING=0 CELLPADDING=3 BGCOLOR=%s\n", MintBackgroundColor)
			r.io.Print("SUMMARY=\"Theorem List for %s\">\n", r.HtmlTitle)

			firstA := (page-1)*theoremsPerPage + 1
			lastA := page * theoremsPerPage
			if lastA > assertions {
				lastA = assertions
			}
			p1 := r.PinkHTML(stmtNmbr[firstA])
			p2 := r.PinkHTML(stmtNmbr[lastA])
			if len(p1) >= len(PinkNBSP) {
				p1 = p1[len(PinkNBSP):]
			}
			if len(p2) >= len(PinkNBSP) {
				p2 = p2[len(PinkNBSP):]
			}
			r.io.PrintLongLine("<CAPTION><B>Theorem List for "+r.HtmlTitle+" - </B>"+p1+
				"<B>-</B>"+p2+" &nbsp; *Has distinct variable group(s)</CAPTION>", " ", "\"")
			r.io.PrintRaw("\n<TR><TH>Type</TH><TH>Label</TH><TH>Description</TH></TR>\n")
			r.io.PrintRaw("<TR><TH COLSPAN=3>Statement</TH></TR>\n\n")
			r.io.PrintRaw("<TR BGCOLOR=white><TD COLSPAN=3><FONT SIZE=-3>&nbsp;</FONT></TD></TR>\n\n")
			_, _ = outBw.WriteString(r.io.PrintString.String())
			r.io.PrintString.Reset()
			r.io.OutputToString = false

			emitSectionBanner := func(s StmtId, hdr, cmt, anchorSuffix string, bigFont bool) {
				if hdr == "" {
					return
				}
				r.io.OutputToString = true
				pink := r.db.StmtMeta[s].PinkNumber
				tagOpen := "<B>"
				tagClose := "</B>"
				if bigFont {
					tagOpen = "<FONT SIZE=\"+1\"><B>"
					tagClose = "</B></FONT>"
				}
				r.io.PrintLongLine("<TR BGCOLOR=\"#FFFFF2\"><TD COLSPAN=3><CENTER>"+tagOpen+
					"<A NAME=\"mm"+FormatInt(int64(pink))+anchorSuffix+"\"></A>"+
					hdr+tagClose+"</CENTER>", " ", "\"")
				if cmt != "" {
					r.io.PrintRaw("<P STYLE=\"margin-bottom:0em\">\n")
					r.io.OutputToString = false
					_, _ = outBw.WriteString(r.io.PrintString.String())
					r.io.PrintString.Reset()
					r.ShowStatement = s
					r.TexFile = outFp
					r.TexWriter = outBw
					r.PrintTexComment(cmt, false, HtmlProcessEverything, true)
					r.TexFile = nil
					r.TexWriter = nil
					r.io.OutputToString = true
				}
				r.io.PrintRaw("</TD></TR>\n")
				r.io.PrintLongLine("<TR BGCOLOR=white><TD COLSPAN=3><FONT SIZE=-3>&nbsp;</FONT></TD></TR>", " ", "\"")
				_, _ = outBw.WriteString(r.io.PrintString.String())
				r.io.PrintString.Reset()
				r.io.OutputToString = false
			}

			for a := firstA; a <= lastA; a++ {
				s := stmtNmbr[a]
				meta := &r.db.StmtMeta[s]
				st := r.db.Statements[s].Type

				var typeLabel string
				if st == StmtP {
					typeLabel = "Theorem"
				} else if strings.HasPrefix(meta.LabelName, "ax-") {
					typeLabel = "<B><FONT COLOR=red>Axiom</FONT></B>"
				} else if strings.HasPrefix(meta.LabelName, "df-") {
					typeLabel = "<B><FONT COLOR=blue>Definition</FONT></B>"
				} else {
					typeLabel = "<B><FONT COLOR=\"#00CC00\">Syntax</FONT></B>"
				}

				descr := r.db.GetDescription(s)
				pink := r.PinkHTML(s)

				_ = outBw.WriteByte('\n')
				emitSectionBanner(s, hugeHdrs[s], hugeComments[s], "h", true)
				emitSectionBanner(s, bigHdrs[s], bigComments[s], "b", true)
				emitSectionBanner(s, smallHdrs[s], smallComments[s], "s", false)
				emitSectionBanner(s, tinyHdrs[s], tinyComments[s], "s", false)

				var rowBg string
				if s >= r.ExtHtmlStmt && s < r.MathboxStmt {
					rowBg = " BGCOLOR=" + PurplishBiblioColor
				} else if s >= r.MathboxStmt {
					rowBg = " BGCOLOR=" + SandboxColor
				}

				disjMark := ""
				if r.db.Statements[s].ReqDisjLen > 0 {
					disjMark = "*"
				}

				r.io.OutputToString = true
				r.io.PrintLongLine("<TR"+rowBg+"><TD NOWRAP>"+typeLabel+
					"</TD><TD ALIGN=CENTER><A HREF=\""+meta.LabelName+".html\">"+
					meta.LabelName+"</A>"+pink+disjMark+
					"</TD><TD ALIGN=LEFT><A NAME=\""+meta.LabelName+"\"></A>", " ", "\"")
				_, _ = outBw.WriteString(r.io.PrintString.String())
				r.io.PrintString.Reset()
				r.io.OutputToString = false

				r.ShowStatement = s
				r.TexFile = outFp
				r.TexWriter = outBw
				r.PrintTexComment(descr, false, HtmlProcessEverything, true)
				r.TexFile = nil
				r.TexWriter = nil

				hypAsrt := r.GetTexOrHtmlHypAndAssertion(s)
				r.io.OutputToString = true
				if strings.HasPrefix(descr, "Lemma for ") && !showLemmas {
					r.io.PrintRaw(" <I>[Auxiliary lemma - not displayed.]</I></TD></TR>\n")
				} else {
					r.io.PrintLongLine("</TD></TR><TR"+rowBg+"><TD COLSPAN=3 ALIGN=CENTER>"+hypAsrt+
						"</TD></TR>", " ", "\"")
				}
				if a != lastA {
					r.io.PrintLongLine("<TR BGCOLOR=white><TD COLSPAN=3><FONT SIZE=-3>&nbsp;</FONT></TD></TR>", " ", "\"")
				}
				_, _ = outBw.WriteString(r.io.PrintString.String())
				r.io.PrintString.Reset()
				r.io.OutputToString = false
			}

			_, _ = outBw.WriteString("</TABLE></CENTER>\n\n")
		}

		// Page footer & page list.
		r.io.OutputToString = true
		r.io.PrintRaw("<TABLE BORDER=0 WIDTH=\"100%\">\n")
		r.io.PrintRaw("  <TR>\n    <TD ALIGN=LEFT VALIGN=TOP WIDTH=\"25%\">\n      &nbsp;\n    </TD>\n")
		r.io.PrintRaw("    <TD NOWRAP ALIGN=CENTER>&nbsp;</TD>\n")
		r.io.PrintRaw("    <TD NOWRAP ALIGN=RIGHT VALIGN=TOP WIDTH=\"25%\"><FONT\n")
		r.io.PrintRaw("      SIZE=-1 FACE=sans-serif>\n")
		r.io.PrintLongLine("      "+prevNextLinks, " ", "\"")
		r.io.PrintRaw("      </FONT></TD>\n  </TR>\n</TABLE>\n")
		r.io.PrintRaw("<HR NOSHADE SIZE=1>\n")
		_, _ = outBw.WriteString(r.io.PrintString.String())
		r.io.PrintString.Reset()
		r.io.OutputToString = false

		_, _ = outBw.WriteString("<A NAME=\"mmpglst\"></A>\n<CENTER>\n<B>Page List</B>\n</CENTER>\n")
		_, _ = outBw.WriteString("Jump to page: \n")
		for p := 0; p <= pages; p++ {
			var rng string
			if p > 0 {
				s1 := (p-1)*theoremsPerPage + 1
				s2 := assertions
				if p < pages {
					s2 = p * theoremsPerPage
				}
				rng = r.PinkRangeHTML(stmtNmbr[s1], stmtNmbr[s2])
			}
			label := "Contents"
			pStr := ""
			if p > 0 {
				pStr = FormatInt(int64(p))
				label = pStr
			}
			var link string
			if p == page {
				link = label
			} else {
				link = "<A HREF=\"mmtheorems" + pStr + ".html\">" + label + "</A>"
			}
			_, _ = outBw.WriteString(link + PinkNBSP + rng + "\n")
		}

		r.io.OutputToString = true
		r.io.PrintRaw("<HR NOSHADE SIZE=1>\n")
		r.io.PrintRaw("<TABLE BORDER=0 WIDTH=\"100%\">\n")
		r.io.PrintRaw("  <TR>\n    <TD ALIGN=LEFT VALIGN=TOP WIDTH=\"25%\">\n      &nbsp;\n    </TD>\n")
		r.io.PrintRaw("    <TD NOWRAP ALIGN=CENTER><FONT SIZE=-2\n      FACE=ARIAL>\n")
		r.io.PrintRaw("Copyright terms:\n<A HREF=\"../copyright.html#pd\">Public domain</A>\n")
		r.io.PrintRaw("      </FONT></TD>\n")
		r.io.PrintRaw("    <TD NOWRAP ALIGN=RIGHT VALIGN=TOP WIDTH=\"25%\"><FONT\n")
		r.io.PrintRaw("      SIZE=-1 FACE=sans-serif>\n")
		r.io.PrintLongLine("      "+prevNextLinks, " ", "\"")
		r.io.PrintRaw("      </FONT></TD>\n  </TR>\n</TABLE>\n")
		r.io.PrintRaw("</BODY></HTML>\n")
		_, _ = outBw.WriteString(r.io.PrintString.String())
		r.io.PrintString.Reset()
		r.io.OutputToString = false

		_ = outBw.Flush()
		_ = outFp.Close()
	}
}

// GetSectionHeadings extracts section headings (####, #*#*, =-=-, -.-.) preceding stmt.
// Returns true for warned if a warning was emitted.
func (r *TexHtmlRenderer) GetSectionHeadings(stmt StmtId, fineResolution, fullComment bool) (
	hugeTitle, bigTitle, smallTitle, tinyTitle,
	hugeComment, bigComment, smallComment, tinyComment string,
	warned bool,
) {
	saveOutputToString := r.io.OutputToString
	r.io.OutputToString = false

	st := &r.db.Statements[stmt]
	meta := &r.db.StmtMeta[stmt]
	if !fineResolution && st.Type != StmtA && st.Type != StmtP {
		r.io.Bug(2340)
	}

	startStmt := meta.HeaderStartStmt
	if fineResolution {
		startStmt = stmt
	}
	if startStmt == 0 || startStmt > stmt {
		r.io.Bug(2241)
	}

	startSec := &r.db.StmtMeta[startStmt].LabelSection
	endSec := &meta.LabelSection
	var labelArea string
	if !startSec.Changed && !endSec.Changed &&
		endSec.Offset+endSec.Length >= startSec.Offset &&
		endSec.Offset+endSec.Length <= len(r.db.SourceBuf) {
		labelArea = r.db.SourceBuf[startSec.Offset : endSec.Offset+endSec.Length]
	} else {
		labelArea = endSec.View(r.db.SourceBuf)
	}

	if !strings.Contains(labelArea, "$(") {
		r.io.OutputToString = saveOutputToString
		return "", "", "", "", "", "", "", "", false
	}
	scanPos := 0

	extractLevel := func(decor string) (outTitle, outComment string) {
		pat1 := "$(\n" + decor
		pat2 := "$( \n" + decor
		p := scanPos
		found := 0
		for {
			prev := p
			p = Instr(p+1, labelArea, pat1)
			alt := Instr(prev+1, labelArea, pat2)
			if alt > p {
				p = alt
			}
			if p == 0 {
				break
			}
			found = p
		}
		if found == 0 {
			return "", ""
		}

		cmtStart := found
		endLine1 := Instr(found+4, labelArea, "\n")
		endLine2 := Instr(endLine1+1, labelArea, "\n")
		if Mid(labelArea, endLine2+1, 4) != decor {
			r.io.Print("?Warning: missing closing \"%s\" decoration above statement \"%s\".\n",
				decor, meta.LabelName)
			warned = true
		}
		bodyStart := Instr(endLine2+1, labelArea, "\n")
		for bodyStart > 0 && bodyStart < len(labelArea) && labelArea[bodyStart] == '\n' {
			bodyStart++
		}
		closePos := Instr(bodyStart, labelArea, "$)")

		if !fullComment {
			outTitle = Edit(Seg(labelArea, endLine1+1, endLine2-1),
				EditDiscardLeadingBlanks|EditDiscardTrailingBlanks)
			outComment = Edit(Seg(labelArea, bodyStart+1, closePos-2),
				EditDiscardLeadingBlanks|EditDiscardTrailingBlanksLF)
		} else {
			wsStart := cmtStart - 1
			for wsStart > 0 && (labelArea[wsStart-1] == ' ' || labelArea[wsStart-1] == '\n') {
				wsStart--
			}
			outTitle = Seg(labelArea, wsStart+1, bodyStart)
			outComment = Seg(labelArea, bodyStart+1, closePos+1)
		}
		scanPos = found
		return outTitle, outComment
	}

	hugeTitle, hugeComment = extractLevel(HugeDecoration)
	bigTitle, bigComment = extractLevel(BigDecoration)
	smallTitle, smallComment = extractLevel(SmallDecoration)
	tinyTitle, tinyComment = extractLevel(TinyDecoration)

	if warned {
		r.io.PrintRaw("  (Note that section titles may not be longer than one line.)\n")
	}
	r.io.OutputToString = saveOutputToString
	return hugeTitle, bigTitle, smallTitle, tinyTitle,
		hugeComment, bigComment, smallComment, tinyComment, warned
}

// PinkHTML returns the rainbow-colored statement number HTML snippet.
func (r *TexHtmlRenderer) PinkHTML(statemNum StmtId) string {
	statemMap := -1
	if statemNum > 0 {
		statemMap = int(r.db.StmtMeta[statemNum].PinkNumber)
	}
	maxPink := int(r.db.StmtMeta[r.db.NumStatements].PinkNumber)
	hex := r.SpectrumToRGB(statemMap, maxPink)
	var out strings.Builder
	out.Grow(64)
	out.WriteString(PinkNBSP)
	out.WriteString("<SPAN CLASS=r STYLE=\"color:#")
	out.WriteString(hex)
	out.WriteString("\">")
	if statemMap != -1 {
		out.WriteString(FormatInt(int64(statemMap)))
	} else {
		out.WriteString("(future)")
	}
	out.WriteString("</SPAN>")
	return out.String()
}

// PinkRangeHTML returns the rainbow-colored range "n1-n2" HTML snippet.
func (r *TexHtmlRenderer) PinkRangeHTML(statemNum1, statemNum2 StmtId) string {
	s1 := r.PinkHTML(statemNum1)
	s2 := r.PinkHTML(statemNum2)
	if len(s1) >= len(PinkNBSP) {
		s1 = s1[len(PinkNBSP):]
	}
	if len(s2) >= len(PinkNBSP) {
		s2 = s2[len(PinkNBSP):]
	}
	return s1 + "-" + s2
}

// SpectrumToRGB converts spectrum index (1..maxColor, or -1 for black) to 6-hex-digit RGB string.
func (r *TexHtmlRenderer) SpectrumToRGB(color, maxColor int) string {
	if color == -1 {
		return "000000"
	}
	if color < 1 || color > maxColor {
		r.io.Bug(2327)
	}

	fraction := float64(color-1) / float64(maxColor)
	partition := int(spectrumPartitions * fraction)
	if partition >= spectrumPartitions {
		r.io.Bug(2325)
	}
	fracInPart := (fraction - float64(partition)/spectrumPartitions) * spectrumPartitions

	red := int(spectrumRedRef[partition] + fracInPart*(spectrumRedRef[partition+1]-spectrumRedRef[partition]))
	green := int(spectrumGreenRef[partition] + fracInPart*(spectrumGreenRef[partition+1]-spectrumGreenRef[partition]))
	blue := int(spectrumBlueRef[partition] + fracInPart*(spectrumBlueRef[partition+1]-spectrumBlueRef[partition]))

	if red < 0 || green < 0 || blue < 0 || red > 255 || green > 255 || blue > 255 {
		r.io.Print("%d %d %d\n", red, green, blue)
		r.io.Bug(2323)
	}

	const hexDigits = "0123456789ABCDEF"
	buf := [6]byte{
		hexDigits[(red>>4)&0xF], hexDigits[red&0xF],
		hexDigits[(green>>4)&0xF], hexDigits[green&0xF],
		hexDigits[(blue>>4)&0xF], hexDigits[blue&0xF],
	}
	return string(buf[:])
}

// GetTexLongMath returns the TeX, GIF HTML, or Unicode HTML string for a math token span.
func (r *TexHtmlRenderer) GetTexLongMath(mathString []TokenId, statemNum StmtId) string {
	if !r.TexDefsRead {
		r.io.Bug(2322)
	}

	var texBuf strings.Builder
	texBuf.Grow(len(mathString) * 12)
	var lastTex string

	tokAt := func(idx int) string {
		return r.db.MathTokens[mathString[idx]].TokenName
	}

	for pos := 0; pos < len(mathString); pos++ {
		tex := r.tokenIdToTex(mathString[pos], statemNum)
		if !r.HtmlFlag {
			alphnew := len(tex) > 0 && isAsciiAlpha(tex[0])
			unknownnew := strings.HasPrefix(tex, "\\mathrm{")
			alphold := len(lastTex) > 0 && isAsciiAlpha(lastTex[0])
			unknownold := strings.HasPrefix(lastTex, "\\mathrm{")
			if (alphold || unknownold) && (alphnew || unknownnew) {
				if !r.OldTexFlag {
					texBuf.WriteString("\\,")
					texBuf.WriteString(tex)
					texBuf.WriteByte(' ')
				} else {
					texBuf.WriteString("\\m{\\,")
					texBuf.WriteString(tex)
					texBuf.WriteByte('}')
				}
			} else {
				if !r.OldTexFlag {
					texBuf.WriteString(tex)
					texBuf.WriteByte(' ')
				} else {
					texBuf.WriteString("\\m{")
					texBuf.WriteString(tex)
					texBuf.WriteByte('}')
				}
			}
		} else {
			cur := tokAt(pos)
			if pos >= 4 {
				m1 := tokAt(pos - 1)
				m2 := tokAt(pos - 2)
				m4 := tokAt(pos - 4)
				if m2 == "e." &&
					(m4 == "E." || m4 == "A." || m4 == "prod_" || m4 == "E*" || m4 == "iota_" ||
						m4 == "Disj_" || m4 == "E!" || m4 == "sum_" || m4 == "X_" || m4 == "U_" ||
						m4 == "|^|_") &&
					cur != ")" && m1 != "(" && m1 != "U." && m1 != "|^|" && m1 != "{" {
					texBuf.WriteByte(' ')
				}
			}
			if pos >= 2 && isSingleAsciiLetter(cur) && isSingleAsciiLetter(tokAt(pos-1)) {
				m2 := tokAt(pos - 2)
				if m2 == "E." || m2 == "A." || m2 == "F/" || m2 == "E!" ||
					m2 == "ran" || m2 == "dom" || m2 == "E*" {
					texBuf.WriteByte(' ')
				}
			}
			if pos >= 1 && cur == "suc" && isSingleAsciiLetter(tokAt(pos-1)) {
				texBuf.WriteByte(' ')
			}
			if pos >= 1 && cur == "-." && tokAt(pos-1) != "(" {
				texBuf.WriteByte(' ')
			}
			if pos >= 4 && cur == "(" && tokAt(pos-2) == "," && tokAt(pos-4) == "Isom" {
				texBuf.WriteByte(' ')
			}
			if pos >= 1 && tokAt(pos-1) == "}" && (cur == "(" || cur == "{") {
				texBuf.WriteByte(' ')
			}
			texBuf.WriteString(tex)
		}
		lastTex = tex
	}

	texLine := Edit(texBuf.String(), EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks)

	if r.AltHtmlFlag {
		return "<SPAN " + r.HtmlFont + ">" + texLine + "</SPAN>"
	}
	return texLine
}

// GetTexOrHtmlHypAndAssertion returns TeX or HTML for "hyp & ... & hyp => assertion".
func (r *TexHtmlRenderer) GetTexOrHtmlHypAndAssertion(statemNum StmtId) string {
	var out strings.Builder
	essHyps := 0

	for _, hyp := range r.db.ReqHypSpan(statemNum) {
		if r.db.Statements[hyp].Type != StmtE {
			continue
		}
		essHyps++
		if out.Len() > 0 {
			if !r.HtmlFlag {
				out.WriteString("\\quad\\&\\quad ")
			} else if r.AltHtmlFlag {
				out.WriteString("<SPAN ")
				out.WriteString(r.HtmlFont)
				out.WriteString(">&nbsp;&nbsp;&nbsp; &amp;&nbsp;&nbsp;&nbsp;</SPAN>")
			} else {
				out.WriteString("&nbsp;&nbsp;&nbsp;<IMG SRC='amp.gif' WIDTH=12 HEIGHT=19 ALT='&amp;'" +
					" ALIGN=TOP>&nbsp;&nbsp;&nbsp;")
			}
		}
		out.WriteString(r.GetTexLongMath(r.db.MathSpan(hyp), statemNum))
	}

	if essHyps > 0 {
		if !r.HtmlFlag {
			out.WriteString("\\quad\\Rightarrow\\quad ")
		} else if r.AltHtmlFlag {
			out.WriteString("&nbsp;&nbsp;&nbsp; <FONT FACE=sans-serif>&#8658;</FONT>&nbsp;&nbsp;&nbsp;")
		} else {
			out.WriteString("&nbsp;&nbsp;&nbsp;<IMG SRC='bigto.gif' WIDTH=15 HEIGHT=19 ALT='=&gt;'" +
				" ALIGN=TOP>&nbsp;&nbsp;&nbsp;")
		}
	}

	out.WriteString(r.GetTexLongMath(r.db.MathSpan(statemNum), statemNum))
	return out.String()
}

// WriteBibliography implements WRITE BIBLIOGRAPHY and VERIFY MARKUP bibliography checking.
// Returns 0 = OK, 1 = warning(s), 2 = error.
func (r *TexHtmlRenderer) WriteBibliography(bibFile, labelMatch string, errorsOnly, fileCheck bool) int {
	if !fileCheck && !errorsOnly {
		r.io.Bug(2336)
	}

	warnFlag := 0
	errFlag := 0
	var list1Fp *os.File
	var list1Br *bufio.Reader
	var list2Fp *os.File
	var list2Bw *bufio.Writer
	backupFile := bibFile + "~1"

	if fileCheck {
		list1Fp = r.io.FSafeOpen(bibFile, "r", false)
		if list1Fp == nil {
			return 1
		}
		if !errorsOnly {
			_ = list1Fp.Close()
			list1Fp = nil
			list2Fp = r.io.FSafeOpen(bibFile, "w", false)
			if list2Fp == nil {
				return 1
			}
			list2Bw = bufio.NewWriterSize(list2Fp, texWriterBufSize)
			list1Fp = r.io.FSafeOpen(backupFile, "r", false)
			if list1Fp == nil {
				r.io.Bug(2337)
			}
		}
		list1Br = bufio.NewReaderSize(list1Fp, texWriterBufSize)
	}

	if !r.TexDefsRead {
		r.HtmlFlag = true
		if r.ReadTexDefs(errorsOnly, fileCheck) == 2 {
			errFlag = 2
		}
	}

	if errFlag == 0 && fileCheck {
		for {
			lineBuf, ok := readLineFromReader(list1Br)
			if !ok {
				r.io.Print("?Error: Could not find \"<!-- #START# -->\" line in input file \"%s\".\n", bibFile)
				errFlag = 2
				break
			}
			if !errorsOnly {
				_, _ = list2Bw.WriteString(lineBuf)
				_ = list2Bw.WriteByte('\n')
			}
			if lineBuf == "<!-- #START# -->" {
				break
			}
		}
	}

	var entries []string
	if errFlag == 0 {
		totalStmts := r.db.NumStatements
		for i := StmtId(1); i <= totalStmts; i++ {
			st := r.db.Statements[i].Type
			if st != StmtP && st != StmtA {
				continue
			}
			label := r.db.StmtMeta[i].LabelName
			if !r.db.MatchesLabelList(label, labelMatch, '*', '?') {
				continue
			}
			if strings.Contains(label, "NEW") || strings.Contains(label, "OLD") {
				continue
			}

			descr := r.db.GetDescription(i)
			if strings.IndexByte(descr, '[') < 0 {
				continue
			}
			if strings.IndexByte(descr, '\n') >= 0 || strings.IndexByte(descr, '\r') >= 0 {
				db := []byte(descr)
				for j := range db {
					if db[j] == '\n' {
						db[j] = ' '
					}
					if db[j] == '\r' {
						r.io.Bug(2338)
					}
				}
				descr = string(db)
			}
			descr = Edit(descr, EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks)

			// Blank out math inside `...` to avoid false [ref] matches.
			if strings.IndexByte(descr, '`') >= 0 {
				db := []byte(descr)
				inMath := false
				for j := 0; j+1 < len(db); j++ {
					if !inMath {
						if db[j] == '`' {
							inMath = true
						}
					} else if db[j] == '`' {
						if db[j+1] == '`' {
							db[j] = ' '
							db[j+1] = ' '
						} else {
							inMath = false
						}
					} else {
						db[j] = ' '
					}
				}
				descr = string(db)
			}

			// Pad page numbers after " p. " to 4 digits and add "###" marker.
			pScan := 0
			for {
				hitRel := strings.Index(descr[pScan:], " p. ")
				if hitRel < 0 {
					break
				}
				hit := pScan + hitRel
				numStart := hit + 4
				numEnd := numStart
				for numEnd < len(descr) && isAsciiDigit(descr[numEnd]) {
					numEnd++
				}
				digits := numEnd - numStart
				if digits < 4 {
					pad := 4 - digits
					descr = descr[:hit+3] + Space(pad) + descr[hit+3:]
				}
				markPos := hit + 8
				if markPos <= len(descr) {
					descr = descr[:markPos] + "###" + descr[markPos:]
				} else {
					descr += "###"
				}
				pScan = hit + 1
			}

			upper := Edit(descr, EditUpperCase)
			bScan := 0
			for bScan < len(descr) {
				openRel := strings.IndexByte(descr[bScan:], '[')
				if openRel < 0 {
					break
				}
				openBr := bScan + openRel
				closeRel := strings.IndexByte(descr[openBr:], ']')
				if closeRel < 0 {
					break
				}
				closeBr := openBr + closeRel

				if strings.IndexByte(descr[openBr:closeBr+1], ' ') >= 0 {
					bScan = openBr + 1
					continue
				}
				if openBr+1 < len(descr) && descr[openBr+1] == '[' {
					bScan = openBr + 2
					continue
				}
				if openBr+1 >= len(descr) || !isAsciiAlnum(descr[openBr+1]) {
					bScan = openBr + 1
					continue
				}

				// Backtrack to rightmost bibliography keyword using first-byte bucket table.
				kwPos := -1
				for k := openBr - 1; k >= 0; k-- {
					bucket := bibKeywordBuckets[upper[k]]
					if len(bucket) == 0 {
						continue
					}
					tail := upper[k:]
					for _, kw := range bucket {
						if strings.HasPrefix(tail, kw) {
							kwPos = k
							break
						}
					}
					if kwPos >= 0 {
						break
					}
				}

				if kwPos < 0 {
					r.io.Print("?Warning: Bibliography keyword missing in comment for \"%s\".\n", label)
					r.io.PrintRaw("    (See HELP WRITE BIBLIOGRAPHY for list of keywords.)\n")
					warnFlag = 1
					bScan = openBr + 1
					continue
				}

				pRel := strings.IndexByte(descr[kwPos:], '[')
				if pRel < 0 {
					r.io.Print("?Warning: Bibliography reference not found in HTML file in \"%s\".\n", label)
					warnFlag = 1
					bScan = openBr + 1
					continue
				}
				p := kwPos + pRel
				qRel := strings.IndexByte(descr[p:], ']')
				if qRel < 0 {
					r.io.Print("?Warning: Bibliography reference not found in HTML file in \"%s\".\n", label)
					warnFlag = 1
					bScan = openBr + 1
					continue
				}
				q := p + qRel

				sRel := strings.Index(descr[q:], "###")
				if sRel < 0 {
					r.io.Print("?Warning: No page number after [<author>] bib ref in \"%s\".\n", label)
					warnFlag = 1
					bScan = openBr + 1
					continue
				}
				s := q + sRel
				if errorsOnly {
					bScan = openBr + 1
					continue
				}

				refType := descr[kwPos:p]
				bibKey := descr[p+1 : q]
				pageStr := descr[q+1 : s]
				if len(refType) > 0 {
					rb := []byte(refType)
					if rb[0] >= 'a' && rb[0] <= 'z' {
						rb[0] -= 'a' - 'A'
					}
					refType = string(rb)
				}

				// Strip trailing " of " / " in " / " from " / " on ".
				for k := len(refType) - 1; k >= 0; k-- {
					tail := refType[k:]
					if strings.HasPrefix(tail, " of ") ||
						strings.HasPrefix(tail, " in ") ||
						strings.HasPrefix(tail, " from ") ||
						strings.HasPrefix(tail, " on ") {
						refType = refType[:k]
						break
					}
				}

				pink := r.PinkHTML(i)
				sortPad := 0
				if len(refType) < 20 {
					sortPad = 20 - len(refType)
				}
				rowBibFile := r.HtmlBibliography
				if i >= r.ExtHtmlStmt && i < r.MathboxStmt {
					rowBibFile = r.ExtHtmlBibliography
				}

				var row strings.Builder
				row.Grow(256 + len(refType) + len(bibKey)*2 + len(label)*4)
				row.WriteString(bibKey)
				row.WriteByte(' ')
				row.WriteString(pageStr)
				row.WriteString(Space(sortPad))
				row.WriteString(refType)
				row.WriteString("|||")
				row.WriteString("<A HREF=\"")
				row.WriteString(label)
				row.WriteString(".html\">")
				row.WriteString(label)
				row.WriteString("</A>")
				row.WriteString(pink)
				row.WriteString("&&&")
				if i < r.ExtHtmlStmt {
					row.WriteString("<TR>")
				} else if i < r.MathboxStmt {
					row.WriteString("<TR BGCOLOR=")
					row.WriteString(PurplishBiblioColor)
					row.WriteByte('>')
				} else {
					row.WriteString("<TR BGCOLOR=")
					row.WriteString(SandboxColor)
					row.WriteByte('>')
				}
				row.WriteString("<TD NOWRAP>[<A HREF=\"")
				row.WriteString(rowBibFile)
				row.WriteByte('#')
				row.WriteString(bibKey)
				row.WriteString("\">")
				row.WriteString(bibKey)
				row.WriteString("</A>]")
				row.WriteString(pageStr)
				row.WriteString("</TD><TD>")
				row.WriteString(refType)
				row.WriteString("</TD><TD><A HREF=\"")
				row.WriteString(label)
				row.WriteString(".html\">")
				row.WriteString(label)
				row.WriteString("</A>")
				row.WriteString(pink)
				entries = append(entries, row.String())

				bScan = openBr + 1
			}
		}

		if !errorsOnly {
			r.io.Print("%d references were processed.\n", len(entries))

			slices.Sort(entries)

			// Combine duplicate references sharing the same key before "|||".
			var prevKey string
			for i := 0; i < len(entries); i++ {
				sep1 := strings.Index(entries[i], "|||")
				curKey := entries[i][:sep1]
				if i > 0 && curKey == prevKey {
					sep2Rel := strings.Index(entries[i][sep1:], "&&&")
					sep2 := sep1 + sep2Rel
					href := entries[i][sep1+3 : sep2]
					entries[i] = entries[i-1] + " &nbsp;" + href
					entries[i-1] = ""
				}
				prevKey = curKey
			}
		}

		if fileCheck && !errorsOnly {
			rowsWritten := 0
			for _, entry := range entries {
				sep2 := strings.Index(entry, "&&&")
				if sep2 < 0 {
					continue
				}
				rowsWritten++
				row := Edit(entry[sep2+3:], EditReduceBlanks) + "</TD></TR>"
				r.io.PrintString.Reset()
				r.io.OutputToString = true
				r.io.PrintLongLine(row, " ", "\"")
				r.io.OutputToString = false
				_, _ = list2Bw.WriteString(r.io.PrintString.String())
				r.io.PrintString.Reset()
			}

			// Discard input file through "<!-- #END# -->".
			for {
				lineBuf, ok := readLineFromReader(list1Br)
				if !ok {
					r.io.Print("?Error: Could not find \"<!-- #END# -->\" line in input file \"%s\".\n", bibFile)
					errFlag = 2
					break
				}
				if lineBuf == "<!-- #END# -->" {
					_, _ = list2Bw.WriteString(lineBuf)
					_ = list2Bw.WriteByte('\n')
					break
				}
			}

			if errFlag == 0 {
				for {
					lineBuf, ok := readLineFromReader(list1Br)
					if !ok {
						break
					}
					if strings.HasPrefix(lineBuf, "This page was last updated on ") {
						lineBuf = "This page was last updated on " + CurrentDate() + "."
					}
					_, _ = list2Bw.WriteString(lineBuf)
					_ = list2Bw.WriteByte('\n')
				}
				r.io.Print("%d table rows were written.\n", rowsWritten)
			}
		} else if fileCheck {
			for {
				lineBuf, ok := readLineFromReader(list1Br)
				if !ok {
					r.io.Print("?Error: Could not find \"<!-- #END# -->\" line in input file \"%s\".\n", bibFile)
					errFlag = 2
					break
				}
				if lineBuf == "<!-- #END# -->" {
					break
				}
			}
		}
	}

	if fileCheck {
		if list1Fp != nil {
			_ = list1Fp.Close()
		}
		if !errorsOnly && list2Fp != nil {
			_ = list2Bw.Flush()
			_ = list2Fp.Close()
			if errFlag != 0 {
				_ = os.Remove(bibFile)
				_ = os.Rename(backupFile, bibFile)
				r.io.Print("?The file \"%s\" was not modified.\n", bibFile)
			}
		}
	}

	if errFlag == 2 {
		warnFlag = 2
	}
	return warnFlag
}

// InDiffMathboxes reports whether stmt1 and stmt2 are in two different mathboxes.
func (r *TexHtmlRenderer) InDiffMathboxes(stmt1, stmt2 StmtId) bool {
	mb1 := r.GetMathboxNum(stmt1)
	mb2 := r.GetMathboxNum(stmt2)
	if mb1 == 0 || mb2 == 0 {
		return false
	}
	return mb1 != mb2
}

// GetMathboxUser returns the mathbox owner name for stmt, or "" if outside mathboxes.
func (r *TexHtmlRenderer) GetMathboxUser(stmt StmtId) string {
	mb := r.GetMathboxNum(stmt)
	if mb == 0 {
		return ""
	}
	return r.MathboxUser[mb-1]
}

// GetMathboxNum returns the 1-based mathbox index containing stmt, or 0 if none.
func (r *TexHtmlRenderer) GetMathboxNum(stmt StmtId) int {
	r.AssignMathboxInfo()
	n := len(r.MathboxStart)
	mbox := 0
	for ; mbox < n; mbox++ {
		if stmt < r.MathboxStart[mbox] {
			break
		}
	}
	return mbox
}

// AssignMathboxInfo populates MathboxStmt, MathboxStart, MathboxEnd, and MathboxUser once.
func (r *TexHtmlRenderer) AssignMathboxInfo() {
	if r.MathboxStmt != 0 {
		return
	}
	found := r.db.LookupLabel(texMbLabel)
	if found == -1 {
		r.MathboxStmt = r.db.NumStatements + 1
		r.MathboxStart = nil
		r.MathboxEnd = nil
		r.MathboxUser = nil
	} else {
		r.MathboxStmt = found
		start, end, user, _ := r.GetMathboxLoc()
		r.MathboxStart = start
		r.MathboxEnd = end
		r.MathboxUser = user
	}
}

// GetMathboxLoc scans statements after MathboxStmt and returns per-mathbox start, end, user, and count.
func (r *TexHtmlRenderer) GetMathboxLoc() (start []StmtId, end []StmtId, user []string, count int) {
	if r.MathboxStmt == 0 {
		r.AssignMathboxInfo()
	}

	totalStmts := r.db.NumStatements
	for stmt := r.MathboxStmt + 1; stmt <= totalStmts; stmt++ {
		comment := r.db.StmtMeta[stmt].LabelSection.View(r.db.SourceBuf)
		found := -1
		p := 0
		for {
			qRel := strings.Index(comment[p:], texMbTag)
			if qRel < 0 {
				break
			}
			found = p + qRel
			p = found + 1
		}
		if found < 0 {
			continue
		}

		nlRel := strings.IndexByte(comment[found:], '\n')
		if nlRel < 0 {
			r.io.Bug(2350)
		}
		userStart := found + len(texMbTag)
		nl := found + nlRel
		user = append(user, comment[userStart:nl])
		start = append(start, stmt)
	}

	count = len(start)
	if count > 0 {
		end = make([]StmtId, count)
		for m := 0; m+1 < count; m++ {
			end[m] = start[m+1] - 1
		}
		end[count-1] = totalStmts
	}
	return start, end, user, count
}

// ResetMathboxInfo clears cached mathbox metadata so it will be recomputed on next query.
func (r *TexHtmlRenderer) ResetMathboxInfo() {
	r.MathboxStmt = 0
	r.MathboxStart = nil
	r.MathboxEnd = nil
	r.MathboxUser = nil
}
