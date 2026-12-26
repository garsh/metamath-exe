package mm

import (
	"bufio"
	"bytes"
	"os"
	"slices"
	"sort"
	"strings"
)

const (
	reviseLineLength = 80
	delStartTag      = "/******* Start of deleted section *******"
	delEndTag        = "******* End of deleted section *******/"
)

func readToolsLine(r *bufio.Reader) (string, bool) {
	var out []byte
	gotAny := false
	for {
		b, err := r.ReadByte()
		if err != nil {
			break
		}
		gotAny = true
		if b == '\n' {
			break
		}
		out = append(out, b)
	}
	if !gotAny {
		return "", false
	}
	if nul := bytes.IndexByte(out, 0); nul >= 0 {
		out = out[:nul]
	}
	return string(out), true
}

func normalizeOutputFileName(inName string, ioCtx *ConsoleIO) string {
	if len(inName) >= 2 && inName[len(inName)-2] == '~' {
		outName := inName[:len(inName)-2]
		ioCtx.Print("The output file will be called %s.\n", outName)
		return outName
	}
	return inName
}

func stripAndTag(line, tag string, tagBlankLines bool, ioCtx *ConsoleIO) string {
	line1 := Edit(line, EditDiscardTrailingBlanks|EditUntab)

	i := 0
	for {
		j := Instr(i+1, line1, "/*")
		if j == 0 {
			break
		}
		i = j
	}
	if i > 0 {
		j := Instr(i, line1, "*/")
		if j == len(line1)-1 {
			comment := Seg(line1, i+2, j-1)
			validTag := true
			for k := 0; k < len(comment); k++ {
				if strings.IndexByte(" 1234567890#", comment[k]) < 0 {
					validTag = false
					break
				}
			}
			if validTag {
				line1 = Edit(Left(line1, i-1), EditDiscardTrailingBlanks)
			}
		}
	}

	n := 0
	for n < len(line1) && line1[n] == '\n' {
		n++
	}
	if tag != "" {
		bodyLen := len(line1) - n
		targetLen := reviseLineLength - 1 - len(tag)
		if bodyLen < targetLen {
			line1 += Space(targetLen - bodyLen)
		}
		line1 += " " + tag
		if len(line1)-n > reviseLineLength && ioCtx != nil {
			ioCtx.Print("Warning: The following line has > %d characters after tag is added:\n", reviseLineLength)
			ioCtx.Print("%s\n", line1)
		}
	}

	if tagBlankLines && n > 0 {
		body := line1[n:]
		pad := reviseLineLength - len(tag)
		var prefix strings.Builder
		for k := 0; k < n; k++ {
			if pad > 0 {
				prefix.WriteString(Space(pad))
			}
			prefix.WriteString(tag)
			prefix.WriteByte('\n')
		}
		line1 = prefix.String() + body
	}
	return line1
}

func stripShortTagComments(s string) string {
	for {
		i := Instr(1, s, "/*")
		if i == 0 {
			break
		}
		i2 := Instr(i+2, s, "*/")
		if i2 == 0 {
			break
		}
		i3 := Instr(i+2, s, "/*")
		if i3 != 0 && i3 < i2 {
			break
		}
		if i2-i > 7 {
			break
		}
		s = Left(s, i-1) + Right(s, i2+2)
	}
	return s
}

func revLinesDiffer(s1, s2 string) bool {
	t1 := stripShortTagComments(Edit(s1, EditDiscardAllBlanks|EditDiscardCtrl))
	t2 := stripShortTagComments(Edit(s2, EditDiscardAllBlanks|EditDiscardCtrl))
	return t1 != t2
}

type revLine struct {
	text  string
	isEof bool
}

func (a revLine) sameAs(b revLine) bool {
	if a.isEof || b.isEof {
		return a.isEof == b.isEof
	}
	return !revLinesDiffer(a.text, b.text)
}

type reviseState struct {
	r1              *bufio.Reader
	r2              *bufio.Reader
	w3              *bufio.Writer
	addTag          string
	delStartCompact string
	delEndCompact   string
	addTagRev       int
	eof1            bool
	eof2            bool
	l1              revLine
	l2              revLine
	line1           []revLine
	line2           []revLine
	reserve1        []revLine
	reserve2        []revLine
	io              *ConsoleIO
}

func (s *reviseState) nextL1() {
	if len(s.reserve1) > 0 {
		s.l1 = s.reserve1[0]
		s.reserve1 = s.reserve1[1:]
		return
	}
	if s.eof1 {
		s.l1 = revLine{isEof: true}
		return
	}
	pendingBlanks := ""
	for {
		raw, ok := readToolsLine(s.r1)
		if !ok {
			s.eof1 = true
			s.l1 = revLine{isEof: true}
			return
		}
		raw = Edit(raw, EditDiscardCtrl|EditDiscardTrailingBlanks|EditUntab)
		if raw == "" {
			pendingBlanks += "\n"
			continue
		}
		s.l1 = revLine{text: pendingBlanks + raw}
		return
	}
}

func (s *reviseState) nextL2() {
	if len(s.reserve2) > 0 {
		s.l2 = s.reserve2[0]
		s.reserve2 = s.reserve2[1:]
		return
	}
	if s.eof2 {
		s.l2 = revLine{isEof: true}
		return
	}
	pendingBlanks := ""
	stripDeleted := false
	for {
		raw, ok := readToolsLine(s.r2)
		if !ok {
			s.eof2 = true
			s.l2 = revLine{isEof: true}
			return
		}
		raw = Edit(raw, EditDiscardCtrl|EditDiscardTrailingBlanks|EditUntab)
		compact := Edit(raw, EditDiscardAllBlanks|EditDiscardCtrl)
		if strings.HasPrefix(compact, s.delStartCompact) && GetRevision(raw) == s.addTagRev {
			stripDeleted = true
			continue
		}
		if stripDeleted {
			if strings.HasPrefix(compact, s.delEndCompact) && GetRevision(raw) == s.addTagRev {
				stripDeleted = false
			}
			continue
		}
		if GetRevision(raw) == s.addTagRev {
			raw = stripAndTag(raw, "", false, s.io)
		}
		if raw == "" {
			pendingBlanks += "\n"
			continue
		}
		s.l2 = revLine{text: pendingBlanks + raw}
		return
	}
}

func (s *reviseState) run(m int) {
	if m < 1 {
		m = 1
	}
	for {
		if s.l1.sameAs(s.l2) {
			if !s.l2.isEof {
				s.w3.WriteString(s.l2.text)
				s.w3.WriteByte('\n')
			}
			s.nextL1()
			s.nextL2()
			if s.l1.isEof && s.l2.isEof {
				return
			}
			continue
		}

		s.line1 = append(s.line1[:0], s.l1)
		s.line2 = append(s.line2[:0], s.l2)
		for i0 := 1; i0 < m; i0++ {
			s.nextL1()
			s.line1 = append(s.line1, s.l1)
		}
		for i0 := 1; i0 < m; i0++ {
			s.nextL2()
			s.line2 = append(s.line2, s.l2)
		}

		i1 := m - 1
		i2 := m - 1
		matchEnd := 0
		matchedInFile1 := false

		for {
			s.nextL1()
			i1++
			s.line1 = append(s.line1, s.l1)
			t := 0
			i := 0
			found := false
			for i <= i2-m+1 {
				a := &s.line1[i1+t-m+1]
				b := &s.line2[i+t]
				if !a.sameAs(*b) {
					t = 0
					i++
				} else {
					*a = *b
					t++
					if t == m {
						matchEnd = i + m - 1
						matchedInFile1 = true
						found = true
						break
					}
				}
			}
			if found {
				break
			}

			s.nextL2()
			i2++
			s.line2 = append(s.line2, s.l2)
			t = 0
			i = 0
			for i <= i1-m+1 {
				a := &s.line1[i+t]
				b := &s.line2[i2+t-m+1]
				if !a.sameAs(*b) {
					t = 0
					i++
				} else {
					*a = *b
					t++
					if t == m {
						matchEnd = i + m - 1
						matchedInFile1 = false
						found = true
						break
					}
				}
			}
			if found {
				break
			}
		}

		if matchedInFile1 {
			push := slices.Clone(s.line2[matchEnd+1 : i2+1])
			s.reserve2 = append(push, s.reserve2...)
			i2 = matchEnd
		} else {
			push := slices.Clone(s.line1[matchEnd+1 : i1+1])
			s.reserve1 = append(push, s.reserve1...)
			i1 = matchEnd
		}

		printedAny := false
		blanksPrefix := ""
		for i := 0; i <= i1-m; i++ {
			cur := &s.line1[i]
			if !cur.isEof {
				if !printedAny {
					printedAny = true
					for len(cur.text) > 0 && cur.text[0] == '\n' {
						s.w3.WriteByte('\n')
						cur.text = cur.text[1:]
					}
					sp := 0
					for sp < len(cur.text) && cur.text[sp] == ' ' {
						sp++
					}
					blanksPrefix = Space(sp)
					header := stripAndTag(blanksPrefix+delStartTag, s.addTag, false, s.io)
					s.w3.WriteString(header)
					s.w3.WriteByte('\n')
				}
				s.w3.WriteString(cur.text)
				s.w3.WriteByte('\n')
			}
		}
		if printedAny {
			footer := stripAndTag(blanksPrefix+delEndTag, s.addTag, false, s.io)
			s.w3.WriteString(footer)
			s.w3.WriteByte('\n')
		}

		for i := 0; i <= i1-m; i++ {
			if i <= i2-m {
				cur := &s.line2[i]
				if !cur.isEof {
					tagged := stripAndTag(cur.text, s.addTag, i != 0, s.io)
					s.w3.WriteString(tagged)
					s.w3.WriteByte('\n')
				}
			}
		}
		for i := i1 - m + 1; i <= i2-m; i++ {
			cur := &s.line2[i]
			if !cur.isEof {
				tagged := stripAndTag(cur.text, s.addTag, i != 0, s.io)
				s.w3.WriteString(tagged)
				s.w3.WriteByte('\n')
			}
		}
		for i := 0; i <= m-1; i++ {
			cur := &s.line1[i1-m+1+i]
			if !cur.isEof {
				s.w3.WriteString(cur.text)
				s.w3.WriteByte('\n')
			}
		}

		s.l1 = revLine{isEof: true}
		s.l2 = revLine{isEof: true}
	}
}

func HighestRevision(fileName string, _ *ConsoleIO) int {
	f, err := os.Open(fileName)
	if err != nil {
		return 0
	}
	defer f.Close()
	r := bufio.NewReader(f)
	largest := 0
	for {
		line, ok := readToolsLine(r)
		if !ok {
			break
		}
		if rev := GetRevision(line); rev > largest {
			largest = rev
		}
	}
	return largest
}

func GetRevision(line string) int {
	if Instr(1, line, "/*") == 0 {
		return 0
	}
	str1 := Edit(line, EditDiscardAllBlanks)
	str2 := Edit(stripAndTag(str1, "", false, nil), EditDiscardAllBlanks)
	if str1 == str2 {
		return 0
	}
	tag := Edit(Seg(str1, len(str2)+3, len(str1)-2), EditDiscardAllBlanks)
	if len(tag) > 0 && tag[0] == '#' {
		tag = tag[1:]
	}
	return int(Val(tag))
}

func Revise(f1, f2, f3 *os.File, addTag string, m int, ioCtx *ConsoleIO) {
	if f1 != nil {
		defer f1.Close()
	}
	if f2 != nil {
		defer f2.Close()
	}
	if f3 != nil {
		defer f3.Close()
	}
	if f1 == nil || f2 == nil || f3 == nil {
		return
	}
	w3 := bufio.NewWriterSize(f3, 32*1024)
	state := &reviseState{
		r1:              bufio.NewReaderSize(f1, 32*1024),
		r2:              bufio.NewReaderSize(f2, 32*1024),
		w3:              w3,
		addTag:          addTag,
		delStartCompact: Edit(delStartTag, EditDiscardAllBlanks),
		delEndCompact:   Edit(delEndTag, EditDiscardAllBlanks),
		addTagRev:       GetRevision(addTag),
		l1:              revLine{isEof: true},
		l2:              revLine{isEof: true},
		io:              ioCtx,
	}
	state.run(m)
	_ = w3.Flush()
}

func parseCleanFlags(spec string) int {
	upper := ToUpperAscii(spec)
	flags := 0
	if strings.IndexByte(upper, 'P') >= 0 {
		flags += EditClearParity
	}
	if strings.IndexByte(upper, 'D') >= 0 {
		flags += EditDiscardAllBlanks
	}
	if strings.IndexByte(upper, 'G') >= 0 {
		flags += EditDiscardCtrl
	}
	if strings.IndexByte(upper, 'B') >= 0 {
		flags += EditDiscardLeadingBlanks
	}
	if strings.IndexByte(upper, 'R') >= 0 {
		flags += EditReduceBlanks
	}
	if strings.IndexByte(upper, 'C') >= 0 {
		flags += EditUpperCase
	}
	if strings.IndexByte(upper, 'E') >= 0 {
		flags += EditDiscardTrailingBlanks
	}
	if strings.IndexByte(upper, 'Q') >= 0 {
		flags += EditPreserveQuotes
	}
	if strings.IndexByte(upper, 'L') >= 0 {
		flags += EditLowerCase
	}
	if strings.IndexByte(upper, 'T') >= 0 {
		flags += EditTab
	}
	if strings.IndexByte(upper, 'U') >= 0 {
		flags += EditUntab
	}
	if strings.IndexByte(upper, 'V') >= 0 {
		flags += EditScreenGraphics
	}
	return flags
}

type lineCmdMode int

const (
	lineCmdNone lineCmdMode = iota
	lineCmdAdd
	lineCmdDelete
	lineCmdClean
	lineCmdSubstitute
	lineCmdSwap
	lineCmdInsert
	lineCmdBreak
	lineCmdBuild
	lineCmdMatch
	lineCmdRight
	lineCmdTag
)

type wholeFileMode int

const (
	wholeNone wholeFileMode = iota
	wholeSort
	wholeUnduplicate
	wholeDuplicate
	wholeUnique
	wholeReverse
)

func runLineCommand(mode lineCmdMode, ioCtx *ConsoleIO, cli *CommandLine) {
	f1 := ioCtx.FSafeOpen(cli.FullArg[1], "r", false)
	if f1 == nil {
		return
	}
	r1 := bufio.NewReaderSize(f1, 32*1024)

	maxLen := 0
	if mode == lineCmdRight {
		for {
			line, ok := readToolsLine(r1)
			if !ok {
				break
			}
			if len(line) > maxLen {
				maxLen = len(line)
			}
		}
		_, _ = f1.Seek(0, 0)
		r1.Reset(f1)
	}

	outName := normalizeOutputFileName(cli.FullArg[1], ioCtx)
	tmpName := ioCtx.GetTmpName("zz~tools")
	f2 := ioCtx.FSafeOpen(tmpName, "w", false)
	if f2 == nil {
		_ = f1.Close()
		return
	}
	w2 := bufio.NewWriterSize(f2, 32*1024)

	lines := 0
	changedLines := 0
	firstChangedLine := 0
	twoMatches := 0
	changedFlag := false
	outMsgFlag := false
	summaryLine := ""
	buildBuf := ""
	bufferedLine := ""
	hasBufferedLine := false

	cleanFlags := 0
	substNewStr := ""
	substOccur := 1
	substJoinLines := false
	insertCol := 1
	tagStartMatch, tagEndMatch := "", ""
	tagStartCount, tagEndCount := 1, 1
	tagStartCounter, tagEndCounter := 0, 0

	switch mode {
	case lineCmdTag:
		tagStartMatch = cli.FullArg[4]
		tagStartCount = int(Val(cli.FullArg[5]))
		if tagStartCount == 0 {
			tagStartCount = 1
		}
		tagEndMatch = cli.FullArg[6]
		tagEndCount = int(Val(cli.FullArg[7]))
		if tagEndCount == 0 {
			tagEndCount = 1
		}
	case lineCmdClean:
		cleanFlags = parseCleanFlags(cli.FullArg[2])
	case lineCmdSubstitute:
		substNewStr = cli.FullArg[3]
		if len(cli.FullArg[4]) > 0 && (cli.FullArg[4][0] == 'A' || cli.FullArg[4][0] == 'a') {
			substOccur = -1
		} else {
			substOccur = int(Val(cli.FullArg[4]))
			if substOccur == 0 {
				substOccur = 1
			}
		}
		if strings.Contains(cli.FullArg[2], "\\n") {
			substJoinLines = true
			substOccur = 1
		}
		if cli.FullArg[3] == "\\n" {
			substNewStr = "\n"
		}
	case lineCmdInsert:
		insertCol = int(Val(cli.FullArg[3]))
	case lineCmdBreak, lineCmdBuild, lineCmdMatch:
		outMsgFlag = true
	}

	for {
		var str1 string
		if hasBufferedLine {
			str1 = bufferedLine
			bufferedLine = ""
			hasBufferedLine = false
		} else {
			var ok bool
			str1, ok = readToolsLine(r1)
			if !ok {
				break
			}
		}
		lines++
		oldChanged := changedLines
		str2 := str1
		emitMatch := true

		switch mode {
		case lineCmdAdd:
			str2 = cli.FullArg[2] + str1 + cli.FullArg[3]
			if str1 != str2 {
				changedLines++
			}
		case lineCmdTag:
			if tagStartCounter < tagStartCount {
				if tagStartMatch == "" || Instr(1, str1, tagStartMatch) != 0 {
					tagStartCounter++
				}
			}
			if tagStartCounter == tagStartCount && tagEndCounter < tagEndCount {
				str2 = cli.FullArg[2] + str1 + cli.FullArg[3]
				if str1 != str2 {
					changedLines++
				}
				if tagEndMatch == "" || Instr(1, str1, tagEndMatch) != 0 {
					tagEndCounter++
				}
			}
		case lineCmdDelete:
			startStr := cli.FullArg[2]
			endStr := cli.FullArg[3]
			p1 := 1
			if startStr != "" {
				p1 = Instr(1, str1, startStr)
			}
			p2 := len(str1) + 1
			if endStr != "" {
				p2 = 0
				if p1 > 0 {
					p2 = Instr(p1, str1, endStr)
				}
			}
			if p1 != 0 && p2 != 0 {
				str2 = Left(str1, p1-1) + Right(str1, p2+len(endStr))
				changedLines++
			}
		case lineCmdClean:
			if cleanFlags != 0 {
				str2 = Edit(str1, cleanFlags)
				if str1 != str2 {
					changedLines++
				}
			}
		case lineCmdSubstitute:
			oldStr := cli.FullArg[2]
			reqMatch := cli.FullArg[5]
			doSubst := oldStr != ""
			if doSubst && reqMatch != "" && Instr(1, str2, reqMatch) == 0 {
				doSubst = false
			}
			if substJoinLines && doSubst {
				nextLine, ok := readToolsLine(r1)
				if ok {
					joined := str1 + "\\n" + nextLine
					if Instr(1, joined, oldStr) != 0 {
						str2 = joined
					} else {
						bufferedLine = nextLine
						hasBufferedLine = true
						doSubst = false
					}
				} else {
					ioCtx.Print("Warning: file %s has an odd number of lines\n", cli.FullArg[1])
				}
			}
			occur := 0
			p1 := 0
			for doSubst {
				p1 = Instr(p1+1, str2, oldStr)
				if p1 == 0 {
					break
				}
				occur++
				if occur == substOccur || substOccur == -1 {
					str2 = Left(str2, p1-1) + substNewStr + Right(str2, p1+len(oldStr))
					if len(substNewStr) > 0 && substNewStr[0] == '\n' {
						lines++
						changedLines++
					}
					p1 = p1 + len(substNewStr) - 1
					if substOccur != -1 {
						break
					}
				}
			}
			if str1 != str2 {
				changedLines++
			}
		case lineCmdSwap:
			midStr := cli.FullArg[2]
			if midStr != "" {
				p1 := Instr(1, str1, midStr)
				if p1 != 0 {
					if Instr(p1+1, str1, midStr) != 0 {
						twoMatches++
					}
					str2 = Right(str1, p1+len(midStr)) + midStr + Left(str1, p1-1)
					if str1 != str2 {
						changedLines++
					}
				}
			}
		case lineCmdInsert:
			if len(str2) < insertCol-1 {
				str2 += Space(insertCol - 1 - len(str2))
			}
			str2 = Left(str2, insertCol-1) + cli.FullArg[2] + Right(str2, insertCol)
			if str1 != str2 {
				changedLines++
			}
		case lineCmdBreak:
			changedLines++
			delims := cli.FullArg[2]
			for di := 0; di < len(delims); di++ {
				dch := delims[di]
				if dch == 0 {
					continue
				}
				dstr := string(dch)
				p := 0
				for {
					p = Instr(p+1, str2, dstr)
					if p == 0 {
						break
					}
					str2 = Left(str2, p-1) + " " + Mid(str2, p, 1) + " " + Right(str2, p+1)
					p += 2
				}
			}
			str2 = Edit(str2, EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks)
			if strings.IndexByte(str2, ' ') >= 0 {
				sb := []byte(str2)
				for i := range sb {
					if sb[i] == ' ' {
						sb[i] = '\n'
						changedLines++
					}
				}
				str2 = string(sb)
			}
			if str2 == "" {
				changedLines--
			}
		case lineCmdBuild:
			if str2 != "" {
				if buildBuf == "" {
					buildBuf = str2
				} else if len(buildBuf)+len(str2) > 72 {
					buildBuf += "\n" + str2
					changedLines++
				} else {
					buildBuf += " " + str2
				}
				if nl := strings.IndexByte(buildBuf, '\n'); nl >= 0 {
					str2 = buildBuf[:nl]
					buildBuf = buildBuf[nl+1:]
				} else {
					str2 = ""
				}
			}
		case lineCmdMatch:
			needle := cli.FullArg[2]
			matched := str1 != ""
			if needle != "" {
				matched = Instr(1, str1, needle) != 0
			}
			if len(cli.FullArg[3]) > 0 && (cli.FullArg[3][0] == 'n' || cli.FullArg[3][0] == 'N') {
				matched = !matched
			}
			emitMatch = matched
			if matched {
				changedLines++
			}
		case lineCmdRight:
			if pad := maxLen - len(str2); pad > 0 {
				str2 = Space(pad) + str2
			}
			if str1 != str2 {
				changedLines++
			}
		}

		if lines == 1 {
			summaryLine = Left(str2, 79)
		}
		if oldChanged != changedLines && !changedFlag {
			changedFlag = true
			summaryLine = Left(str2, 79)
			firstChangedLine = lines
			if (mode == lineCmdSubstitute && len(substNewStr) > 0 && substNewStr[0] == '\n') || mode == lineCmdBuild {
				firstChangedLine = 1
			}
		}
		if ((mode != lineCmdBuild && mode != lineCmdBreak) || str2 != "") && (mode != lineCmdMatch || emitMatch) {
			w2.WriteString(str2)
			w2.WriteByte('\n')
		}
	}

	if mode == lineCmdBuild && buildBuf != "" {
		w2.WriteString(buildBuf)
		w2.WriteByte('\n')
		changedLines++
		if summaryLine == "" {
			summaryLine = buildBuf
		}
	}

	if nl := strings.IndexByte(summaryLine, '\n'); nl >= 0 {
		summaryLine = summaryLine[:nl]
	}

	plural := func(n int) string {
		if n == 1 {
			return ""
		}
		return "s"
	}
	if !outMsgFlag {
		if !changedFlag {
			if lines == 0 {
				ioCtx.Print("The file %s has no lines.\n", cli.FullArg[1])
			} else {
				ioCtx.Print("The file %s has %d line%s; none were changed.  First line:\n", outName, lines, plural(lines))
				ioCtx.Print("%s\n", summaryLine)
			}
		} else {
			wasWere := "ere"
			if changedLines == 1 {
				wasWere = "as"
			}
			ioCtx.Print("The file %s has %d line%s; %d w%s changed.  First changed line is %d:\n",
				outName, lines, plural(lines), changedLines, wasWere, firstChangedLine)
			ioCtx.Print("%s\n", summaryLine)
		}
		if twoMatches > 0 {
			hasHave := "s have"
			if twoMatches == 1 {
				hasHave = " has"
			}
			ioCtx.Print("Warning:  %d line%s more than one \"%s\".  The first one was used.\n",
				twoMatches, hasHave, cli.FullArg[2])
		}
	} else {
		extra := " First output line:"
		if changedLines == 0 {
			extra = ""
		}
		ioCtx.Print("The input had %d line%s, the output has %d line%s.%s\n",
			lines, plural(lines), changedLines, plural(changedLines), extra)
		if changedLines != 0 {
			ioCtx.Print("%s\n", summaryLine)
		}
	}

	_ = f1.Close()
	_ = w2.Flush()
	_ = f2.Close()
	ioCtx.FSafeRename(tmpName, outName)
}

func runWholeFileCommand(mode wholeFileMode, ioCtx *ConsoleIO, cli *CommandLine) {
	f1 := ioCtx.FSafeOpen(cli.FullArg[1], "r", false)
	if f1 == nil {
		return
	}
	r1 := bufio.NewReaderSize(f1, 32*1024)
	outName := normalizeOutputFileName(cli.FullArg[1], ioCtx)
	tmpName := ioCtx.GetTmpName("zz~tools")
	f2 := ioCtx.FSafeOpen(tmpName, "w", false)
	if f2 == nil {
		_ = f1.Close()
		return
	}
	w2 := bufio.NewWriterSize(f2, 32*1024)

	var allLines []string
	for {
		line, ok := readToolsLine(r1)
		if !ok {
			break
		}
		allLines = append(allLines, line)
	}
	_ = f1.Close()

	numLines := len(allLines)
	if mode != wholeSort && mode != wholeReverse {
		ioCtx.Print("The input file has %d lines.\n", numLines)
	}

	if mode != wholeReverse {
		sortKey := ""
		if mode == wholeSort {
			sortKey = cli.FullArg[2]
		}
		if sortKey == "" {
			sort.SliceStable(allLines, func(i, j int) bool { return allLines[i] < allLines[j] })
		} else {
			sort.SliceStable(allLines, func(i, j int) bool {
				n1 := Instr(1, allLines[i], sortKey)
				n2 := Instr(1, allLines[j], sortKey)
				return Right(allLines[i], n1) < Right(allLines[j], n2)
			})
		}
	} else {
		slices.Reverse(allLines)
	}

	outCount := 0
	firstOut := ""
	for i := 0; i < numLines; i++ {
		emit := false
		switch mode {
		case wholeSort, wholeReverse:
			emit = true
		case wholeUnduplicate:
			emit = i == 0 || allLines[i-1] != allLines[i]
		case wholeDuplicate:
			emit = i > 0 && allLines[i-1] == allLines[i] && (i+1 == numLines || allLines[i] != allLines[i+1])
		case wholeUnique:
			emit = (i == 0 || allLines[i-1] != allLines[i]) && (i+1 == numLines || allLines[i] != allLines[i+1])
		}
		if emit {
			w2.WriteString(allLines[i])
			w2.WriteByte('\n')
			outCount++
			if outCount == 1 {
				firstOut = Left(allLines[i], 79)
			}
		}
	}

	ioCtx.Print("The output file has %d lines.  The first line is:\n", outCount)
	ioCtx.Print("%s\n", firstOut)
	_ = w2.Flush()
	_ = f2.Close()
	ioCtx.FSafeRename(tmpName, outName)
}

func ExecuteToolsCommand(ioCtx *ConsoleIO, cli *CommandLine) {
	if cli.CmdMatches("BEEP") || cli.CmdMatches("B") {
		ioCtx.PrintRaw("\x07")
		return
	}
	if cli.CmdMatches("HELP") {
		PrintHelp(ioCtx, cli, cli.FullArgString)
		return
	}
	if cli.CmdMatches("EXIT") || cli.CmdMatches("QUIT") {
		if !ioCtx.ListMode {
			if !cli.PfasMode {
				ioCtx.PrintRaw("Exiting the Text Tools.  Type EXIT again to exit Metamath.\n")
			} else {
				ioCtx.PrintRaw("Exiting the Text Tools.  Type EXIT again to exit the Proof Assistant.\n")
			}
			cli.ToolsMode = false
		}
		return
	}
	if cli.CmdMatches("SUBMIT") {
		if len(ioCtx.SubmitStack) >= MaxCommandFileNesting {
			ioCtx.PrintRaw("?The SUBMIT nesting level has been exceeded.\n")
			return
		}
		f := ioCtx.FSafeOpen(cli.FullArg[1], "r", false)
		if f == nil {
			return
		}
		silent := cli.SwitchPos("SILENT") != 0 || ioCtx.CommandFileSilentFlag
		ioCtx.SubmitStack = append(ioCtx.SubmitStack, SubmitFrame{
			File:     f,
			Reader:   bufio.NewReaderSize(f, 4096),
			FileName: cli.FullArg[1],
			Silent:   silent,
		})
		ioCtx.CommandFileSilentFlag = silent
		if !ioCtx.CommandFileSilentFlag {
			ioCtx.Print("Taking command lines from file \"%s\"...\n", cli.FullArg[1])
		}
		return
	}

	lineMode := lineCmdNone
	switch {
	case cli.CmdMatches("ADD"):
		lineMode = lineCmdAdd
	case cli.CmdMatches("DELETE"):
		lineMode = lineCmdDelete
	case cli.CmdMatches("CLEAN"):
		lineMode = lineCmdClean
	case cli.CmdMatches("SUBSTITUTE"), cli.CmdMatches("S"):
		lineMode = lineCmdSubstitute
	case cli.CmdMatches("SWAP"):
		lineMode = lineCmdSwap
	case cli.CmdMatches("INSERT"):
		lineMode = lineCmdInsert
	case cli.CmdMatches("BREAK"):
		lineMode = lineCmdBreak
	case cli.CmdMatches("BUILD"):
		lineMode = lineCmdBuild
	case cli.CmdMatches("MATCH"):
		lineMode = lineCmdMatch
	case cli.CmdMatches("RIGHT"):
		lineMode = lineCmdRight
	case cli.CmdMatches("TAG"):
		lineMode = lineCmdTag
	}
	if lineMode != lineCmdNone {
		runLineCommand(lineMode, ioCtx, cli)
		return
	}

	wholeMode := wholeNone
	switch {
	case cli.CmdMatches("SORT"):
		wholeMode = wholeSort
	case cli.CmdMatches("UNDUPLICATE"):
		wholeMode = wholeUnduplicate
	case cli.CmdMatches("DUPLICATE"):
		wholeMode = wholeDuplicate
	case cli.CmdMatches("UNIQUE"):
		wholeMode = wholeUnique
	case cli.CmdMatches("REVERSE"):
		wholeMode = wholeReverse
	}
	if wholeMode != wholeNone {
		runWholeFileCommand(wholeMode, ioCtx, cli)
		return
	}

	if cli.CmdMatches("PARALLEL") {
		f1 := ioCtx.FSafeOpen(cli.FullArg[1], "r", false)
		f2 := ioCtx.FSafeOpen(cli.FullArg[2], "r", false)
		if f1 == nil || f2 == nil {
			if f1 != nil {
				_ = f1.Close()
			}
			if f2 != nil {
				_ = f2.Close()
			}
			return
		}
		tmpName := ioCtx.GetTmpName("zz~tools")
		f3 := ioCtx.FSafeOpen(tmpName, "w", false)
		if f3 == nil {
			_ = f1.Close()
			_ = f2.Close()
			return
		}
		r1 := bufio.NewReaderSize(f1, 32*1024)
		r2 := bufio.NewReaderSize(f2, 32*1024)
		w3 := bufio.NewWriterSize(f3, 32*1024)

		ok1, ok2 := true, true
		count1, count2 := 0, 0
		haveFirst := false
		firstLine := ""
		for {
			s1, s2 := "", ""
			if ok1 {
				s1, ok1 = readToolsLine(r1)
				if ok1 {
					count1++
				}
			}
			if ok2 {
				s2, ok2 = readToolsLine(r2)
				if ok2 {
					count2++
				}
			}
			if !ok1 && !ok2 {
				break
			}
			out := s1 + cli.FullArg[4] + s2
			w3.WriteString(out)
			w3.WriteByte('\n')
			if !haveFirst {
				firstLine = out
				haveFirst = true
			}
		}
		if count1 == count2 {
			ioCtx.Print("The input files each had %d lines.  The first output line is:\n", count1)
		} else {
			ioCtx.Print("Warning: file \"%s\" had %d lines while file \"%s\" had %d lines.\n",
				cli.FullArg[1], count1, cli.FullArg[2], count2)
			maxCount := count1
			if count2 > maxCount {
				maxCount = count2
			}
			ioCtx.Print("The output file \"%s\" has %d lines.  The first line is:\n", cli.FullArg[3], maxCount)
		}
		ioCtx.Print("%s\n", firstLine)
		_ = f1.Close()
		_ = f2.Close()
		_ = w3.Flush()
		_ = f3.Close()
		ioCtx.FSafeRename(tmpName, cli.FullArg[3])
		return
	}

	if cli.CmdMatches("NUMBER") {
		f1 := ioCtx.FSafeOpen(cli.FullArg[1], "w", false)
		if f1 == nil {
			return
		}
		w1 := bufio.NewWriterSize(f1, 16*1024)
		first := int(Val(cli.FullArg[2]))
		last := int(Val(cli.FullArg[3]))
		incr := int(Val(cli.FullArg[4]))
		if incr == 0 && first <= last {
			ioCtx.PrintRaw("?Increment cannot be zero.\n")
			_ = f1.Close()
			return
		}
		for i := first; i <= last; i += incr {
			if incr < 0 {
				break
			}
			w1.WriteString(FormatNum(float64(i)))
			w1.WriteByte('\n')
		}
		_ = w1.Flush()
		_ = f1.Close()
		return
	}

	if cli.CmdMatches("COUNT") {
		f1 := ioCtx.FSafeOpen(cli.FullArg[1], "r", false)
		if f1 == nil {
			return
		}
		defer f1.Close()
		r1 := bufio.NewReaderSize(f1, 32*1024)
		needle := cli.FullArg[2]
		lines, lineMatches, totalMatches := 0, 0, 0
		longestLen, firstLongestLine, numLongest, firstMatchLine := 0, 0, 0, 0
		sum := 0.0
		firstMatchText, longestText := "", ""
		for {
			line, ok := readToolsLine(r1)
			if !ok {
				break
			}
			lines++
			if longestLen < len(line) {
				longestLen = len(line)
				longestText = line
				firstLongestLine = lines
				numLongest = 0
			}
			if longestLen == len(line) {
				numLongest++
			}
			if needle == "" {
				if firstMatchLine == 0 {
					firstMatchLine = lines
					firstMatchText = line
				}
				lineMatches++
				totalMatches++
			} else if Instr(1, line, needle) != 0 {
				if firstMatchLine == 0 {
					firstMatchLine = lines
					firstMatchText = line
				}
				lineMatches++
				p := 0
				for {
					p = Instr(p+1, line, needle)
					if p == 0 {
						break
					}
					totalMatches++
				}
			}
			sum += Val(line)
		}
		ioCtx.Print("The file has %d lines.  The string \"%s\" occurs %d times on %d lines.\n",
			lines, needle, totalMatches, lineMatches)
		if firstMatchLine != 0 {
			ioCtx.Print("The first occurrence is on line %d:\n", firstMatchLine)
			ioCtx.Print("%s\n", firstMatchText)
		}
		ioCtx.Print("The first longest line (out of %d) is line %d and has %d characters:\n",
			numLongest, firstLongestLine, longestLen)
		ioCtx.PrintLongLine(longestText, "    ", "")
		ioCtx.PrintLongLine("Stripping all but digits, \".\", and \"-\", the sum of lines is "+FormatNum(sum), "    ", " ")
		return
	}

	if cli.CmdMatches("TYPE") || cli.CmdMatches("T") {
		f1 := ioCtx.FSafeOpen(cli.FullArg[1], "r", false)
		if f1 == nil {
			return
		}
		defer f1.Close()
		r1 := bufio.NewReaderSize(f1, 32*1024)
		count := 10
		if len(cli.RawArgs) > 2 {
			if len(cli.FullArg[2]) > 0 && (cli.FullArg[2][0] == 'A' || cli.FullArg[2][0] == 'a') {
				count = -1
			} else {
				count = int(Val(cli.FullArg[2]))
			}
		}
		for i := 0; count == -1 || i < count; i++ {
			line, ok := readToolsLine(r1)
			if !ok {
				break
			}
			if !ioCtx.Print("%s\n", line) {
				break
			}
		}
		return
	}

	if cli.CmdMatches("UPDATE") {
		f1 := ioCtx.FSafeOpen(cli.FullArg[1], "r", false)
		f2 := ioCtx.FSafeOpen(cli.FullArg[2], "r", false)
		if f1 == nil || f2 == nil {
			if f1 != nil {
				_ = f1.Close()
			}
			if f2 != nil {
				_ = f2.Close()
			}
			return
		}
		if GetRevision(cli.FullArg[4]) == 0 {
			ioCtx.PrintRaw("?The revision tag must be of the form /*nn*/ or /*#nn*/.  Please try again.\n")
			_ = f1.Close()
			_ = f2.Close()
			return
		}
		tmpName := ioCtx.GetTmpName("zz~tools")
		f3 := ioCtx.FSafeOpen(tmpName, "w", false)
		if f3 == nil {
			_ = f1.Close()
			_ = f2.Close()
			return
		}
		Revise(f1, f2, f3, cli.FullArg[4], int(Val(cli.FullArg[5])), ioCtx)
		ioCtx.FSafeRename(tmpName, cli.FullArg[3])
		return
	}

	if cli.CmdMatches("COPY") || cli.CmdMatches("C") {
		tmpName := ioCtx.GetTmpName("zz~tools")
		fOut := ioCtx.FSafeOpen(tmpName, "w", false)
		if fOut == nil {
			return
		}
		wOut := bufio.NewWriterSize(fOut, 32*1024)
		multiple := strings.IndexByte(cli.FullArg[1], ',') >= 0
		remaining := cli.FullArg[1] + ","
		totalLines := 0
		errFlag := false
		for remaining != "" {
			comma := strings.IndexByte(remaining, ',')
			srcName := remaining[:comma]
			remaining = remaining[comma+1:]
			fIn := ioCtx.FSafeOpen(srcName, "r", false)
			if fIn == nil {
				errFlag = true
				break
			}
			rIn := bufio.NewReaderSize(fIn, 32*1024)
			fileLines := 0
			for {
				line, ok := readToolsLine(rIn)
				if !ok {
					break
				}
				totalLines++
				fileLines++
				wOut.WriteString(line)
				wOut.WriteByte('\n')
			}
			_ = fIn.Close()
			if multiple {
				ioCtx.Print("The input file \"%s\" has %d lines.\n", srcName, fileLines)
			}
		}
		if errFlag {
			_ = fOut.Close()
			_ = os.Remove(tmpName)
			return
		}
		_ = wOut.Flush()
		_ = fOut.Close()
		ioCtx.Print("The output file \"%s\" has %d lines.\n", cli.FullArg[2], totalLines)
		ioCtx.FSafeRename(tmpName, cli.FullArg[2])
		return
	}

	ioCtx.PrintRaw("?This command has not been implemented yet.\n")
}
