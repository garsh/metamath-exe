package mm

import (
	"bufio"
	"fmt"
	"math/big"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

const (
	subtypeSyntax     = 1
	subtypeDefinition = 2
	subtypeAxiom      = 3
	subtypeTheorem    = 4
)

func appendHtmlPrefix(out *strings.Builder, altHtml bool, font string) {
	if altHtml {
		out.WriteString("<SPAN ")
		out.WriteString(font)
		out.WriteByte('>')
	}
}

func appendHtmlSuffix(out *strings.Builder, altHtml bool) {
	if altHtml {
		out.WriteString("</SPAN>")
	}
}

func htmlHomePrefix(htmlHome string) string {
	if strings.Contains(htmlHome, "mmset.html") {
		return "mmset.html"
	}
	return "../mpeuni/mmset.html"
}

func hasLabelWildcard(s string) bool {
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '*', '?', '=', '~', '%', '#', '@', ',':
			return true
		}
	}
	return false
}

func doubleSpaces(s string) string {
	var b strings.Builder
	b.Grow(len(s) + len(s)/2 + 4)
	for i := 0; i < len(s); i++ {
		c := s[i]
		b.WriteByte(c)
		if c == ' ' {
			b.WriteByte(' ')
		}
	}
	return b.String()
}

func makeSpaces(count int) string {
	if count <= 0 {
		return ""
	}
	return strings.Repeat(" ", count)
}

func spanEq[T comparable](a, b []T) bool {
	return slices.Equal(a, b)
}

func int64Str(v int64) string {
	return strconv.FormatInt(v, 10)
}

func intStr(v int) string {
	return strconv.Itoa(v)
}

func stmtStr(v StmtId) string {
	return strconv.FormatInt(int64(v), 10)
}

// BigAdd adds two arbitrary-precision non-negative decimal integer strings.
func BigAdd(bignum1, bignum2 string) string {
	len1 := len(bignum1)
	len2 := len(bignum2)
	maxlen := len1
	if len2 > maxlen {
		maxlen = len2
	}
	out := make([]byte, 0, maxlen+1)
	carry := 0
	for p := 1; p <= maxlen; p++ {
		d1 := 0
		if p <= len1 {
			d1 = int(bignum1[len1-p] - '0')
		}
		d2 := 0
		if p <= len2 {
			d2 = int(bignum2[len2-p] - '0')
		}
		dsum := d1 + d2 + carry
		if dsum > 9 {
			dsum -= 10
			carry = 1
		} else {
			carry = 0
		}
		out = append(out, byte(dsum+'0'))
	}
	if carry > 0 {
		out = append(out, byte(carry+'0'))
	}
	for len(out) > 0 && out[len(out)-1] == '0' {
		out = out[:len(out)-1]
	}
	for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
		out[i], out[j] = out[j], out[i]
	}
	return string(out)
}

// BigSub subtracts two arbitrary-precision non-negative decimal integer strings (bignum1 >= bignum2).
func BigSub(bignum1, bignum2 string) string {
	len1 := len(bignum1)
	cmpl := make([]byte, len1)
	for p := 0; p < len1; p++ {
		cmpl[p] = byte(9 - int(bignum1[p]-'0') + '0')
	}
	resStr := BigAdd(string(cmpl), bignum2)
	res := make([]byte, 0, len1)
	if len(resStr) < len1 {
		for i := 0; i < len1-len(resStr); i++ {
			res = append(res, '0')
		}
	}
	res = append(res, resStr...)
	for i := 0; i < len(res); i++ {
		res[i] = byte(9 - int(res[i]-'0') + '0')
	}
	firstNonZero := 0
	for firstNonZero < len(res) && res[firstNonZero] == '0' {
		firstNonZero++
	}
	if firstNonZero > 0 {
		res = res[firstNonZero:]
	}
	return string(res)
}

// Commands implements Metamath user commands modernized from cpp/src/commands.cpp.
type Commands struct {
	db       *Database
	parser   *Parser
	verifier *Verifier
	cli      *CommandLine
	io       *ConsoleIO
	tex      *TexHtmlRenderer
	pa       *ProofAssistant

	// Public MIDI state (mirrors g_midiFlag / g_midiParam).
	MidiFlag  bool
	MidiParam string
	// Saved "used by" HTML string between TypeStatement() and TypeProof().
	PrintStringForUsedBy string

	wffTokenCache TokenId
}

// NewCommands constructs a Commands instance.
func NewCommands(db *Database, parser *Parser, verifier *Verifier, cli *CommandLine, ioCtx *ConsoleIO) *Commands {
	return &Commands{
		db:            db,
		parser:        parser,
		verifier:      verifier,
		cli:           cli,
		io:            ioCtx,
		wffTokenCache: -1,
	}
}

// SetTex attaches the TexHtmlRenderer directly for zero-overhead calls.
func (c *Commands) SetTex(tex *TexHtmlRenderer) {
	c.tex = tex
}

// SetPA attaches the ProofAssistant directly for zero-overhead calls.
func (c *Commands) SetPA(pa *ProofAssistant) {
	c.pa = pa
}

func (c *Commands) writeTexString(s string) {
	if c.tex == nil || len(s) == 0 {
		return
	}
	c.tex.writeTex(s)
}

// TypeStatement displays a statement in text, TeX, or HTML form.
func (c *Commands) TypeStatement(showStmt StmtId, briefFlag, commentOnlyFlag, texFlag, htmlFlag bool) {
	if showStmt <= 0 {
		c.io.Bug(225)
	}

	oldTexFlag := false
	altHtmlFlag := false
	htmlHome := ""
	htmlVarColor := ""
	htmlFont := ""
	if c.tex != nil {
		oldTexFlag = c.tex.OldTexFlag
		altHtmlFlag = c.tex.AltHtmlFlag
		htmlHome = c.tex.HtmlHome
		htmlVarColor = c.tex.HtmlVarColor
		htmlFont = c.tex.HtmlFont
	}

	st := &c.db.Statements[showStmt]
	meta := &c.db.StmtMeta[showStmt]
	math := c.db.MathSpan(showStmt)
	subType := 0

	if !commentOnlyFlag && !briefFlag {
		c.parser.AssignStmtFileAndLineNum(showStmt)
		str1 := "Statement " + stmtStr(showStmt) + " is located on line " + int64Str(meta.LineNum) + " of the file "
		if !texFlag {
			if c.tex != nil {
				c.tex.AssignMathboxInfo()
			}
			str1 += "\"" + meta.FileName + "\"."
			if meta.PinkNumber != 0 {
				str1 += "  Its statement number for HTML pages is " + int64Str(int64(meta.PinkNumber)) + "."
			}
			if c.tex != nil {
				mbUser := c.tex.GetMathboxUser(showStmt)
				if mbUser != "" {
					str1 += "  It is in the mathbox for " + mbUser + "."
				}
			}
			c.io.PrintLongLine(str1, "", " ")
		} else {
			if !htmlFlag {
				c.io.PrintString.Reset()
			}
			c.io.OutputToString = true
			if htmlFlag && texFlag {
				if st.Type == StmtP {
					subType = subtypeTheorem
				} else {
					if st.Type != StmtA {
						c.io.Bug(228)
					}
					if len(math) == 0 || c.db.MathTokens[math[0]].TokenName != "|-" {
						subType = subtypeSyntax
					} else if strings.HasPrefix(meta.LabelName, "ax-") {
						subType = subtypeAxiom
					} else {
						subType = subtypeDefinition
					}
				}
				var subName string
				switch subType {
				case subtypeSyntax:
					subName = "Syntax Definition"
				case subtypeDefinition:
					subName = "Definition"
				case subtypeAxiom:
					subName = "Axiom"
				case subtypeTheorem:
					subName = "Theorem"
				default:
					c.io.Bug(229)
				}
				pink := ""
				if c.tex != nil {
					pink = c.tex.PinkHTML(showStmt)
				}
				var line strings.Builder
				line.WriteString("<CENTER><B><FONT SIZE=\"+1\">")
				line.WriteString(subName)
				line.WriteString(" <FONT COLOR=")
				line.WriteString(GreenTitleColor)
				line.WriteByte('>')
				line.WriteString(meta.LabelName)
				line.WriteString("</FONT></FONT></B>")
				line.WriteString(pink)
				line.WriteString("</CENTER>")
				c.io.PrintLongLine(line.String(), "", "\"")
			}
			c.io.OutputToString = false
		}
	}

	if !briefFlag || commentOnlyFlag {
		descr := c.db.GetDescription(showStmt)
		if descr == "" {
			c.io.Print("?Warning: Statement \"%s\" has no comment\n", meta.LabelName)
			if texFlag && !htmlFlag && !oldTexFlag {
				descr = "TO DO: PUT DESCRIPTION HERE"
			}
		}
		if descr != "" {
			if !texFlag {
				c.io.PrintLongLine("\""+descr+"\"", "", " ")
			} else {
				if !htmlFlag {
					if !oldTexFlag {
						env := "theorem"
						if st.Type == StmtA {
							if strings.HasPrefix(meta.LabelName, "ax-") {
								env = "axiom"
							} else {
								env = "definition"
							}
						}
						descr = "\\begin{" + env + "}\\label{" + env[:3] + ":" + meta.LabelName + "} " + descr
					} else {
						descr = "\n\\vspace{1ex} %2\n\n" + descr
					}
				}
				if c.tex != nil {
					c.tex.PrintTexComment(descr, true, HtmlProcessEverything, true)
				}
			}
		}
	}
	if commentOnlyFlag && !briefFlag {
		return
	}

	var htmlDistinctVars strings.Builder
	htmlDistinctVarsCommaFlag := false
	distVarGrps := 0

	if (briefFlag && !texFlag) || (htmlFlag && texFlag) {
		disjA := c.db.ReqDisjASpan(showStmt)
		disjB := c.db.ReqDisjBSpan(showStmt)
		numD := len(disjA)
		if numD > 0 {
			var str1 strings.Builder
			var ddList []TokenId
			for k := 0; k < numD; k++ {
				a := disjA[k]
				b := disjB[k]
				aIn := slices.Contains(ddList, a)
				bIn := slices.Contains(ddList, b)
				if !aIn && !bIn {
					if !(htmlFlag && texFlag) {
						if k == 0 {
							str1.WriteString("$d")
						} else {
							str1.WriteString(" $.  $d")
						}
					} else {
						htmlDistinctVars.WriteString(" &nbsp; ")
						htmlDistinctVarsCommaFlag = false
						distVarGrps++
					}
					ddList = ddList[:0]
				}
				for n := 0; n < len(ddList); n++ {
					cur := ddList[n]
					if cur != a && cur != b {
						q1 := false
						q2 := false
						for m := 0; m < numD; m++ {
							if (disjA[m] == cur && disjB[m] == a) || (disjB[m] == cur && disjA[m] == a) {
								q1 = true
							}
							if (disjA[m] == cur && disjB[m] == b) || (disjB[m] == cur && disjA[m] == b) {
								q2 = true
							}
							if q1 && q2 {
								break
							}
						}
						if !q1 || !q2 {
							if !(htmlFlag && texFlag) {
								if k == 0 {
									str1.WriteString("$d")
								} else {
									str1.WriteString(" $.  $d")
								}
							} else {
								htmlDistinctVars.WriteString(" &nbsp; ")
								htmlDistinctVarsCommaFlag = false
								distVarGrps++
							}
							ddList = ddList[:0]
							break
						}
					}
				}
				if !slices.Contains(ddList, a) {
					nameA := c.db.MathTokens[a].TokenName
					if !(htmlFlag && texFlag) {
						str1.WriteByte(' ')
						str1.WriteString(nameA)
					} else {
						if htmlDistinctVarsCommaFlag {
							htmlDistinctVars.WriteByte(',')
						}
						htmlDistinctVarsCommaFlag = true
						if c.tex != nil {
							htmlDistinctVars.WriteString(c.tex.TokenToTex(nameA, showStmt))
						} else {
							htmlDistinctVars.WriteString(nameA)
						}
					}
					ddList = append(ddList, a)
				}
				if !slices.Contains(ddList, b) {
					nameB := c.db.MathTokens[b].TokenName
					if !(htmlFlag && texFlag) {
						str1.WriteByte(' ')
						str1.WriteString(nameB)
					} else {
						if htmlDistinctVarsCommaFlag {
							htmlDistinctVars.WriteByte(',')
						}
						htmlDistinctVarsCommaFlag = true
						if c.tex != nil {
							htmlDistinctVars.WriteString(c.tex.TokenToTex(nameB, showStmt))
						} else {
							htmlDistinctVars.WriteString(nameB)
						}
					}
					ddList = append(ddList, b)
				}
			}
			if !(htmlFlag && texFlag) {
				str1.WriteString(" $.")
				c.io.PrintLongLine(str1.String(), "  ", " ")
			}
		}
	}

	reqHyps := c.db.ReqHypSpan(showStmt)
	if briefFlag || texFlag {
		eCount := 0
		for _, h := range reqHyps {
			ht := c.db.Statements[h].Type
			if ht == StmtE {
				eCount++
			}
			if subType == subtypeSyntax && texFlag && htmlFlag && ht == StmtF {
				eCount++
			}
		}
		if eCount > 0 {
			if texFlag {
				c.io.OutputToString = true
			}
			if texFlag && htmlFlag {
				c.io.Print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%s\n", MintBackgroundColor)
				label := "Hypotheses"
				if eCount == 1 {
					label = "Hypothesis"
				}
				c.io.Print("SUMMARY=\"%s\">\n", label)
				c.io.Print("<CAPTION><B>%s</B></CAPTION>\n", label)
				c.io.Print("<TR><TH>Ref\n")
				c.io.Print("</TH><TH>Expression</TH></TR>\n")
			}
			for _, h := range reqHyps {
				ht := c.db.Statements[h].Type
				if ht != StmtE && !(subType == subtypeSyntax && texFlag && htmlFlag && ht == StmtF) {
					continue
				}
				hLabel := c.db.StmtMeta[h].LabelName
				hMath := c.db.MathSpan(h)
				var prefix string
				if !texFlag {
					prefix = stmtStr(h) + " "
				} else {
					prefix = "  "
				}
				prefix += hLabel + " $" + string(ht) + " "
				if !texFlag {
					c.io.PrintLongLine(prefix+c.db.CvtMToString(hMath)+" $.", "      ", " ")
				} else {
					if !(htmlFlag && texFlag) {
						if oldTexFlag && c.tex != nil {
							cont := makeSpaces(len(prefix))
							c.tex.PrintTexLongMath(hMath, prefix, cont, 0, 0)
						}
					} else {
						c.io.OutputToString = true
						c.io.Print("<TR ALIGN=LEFT><TD>%s</TD><TD>\n", hLabel)
						if c.tex != nil {
							c.tex.PrintTexLongMath(hMath, "", "", 0, 0)
						}
					}
				}
			}
			if texFlag && htmlFlag {
				c.io.OutputToString = true
				c.io.Print("</TABLE></CENTER>\n")
			}
		}
	}

	stmtType := st.Type
	var str2 string
	if !texFlag {
		str2 = stmtStr(showStmt) + " "
	} else {
		str2 = "  "
	}
	str2 += meta.LabelName + " $" + string(stmtType) + " "
	if !texFlag {
		line := str2 + c.db.CvtMToString(math)
		if stmtType == StmtP {
			line += " $= ..."
		}
		line += " $."
		c.io.PrintLongLine(line, "      ", " ")
	} else if !(htmlFlag && texFlag) {
		if !oldTexFlag {
			c.io.OutputToString = true
			c.io.Print("\\begin{align}\n")
			hypAndAss := ""
			if c.tex != nil {
				hypAndAss = c.tex.GetTexOrHtmlHypAndAssertion(showStmt)
			}
			c.io.PrintLongLine(hypAndAss+"\\label{eq:"+meta.LabelName+"}\\tag{"+meta.LabelName+"}", "    ", " ")
			c.io.Print("\\end{align}\n")
			env := "theorem"
			if stmtType == StmtA {
				if strings.HasPrefix(meta.LabelName, "ax-") {
					env = "axiom"
				} else {
					env = "definition"
				}
			}
			c.io.Print("\\end{%s}\n", env)
			c.writeTexString(c.io.PrintString.String())
			c.io.PrintString.Reset()
			c.io.OutputToString = false
		} else if c.tex != nil {
			cont := makeSpaces(len(str2))
			c.tex.PrintTexLongMath(math, str2, cont, 0, 0)
		}
	} else {
		c.io.OutputToString = true
		c.io.Print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%s\n", MintBackgroundColor)
		c.io.Print("SUMMARY=\"Assertion\">\n")
		c.io.Print("<CAPTION><B>Assertion</B></CAPTION>\n")
		c.io.Print("<TR><TH>Ref\n")
		c.io.Print("</TH><TH>Expression</TH></TR>\n")
		row := "<TR ALIGN=LEFT><TD><FONT COLOR=" + GreenTitleColor + "><B>" + meta.LabelName + "</B></FONT></TD><TD>"
		c.io.PrintLongLine(row, "      ", " ")
		if c.tex != nil {
			c.tex.PrintTexLongMath(math, "", "", 0, 0)
		}
		c.io.OutputToString = true
		c.io.Print("</TABLE></CENTER>\n")
	}

	if briefFlag {
		return
	}

	if stmtType == StmtA || stmtType == StmtP {
		if texFlag && htmlFlag {
			c.io.OutputToString = true
			c.io.Print("\n")
			c.io.OutputToString = false
		}
		if !texFlag {
			c.io.Print("Its mandatory hypotheses in RPN order are:\n")
			for _, h := range reqHyps {
				ht := c.db.Statements[h].Type
				hLabel := c.db.StmtMeta[h].LabelName
				line := "  " + hLabel + " $" + string(ht) + " " + c.db.CvtMToString(c.db.MathSpan(h)) + " $."
				c.io.PrintLongLine(line, "      ", " ")
			}
			if len(reqHyps) == 0 {
				c.io.Print("  (None)\n")
			}
		} else if texFlag && htmlFlag {
			c.io.OutputToString = true
			c.io.Print("\n")
			c.io.OutputToString = false
		}

		disjA := c.db.ReqDisjASpan(showStmt)
		disjB := c.db.ReqDisjBSpan(showStmt)
		if len(disjA) > 0 && !texFlag {
			var dStr strings.Builder
			for k := 0; k < len(disjA); k++ {
				if k > 0 {
					dStr.WriteString(", ")
				}
				dStr.WriteByte('<')
				dStr.WriteString(c.db.MathTokens[disjA[k]].TokenName)
				dStr.WriteByte(',')
				dStr.WriteString(c.db.MathTokens[disjB[k]].TokenName)
				dStr.WriteByte('>')
			}
			c.io.PrintLongLine("Its mandatory disjoint variable pairs are:  "+dStr.String(), "  ", " ")
		}

		if stmtType == StmtP && !texFlag {
			if optHyps := c.db.GetOptHypList(showStmt); len(optHyps) > 0 {
				c.io.PrintLongLine(
					"Its optional hypotheses are:  "+c.db.CvtRToString(optHyps, false, 0, c.io),
					"      ", " ")
			}
		}

		if stmtType == StmtP && len(meta.OptDisjVarsA) > 0 && !texFlag {
			var dStr strings.Builder
			for k := 0; k < len(meta.OptDisjVarsA); k++ {
				if k > 0 {
					dStr.WriteString(", ")
				}
				dStr.WriteByte('<')
				dStr.WriteString(c.db.MathTokens[meta.OptDisjVarsA[k]].TokenName)
				dStr.WriteByte(',')
				dStr.WriteString(c.db.MathTokens[meta.OptDisjVarsB[k]].TokenName)
				dStr.WriteByte('>')
			}
			c.io.PrintLongLine("Its optional disjoint variable pairs are:  "+dStr.String(), "  ", " ")
		}

		if texFlag && htmlFlag {
			if htmlDistinctVars.Len() > 0 {
				c.io.OutputToString = true
				var line strings.Builder
				line.WriteString("<CENTER><A HREF=\"")
				line.WriteString(htmlHomePrefix(htmlHome))
				line.WriteString("#distinct\">Distinct variable</A> group")
				if distVarGrps > 1 {
					line.WriteByte('s')
				}
				line.WriteString(": ")
				appendHtmlPrefix(&line, altHtmlFlag, htmlFont)
				line.WriteString(htmlDistinctVars.String())
				appendHtmlSuffix(&line, altHtmlFlag)
				line.WriteString("</CENTER>")
				c.io.PrintLongLine(line.String(), "", "\"")
				c.io.OutputToString = false
			}
			allowed := c.HtmlAllowedSubst(showStmt)
			if allowed != "" {
				c.io.OutputToString = true
				c.io.PrintLongLine(allowed, "", "\"")
				c.io.OutputToString = false
			}
			c.io.OutputToString = true
			c.io.Print("<HR NOSHADE SIZE=1>\n")
			c.io.OutputToString = false
		} else if !texFlag {
			reqVars := c.db.ReqVarSpan(showStmt)
			rv := c.db.CvtMToString(reqVars)
			if rv == "" {
				rv = "(None)"
			}
			c.io.PrintLongLine("The statement and its hypotheses require the variables:  "+rv, "      ", " ")
			if stmtType == StmtP {
				if optVars := c.db.GetOptVarList(showStmt); len(optVars) > 0 {
					c.io.PrintLongLine(
						"These additional variables are allowed in its proof:  "+c.db.CvtMToString(optVars),
						"      ", " ")
				}
			}
			c.io.PrintLongLine("The variables it contains are:  "+rv, "      ", " ")
		}
	}

	if texFlag {
		c.io.OutputToString = false
	}

	// HTML syntax / definition breakdown
	if htmlFlag && texFlag {
		if subType == subtypeSyntax {
			for i := showStmt + 1; i <= c.db.NumStatements; i++ {
				if c.db.Statements[i].Type != StmtA {
					continue
				}
				iMath := c.db.MathSpan(i)
				if len(iMath) == 0 || c.db.MathTokens[iMath[0]].TokenName != "|-" {
					continue
				}
				ok := true
				for k := 1; k < len(math); k++ {
					if c.db.MathTokens[math[k]].TokenType == TokCon {
						if !slices.Contains(iMath, math[k]) {
							ok = false
							break
						}
					}
				}
				if ok {
					c.io.OutputToString = true
					iLabel := c.db.StmtMeta[i].LabelName
					pink := ""
					if c.tex != nil {
						pink = c.tex.PinkHTML(i)
					}
					var msg string
					if strings.HasPrefix(iLabel, "ax-") {
						msg = "<CENTER>This syntax is primitive.  The first axiom using it is <A HREF=\"" +
							iLabel + ".html\">" + iLabel + "</A>" + pink +
							".</CENTER><HR NOSHADE SIZE=1>"
					} else {
						msg = "<CENTER>See definition <A HREF=\"" + iLabel + ".html\">" + iLabel + "</A>" +
							pink + " for more information.</CENTER><HR NOSHADE SIZE=1>"
					}
					c.io.PrintLongLine(msg, "", "\"")
					colors := "<CENTER><TABLE CELLSPACING=7><TR><TD ALIGN=LEFT><FONT SIZE=-1>" +
						"<B>Colors of variables:</B> &nbsp;" + htmlVarColor + "</FONT></TD></TR>"
					c.io.PrintLongLine(colors, "", "\"")
					c.io.OutputToString = false
					break
				}
			}
		}

		if (subType == subtypeDefinition || subType == subtypeAxiom) && c.pa != nil {
			if c.wffTokenCache == -1 {
				c.wffTokenCache = -2
				for i := TokenId(0); i < c.db.NumMathTokens; i++ {
					if c.db.MathTokens[i].TokenName == "wff" {
						c.wffTokenCache = i
						break
					}
				}
			}
			if c.wffTokenCache >= 0 {
				mutSt := &c.db.Statements[showStmt]
				mutMeta := &c.db.StmtMeta[showStmt]
				if mutSt.Type != StmtA {
					c.io.Bug(231)
				}
				savedFirstTok := c.db.MathPool[mutSt.MathOffset]
				if c.db.MathTokens[savedFirstTok].TokenName != "|-" {
					c.io.Bug(230)
				}
				mutSt.Type = StmtP
				c.db.MathPool[mutSt.MathOffset] = c.wffTokenCache

				startOff := int(mutSt.MathOffset)
				endOff := startOff + int(mutSt.MathLen)
				wffMath := make(MathString, endOff-startOff)
				copy(wffMath, c.db.MathPool[startOff:endOff])

				pf := c.pa.ProveFloating(wffMath, showStmt, 0, 0, false, 2, true)
				if len(pf) > 0 {
					pf = SquishProof(c.db, pf, c.io)
					if mutMeta.ProofSection.View(c.db.SourceBuf) != "" {
						c.io.Bug(236)
					}
					if mutMeta.ProofSection.Length != 0 {
						c.io.Bug(232)
					}
					pfStr := c.db.CvtRToString(pf, false, 0, c.io)
					savedProofSec := mutMeta.ProofSection
					mutMeta.ProofSection.SetOwned(pfStr)

					c.TypeProof(showStmt, false, 0, 0, 0, false, true, false, false, false,
						true, 0, false, true, true)

					mutMeta.ProofSection = savedProofSec
				} else {
					if c.io.OutputToString {
						c.io.Bug(246)
					}
					c.io.PrintLongLine("?Warning: Unable to generate syntax breakdown for \""+mutMeta.LabelName+"\".",
						"    ", " ")
				}

				mutSt.Type = StmtA
				c.db.MathPool[mutSt.MathOffset] = savedFirstTok
			}
		}

		// Used-by list for HTML page
		c.writeTexString(c.io.PrintString.String())
		c.io.PrintString.Reset()
		if c.io.OutputToString {
			c.io.Bug(242)
		}
		c.io.OutputToString = true

		if subType != subtypeSyntax {
			c.io.OutputToString = false
			c.ensureUsageIndex()
			c.io.OutputToString = true
			kind := "theorem"
			if subType == subtypeAxiom {
				kind = "axiom"
			} else if subType == subtypeDefinition {
				kind = "definition"
			}

			var out strings.Builder
			out.Grow(256)
			out.WriteString("<TR><TD ALIGN=LEFT><FONT SIZE=-1><B>This ")
			out.WriteString(kind)
			out.WriteString(" is used by:</B>")
			var directUsers []StmtId
			if showStmt >= 1 && int(showStmt) < len(c.db.usageDirect) {
				directUsers = c.db.usageDirect[showStmt]
			}
			if len(directUsers) > 0 {
				for _, m := range directUsers {
					if c.db.Statements[m].Type != StmtP {
						c.io.Bug(241)
					}
					mLabel := c.db.StmtMeta[m].LabelName
					pink := ""
					if c.tex != nil {
						pink = c.tex.PinkHTML(m)
					}
					out.WriteString(" &nbsp;<A HREF=\"")
					out.WriteString(mLabel)
					out.WriteString(".html\">")
					out.WriteString(mLabel)
					out.WriteString("</A>\n")
					out.WriteString(pink)
				}
			} else {
				out.WriteString(" (None)")
			}
			out.WriteString("</FONT></TD></TR>")
			if c.io.PrintString.Len() > 0 {
				c.io.Bug(256)
			}
			c.io.PrintString.WriteString(out.String())
		}

		if subType == subtypeTheorem {
			c.PrintStringForUsedBy = c.io.PrintString.String()
			c.io.PrintString.Reset()
		}
		c.io.OutputToString = false

		if st.Type == StmtP {
			c.TypeProof(showStmt, false, 0, 0, 0, true, true, false, false, false,
				true, 0, false, true, true)
		}
		if c.PrintStringForUsedBy != "" {
			c.io.Bug(243)
		}
	}
}

// HtmlDummyVars returns the HTML note listing dummy variables in showStmt's proof.
func (c *Commands) HtmlDummyVars(showStmt StmtId) string {
	htmlFlag := false
	altHtmlFlag := false
	htmlHome := ""
	htmlFont := ""
	if c.tex != nil {
		htmlFlag = c.tex.HtmlFlag
		altHtmlFlag = c.tex.AltHtmlFlag
		htmlHome = c.tex.HtmlHome
		htmlFont = c.tex.HtmlFont
	}

	if !htmlFlag {
		c.io.Bug(261)
	}
	if c.db.Statements[showStmt].Type != StmtP {
		c.io.Bug(262)
	}
	math := c.db.MathSpan(showStmt)
	if len(math) == 0 || c.db.MathTokens[math[0]].TokenName != "|-" {
		return ""
	}

	meta := &c.db.StmtMeta[showStmt]
	optDVA := meta.OptDisjVarsA
	optDVB := meta.OptDisjVarsB
	if len(optDVA) == 0 {
		return ""
	}
	optHyps := c.db.GetOptHypList(showStmt)

	c.parser.ParseProof(showStmt)
	pf := c.db.WrkProof.ProofString

	used := make([]byte, c.db.NumMathTokens)
	dummyVarCount := 0
	var dummyVarList strings.Builder

	for k := 0; k < len(optDVA); k++ {
		for side := 0; side < 2; side++ {
			dv := optDVA[k]
			if side == 1 {
				dv = optDVB[k]
			}
			if dv < 0 || int(dv) >= len(used) {
				continue
			}
			if used[dv] != 0 {
				continue
			}
			for _, hypStmt := range optHyps {
				hMath := c.db.MathSpan(hypStmt)
				if len(hMath) >= 2 && hMath[1] == dv {
					if !slices.Contains(pf, hypStmt) {
						break
					}
					used[dv] = 1
					dummyVarCount++
					tokName := c.db.MathTokens[dv].TokenName
					dummyVarList.WriteByte(' ')
					if c.tex != nil {
						dummyVarList.WriteString(c.tex.TokenToTex(tokName, showStmt))
					} else {
						dummyVarList.WriteString(tokName)
					}
					break
				}
			}
		}
	}

	if dummyVarCount == 0 {
		return ""
	}

	var out strings.Builder
	out.WriteString("<CENTER><A HREF=\"")
	out.WriteString(htmlHomePrefix(htmlHome))
	out.WriteString("#dvnote1\">Dummy variable")
	if dummyVarCount > 1 {
		out.WriteByte('s')
	}
	out.WriteString("</A> ")
	appendHtmlPrefix(&out, altHtmlFlag, htmlFont)
	out.WriteString(dummyVarList.String())
	appendHtmlSuffix(&out, altHtmlFlag)
	if dummyVarCount > 1 {
		out.WriteString(" are mutually distinct and")
	} else {
		out.WriteString(" is")
	}
	out.WriteString(" distinct from all other variables.</CENTER>")
	return out.String()
}

// HtmlAllowedSubst returns the HTML allowed substitution hint line for showStmt.
func (c *Commands) HtmlAllowedSubst(showStmt StmtId) string {
	htmlFlag := false
	altHtmlFlag := false
	htmlHome := ""
	htmlFont := ""
	if c.tex != nil {
		htmlFlag = c.tex.HtmlFlag
		altHtmlFlag = c.tex.AltHtmlFlag
		htmlHome = c.tex.HtmlHome
		htmlFont = c.tex.HtmlFont
	}

	if !htmlFlag {
		c.io.Bug(250)
	}
	math := c.db.MathSpan(showStmt)
	if len(math) == 0 {
		c.io.Bug(254)
	}
	if c.db.MathTokens[math[0]].TokenName != "|-" {
		return ""
	}

	disjA := c.db.ReqDisjASpan(showStmt)
	disjB := c.db.ReqDisjBSpan(showStmt)
	if len(disjA) == 0 {
		return ""
	}

	reqHyps := c.db.ReqHypSpan(showStmt)
	var setVars []TokenId
	for _, h := range reqHyps {
		ht := c.db.Statements[h].Type
		if ht == StmtE {
			continue
		}
		if ht != StmtF {
			c.io.Bug(251)
		}
		hm := c.db.MathSpan(h)
		if len(hm) != 2 {
			c.io.Bug(252)
		}
		if c.db.MathTokens[hm[0]].TokenName == "setvar" {
			setVars = append(setVars, hm[1])
		}
	}

	var allowed strings.Builder
	countInfo := 0
	hasDv := make([]byte, len(setVars))

	for _, h := range reqHyps {
		ht := c.db.Statements[h].Type
		if ht == StmtE {
			continue
		}
		hm := c.db.MathSpan(h)
		tc := c.db.MathTokens[hm[0]].TokenName
		if tc != "wff" && tc != "class" {
			continue
		}
		wcVar := hm[1]
		clear(hasDv)
		for j := 0; j < len(disjA); j++ {
			other := TokenId(-1)
			if disjA[j] == wcVar {
				other = disjB[j]
			} else if disjB[j] == wcVar {
				other = disjA[j]
			}
			if other != -1 {
				for k := 0; k < len(setVars); k++ {
					if setVars[k] == other {
						hasDv[k] = 1
						break
					}
				}
			}
		}
		anyFree := false
		for _, f := range hasDv {
			if f == 0 {
				anyFree = true
				break
			}
		}
		if !anyFree {
			continue
		}

		wcName := c.db.MathTokens[wcVar].TokenName
		countInfo++
		allowed.WriteString(" &nbsp; ")
		if c.tex != nil {
			allowed.WriteString(c.tex.TokenToTex(wcName, showStmt))
		} else {
			allowed.WriteString(wcName)
		}
		allowed.WriteByte('(')
		first := true
		for k := 0; k < len(setVars); k++ {
			if hasDv[k] == 0 {
				if !first {
					allowed.WriteString(", ")
					countInfo++
				}
				first = false
				sName := c.db.MathTokens[setVars[k]].TokenName
				if c.tex != nil {
					allowed.WriteString(c.tex.TokenToTex(sName, showStmt))
				} else {
					allowed.WriteString(sName)
				}
			}
		}
		allowed.WriteByte(')')
	}

	if allowed.Len() == 0 {
		return ""
	}

	var out strings.Builder
	out.WriteString("<CENTER><A HREF=\"")
	out.WriteString(htmlHomePrefix(htmlHome))
	out.WriteString("#allowedsubst\">Allowed substitution</A> hint")
	if countInfo != 1 {
		out.WriteByte('s')
	}
	out.WriteString(": ")
	appendHtmlPrefix(&out, altHtmlFlag, htmlFont)
	out.WriteString(allowed.String())
	appendHtmlSuffix(&out, altHtmlFlag)
	out.WriteString("</CENTER>")
	return out.String()
}

// TypeProof formats and prints a proof (or proof-in-progress) in text, TeX, HTML, or MIDI form.
func (c *Commands) TypeProof(statemNum StmtId, pipFlag bool, startStep, endStep, endIndent int,
	essentialFlag, renumberFlag, unknownFlag, notUnifiedFlag, reverseFlag, noIndentFlag bool,
	splitColumn int, skipRepeatedSteps, texFlag, htmlFlag bool) {
	if htmlFlag && texFlag {
		skipRepeatedSteps = true
	}

	altHtmlFlag := false
	htmlVarColor := ""
	htmlFont := ""
	if c.tex != nil {
		altHtmlFlag = c.tex.AltHtmlFlag
		htmlVarColor = c.tex.HtmlVarColor
		htmlFont = c.tex.HtmlFont
	}
	stmtLabel := c.db.StmtMeta[statemNum].LabelName

	if htmlFlag && texFlag {
		c.io.OutputToString = true
		if essentialFlag {
			dvHtml := c.HtmlDummyVars(statemNum)
			if dvHtml != "" {
				c.io.Print("<CENTER><B>Proof of Theorem <FONT\n")
				c.io.PrintLongLine("   COLOR="+GreenTitleColor+">"+stmtLabel+"</FONT></B></CENTER>", "", "\"")
				c.io.PrintLongLine(dvHtml, "", "\"")
				c.io.Print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%s\n", MintBackgroundColor)
				c.io.Print("SUMMARY=\"Proof of theorem\">\n")
			} else {
				c.io.Print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%s\n", MintBackgroundColor)
				c.io.Print("SUMMARY=\"Proof of theorem\">\n")
				c.io.Print("<CAPTION><B>Proof of Theorem <FONT\n")
				c.io.PrintLongLine("   COLOR="+GreenTitleColor+">"+stmtLabel+"</FONT></B></CAPTION>", "", "\"")
			}
		} else {
			c.io.Print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%s\n", MintBackgroundColor)
			showLabel := c.db.StmtMeta[c.cli.ShowStatement].LabelName
			if strings.HasPrefix(showLabel, "ax-") {
				c.io.Print("SUMMARY=\"Detailed syntax breakdown of axiom\">\n")
				c.io.Print("<CAPTION><B>Detailed syntax breakdown of Axiom <FONT\n")
			} else {
				c.io.Print("SUMMARY=\"Detailed syntax breakdown of definition\">\n")
				c.io.Print("<CAPTION><B>Detailed syntax breakdown of Definition <FONT\n")
			}
			c.io.PrintLongLine("   COLOR="+GreenTitleColor+">"+stmtLabel+"</FONT></B></CAPTION>", "", "\"")
		}
		c.io.Print("<TR><TH>Step</TH><TH>Hyp</TH><TH>Ref\n")
		c.io.Print("</TH><TH>Expression</TH></TR>\n")
		c.io.OutputToString = false
	}

	var pip *ProofInProgress
	if pipFlag && c.pa != nil {
		pip = &c.pa.Pip
	}

	if !pipFlag {
		c.parser.ParseProof(c.cli.ShowStatement)
		if c.db.WrkProof.ErrorSeverity > 1 {
			if htmlFlag && texFlag {
				c.io.OutputToString = true
				c.io.Print("<TD COLSPAN=4><B><FONT COLOR=RED>WARNING: Proof has a severe error.\n")
				c.io.Print("</FONT></B></TD></TR>\n")
				c.io.OutputToString = false
				c.PrintStringForUsedBy = ""
			}
			return
		}
		c.verifier.VerifyProof(c.cli.ShowStatement, true)
	}

	var proof ProofString
	var origProof ProofString
	if !pipFlag {
		origProof = c.db.WrkProof.ProofString
		if c.MidiFlag {
			proof = UnsquishProof(c.db, origProof, c.io)
		} else {
			proof = make(ProofString, len(origProof))
			copy(proof, origProof)
		}
	} else if pip != nil {
		origProof = pip.Proof
		proof = make(ProofString, len(pip.Proof))
		copy(proof, pip.Proof)
	}
	plen := len(proof)

	if htmlFlag && texFlag && !noIndentFlag {
		c.io.Bug(218)
	}

	if skipRepeatedSteps {
		for step := 0; step < plen; step++ {
			s := proof[step]
			if s < 0 {
				continue
			}
			stObj := &c.db.Statements[s]
			if stObj.Type == StmtF || stObj.Type == StmtE || stObj.ReqHypLen == 0 {
				for i := 0; i < step; i++ {
					if s == proof[i] {
						proof[step] = -1000 - StmtId(i)
						break
					}
				}
			}
		}
	}

	isLocalTarget := make([]byte, plen)
	for step := 0; step < plen; step++ {
		s := proof[step]
		if s <= -1000 {
			ref := int(-1000 - s)
			if ref >= 0 && ref < plen {
				isLocalTarget[ref] = 1
			}
		}
	}
	localLabelNames := make([]int, plen)

	indentationLevel := c.db.GetIndentation(proof, 0, c.io)
	targetHyps := c.db.GetTargetHyp(proof, statemNum, c.io)
	var essentialFlags []byte
	if essentialFlag || c.MidiFlag {
		essentialFlags = c.db.GetEssential(proof, c.io)
	}

	if c.MidiFlag {
		c.OutputMidi(plen, indentationLevel, essentialFlags, c.MidiParam, stmtLabel)
		if !pipFlag {
			c.verifier.CleanWrkProof()
		}
		return
	}

	stepRenumber := make([]int, plen)
	nextNum := 0
	maxStepNum := 0
	for step := 0; step < plen; step++ {
		printIt := true
		if renumberFlag && essentialFlag && essentialFlags[step] == 0 {
			printIt = false
		}
		if skipRepeatedSteps && proof[step] < 0 {
			printIt = false
		}
		if printIt {
			nextNum++
			stepRenumber[step] = nextNum
			maxStepNum = nextNum
		}
	}

	var relativeStepNums []int
	if unknownFlag {
		relativeStepNums = c.GetRelStepNums(origProof)
	}

	var notUnifiedFlags []byte
	if notUnifiedFlag {
		if !pipFlag {
			c.io.Bug(205)
		}
		notUnifiedFlags = make([]byte, plen)
		if pip != nil {
			for step := 0; step < plen; step++ {
				if len(pip.Source[step]) > 0 && !spanEq(pip.Target[step], pip.Source[step]) {
					notUnifiedFlags[step] = 1
				}
				if len(pip.User[step]) > 0 && !spanEq(pip.Target[step], pip.User[step]) {
					notUnifiedFlags[step] = 1
				}
			}
		}
	}

	maxStepNumLen := 1
	for i := maxStepNum; i >= 10; i /= 10 {
		maxStepNumLen++
	}

	maxStepNumOffsetLen := 0
	if unknownFlag {
		maxStepNumOffsetLen = 3
		j := 0
		for i := 0; i < plen; i++ {
			j = relativeStepNums[i]
			if j <= 0 {
				break
			}
		}
		for j <= -10 {
			j /= 10
			maxStepNumOffsetLen++
		}
	}

	maxLabelLen := 0
	for step := 0; step < plen; step++ {
		lent := len(c.db.StmtMeta[targetHyps[step]].LabelName)
		s := proof[step]
		lens := 0
		if s < 0 {
			if s <= -1000 {
				ref := int(-1000 - s)
				lens = len(intStr(localLabelNames[ref]))
			} else {
				if s != ProofUnknown {
					c.io.Bug(219)
				}
				lens = 1
			}
		} else {
			if isLocalTarget[step] != 0 {
				localLabelNames[step] = stepRenumber[step]
			}
			lens = len(c.db.StmtMeta[s].LabelName)
		}
		if maxLabelLen < lent+1+lens {
			maxLabelLen = lent + 1 + lens
		}
	}

	const indentInc = 2
	fromStep := 0
	toStep := plen
	byStep := 1
	if reverseFlag {
		fromStep = plen - 1
		toStep = -1
		byStep = -1
	}

	for step := fromStep; step != toStep; step += byStep {
		printIt := true
		if startStep > 0 && step+1 < startStep {
			printIt = false
		}
		if endStep > 0 && step+1 > endStep {
			printIt = false
		}
		if endIndent > 0 && indentationLevel[step]+1 > endIndent {
			printIt = false
		}
		if essentialFlag && essentialFlags[step] == 0 {
			printIt = false
		}
		if notUnifiedFlag && notUnifiedFlags[step] == 0 {
			printIt = false
		}
		if unknownFlag && proof[step] != ProofUnknown {
			printIt = false
		}
		if skipRepeatedSteps && stepRenumber[step] == 0 {
			printIt = false
		}
		if !printIt {
			continue
		}

		var srcLabel, tgtLabel, locLabDecl string
		if !noIndentFlag {
			tgtLabel = c.db.StmtMeta[targetHyps[step]].LabelName
		}
		s := proof[step]
		var typ byte = '?'
		if s < 0 {
			if s <= -1000 {
				ref := int(-1000 - s)
				if skipRepeatedSteps {
					c.io.Bug(220)
				}
				pfx := "="
				if noIndentFlag {
					pfx = "@"
				}
				srcLabel = pfx + intStr(localLabelNames[ref])
				typ = c.db.Statements[proof[ref]].Type
			} else {
				if s != ProofUnknown {
					c.io.Bug(206)
				}
				if noIndentFlag {
					srcLabel = "?"
				} else {
					srcLabel = "=?"
				}
				typ = '?'
			}
		} else {
			if isLocalTarget[step] != 0 && (!noIndentFlag || !skipRepeatedSteps) {
				if noIndentFlag {
					locLabDecl = "@" + intStr(localLabelNames[step]) + ":"
				} else {
					locLabDecl = intStr(localLabelNames[step]) + ":"
				}
			}
			if noIndentFlag {
				srcLabel = c.db.StmtMeta[s].LabelName
				var hypStr string
				hypStep := step - 1
				hypSpan := c.db.ReqHypSpan(s)
				for hyp := len(hypSpan) - 1; hyp >= 0; hyp-- {
					hStmt := hypSpan[hyp]
					if !essentialFlag || c.db.Statements[hStmt].Type == StmtE {
						num := stepRenumber[hypStep]
						if num == 0 {
							if !skipRepeatedSteps {
								c.io.Bug(221)
							}
							hs := proof[hypStep]
							if hs != ProofUnknown {
								if hs > -1000 {
									c.io.Bug(222)
								}
								ref := int(-1000 - hs)
								if localLabelNames[ref] == 0 {
									c.io.Bug(223)
								}
								if localLabelNames[ref] != stepRenumber[ref] {
									c.io.Bug(224)
								}
								num = stepRenumber[ref]
							} else {
								num = int(ProofUnknown)
							}
						}
						tok := "?"
						if num != int(ProofUnknown) {
							tok = intStr(num)
						}
						if hypStr == "" {
							hypStr = tok
						} else {
							hypStr = tok + "," + hypStr
						}
					}
					hypStep -= c.db.GetSubproofLen(proof, hypStep, c.io)
				}
				if hypStr != "" {
					srcLabel = hypStr + " " + srcLabel
				}
			} else {
				srcLabel = "=" + c.db.StmtMeta[s].LabelName
			}
			typ = c.db.Statements[s].Type
		}

		stepNumStr := intStr(stepRenumber[step])
		var startPrefix, srcPrefix, tgtPrefix, userPrefix, contPrefix string
		if noIndentFlag {
			startPrefix = makeSpaces(maxStepNumLen-len(stepNumStr)) + stepNumStr + " " + srcLabel +
				makeSpaces(splitColumn-len(srcLabel)-len(locLabDecl)-1-maxStepNumLen-1) + " " + locLabDecl
			if pipFlag {
				tgtPrefix = startPrefix
				srcPrefix = makeSpaces(maxStepNumLen+1) + makeSpaces(splitColumn-1-maxStepNumLen)
				userPrefix = makeSpaces(maxStepNumLen+1) + "(User)" + makeSpaces(splitColumn-6-1-maxStepNumLen)
			}
			contPrefix = makeSpaces(len(startPrefix) + 4)
		} else {
			offStr := ""
			if unknownFlag {
				if relativeStepNums[step] < 0 {
					offStr = " " + intStr(relativeStepNums[step])
				}
				offStr += makeSpaces(maxStepNumOffsetLen - len(offStr))
			}
			startWithNum := makeSpaces(maxStepNumLen-len(stepNumStr)) + stepNumStr + offStr + " "
			startNoNum := makeSpaces(maxStepNumLen + 1)
			indentCols := indentationLevel[step]*indentInc - len(locLabDecl)
			padCols := maxLabelLen - len(tgtLabel) - len(srcLabel)
			startPrefix = startWithNum + makeSpaces(indentCols) + locLabDecl + tgtLabel + srcLabel + makeSpaces(padCols)
			if pipFlag {
				tgtPrefix = startWithNum + makeSpaces(indentCols) + locLabDecl + tgtLabel + makeSpaces(len(srcLabel)) + makeSpaces(padCols)
				srcPrefix = startNoNum + makeSpaces(indentCols) + makeSpaces(len(locLabDecl)) + makeSpaces(len(tgtLabel)) + srcLabel + makeSpaces(padCols)
				userPrefix = startNoNum + makeSpaces(indentCols) + makeSpaces(len(locLabDecl)) + makeSpaces(len(tgtLabel)) + "=(User)" + makeSpaces(maxLabelLen-len(tgtLabel)-7)
			}
		}

		const rightJustify = "\x01"
		typeTag := " $" + string(typ) + " "
		if !pipFlag {
			sm := c.db.WrkProof.StepMathStrings[step]
			if !texFlag {
				c.io.PrintLongLine(startPrefix+typeTag+c.db.CvtMToString(sm), contPrefix, rightJustify)
			} else if c.tex != nil {
				c.tex.PrintTexLongMath(sm, startPrefix+typeTag, contPrefix, s, indentationLevel[step])
			}
		} else {
			if texFlag {
				c.io.Print("?Unsupported:  HTML or LaTeX proof for NEW_PROOF.\n")
				c.io.Bug(244)
			}
			if pip != nil {
				if len(pip.Source[step]) > 0 && !spanEq(pip.Target[step], pip.Source[step]) {
					c.io.PrintLongLine(tgtPrefix+typeTag+c.db.CvtMToString(pip.Target[step]), contPrefix, rightJustify)
					c.io.PrintLongLine(srcPrefix+"  = "+c.db.CvtMToString(pip.Source[step]), contPrefix, rightJustify)
				} else {
					c.io.PrintLongLine(startPrefix+typeTag+c.db.CvtMToString(pip.Target[step]), contPrefix, rightJustify)
				}
				if len(pip.User[step]) > 0 {
					c.io.PrintLongLine(userPrefix+"  = "+c.db.CvtMToString(pip.User[step]), contPrefix, rightJustify)
				}
			}
		}
	}

	if !pipFlag {
		c.verifier.CleanWrkProof()
	}

	if htmlFlag && texFlag {
		c.io.OutputToString = true
		c.io.Print("</TABLE></CENTER>\n")
		colors := "<CENTER><TABLE CELLSPACING=5><TR><TD ALIGN=LEFT><FONT SIZE=-1>" +
			"<B>Colors of variables:</B> &nbsp;" + htmlVarColor + "</FONT></TD></TR>"
		c.io.PrintLongLine(colors, "", "\"")

		if essentialFlag {
			stmtUsed := make([]byte, c.db.NumStatements+1)
			for _, s := range proof {
				if s > 0 && c.db.Statements[s].Type == StmtA {
					sm := c.db.MathSpan(s)
					if len(sm) > 0 && c.db.MathTokens[sm[0]].TokenName != "|-" {
						stmtUsed[s] = 1
					}
				}
			}

			if c.wffTokenCache == -1 {
				c.wffTokenCache = -2
				for i := TokenId(0); i < c.db.NumMathTokens; i++ {
					if c.db.MathTokens[i].TokenName == "wff" {
						c.wffTokenCache = i
						break
					}
				}
			}
			if c.wffTokenCache >= 0 && c.pa != nil {
				reqHyps := c.db.ReqHypSpan(statemNum)
				for i := -1; i < len(reqHyps); i++ {
					var target MathString
					if i == -1 {
						if c.db.Statements[statemNum].Type != StmtP {
							c.io.Bug(245)
						}
						sm := c.db.MathSpan(statemNum)
						target = make(MathString, len(sm))
						copy(target, sm)
					} else {
						h := reqHyps[i]
						ht := c.db.Statements[h].Type
						if ht == StmtF {
							continue
						}
						if ht != StmtE {
							c.io.Bug(234)
						}
						hm := c.db.MathSpan(h)
						target = make(MathString, len(hm))
						copy(target, hm)
					}
					if len(target) == 0 || c.db.MathTokens[target[0]].TokenName != "|-" {
						break
					}
					target[0] = c.wffTokenCache
					pf := c.pa.ProveFloating(target, statemNum, 0, 0, false, 2, true)
					if len(pf) == 0 {
						break
					}
					for _, s := range pf {
						if s <= 0 {
							c.io.Bug(238)
						}
						if stmtUsed[s] == 0 && c.db.Statements[s].Type == StmtA {
							sm := c.db.MathSpan(s)
							if len(sm) == 0 || c.db.MathTokens[sm[0]].TokenName != "|-" {
								stmtUsed[s] = 1
							} else {
								c.io.Bug(237)
							}
						}
					}
				}
			}

			var row strings.Builder
			for s := StmtId(1); s <= c.db.NumStatements; s++ {
				if stmtUsed[s] == 0 {
					continue
				}
				sLabel := c.db.StmtMeta[s].LabelName
				if sLabel == "cv" {
					continue
				}
				var sym strings.Builder
				sm := c.db.MathSpan(s)
				for i := 1; i < len(sm); i++ {
					tid := sm[i]
					if c.db.MathTokens[tid].TokenType == TokCon {
						tName := c.db.MathTokens[tid].TokenName
						if tName != "(" && tName != "," && tName != ")" && tName != ":" &&
							!(tName == "e." && (sLabel == "cmpt" || sLabel == "cmpt2")) {
							appendHtmlPrefix(&sym, altHtmlFlag, htmlFont)
							if c.tex != nil {
								sym.WriteString(c.tex.TokenToTex(tName, s))
							} else {
								sym.WriteString(tName)
							}
							appendHtmlSuffix(&sym, altHtmlFlag)
							break
						}
					}
				}
				symStr := sym.String()
				if sLabel == "wbr" {
					symStr = "<i> class class class </i>"
				}
				if sLabel == "co" {
					symStr = "(<i>class class class</i>)"
				}
				if row.Len() == 0 {
					row.WriteString("<TR><TD ALIGN=LEFT><FONT SIZE=-1><B>This proof depends on syntax axioms:</B> ")
				}
				pink := ""
				if c.tex != nil {
					pink = c.tex.PinkHTML(s)
				}
				row.WriteString(" &nbsp;")
				row.WriteString(symStr)
				row.WriteString("<A HREF=\"")
				row.WriteString(sLabel)
				row.WriteString(".html\">")
				row.WriteString(sLabel)
				row.WriteString("</A>")
				row.WriteString(pink)
			}
			if row.Len() > 0 {
				row.WriteString("</FONT></TD></TR>")
				c.io.PrintLongLine(row.String(), "", "\"")
				row.Reset()
			}

			traceFlags := make([]byte, c.db.NumStatements+1)
			var unprovedList []StmtId
			c.TraceProofWork(statemNum, true, "", traceFlags, &unprovedList)
			if len(traceFlags) != int(c.db.NumStatements)+1 {
				c.io.Bug(227)
			}

			for s := StmtId(1); s <= c.db.NumStatements; s++ {
				if traceFlags[s] == 0 || c.db.Statements[s].Type != StmtA {
					continue
				}
				sLabel := c.db.StmtMeta[s].LabelName
				if !strings.HasPrefix(sLabel, "ax-") {
					continue
				}
				if row.Len() == 0 {
					row.WriteString("<TR><TD ALIGN=LEFT><FONT SIZE=-1><B>This proof depends on axioms:</B>")
				}
				pink := ""
				if c.tex != nil {
					pink = c.tex.PinkHTML(s)
				}
				row.WriteString(" &nbsp;<A HREF=\"")
				row.WriteString(sLabel)
				row.WriteString(".html\">")
				row.WriteString(sLabel)
				row.WriteString("</A>")
				row.WriteString(pink)
			}
			if row.Len() > 0 {
				row.WriteString("</FONT></TD></TR>")
				c.io.PrintLongLine(row.String(), "", "\"")
				row.Reset()
			}

			for s := StmtId(1); s <= c.db.NumStatements; s++ {
				if traceFlags[s] == 0 || c.db.Statements[s].Type != StmtA {
					continue
				}
				sLabel := c.db.StmtMeta[s].LabelName
				if !strings.HasPrefix(sLabel, "df-") {
					continue
				}
				if row.Len() == 0 {
					row.WriteString("<TR><TD ALIGN=LEFT><FONT SIZE=-1><B>This proof depends on definitions:</B>")
				}
				pink := ""
				if c.tex != nil {
					pink = c.tex.PinkHTML(s)
				}
				row.WriteString(" &nbsp;<A HREF=\"")
				row.WriteString(sLabel)
				row.WriteString(".html\">")
				row.WriteString(sLabel)
				row.WriteString("</A>")
				row.WriteString(pink)
			}
			if row.Len() > 0 {
				row.WriteString("</FONT></TD></TR>")
				c.io.PrintLongLine(row.String(), "", "\"")
				row.Reset()
			}

			if len(unprovedList) > 0 {
				if len(unprovedList) == 1 && unprovedList[0] == statemNum {
					c.io.PrintLongLine(
						"<TR><TD ALIGN=left >&nbsp;<B><FONT COLOR=\"#FF6600\">"+
							"WARNING: This theorem has an incomplete proof.</FONT></B><BR></TD></TR>",
						"", "\"")
				} else {
					c.io.PrintLongLine(
						"<TR><TD ALIGN=left >&nbsp;</TD><TD><B><FONT COLOR=\"#FF6600\">"+
							"WARNING: This proof depends on the following unproved theorem(s): ",
						"", "\"")
					var uRow strings.Builder
					for _, u := range unprovedList {
						uLabel := c.db.StmtMeta[u].LabelName
						uRow.WriteString(" <A HREF=\"")
						uRow.WriteString(uLabel)
						uRow.WriteString(".html\">")
						uRow.WriteString(uLabel)
						uRow.WriteString("</A>")
					}
					uRow.WriteString("</B></FONT></TD></TR>")
					c.io.PrintLongLine(uRow.String(), "", "\"")
				}
			}

			if c.PrintStringForUsedBy != "" {
				if !c.io.OutputToString {
					c.io.Bug(257)
				}
				c.io.PrintLongLine(c.PrintStringForUsedBy, "", "\"")
				c.PrintStringForUsedBy = ""
			} else {
				c.io.Bug(263)
			}
		}
		c.io.OutputToString = false
	}
}

// ShowDetailStep displays detailed unification and substitution info for one proof step.
func (c *Commands) ShowDetailStep(statemNum StmtId, detailStep int) {
	if c.parser.ParseProof(statemNum) != 0 {
		c.io.PrintLongLine("?The proof is incomplete or has an error", "", " ")
		return
	}
	plen := len(c.db.WrkProof.ProofString)
	if detailStep > plen || detailStep < 1 {
		c.io.PrintLongLine("?The step number should be from 1 to "+intStr(plen), "", " ")
		return
	}

	c.verifier.GetStep.Clear()
	c.verifier.GetStep.StepNum = detailStep
	c.parser.ParseProof(statemNum)
	c.verifier.VerifyProof(statemNum, true)

	proof := make(ProofString, len(c.db.WrkProof.ProofString))
	copy(proof, c.db.WrkProof.ProofString)

	isLocalTarget := make([]byte, plen)
	for step := 0; step < plen; step++ {
		s := proof[step]
		if s <= -1000 {
			ref := int(-1000 - s)
			if ref >= 0 && ref < plen {
				isLocalTarget[ref] = 1
			}
		}
	}

	localLabelNames := make([]int, plen)
	targetHyps := c.db.GetTargetHyp(proof, statemNum, c.io)
	nextLocLabNum := 1
	for step := 0; step < plen; step++ {
		if proof[step] >= 0 && isLocalTarget[step] != 0 {
			for c.db.HasAnyLabel(intStr(nextLocLabNum)) {
				nextLocLabNum++
			}
			localLabelNames[step] = nextLocLabNum
			nextLocLabNum++
		}
	}

	dIdx := detailStep - 1
	targetStmt := targetHyps[dIdx]
	tmpStr := c.db.StmtMeta[targetStmt].LabelName
	tmpStr1 := ""
	stmt := proof[dIdx]
	var typ byte = '?'
	if stmt < 0 {
		if stmt <= -1000 {
			ref := int(-1000 - stmt)
			tmpStr += "=" + intStr(localLabelNames[ref])
			typ = c.db.Statements[proof[ref]].Type
		} else {
			if stmt != ProofUnknown {
				c.io.Bug(207)
			}
			tmpStr += "=?"
		}
	} else {
		if isLocalTarget[dIdx] != 0 {
			tmpStr1 = intStr(localLabelNames[dIdx]) + ":"
		}
		tmpStr += "=" + c.db.StmtMeta[stmt].LabelName
		typ = c.db.Statements[stmt].Type
	}

	headerLine := "Proof step " + intStr(detailStep) + ":  " + tmpStr1 + tmpStr + " $" + string(typ) + " " +
		c.db.CvtMToString(c.db.WrkProof.StepMathStrings[dIdx])
	c.io.PrintLongLine(headerLine, "  ", " ")

	var desc strings.Builder
	desc.WriteString("This step assigns ")
	locMsg := ""
	sourceStmt := proof[dIdx]
	if sourceStmt < 0 {
		if sourceStmt <= -1000 {
			ref := int(-1000 - sourceStmt)
			desc.WriteString("step " + intStr(ref) + " (via local label reference \"" + intStr(localLabelNames[ref]) + "\") to ")
		} else {
			if sourceStmt != ProofUnknown {
				c.io.Bug(208)
			}
			desc.WriteString("an unknown statement to ")
		}
	} else {
		desc.WriteString("source \"" + c.db.StmtMeta[sourceStmt].LabelName + "\" ($" + string(c.db.Statements[sourceStmt].Type) + ") to ")
		if isLocalTarget[dIdx] != 0 {
			locMsg = "  This step also declares the local label " + intStr(localLabelNames[dIdx]) + ", which is used later on."
		}
	}

	if detailStep == plen {
		desc.WriteString("the final assertion being proved.")
	} else {
		desc.WriteString("target \"" + c.db.StmtMeta[targetStmt].LabelName + "\" ($" + string(c.db.Statements[targetStmt].Type) + ").")
	}
	desc.WriteString(locMsg)

	if sourceStmt >= 0 {
		srcObj := &c.db.Statements[sourceStmt]
		if srcObj.Type == StmtA || srcObj.Type == StmtP {
			reqHyps := c.db.ReqHypSpan(sourceStmt)
			if len(reqHyps) != len(c.verifier.GetStep.SourceHyps) {
				c.io.Bug(209)
			}
			if len(reqHyps) == 0 {
				desc.WriteString("  The source assertion requires no hypotheses.")
			} else if len(reqHyps) == 1 {
				desc.WriteString("  The source assertion requires the hypothesis ")
			} else {
				desc.WriteString("  The source assertion requires the hypotheses ")
			}
			for i, h := range reqHyps {
				desc.WriteString("\"" + c.db.StmtMeta[h].LabelName + "\" ($" + string(c.db.Statements[h].Type) +
					", step " + intStr(c.verifier.GetStep.SourceHyps[i]+1) + ")")
				if i == 0 && len(reqHyps) == 2 {
					desc.WriteString(" and ")
				} else if i+2 < len(reqHyps) && len(reqHyps) > 2 {
					desc.WriteString(", ")
				} else if i+2 == len(reqHyps) && len(reqHyps) > 2 {
					desc.WriteString(", and ")
				}
			}
			if len(reqHyps) > 0 {
				desc.WriteByte('.')
			}
		}
	}

	if detailStep < plen {
		parentStmt := c.verifier.GetStep.TargetParentStmt
		desc.WriteString("  The parent assertion of the target hypothesis is \"" +
			c.db.StmtMeta[parentStmt].LabelName + "\" ($" + string(c.db.Statements[parentStmt].Type) +
			", step " + intStr(c.verifier.GetStep.TargetParentStep) + ").")
	} else {
		desc.WriteString("  The target has no parent because it is the assertion being proved.")
	}
	c.io.PrintLongLine(desc.String(), "", " ")

	if sourceStmt >= 0 {
		srcObj := &c.db.Statements[sourceStmt]
		if srcObj.Type == StmtA || srcObj.Type == StmtP {
			c.io.Print("The source assertion before substitution was:\n")
			line := "    " + c.db.StmtMeta[sourceStmt].LabelName + " $" + string(srcObj.Type) + " " +
				c.db.CvtMToString(c.db.MathSpan(sourceStmt))
			c.io.PrintLongLine(line, "        ", " ")
			vars := c.verifier.GetStep.SourceSubstVars
			vals := c.verifier.GetStep.SourceSubstVals
			msg := "The following substitutions were made to the source assertion:"
			if len(vars) == 1 {
				msg = "The following substitution was made to the source assertion:"
			}
			c.io.PrintLongLine(msg, "", " ")
			if len(vars) == 0 {
				c.io.Print("    (None)\n")
			} else {
				c.io.Print("    Variable  Substituted with\n")
				for i, v := range vars {
					vName := c.db.MathTokens[v].TokenName
					c.io.PrintLongLine("     "+vName+" "+makeSpaces(9-len(vName))+c.db.CvtMToString(vals[i]),
						"                ", " ")
				}
			}
		}
	}

	if detailStep < plen {
		c.io.Print("The target hypothesis before substitution was:\n")
		line := "    " + c.db.StmtMeta[targetStmt].LabelName + " $" + string(c.db.Statements[targetStmt].Type) + " " +
			c.db.CvtMToString(c.db.MathSpan(targetStmt))
		c.io.PrintLongLine(line, "        ", " ")
		vars := c.verifier.GetStep.TargetSubstVars
		vals := c.verifier.GetStep.TargetSubstVals
		msg := "The following substitutions were made to the target hypothesis:"
		if len(vars) == 1 {
			msg = "The following substitution was made to the target hypothesis:"
		}
		c.io.PrintLongLine(msg, "", " ")
		if len(vars) == 0 {
			c.io.Print("    (None)\n")
		} else {
			c.io.Print("    Variable  Substituted with\n")
			for i, v := range vars {
				vName := c.db.MathTokens[v].TokenName
				c.io.PrintLongLine("     "+vName+" "+makeSpaces(9-len(vName))+c.db.CvtMToString(vals[i]),
					"                ", " ")
			}
		}
	}

	c.verifier.CleanWrkProof()
	c.verifier.GetStep.Clear()
}

// ProofStmtSumm displays a summary of statements used in statemNum's proof.
func (c *Commands) ProofStmtSumm(statemNum StmtId, essentialFlag, texFlag bool) {
	htmlFlag := false
	if c.tex != nil {
		htmlFlag = c.tex.HtmlFlag
	}
	if texFlag && htmlFlag {
		c.io.Bug(239)
	}
	label := c.db.StmtMeta[statemNum].LabelName

	if !texFlag {
		c.io.Print("Summary of statements used in the proof of \"%s\":\n", label)
	} else {
		c.io.OutputToString = true
		if !htmlFlag {
			c.io.Print("\n")
			c.io.PrintRaw("\\vspace{1ex} %3\n")
			c.io.PrintLongLine("Summary of statements used in the proof of {\\tt "+label+"}:", "", " ")
		} else {
			c.io.PrintLongLine("Summary of statements used in the proof of <B>"+label+"</B>:", "", "\"")
		}
		c.io.OutputToString = false
		c.writeTexString(c.io.PrintString.String())
		c.io.PrintString.Reset()
	}

	if c.db.Statements[statemNum].Type != StmtP {
		c.io.Print("  This is not a provable ($p) statement.\n")
		return
	}

	var proof ProofString
	if c.parser.ParseProof(statemNum) > 1 {
		proof = ProofString{ProofUnknown}
	} else {
		proof = make(ProofString, len(c.db.WrkProof.ProofString))
		copy(proof, c.db.WrkProof.ProofString)
	}

	var essentialFlags []byte
	if essentialFlag {
		essentialFlags = c.db.GetEssential(proof, c.io)
	}
	used := make([]byte, c.db.NumStatements+1)
	for step, s := range proof {
		if essentialFlag && essentialFlags[step] == 0 {
			continue
		}
		if s < 0 {
			continue
		}
		t := c.db.Statements[s].Type
		if t != StmtA && t != StmtP {
			continue
		}
		if s > statemNum || s < 1 {
			c.io.Bug(210)
		}
		used[s] = 1
	}

	for stmt := StmtId(1); stmt < statemNum; stmt++ {
		if used[stmt] == 0 {
			continue
		}
		c.parser.AssignStmtFileAndLineNum(stmt)
		meta := &c.db.StmtMeta[stmt]
		locStr := " is located on line " + int64Str(meta.LineNum) + " of the file "
		if !texFlag {
			c.io.Print("\n")
			c.io.PrintLongLine("Statement "+meta.LabelName+locStr+"\""+meta.FileName+"\".", "", " ")
		} else {
			c.io.OutputToString = true
			if !htmlFlag {
				c.io.PrintRaw("\n\n\\vspace{1ex} %4\n")
				c.io.PrintLongLine("Statement {\\tt "+meta.LabelName+"} "+locStr+"{\\tt "+meta.FileName+"}.", "", " ")
				c.io.Print("\n")
			} else {
				c.io.PrintLongLine("Statement <B>"+meta.LabelName+"</B> "+locStr+" <B>"+meta.FileName+"</B> ", "", "\"")
			}
			c.io.OutputToString = false
			c.writeTexString(c.io.PrintString.String())
			c.io.PrintString.Reset()
		}

		descr := c.db.GetDescription(stmt)
		if descr != "" {
			if !texFlag {
				c.io.PrintLongLine("\""+descr+"\"", "", " ")
			} else if c.tex != nil {
				c.tex.PrintTexComment(descr, true, HtmlProcessEverything, true)
			}
		}

		for _, h := range c.db.ReqHypSpan(stmt) {
			ht := c.db.Statements[h].Type
			if essentialFlag && ht == StmtF {
				continue
			}
			hm := c.db.MathSpan(h)
			prefix := "  " + c.db.StmtMeta[h].LabelName + " $" + string(ht) + " "
			if !texFlag {
				c.io.PrintLongLine(prefix+c.db.CvtMToString(hm)+" $.", "      ", " ")
			} else if c.tex != nil {
				c.tex.PrintTexLongMath(hm, prefix, makeSpaces(len(prefix)), 0, 0)
			}
		}

		t := c.db.Statements[stmt].Type
		prefix := "  " + meta.LabelName + " $" + string(t) + " "
		sm := c.db.MathSpan(stmt)
		if !texFlag {
			suffix := " $."
			if t == StmtP {
				suffix = " $= ... $."
			}
			c.io.PrintLongLine(prefix+c.db.CvtMToString(sm)+suffix, "      ", " ")
		} else if c.tex != nil {
			c.tex.PrintTexLongMath(sm, prefix, makeSpaces(len(prefix)), 0, 0)
		}
	}
}

// TraceProof traces statements/axioms used directly or indirectly by statemNum.
// Returns 1 if any match printed/found, 0 if none, -1 if aborted on quit.
func (c *Commands) TraceProof(statemNum StmtId, essentialFlag, axiomFlag bool,
	matchList, traceToList string, testOnlyFlag, abortOnQuit bool) int8 {
	if c.db.Statements[statemNum].Type != StmtP {
		c.io.Bug(249)
	}
	label := c.db.StmtMeta[statemNum].LabelName

	if !testOnlyFlag {
		notQuit := true
		if axiomFlag {
			notQuit = c.io.Print("Statement \"%s\" assumes the following axioms ($a statements):\n", label)
		} else if traceToList == "" {
			notQuit = c.io.Print("The proof of statement \"%s\" uses the following earlier statements:\n", label)
		} else {
			notQuit = c.io.Print("The proof of statement \"%s\" traces back to \"%s\" via:\n", label, traceToList)
		}
		if abortOnQuit && !notQuit {
			return -1
		}
	}

	statementUsedFlags := make([]byte, c.db.NumStatements+1)
	var unprovedList []StmtId
	c.TraceProofWork(statemNum, essentialFlag, traceToList, statementUsedFlags, &unprovedList)
	if len(statementUsedFlags) != int(c.db.NumStatements)+1 {
		c.io.Bug(226)
	}

	var foundFlag int8
	var output strings.Builder
	for stmt := StmtId(1); stmt < statemNum; stmt++ {
		if statementUsedFlags[stmt] == 0 {
			continue
		}
		sLabel := c.db.StmtMeta[stmt].LabelName
		if matchList != "" && !c.db.MatchesLabelList(sLabel, matchList, '*', '?') {
			continue
		}
		foundFlag = 1
		if testOnlyFlag {
			return foundFlag
		}
		t := c.db.Statements[stmt].Type
		if axiomFlag {
			if t == StmtA {
				output.WriteByte(' ')
				output.WriteString(sLabel)
			}
		} else {
			output.WriteByte(' ')
			output.WriteString(sLabel)
			switch t {
			case StmtA:
				output.WriteString("($a)")
			case StmtE:
				output.WriteString("($e)")
			case StmtF:
				output.WriteString("($f)")
			}
		}
	}

	if testOnlyFlag {
		return foundFlag
	}

	if output.Len() > 0 {
		c.io.PrintLongLine(" "+output.String(), "  ", " ")
	} else {
		c.io.PrintLongLine("  (None)", "  ", " ")
	}

	if len(unprovedList) > 0 {
		c.io.Print("Warning: The following traced statement(s) were not proved:\n")
		var uStr strings.Builder
		uStr.WriteString("  ")
		for _, u := range unprovedList {
			uStr.WriteByte(' ')
			uStr.WriteString(c.db.StmtMeta[u].LabelName)
		}
		c.io.PrintLongLine(uStr.String(), "  ", " ")
	}
	return foundFlag
}

// TraceProofWork computes the transitive closure of statements used by statemNum's proof.
func (c *Commands) TraceProofWork(statemNum StmtId, essentialFlag bool, traceToList string,
	statementUsedFlags []byte, unprovedList *[]StmtId) {
	c.TraceProofWorkFromProof(statemNum, nil, essentialFlag, traceToList, statementUsedFlags, unprovedList)
}

// TraceProofWorkFromProof computes the transitive closure of statements used by statemNum's proof,
// using rootProof directly when non-empty instead of parsing statemNum's stored proof section.
func (c *Commands) TraceProofWorkFromProof(statemNum StmtId, rootProof ProofString,
	essentialFlag bool, traceToList string,
	statementUsedFlags []byte, unprovedList *[]StmtId) {
	var traceToFilter []byte
	if traceToList != "" {
		traceToFilter = make([]byte, c.db.NumStatements+1)
		for stmt := StmtId(1); stmt <= c.db.NumStatements; stmt++ {
			t := c.db.Statements[stmt].Type
			if t != StmtA && t != StmtP {
				continue
			}
			if !c.db.MatchesLabelList(c.db.StmtMeta[stmt].LabelName, traceToList, '*', '?') {
				continue
			}
			usage := c.TraceUsage(stmt, true, statemNum)
			traceToFilter[stmt] = 1
			if usage[0] != 0 {
				for j := stmt + 1; j <= c.db.NumStatements; j++ {
					if usage[j] != 0 {
						traceToFilter[j] = 1
					}
				}
			}
		}
	}

	*unprovedList = (*unprovedList)[:0]
	unprovedSeen := make([]byte, c.db.NumStatements+1)
	clear(statementUsedFlags)
	statementUsedFlags[statemNum] = 1

	work := make([]StmtId, 1, 256)
	work[0] = statemNum

	for pos := 0; pos < len(work); pos++ {
		cur := work[pos]
		if c.db.Statements[cur].Type != StmtP {
			continue
		}
		var proof ProofString
		if cur == statemNum && len(rootProof) > 0 {
			proof = rootProof
		} else if c.parser.ParseProof(cur) > 1 {
			proof = ProofString{ProofUnknown}
		} else {
			proof = c.db.WrkProof.ProofString
		}
		var essentialFlags []byte
		if essentialFlag {
			essentialFlags = c.db.GetEssential(proof, c.io)
		}
		for step, s := range proof {
			if essentialFlag && essentialFlags[step] == 0 {
				continue
			}
			if s < 0 {
				if s > -1000 && unprovedSeen[cur] == 0 {
					unprovedSeen[cur] = 1
					*unprovedList = append(*unprovedList, cur)
				}
				continue
			}
			t := c.db.Statements[s].Type
			if t != StmtA && t != StmtP {
				continue
			}
			if statementUsedFlags[s] == 0 {
				if traceToList == "" || traceToFilter[s] != 0 {
					statementUsedFlags[s] = 1
					work = append(work, s)
				}
			}
		}
	}
}

// EnsureAxiomTraceIndex builds (or propagates if stale) the cached transitive
// essential-axiom bitset index on Database. Returns false if database has duplicate labels.
func (c *Commands) EnsureAxiomTraceIndex() bool {
	if c.db.HasDuplicateLabels {
		return false
	}
	ax := c.db.AxiomTrace()
	if ax.Ready {
		if ax.NeedsPropagate {
			c.db.PropagateAxiomTrace(1)
		}
		return true
	}

	total := c.db.NumStatements
	ax.Clear()
	ax.StmtToAxBit = make([]int32, total+1)
	ax.StmtToAssertIdx = make([]int32, total+1)
	for i := range ax.StmtToAxBit {
		ax.StmtToAxBit[i] = -1
		ax.StmtToAssertIdx[i] = -1
	}

	pStmts := make([]StmtId, 0, total)
	numAssert := 0
	for s := StmtId(1); s <= total; s++ {
		t := c.db.Statements[s].Type
		if t == StmtA {
			bit := ax.NumA
			ax.NumA++
			ax.StmtToAxBit[s] = int32(bit)
			ax.AStmtIds = append(ax.AStmtIds, s)
			ax.StmtToAssertIdx[s] = int32(numAssert)
			numAssert++
		} else if t == StmtP {
			ax.StmtToAssertIdx[s] = int32(numAssert)
			numAssert++
			pStmts = append(pStmts, s)
		}
	}

	ax.AxWords = int((ax.NumA + 63) / 64)
	ax.EssRefs = make([][]StmtId, numAssert)
	ax.EssAxBits = make([]uint64, numAssert*ax.AxWords)

	extractEssRefs := func(pf ProofString, essStack, stepEss []byte) ([]StmtId, []byte, []byte, bool) {
		n := len(pf)
		if n == 0 {
			return nil, essStack, stepEss, true
		}
		if cap(stepEss) < n {
			stepEss = make([]byte, n)
		} else {
			stepEss = stepEss[:n]
			clear(stepEss)
		}
		essStack = essStack[:0]
		essStack = append(essStack, 1)
		var refs []StmtId
		stmts := c.db.Statements
		for i := n - 1; i >= 0; i-- {
			var e byte
			if len(essStack) > 0 {
				e = essStack[len(essStack)-1]
				essStack = essStack[:len(essStack)-1]
			}
			e |= stepEss[i]
			stepEss[i] = e
			s := pf[i]
			if s <= -1000 {
				ref := int(-1000 - s)
				if ref < 0 || ref >= i {
					return nil, essStack, stepEss, false
				}
				stepEss[ref] |= e
				continue
			}
			if s < 1 || s > total {
				continue
			}
			st := &stmts[s]
			if st.Type == StmtA || st.Type == StmtP {
				if e != 0 {
					refs = append(refs, s)
				}
				for _, h := range c.db.ReqHypSpan(s) {
					var he byte
					if e != 0 && stmts[h].Type == StmtE {
						he = 1
					}
					essStack = append(essStack, he)
				}
			}
		}
		if len(refs) > 1 {
			slices.Sort(refs)
			refs = slices.Compact(refs)
		}
		return refs, essStack, stepEss, true
	}

	needSerial := make([]byte, len(pStmts))
	for i := range needSerial {
		needSerial[i] = 1
	}
	numWorkers := runtime.GOMAXPROCS(0)
	if numWorkers > 8 {
		numWorkers = 8
	}
	if numWorkers > 1 && len(pStmts) >= 64 {
		var nextIdx atomic.Int64
		const chunk = 64
		nW := (len(pStmts) + chunk - 1) / chunk
		if nW > numWorkers {
			nW = numWorkers
		}
		var wg sync.WaitGroup
		wg.Add(nW)
		for w := 0; w < nW; w++ {
			go func() {
				defer wg.Done()
				var wp WorkingProof
				var essStack, stepEss []byte
				for {
					start := int(nextIdx.Add(chunk) - chunk)
					if start >= len(pStmts) {
						return
					}
					end := start + chunk
					if end > len(pStmts) {
						end = len(pStmts)
					}
					for idx := start; idx < end; idx++ {
						s := pStmts[idx]
						if !c.parser.ParseCompressedProofFast(s, &wp) {
							continue
						}
						ai := ax.StmtToAssertIdx[s]
						var refs []StmtId
						var ok bool
						refs, essStack, stepEss, ok = extractEssRefs(wp.ProofString, essStack, stepEss)
						if ok {
							ax.EssRefs[ai] = refs
							needSerial[idx] = 0
						}
					}
				}
			}()
		}
		wg.Wait()
	}

	var essStack, stepEss []byte
	for idx, s := range pStmts {
		if needSerial[idx] == 0 {
			continue
		}
		ai := ax.StmtToAssertIdx[s]
		if c.parser.ParseProof(s) > 1 {
			continue
		}
		pf := c.db.WrkProof.ProofString
		var refs []StmtId
		var ok bool
		refs, essStack, stepEss, ok = extractEssRefs(pf, essStack, stepEss)
		if !ok {
			ess := c.db.GetEssential(pf, c.io)
			for i, u := range pf {
				if ess[i] == 0 || u < 1 || u > total {
					continue
				}
				ut := c.db.Statements[u].Type
				if ut == StmtA || ut == StmtP {
					refs = append(refs, u)
				}
			}
			if len(refs) > 1 {
				slices.Sort(refs)
				refs = slices.Compact(refs)
			}
		}
		ax.EssRefs[ai] = refs
	}

	aw := ax.AxWords
	for s := StmtId(1); s <= total; s++ {
		t := c.db.Statements[s].Type
		if t == StmtA {
			ai := ax.StmtToAssertIdx[s]
			bit := ax.StmtToAxBit[s]
			if ai >= 0 && bit >= 0 && aw > 0 {
				ax.EssAxBits[int(ai)*aw+int(bit>>6)] |= uint64(1) << uint(bit&63)
			}
		} else if t == StmtP {
			ai := ax.StmtToAssertIdx[s]
			if ai < 0 || aw == 0 {
				continue
			}
			dst := ax.EssAxBits[int(ai)*aw : (int(ai)+1)*aw]
			for _, u := range ax.EssRefs[ai] {
				if u < 1 || u >= s {
					continue
				}
				uai := ax.StmtToAssertIdx[u]
				if uai < 0 {
					continue
				}
				src := ax.EssAxBits[int(uai)*aw : (int(uai)+1)*aw]
				for w := 0; w < aw; w++ {
					dst[w] |= src[w]
				}
			}
		}
	}

	ax.Ready = true
	ax.NeedsPropagate = false
	return true
}

// BuildForbidVector builds out[1..numStatements] where 1 means stmt is $a/$p and
// transitively uses (essential OR floating steps) any statement matching forbidList.
func (c *Commands) BuildForbidVector(forbidList string) ([]byte, bool) {
	total := c.db.NumStatements
	out := make([]byte, total+1)
	if forbidList == "" || c.db.HasDuplicateLabels {
		return out, false
	}
	pStmts := make([]StmtId, 0, total)
	for s := StmtId(1); s <= total; s++ {
		t := c.db.Statements[s].Type
		if t != StmtA && t != StmtP {
			continue
		}
		if c.db.MatchesLabelList(c.db.StmtMeta[s].LabelName, forbidList, '*', '?') {
			out[s] = 1
		}
		if t == StmtP {
			pStmts = append(pStmts, s)
		}
	}
	allRefs := make([][]StmtId, len(pStmts))
	needSerial := make([]byte, len(pStmts))
	for i := range needSerial {
		needSerial[i] = 1
	}
	numWorkers := runtime.GOMAXPROCS(0)
	if numWorkers > 8 {
		numWorkers = 8
	}
	if numWorkers > 1 && len(pStmts) >= 64 {
		var nextIdx atomic.Int64
		const chunk = 64
		nW := (len(pStmts) + chunk - 1) / chunk
		if nW > numWorkers {
			nW = numWorkers
		}
		var wg sync.WaitGroup
		wg.Add(nW)
		for w := 0; w < nW; w++ {
			go func() {
				defer wg.Done()
				var wp WorkingProof
				for {
					start := int(nextIdx.Add(chunk) - chunk)
					if start >= len(pStmts) {
						return
					}
					end := start + chunk
					if end > len(pStmts) {
						end = len(pStmts)
					}
					for idx := start; idx < end; idx++ {
						s := pStmts[idx]
						if !c.parser.ParseCompressedProofFast(s, &wp) {
							continue
						}
						var refs []StmtId
						for _, u := range wp.ProofString {
							if u < 1 || u > total {
								continue
							}
							ut := c.db.Statements[u].Type
							if ut == StmtA || ut == StmtP {
								refs = append(refs, u)
							}
						}
						if len(refs) > 1 {
							slices.Sort(refs)
							refs = slices.Compact(refs)
						}
						allRefs[idx] = refs
						needSerial[idx] = 0
					}
				}
			}()
		}
		wg.Wait()
	}
	for idx, s := range pStmts {
		if needSerial[idx] != 0 {
			if c.parser.ParseProof(s) > 1 {
				continue
			}
			var refs []StmtId
			for _, u := range c.db.WrkProof.ProofString {
				if u < 1 || u > total {
					continue
				}
				ut := c.db.Statements[u].Type
				if ut == StmtA || ut == StmtP {
					refs = append(refs, u)
				}
			}
			if len(refs) > 1 {
				slices.Sort(refs)
				refs = slices.Compact(refs)
			}
			allRefs[idx] = refs
		}
		if out[s] != 0 {
			continue
		}
		for _, u := range allRefs[idx] {
			if u < s && out[u] != 0 {
				out[s] = 1
				break
			}
		}
	}
	return out, true
}

// TraceProofTree displays a recursive proof tree traceback for statemNum.
func (c *Commands) TraceProofTree(statemNum StmtId, essentialFlag bool, endIndent int) {
	label := c.db.StmtMeta[statemNum].LabelName
	if c.db.Statements[statemNum].Type != StmtP {
		c.io.Print("Statement %s is not a $p statement.\n", label)
		return
	}
	c.io.PrintLongLine(
		"The proof tree traceback for statement \""+label+
			"\" follows.  The statements used by each proof are indented one level in, "+
			"below the statement being proved.  Hypotheses are not included.",
		"", " ")
	c.io.Print("\n")

	var foundList []StmtId
	indentShift := 0
	c.traceProofTreeRec(statemNum, essentialFlag, endIndent, 0, &foundList, &indentShift)
}

func (c *Commands) traceProofTreeRec(statemNum StmtId, essentialFlag bool, endIndent, recursDepth int,
	stmtFoundList *[]StmtId, indentShift *int) {
	descrBytes := []byte(Edit(c.db.GetDescription(statemNum),
		EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks))
	for i := 0; i < len(descrBytes); i++ {
		if descrBytes[i] == '\n' {
			descrBytes[i] = ' '
		}
	}
	descr := string(descrBytes)

	const indentIncr = 3
	const maxLineLen = 79

	if (recursDepth*indentIncr - *indentShift) > (c.io.ScreenWidth-maxLineLen)+50 {
		*indentShift += 40 + (c.io.ScreenWidth - maxLineLen)
		c.io.Print("****** Shifting indentation.  Total shift is now %d.\n", *indentShift)
	}
	if (recursDepth*indentIncr-*indentShift) < 1 && *indentShift != 0 {
		*indentShift -= 40 + (c.io.ScreenWidth - maxLineLen)
		c.io.Print("****** Shifting indentation.  Total shift is now %d.\n", *indentShift)
	}

	t := c.db.Statements[statemNum].Type
	label := c.db.StmtMeta[statemNum].LabelName
	out := makeSpaces(recursDepth*indentIncr-*indentShift) + label + " $" + string(t) + "  \"" +
		Edit(descr, EditDiscardLeadingBlanks|EditDiscardTrailingBlanks) + "\""
	maxLen := maxLineLen + (c.io.ScreenWidth - maxLineLen)
	if len(out) > maxLen {
		trunc := maxLen - 3
		if trunc < 0 {
			trunc = 0
		}
		out = out[:trunc] + "..."
	}

	if t == StmtP || t == StmtA {
		c.io.Print("%s\n", out)
	}
	if t != StmtP {
		return
	}
	if endIndent != 0 && endIndent < recursDepth+2 {
		return
	}

	var proof ProofString
	if c.parser.ParseProof(statemNum) > 1 {
		proof = ProofString{ProofUnknown}
	} else {
		proof = make(ProofString, len(c.db.WrkProof.ProofString))
		copy(proof, c.db.WrkProof.ProofString)
	}
	var essentialFlags []byte
	if essentialFlag {
		essentialFlags = c.db.GetEssential(proof, c.io)
	}

	var localFound []StmtId
	var localPrinted []StmtId
	unprovedFlag := false
	for step, s := range proof {
		if essentialFlag && essentialFlags[step] == 0 {
			continue
		}
		if s < 0 {
			if s > -1000 {
				unprovedFlag = true
			}
			continue
		}
		if !slices.Contains(localFound, s) {
			localFound = append(localFound, s)
		}
		if !slices.Contains(*stmtFoundList, s) {
			c.traceProofTreeRec(s, essentialFlag, endIndent, recursDepth+1, stmtFoundList, indentShift)
			localPrinted = append(localPrinted, s)
			*stmtFoundList = append(*stmtFoundList, s)
		}
	}

	var aboveStr strings.Builder
	for _, s := range localFound {
		if !slices.Contains(localPrinted, s) {
			st := c.db.Statements[s].Type
			if st == StmtP || st == StmtA {
				aboveStr.WriteByte(' ')
				aboveStr.WriteString(c.db.StmtMeta[s].LabelName)
			}
		}
	}
	if aboveStr.Len() > 0 {
		c.io.PrintLongLine(
			makeSpaces(indentIncr*(recursDepth+1)-1-*indentShift)+aboveStr.String()+" (shown above)",
			makeSpaces(indentIncr*(recursDepth+2)-*indentShift), " ")
	}
	if unprovedFlag {
		c.io.PrintLongLine(
			makeSpaces(indentIncr*(recursDepth+1)-*indentShift)+"*** Statement "+label+" has not been proved.",
			makeSpaces(indentIncr*(recursDepth+2)), " ")
	}
}

type countStepsState struct {
	stmtCount     []float64
	stmtBigCount  []string
	stmtNodeCount []float64
	stmtDist      []int
	stmtMaxPath   []StmtId
	stmtAveDist   []float64
	stmtProofLen  []int
	stmtUsage     []int
	unprovedFlag  bool
}

// CountSteps counts actual and fully expanded steps in statemNum's proof.
type countChildEdge struct {
	childP StmtId
	count  uint32
}

// CountStepsCache memoizes intrinsic per-node step counts and longest paths across
// repeated CountStepsCached queries (e.g. SHOW TRACE_BACK * / COUNT_STEPS).
type CountStepsCache struct {
	initialized   bool
	essentialFlag bool
	computed      []byte
	proofLen      []int
	dist          []int
	maxPath       []StmtId
	hasUnknown    []byte
	reqHypSub     []int
	count         []float64
	bigCount      []*big.Int
	directP       [][]countChildEdge
	seenGen       []uint32
	subUsage      []uint32
	gen           uint32
	visitedSubs   []StmtId
	bfsQueue      []StmtId
}

func (c *Commands) CountSteps(statemNum StmtId, essentialFlag bool) float64 {
	var cache CountStepsCache
	return c.CountStepsCached(statemNum, essentialFlag, &cache)
}

func (c *Commands) CountStepsCached(statemNum StmtId, essentialFlag bool, cache *CountStepsCache) float64 {
	if !cache.initialized || cache.essentialFlag != essentialFlag {
		n := int(c.db.NumStatements) + 1
		cache.initialized = true
		cache.essentialFlag = essentialFlag
		cache.computed = make([]byte, n)
		cache.proofLen = make([]int, n)
		cache.dist = make([]int, n)
		cache.maxPath = make([]StmtId, n)
		cache.hasUnknown = make([]byte, n)
		cache.reqHypSub = make([]int, n)
		cache.count = make([]float64, n)
		cache.bigCount = make([]*big.Int, n)
		cache.directP = make([][]countChildEdge, n)
		cache.seenGen = make([]uint32, n)
		cache.subUsage = make([]uint32, n)
		cache.gen = 0
	}

	var oneBig = big.NewInt(1)
	var ensureNode func(u StmtId)
	ensureNode = func(u StmtId) {
		if cache.computed[u] != 0 {
			return
		}
		cache.computed[u] = 1
		if c.db.Statements[u].Type != StmtP {
			cache.count[u] = 1.0
			cache.bigCount[u] = oneBig
			cache.dist[u] = 0
			cache.maxPath[u] = 0
			cache.proofLen[u] = 0
			return
		}

		rhs := 0
		for _, h := range c.db.ReqHypSpan(u) {
			if !essentialFlag || c.db.Statements[h].Type == StmtE {
				rhs++
			}
		}
		cache.reqHypSub[u] = rhs

		var proof ProofString
		if c.parser.ParseProof(u) > 1 {
			proof = ProofString{ProofUnknown}
		} else {
			proof = slices.Clone(c.db.WrkProof.ProofString)
		}
		var essentialFlags []byte
		if essentialFlag {
			essentialFlags = c.db.GetEssential(proof, c.io)
		}

		stepCount := 0.0
		bigC := new(big.Int)
		tmpSub := new(big.Int)
		maxD := -2
		maxP := StmtId(0)
		essentialPlen := 0
		unk := false
		var pKids []StmtId

		for step, s := range proof {
			if essentialFlag && essentialFlags[step] == 0 {
				continue
			}
			essentialPlen++
			if s < 0 {
				if s <= -1000 {
					continue
				}
				unk = true
				stepCount += 1.0
				bigC.Add(bigC, oneBig)
			} else {
				ensureNode(s)
				stepCount += cache.count[s]
				bigC.Add(bigC, cache.bigCount[s])
				if c.db.Statements[s].Type == StmtP {
					rsub := cache.reqHypSub[s]
					stepCount -= float64(rsub)
					if rsub > 0 {
						tmpSub.SetInt64(int64(rsub))
						bigC.Sub(bigC, tmpSub)
					}
					pKids = append(pKids, s)
				}
				if maxD < cache.dist[s]+1 {
					maxD = cache.dist[s] + 1
					maxP = s
				}
			}
		}

		if len(pKids) > 0 {
			slices.Sort(pKids)
			edges := make([]countChildEdge, 0, len(pKids))
			for i := 0; i < len(pKids); {
				kid := pKids[i]
				cnt := uint32(1)
				for i+int(cnt) < len(pKids) && pKids[i+int(cnt)] == kid {
					cnt++
				}
				edges = append(edges, countChildEdge{childP: kid, count: cnt})
				i += int(cnt)
			}
			cache.directP[u] = edges
		}

		cache.count[u] = stepCount
		cache.bigCount[u] = bigC
		cache.dist[u] = maxD
		cache.maxPath[u] = maxP
		cache.proofLen[u] = essentialPlen
		if unk {
			cache.hasUnknown[u] = 1
		}
	}

	ensureNode(statemNum)

	cache.gen++
	if cache.gen == 0 {
		clear(cache.seenGen)
		cache.gen = 1
	}
	gen := cache.gen
	cache.visitedSubs = cache.visitedSubs[:0]
	cache.bfsQueue = cache.bfsQueue[:0]
	cache.seenGen[statemNum] = gen
	cache.bfsQueue = append(cache.bfsQueue, statemNum)
	unproved := cache.hasUnknown[statemNum] != 0
	for qi := 0; qi < len(cache.bfsQueue); qi++ {
		u := cache.bfsQueue[qi]
		for _, e := range cache.directP[u] {
			if cache.seenGen[e.childP] != gen {
				cache.seenGen[e.childP] = gen
				cache.subUsage[e.childP] = e.count
				cache.visitedSubs = append(cache.visitedSubs, e.childP)
				cache.bfsQueue = append(cache.bfsQueue, e.childP)
				if cache.hasUnknown[e.childP] != 0 {
					unproved = true
				}
			} else {
				cache.subUsage[e.childP] += e.count
			}
		}
	}

	stepCount := cache.count[statemNum]
	if unproved {
		stepCount = 0.0
	}
	actualSteps := cache.proofLen[statemNum]
	actualSubTheorems := 0
	actualSteps2 := actualSteps
	actualSubTheorems2 := 0
	for _, i := range cache.visitedSubs {
		if i >= statemNum || cache.count[i] == 0.0 {
			continue
		}
		actualSteps += cache.proofLen[i]
		actualSubTheorems++
		if cache.subUsage[i] > 1 {
			actualSubTheorems2++
			actualSteps2 += cache.proofLen[i]
		} else {
			actualSteps2 += cache.proofLen[i] - 1 - cache.reqHypSub[i]
		}
	}

	var pathStr strings.Builder
	cur := statemNum
	for i := cache.dist[statemNum]; i >= 0; i-- {
		if cache.dist[cur] != i {
			c.io.Bug(214)
		}
		pathStr.WriteString(" <- ")
		pathStr.WriteString(c.db.StmtMeta[cur].LabelName)
		cur = cache.maxPath[cur]
	}
	longestPath := ""
	if pathStr.Len() > 4 {
		longestPath = pathStr.String()[4:]
	}

	stepBigCount := ""
	if cache.bigCount[statemNum].Sign() > 0 {
		stepBigCount = cache.bigCount[statemNum].String()
	}
	approx := ""
	if len(stepBigCount) >= 6 {
		lead := (5.0 + Val(stepBigCount[:3])) / 100.0
		approx = " =~ " + Left(FormatNum(lead), 3) + " x 10^" + intStr(len(stepBigCount)-1)
	}

	c.io.PrintLongLine(
		"The statement's actual proof has "+intStr(cache.proofLen[statemNum])+
			" steps.  Backtracking, a total of "+intStr(actualSubTheorems)+
			" different subtheorems are used.  The statement and subtheorems have a total of "+
			intStr(actualSteps)+
			" actual steps.  If subtheorems used only once were eliminated, "+
			"there would be a total of "+intStr(actualSubTheorems2)+
			" subtheorems, and the statement and subtheorems would have a total of "+
			intStr(actualSteps2)+" steps.  The proof would have "+
			stepBigCount+approx+
			" steps if fully expanded back to axiom references.  "+
			"The maximum path length is "+intStr(cache.dist[statemNum])+
			".  A longest path is:  "+longestPath+" .",
		"", " ")

	return stepCount
}

// ensureUsageIndex parses each proof once and records direct statement
// references. Later TraceUsage calls answer from that index until a stored
// proof changes or the database is cleared.
func (c *Commands) ensureUsageIndex() {
	db := c.db
	if db.usageIndexReady {
		return
	}
	n := int(db.NumStatements)
	users := make([][]StmtId, n+1)
	pStmts := make([]StmtId, 0, n/4)
	for stmt := StmtId(1); stmt <= db.NumStatements; stmt++ {
		if db.Statements[stmt].Type == StmtP {
			pStmts = append(pStmts, stmt)
		}
	}

	numWorkers := runtime.GOMAXPROCS(0)
	if numWorkers > 8 {
		numWorkers = 8
	}
	if numWorkers > 1 && len(pStmts) >= 128 {
		refs := make([][]StmtId, len(pStmts))
		needSerial := make([]byte, len(pStmts))
		var nextIdx atomic.Int64
		const chunk = 128
		nW := (len(pStmts) + chunk - 1) / chunk
		if nW > numWorkers {
			nW = numWorkers
		}
		var wg sync.WaitGroup
		wg.Add(nW)
		for w := 0; w < nW; w++ {
			go func() {
				defer wg.Done()
				var wp WorkingProof
				mark := make([]uint32, n+1)
				gen := uint32(1)
				for {
					start := int(nextIdx.Add(chunk) - chunk)
					if start >= len(pStmts) {
						break
					}
					end := start + chunk
					if end > len(pStmts) {
						end = len(pStmts)
					}
					for idx := start; idx < end; idx++ {
						stmt := pStmts[idx]
						if !c.parser.ParseCompressedProofFast(stmt, &wp) {
							needSerial[idx] = 1
							continue
						}
						gen++
						if gen == 0 {
							clear(mark)
							gen = 1
						}
						out := make([]StmtId, 0, len(wp.ProofString))
						for _, s := range wp.ProofString {
							if s < 1 || int(s) > n || s >= stmt {
								continue
							}
							if mark[s] == gen {
								continue
							}
							mark[s] = gen
							out = append(out, s)
						}
						refs[idx] = out
					}
				}
			}()
		}
		wg.Wait()

		mark := make([]uint32, n+1)
		gen := uint32(1)
		for idx, stmt := range pStmts {
			if needSerial[idx] != 0 {
				var proof []StmtId
				if c.parser.ParseProof(stmt) <= 1 {
					proof = db.WrkProof.ProofString
				}
				gen++
				if gen == 0 {
					clear(mark)
					gen = 1
				}
				for _, s := range proof {
					if s < 1 || int(s) > n || s >= stmt {
						continue
					}
					if mark[s] == gen {
						continue
					}
					mark[s] = gen
					users[s] = append(users[s], stmt)
				}
			} else {
				for _, s := range refs[idx] {
					users[s] = append(users[s], stmt)
				}
			}
		}
	} else {
		mark := make([]uint32, n+1)
		gen := uint32(1)
		for _, stmt := range pStmts {
			var proof []StmtId
			if c.parser.ParseProof(stmt) > 1 {
				proof = nil
			} else {
				proof = db.WrkProof.ProofString
			}
			gen++
			if gen == 0 {
				clear(mark)
				gen = 1
			}
			for _, s := range proof {
				if s < 1 || int(s) > n || s >= stmt {
					continue
				}
				if mark[s] == gen {
					continue
				}
				mark[s] = gen
				users[s] = append(users[s], stmt)
			}
		}
	}
	db.usageDirect = users
	db.usageIndexReady = true
}

// traceUsageIndexed answers TraceUsage from usageDirect.
func (c *Commands) traceUsageIndexed(statemNum StmtId, recursiveFlag bool, cutoffStmt StmtId) []byte {
	n := c.db.NumStatements
	if cutoffStmt == 0 || cutoffStmt > n {
		cutoffStmt = n
	}
	used := make([]byte, n+1)
	users := c.db.usageDirect
	if statemNum < 1 || int(statemNum) >= len(users) {
		return used
	}
	if !recursiveFlag {
		anyUsed := false
		for _, s := range users[statemNum] {
			if s > cutoffStmt {
				break
			}
			used[s] = 1
			anyUsed = true
		}
		if anyUsed {
			used[0] = 1
		}
		return used
	}
	// Edges point from a referenced statement to a later proof, which is the
	// same reachability as the forward scan that marks a proof when any step
	// is already used.
	seen := make([]byte, n+1)
	queue := make([]StmtId, 0, 16)
	seen[statemNum] = 1
	queue = append(queue, statemNum)
	anyUsed := false
	for qi := 0; qi < len(queue); qi++ {
		u := queue[qi]
		if int(u) >= len(users) {
			continue
		}
		for _, s := range users[u] {
			if s > cutoffStmt {
				break
			}
			if seen[s] != 0 {
				continue
			}
			seen[s] = 1
			used[s] = 1
			anyUsed = true
			queue = append(queue, s)
		}
	}
	if anyUsed {
		used[0] = 1
	}
	return used
}

// TraceUsage returns a slice sized NumStatements+1 where [0]=1 if any use, [stmt]=1 if stmt uses statemNum.
func (c *Commands) TraceUsage(statemNum StmtId, recursiveFlag bool, cutoffStmt StmtId) []byte {
	if c.db.usageIndexReady {
		return c.traceUsageIndexed(statemNum, recursiveFlag, cutoffStmt)
	}
	stType := c.db.Statements[statemNum].Type
	notEFRec := stType != StmtE && stType != StmtF && !recursiveFlag
	targetLabel := c.db.StmtMeta[statemNum].LabelName

	if cutoffStmt == 0 {
		cutoffStmt = c.db.NumStatements
	}
	used := make([]byte, c.db.NumStatements+1)
	used[statemNum] = 1
	anyUsed := false

	var tmpUnknown ProofString
	for stmt := statemNum + 1; stmt <= cutoffStmt; stmt++ {
		if c.db.Statements[stmt].Type != StmtP {
			continue
		}
		if notEFRec {
			pf := c.db.StmtMeta[stmt].ProofSection.View(c.db.SourceBuf)
			if pf == "" {
				continue
			}
			ws := WhiteSpaceLen(pf)
			pf = pf[ws:]
			if len(pf) > 0 && pf[0] == '(' {
				closePos := strings.IndexByte(pf, ')')
				if closePos < 0 {
					c.io.Bug(217)
				}
				pf = pf[:closePos]
			}
			if !strings.Contains(pf, targetLabel) {
				continue
			}
		}

		var proof []StmtId
		if c.parser.ParseProof(stmt) > 1 {
			if len(tmpUnknown) == 0 {
				tmpUnknown = ProofString{ProofUnknown}
			}
			proof = tmpUnknown
		} else {
			proof = c.db.WrkProof.ProofString
		}

		hit := false
		if !recursiveFlag {
			for _, s := range proof {
				if s == statemNum {
					hit = true
					break
				}
			}
		} else {
			for _, s := range proof {
				if s > 0 && int(s) < len(used) && used[s] != 0 {
					hit = true
					break
				}
			}
		}
		if !hit {
			continue
		}
		used[stmt] = 1
		anyUsed = true
	}

	used[statemNum] = 0
	if anyUsed {
		used[0] = 1
	} else {
		used[0] = 0
	}
	return used
}

// WriteSource writes the database (or a subset/split) to the configured output file.
func (c *Commands) WriteSource(reformatFlag byte, splitFlag, noVersioningFlag, keepSplitsFlag bool, extractLabelList string) {
	fullOutputFn := c.cli.RootDirectory + c.io.OutputFn
	if !splitFlag && extractLabelList == "" {
		c.io.Print("Writing \"%s\"...\n", fullOutputFn)
	}
	if extractLabelList != "" {
		c.WriteExtractedSource(extractLabelList, fullOutputFn, noVersioningFlag)
		return
	}
	if reformatFlag > 0 {
		c.parser.ReformatAll(int(reformatFlag))
	}
	if splitFlag {
		buffer := c.parser.WriteSourceToBuffer()
		for i := 1; i < len(c.db.IncludeCalls); i++ {
			if !c.db.IncludeCalls[i].PushOrPop && c.io.OutputFn == c.db.IncludeCalls[i].IncludedFn {
				c.io.Print("?The output was not written because the main output file name is\n")
				c.io.Print("  the same as an included file.  Use a different name.\n")
				return
			}
		}
		c.parser.WriteSplitSource(&buffer, c.io.OutputFn, c.cli.RootDirectory, c.io.OutputFn,
			noVersioningFlag, keepSplitsFlag)
	} else {
		f := c.io.FSafeOpen(fullOutputFn, "w", noVersioningFlag)
		if f == nil {
			c.io.Print("?Error trying to write \"%s\".\n", fullOutputFn)
		} else {
			bw := bufio.NewWriterSize(f, 256*1024)
			sawInclude := c.parser.WriteSourceToWriter(bw)
			_ = bw.Flush()
			_ = f.Close()
			if !keepSplitsFlag && sawInclude {
				buffer := c.parser.WriteSourceToBuffer()
				c.parser.DeleteSplits(buffer, c.cli.RootDirectory, noVersioningFlag)
			}
		}
	}
	c.io.Print("%d source statement(s) were written.\n", c.db.NumStatements)
}

// WriteExtractedSource extracts statements matching extractLabelList and their dependencies to fullOutputFn.
func (c *Commands) WriteExtractedSource(extractLabelList, fullOutputFn string, noVersioningFlag bool) {
	extractNeeded := make([]byte, c.db.NumStatements+2)
	stmtUsed := make([]byte, c.db.NumStatements+1)
	var unproved []StmtId

	c.io.Print("Tracing back through proofs for $a and $p statements needed...\n")
	if extractLabelList == "*" {
		c.io.Print("   This may take up to 10 minutes.  (For audio alert when done,\n")
		c.io.Print("   type ahead \"b\" then \"<enter>\".)\n")
	}

	for stmt := c.db.NumStatements; stmt >= 1; stmt-- {
		if extractNeeded[stmt] != 0 {
			continue
		}
		if !c.db.MatchesLabelList(c.db.StmtMeta[stmt].LabelName, extractLabelList, '*', '?') {
			continue
		}
		t := c.db.Statements[stmt].Type
		if t == StmtA {
			extractNeeded[stmt] = 1
			continue
		}
		if t != StmtP {
			continue
		}
		c.TraceProofWork(stmt, false, "", stmtUsed, &unproved)
		if len(stmtUsed) != int(c.db.NumStatements)+1 {
			c.io.Bug(268)
		}
		for j := StmtId(1); j <= stmt; j++ {
			if stmtUsed[j] != 0 {
				extractNeeded[j] = 1
			}
		}
	}

	c.io.Print("Determining which ${ and $} scoping statements are needed...\n")
	for stmt := StmtId(1); stmt <= c.db.NumStatements; stmt++ {
		t := c.db.Statements[stmt].Type
		if extractNeeded[stmt] == 0 || (t != StmtA && t != StmtP) {
			continue
		}
		scp := stmt
		for c.db.Statements[scp].BeginScopeStmt != 0 {
			startScp := c.db.Statements[scp].BeginScopeStmt
			if c.db.Statements[startScp].Type != StmtLb {
				c.io.Bug(269)
			}
			if extractNeeded[startScp] != 0 {
				break
			}
			endScp := c.db.Statements[startScp].EndScopeStmt
			if c.db.Statements[endScp].Type != StmtRb {
				c.io.Bug(270)
			}
			extractNeeded[startScp] = 1
			extractNeeded[endScp] = 1
			scp = startScp
		}
	}

	c.io.Print("Adding in $e and $f hypotheses and $d provisos...\n")
	for stmt := StmtId(1); stmt <= c.db.NumStatements; stmt++ {
		t := c.db.Statements[stmt].Type
		if extractNeeded[stmt] == 0 || (t != StmtA && t != StmtP) {
			continue
		}
		meta := &c.db.StmtMeta[stmt]
		for _, h := range c.db.ReqHypSpan(stmt) {
			extractNeeded[h] = 1
		}
		for _, h := range c.db.GetOptHypList(stmt) {
			extractNeeded[h] = 1
		}
		for _, v := range c.db.ReqVarSpan(stmt) {
			extractNeeded[c.db.MathTokens[v].Statement] = 1
		}
		for _, v := range c.db.GetOptVarList(stmt) {
			extractNeeded[c.db.MathTokens[v].Statement] = 1
		}
		for _, d := range meta.ReqDisjVarsStmt {
			extractNeeded[d] = 1
		}
		for _, d := range meta.OptDisjVarsStmt {
			extractNeeded[d] = 1
		}
	}

	c.io.Print("Determining which $c and $v statements are needed...\n")
	for stmt := StmtId(1); stmt <= c.db.NumStatements; stmt++ {
		if extractNeeded[stmt] == 0 {
			continue
		}
		t := c.db.Statements[stmt].Type
		if t != StmtA && t != StmtP && t != StmtE && t != StmtF {
			continue
		}
		for _, tid := range c.db.MathSpan(stmt) {
			extractNeeded[c.db.MathTokens[tid].Statement] = 1
		}
	}

	maxStmt := StmtId(0)
	for stmt := c.db.NumStatements; stmt >= 1; stmt-- {
		if extractNeeded[stmt] != 0 {
			maxStmt = stmt
			break
		}
	}

	c.io.Print("Locating the $t statement if any...\n")
	dollarTStmt := StmtId(0)
	dollarTCmt := ""
	for stmt := StmtId(1); stmt <= c.db.NumStatements+1; stmt++ {
		ls := c.db.StmtMeta[stmt].LabelSection.View(c.db.SourceBuf)
		p1 := strings.Index(ls, "$t")
		if p1 >= 0 {
			dollarTStmt = stmt
			p2 := strings.Index(ls[p1:], "$)")
			endPos := len(ls)
			if p2 >= 0 {
				endPos = p1 + p2 + 2
			}
			prefix := ls[:endPos]
			openPos := strings.LastIndex(prefix, "$(")
			if openPos < 0 {
				openPos = 0
			} else {
				for openPos > 0 && prefix[openPos-1] == ' ' {
					openPos--
				}
			}
			dollarTCmt = "\n" + prefix[openPos:]
			break
		}
	}

	c.io.Print("Analyzing scopes of section headings...\n")
	hdrArrSize := int(c.db.NumStatements) + 2
	hugeNeeded := make([]byte, hdrArrSize)
	bigNeeded := make([]byte, hdrArrSize)
	smallNeeded := make([]byte, hdrArrSize)
	tinyNeeded := make([]byte, hdrArrSize)
	for i := 0; i < hdrArrSize; i++ {
		hugeNeeded[i] = 'N'
		bigNeeded[i] = 'N'
		smallNeeded[i] = 'N'
		tinyNeeded[i] = 'N'
	}

	if c.tex != nil {
		for stmt := StmtId(1); stmt <= maxStmt; stmt++ {
			hugeHdr, bigHdr, smallHdr, tinyHdr, _, _, _, _, _ := c.tex.GetSectionHeadings(stmt, true, true)
			if hugeHdr != "" {
				hugeNeeded[stmt] = '?'
			}
			if bigHdr != "" {
				bigNeeded[stmt] = '?'
			}
			if smallHdr != "" {
				smallNeeded[stmt] = '?'
			}
			if tinyHdr != "" {
				tinyNeeded[stmt] = '?'
			}
		}
	}

	resolveHeader := func(arr []byte, level int) {
		for stmt := StmtId(1); stmt <= maxStmt; stmt++ {
			if arr[stmt] != '?' {
				continue
			}
			needed := false
			for j := stmt; j <= maxStmt; j++ {
				if j > stmt {
					boundary := hugeNeeded[j] != 'N'
					if level >= 1 {
						boundary = boundary || bigNeeded[j] != 'N'
					}
					if level >= 2 {
						boundary = boundary || smallNeeded[j] != 'N'
					}
					if level >= 3 {
						boundary = boundary || tinyNeeded[j] != 'N'
					}
					if boundary {
						break
					}
				}
				if extractNeeded[j] != 0 {
					needed = true
					break
				}
			}
			if needed {
				arr[stmt] = 'Y'
			} else {
				arr[stmt] = 'N'
			}
		}
	}
	resolveHeader(tinyNeeded, 3)
	resolveHeader(smallNeeded, 2)
	resolveHeader(bigNeeded, 1)
	resolveHeader(hugeNeeded, 0)

	c.io.Print("Building $c and $v statements for unused math tokens...\n")
	tokDecl := make([]byte, c.db.NumMathTokens)
	for stmt := StmtId(1); stmt <= c.db.NumStatements; stmt++ {
		if extractNeeded[stmt] == 0 {
			continue
		}
		t := c.db.Statements[stmt].Type
		if t != StmtC && t != StmtV {
			continue
		}
		for _, tid := range c.db.MathSpan(stmt) {
			tokDecl[tid] = 1
		}
	}
	var undeclaredC strings.Builder
	var undeclaredV strings.Builder
	for t := TokenId(0); t < c.db.NumMathTokens; t++ {
		if tokDecl[t] != 0 {
			continue
		}
		mt := &c.db.MathTokens[t]
		if mt.TokenType == TokCon {
			undeclaredC.WriteByte(' ')
			undeclaredC.WriteString(mt.TokenName)
		} else {
			if mt.TokenType != TokVar {
				c.io.Bug(271)
			}
			dupDecl := false
			for j := TokenId(0); j < c.db.NumMathTokens; j++ {
				if j == t {
					continue
				}
				if mt.TokenName == c.db.MathTokens[j].TokenName && tokDecl[j] != 0 {
					dupDecl = true
					break
				}
			}
			if !dupDecl {
				undeclaredV.WriteByte(' ')
				undeclaredV.WriteString(mt.TokenName)
			}
			tokDecl[t] = 1
		}
	}

	c.io.Print("Creating the final output file \"%s\"...\n", fullOutputFn)
	f := c.io.FSafeOpen(fullOutputFn, "w", noVersioningFlag)
	if f == nil {
		c.io.Print("?Error trying to write \"%s\".\n", fullOutputFn)
		return
	}
	bw := bufio.NewWriterSize(f, 64*1024)

	firstLine := ""
	if c.db.NumStatements >= 1 {
		ls := c.db.StmtMeta[1].LabelSection.View(c.db.SourceBuf)
		if nl := strings.IndexByte(ls, '\n'); nl >= 0 {
			firstLine = ls[:nl]
		} else {
			firstLine = ls
		}
		firstLine = Edit(firstLine, EditDiscardLeadingBlanks)
		if len(firstLine) >= 2 {
			firstLine = firstLine[2:]
		}
		if strings.HasPrefix(firstLine, " Extracted from: ") {
			firstLine = firstLine[17:]
		}
	}
	fmt.Fprintf(bw, "$( Extracted from: %s", firstLine)
	if !strings.Contains(firstLine, "$)") {
		bw.WriteString(" $)")
	}
	fmt.Fprintf(bw, "\n$( Created %s %s using \"READ '%s'\" then\n",
		CurrentDate(), CurrentTime(), c.io.InputFn)
	fmt.Fprintf(bw, "   \"WRITE SOURCE '%s' /EXTRACT %s\" $)", fullOutputFn, extractLabelList)

	for stmt := StmtId(1); stmt <= c.db.NumStatements+1; stmt++ {
		hdrSuffix := "\n"
		if extractNeeded[stmt] != 0 {
			hdrSuffix = ""
		}
		if c.tex != nil &&
			(hugeNeeded[stmt] == 'Y' || bigNeeded[stmt] == 'Y' ||
				smallNeeded[stmt] == 'Y' || tinyNeeded[stmt] == 'Y') {
			hugeHdr, bigHdr, smallHdr, tinyHdr, hugeCmt, bigCmt, smallCmt, tinyCmt, _ :=
				c.tex.GetSectionHeadings(stmt, true, true)
			emitHdr := func(flag byte, h, cmt string) {
				if flag != 'Y' {
					return
				}
				c.FixUndefinedLabels(extractNeeded, &cmt)
				bw.WriteString(h)
				bw.WriteString(cmt)
				bw.WriteString(hdrSuffix)
			}
			emitHdr(hugeNeeded[stmt], hugeHdr, hugeCmt)
			emitHdr(bigNeeded[stmt], bigHdr, bigCmt)
			emitHdr(smallNeeded[stmt], smallHdr, smallCmt)
			emitHdr(tinyNeeded[stmt], tinyHdr, tinyCmt)
		}

		if dollarTStmt == stmt {
			bw.WriteByte('\n')
			bw.WriteString(dollarTCmt)
		}

		if extractNeeded[stmt] != 0 {
			buf := c.db.GetDescriptionAndLabel(stmt)
			c.FixUndefinedLabels(extractNeeded, &buf)
			bw.WriteString(buf)
			if stmt == c.db.NumStatements+1 {
				c.io.Bug(272)
			}
			if stmt != c.db.NumStatements+1 {
				stObj := &c.db.Statements[stmt]
				meta := &c.db.StmtMeta[stmt]
				bw.WriteByte('$')
				bw.WriteByte(stObj.Type)
				if stObj.Type != StmtLb && stObj.Type != StmtRb {
					ms := meta.MathSection.View(c.db.SourceBuf)
					if ms != "" {
						bw.WriteString(ms)
					}
					if stObj.Type != StmtP {
						bw.WriteString("$.")
					} else {
						ps := meta.ProofSection.View(c.db.SourceBuf)
						bw.WriteString("$=")
						if ps != "" {
							bw.WriteString(ps)
						}
						bw.WriteString("$.")
					}
				}
				if extractNeeded[stmt+1] == 0 {
					bw.WriteByte('\n')
				}
			}
		}
	}

	if c.io.OutputToString {
		c.io.Bug(273)
	}
	if c.io.PrintString.Len() > 0 {
		c.io.Bug(274)
	}
	c.io.OutputToString = true
	if undeclaredC.Len() > 0 {
		c.io.Print("\n")
		c.io.Print("  $( Unused constants to satisfy the htmldef's in the $ t comment. $)\n")
		c.io.PrintLongLine("  $c"+undeclaredC.String()+" $.", "    ", " ")
	}
	if undeclaredV.Len() > 0 {
		c.io.Print("\n")
		c.io.Print("  $( Unused variables to satisfy the htmldef's in the $ t comment. $)\n")
		c.io.PrintLongLine("  $v"+undeclaredV.String()+" $.", "    ", " ")
	}
	c.io.OutputToString = false
	if c.io.PrintString.Len() > 0 {
		bw.WriteString(c.io.PrintString.String())
		c.io.PrintString.Reset()
	}
	_ = bw.Flush()
	_ = f.Close()

	tot, aCnt, pCnt, axCnt, dfCnt := 0, 0, 0, 0, 0
	for stmt := StmtId(1); stmt <= c.db.NumStatements; stmt++ {
		if extractNeeded[stmt] == 0 {
			continue
		}
		tot++
		t := c.db.Statements[stmt].Type
		if t == StmtA {
			aCnt++
			lbl := c.db.StmtMeta[stmt].LabelName
			if strings.HasPrefix(lbl, "ax-") {
				axCnt++
			}
			if strings.HasPrefix(lbl, "df-") {
				dfCnt++
			}
		} else if t == StmtP {
			pCnt++
		}
	}
	c.io.Print("Extracted %d statements incl. %d $a (%d \"ax-\", %d \"df-\"), %d $p.\n",
		tot, aCnt, axCnt, dfCnt, pCnt)
}

// FixUndefinedLabels converts ~label references outside extracted statements to URLs.
func (c *Commands) FixUndefinedLabels(extractNeeded []byte, buf *string) {
	const ascii4 = byte(4)
	raw := []byte(*buf)
	mathMode := false
	for i := 0; i < len(raw); i++ {
		if raw[i] == '`' {
			mathMode = !mathMode
			continue
		}
		if raw[i] == '~' && mathMode {
			raw[i] = ascii4
		}
	}

	raw = append(raw, ' ', '\n')
	pos := 0
	for pos < len(raw) {
		relTilde := -1
		for i := pos; i < len(raw); i++ {
			if raw[i] == '~' {
				relTilde = i
				break
			}
		}
		if relTilde < 0 {
			break
		}
		tilde := relTilde
		pos = tilde + 1
		if tilde > 0 && raw[tilde-1] == '~' {
			continue
		}
		ws := tilde + 1
		for ws < len(raw) && (raw[ws] == ' ' || raw[ws] == '\n') {
			ws++
		}
		if ws >= len(raw) {
			break
		}
		endPos := -1
		for i := ws; i < len(raw); i++ {
			if raw[i] == ' ' || raw[i] == '\n' {
				endPos = i
				break
			}
		}
		if endPos < 0 {
			break
		}
		label := string(raw[ws:endPos])
		stmtId := c.db.LookupLabel(label)
		if stmtId == -1 || extractNeeded[stmtId] != 0 {
			pos = ws
			continue
		}
		var repl strings.Builder
		repl.Grow(len(label)*2 + 40)
		repl.WriteString(label)
		repl.WriteString("\n ~ http://us.metamath.org/mpeuni/")
		repl.WriteString(label)
		repl.WriteString(".html")
		if raw[endPos] != '\n' {
			repl.WriteByte('\n')
		}
		replStr := repl.String()
		newRaw := make([]byte, 0, len(raw)-(endPos-tilde)+len(replStr))
		newRaw = append(newRaw, raw[:tilde]...)
		newRaw = append(newRaw, replStr...)
		newRaw = append(newRaw, raw[endPos:]...)
		raw = newRaw
		pos = tilde + len(replStr)
	}

	if len(raw) >= 2 {
		raw = raw[:len(raw)-2]
	}
	for i := 0; i < len(raw); i++ {
		if raw[i] == ascii4 {
			raw[i] = '~'
		}
	}
	*buf = string(raw)
}

// EraseSource clears database, markup cache, TeX defs, mathbox info, and proof assistant state.
func (c *Commands) EraseSource() {
	c.db.Clear()
	c.db.ResetMarkupCache()
	c.verifier.GetStep.Clear()
	if c.tex != nil {
		c.tex.EraseTexDefs()
		c.tex.ResetMathboxInfo()
	}
	if c.pa != nil {
		c.pa.ResetAll()
	}
	c.io.ErrorCount = 0
	c.cli.MinSubstLen = 1
}

// VerifyProofs verifies (or syntax-checks) proofs matching labelMatch.
func (c *Commands) VerifyProofs(labelMatch string, verifyFlag bool) {
	clockStart := time.Now()
	isAll := labelMatch == "*"
	if isAll && verifyFlag {
		c.io.PrintRaw("0 10%  20%  30%  40%  50%  60%  70%  80%  90% 100%\n")
	}
	lineLen := 0
	errorFound := false
	var emptyProofList strings.Builder
	total := c.db.NumStatements

	// Parallel read-only fast path for bulk verification.
	var needsReplay []byte
	usedParallel := false
	numWorkers := runtime.GOMAXPROCS(0)
	if numWorkers > 8 {
		numWorkers = 8
	}
	if verifyFlag && !c.db.HasDuplicateLabels && numWorkers > 1 && total >= 64 {
		pStmts := make([]StmtId, 0, int(total)/4)
		for i := StmtId(1); i <= total; i++ {
			if c.db.Statements[i].Type != StmtP {
				continue
			}
			if !isAll && !c.db.MatchesLabelList(c.db.StmtMeta[i].LabelName, labelMatch, '*', '?') {
				continue
			}
			pStmts = append(pStmts, i)
		}
		if len(pStmts) >= 64 {
			usedParallel = true
			needsReplay = make([]byte, int(total)+1)
			for i := range needsReplay {
				needsReplay[i] = 1
			}
			const chunk = 64
			nW := (len(pStmts) + chunk - 1) / chunk
			if nW > numWorkers {
				nW = numWorkers
			}
			var nextIdx atomic.Int64
			var wg sync.WaitGroup
			wg.Add(nW)
			for w := 0; w < nW; w++ {
				go func() {
					defer wg.Done()
					dummyIO := NewConsoleIO()
					dummyIO.OutputToString = true
					var wp WorkingProof
					ver := NewVerifier(c.db, c.parser, dummyIO)
					for {
						start := int(nextIdx.Add(chunk) - chunk)
						if start >= len(pStmts) {
							return
						}
						end := start + chunk
						if end > len(pStmts) {
							end = len(pStmts)
						}
						for idx := start; idx < end; idx++ {
							s := pStmts[idx]
							if c.parser.ParseCompressedProofFast(s, &wp) && ver.VerifyProofFast(s, &wp) {
								needsReplay[s] = 0
							}
						}
					}
				}()
			}
			wg.Wait()
		}
	}

	for i := StmtId(1); i <= total; i++ {
		if isAll && verifyFlag && total > 0 {
			for lineLen < int((50*int64(i))/int64(total)) {
				c.io.PrintRaw(".")
				lineLen++
			}
		}
		if c.db.Statements[i].Type != StmtP {
			continue
		}
		lbl := c.db.StmtMeta[i].LabelName
		if !isAll && !c.db.MatchesLabelList(lbl, labelMatch, '*', '?') {
			continue
		}
		if !isAll && verifyFlag {
			lineLen += len(lbl) + 1
			if lineLen > 72 {
				lineLen = len(lbl) + 1
				c.io.PrintRaw("\n")
			}
			c.io.PrintRaw(lbl)
			c.io.PrintRaw(" ")
		}
		if usedParallel && needsReplay[i] == 0 {
			continue
		}
		k := c.parser.ParseProof(i)
		if k >= 2 {
			errorFound = true
		}
		if k < 2 && verifyFlag {
			if c.verifier.VerifyProof(i, false) >= 2 {
				errorFound = true
			}
			c.verifier.CleanWrkProof()
		}
		if k == 1 {
			if emptyProofList.Len() > 0 {
				emptyProofList.WriteString(", ")
			}
			emptyProofList.WriteString(lbl)
		}
	}
	if verifyFlag {
		c.io.PrintRaw("\n")
	}

	if emptyProofList.Len() > 0 {
		c.io.PrintLongLine("Warning: The following $p statement(s) were not proved:  "+emptyProofList.String(),
			" ", "  ")
	}
	if emptyProofList.Len() == 0 && !errorFound && isAll {
		if verifyFlag {
			elapsed := time.Since(clockStart).Seconds()
			c.io.Print("All proofs in the database were verified in %1.2f s.\n", elapsed)
		} else {
			c.io.Print("All proofs in the database passed the syntax-only check.\n")
		}
	}
}

// VerifyMarkup checks label conventions, formatting, $t definitions, comments, headers, biblio, and mathboxes.
func (c *Commands) VerifyMarkup(labelMatch string, dateCheck, topDateCheck, fileCheck,
	underscoreCheck, mathboxCheck, verboseMode bool) {
	saveHtml := false
	saveAltHtml := false
	if c.tex != nil {
		saveHtml = c.tex.HtmlFlag
		saveAltHtml = c.tex.AltHtmlFlag
	}
	errFound := false

	c.io.Print("Checking statement label conventions...\n")
	const reservedNames = ",CON,PRN,AUX,NUL,COM1,COM2,COM3,COM4,COM5,COM6,COM7,COM8,COM9,LPT1,LPT2,LPT3,LPT4,LPT5,LPT6,LPT7,LPT8,LPT9,"

	for stmtNum := StmtId(1); stmtNum <= c.db.NumStatements; stmtNum++ {
		meta := &c.db.StmtMeta[stmtNum]
		if !c.db.MatchesLabelList(meta.LabelName, labelMatch, '*', '?') {
			continue
		}

		if underscoreCheck && strings.IndexByte(meta.LabelName, '_') >= 0 {
			c.parser.AssignStmtFileAndLineNum(stmtNum)
			c.io.PrintLongLine(
				"?Warning: In statement \""+meta.LabelName+"\" at line "+
					int64Str(meta.LineNum)+" in file \""+meta.FileName+
					"\".  Underscores in labels are not recommended per our conventions.  "+
					"Use the / UNDERSCORE_SKIP qualifier to skip this check.",
				"    ", " ")
			errFound = true
		}

		t := c.db.Statements[stmtNum].Type
		if t != StmtA && t != StmtP {
			continue
		}

		llen := len(meta.LabelName)
		isReserved := false
		if llen >= 2 &&
			(meta.LabelName[0] == 'm' || meta.LabelName[0] == 'M') &&
			(meta.LabelName[1] == 'm' || meta.LabelName[1] == 'M') {
			isReserved = true
		} else if llen == 3 || llen == 4 {
			up := "," + Edit(meta.LabelName, EditUpperCase) + ","
			isReserved = strings.Contains(reservedNames, up)
		}
		if isReserved {
			c.parser.AssignStmtFileAndLineNum(stmtNum)
			c.io.PrintLongLine(
				"?Warning: In statement \""+meta.LabelName+"\" at line "+
					int64Str(meta.LineNum)+" in file \""+meta.FileName+
					"\".  To workaround a Microsoft operating system limitation, the"+
					" the following reserved words cannot be used for label names:"+
					" CON, PRN, AUX, CLOCK$, NUL, COM1, COM2, COM3, COM4, COM5,"+
					" COM6, COM7, COM8, COM9, LPT1, LPT2, LPT3, LPT4, LPT5, LPT6,"+
					" LPT7, LPT8, and LPT9.  Also, \"mm*.html\" is reserved for"+
					" Metamath file names.  Use another name for this label.",
				"    ", " ")
			errFound = true
		}

		if t == StmtA {
			sm := c.db.MathSpan(stmtNum)
			if len(sm) > 0 && c.db.MathTokens[sm[0]].TokenName == "|-" {
				if !strings.HasPrefix(meta.LabelName, "ax-") && !strings.HasPrefix(meta.LabelName, "df-") {
					c.parser.AssignStmtFileAndLineNum(stmtNum)
					c.io.PrintLongLine(
						"?Warning: In the $a statement \""+meta.LabelName+"\" at line "+
							int64Str(meta.LineNum)+" in file \""+meta.FileName+
							"\", the label does not start with \"ax-\" or \"df-\""+
							" per our convention for axiomatic assertions (\"$a |- ...\").",
						"    ", " ")
					errFound = true
				}
			}
		}
	}

	for p1 := TokenId(0); p1 < c.db.NumMathTokens; p1++ {
		mt := &c.db.MathTokens[p1]
		if strings.IndexByte(mt.TokenName, '@') >= 0 {
			sn := mt.Statement
			c.parser.AssignStmtFileAndLineNum(sn)
			m := &c.db.StmtMeta[sn]
			c.io.PrintLongLine(
				"?Warning: The token \""+mt.TokenName+"\" declared at line "+
					int64Str(m.LineNum)+" in file \""+m.FileName+
					"\" has an \"@\" character, which is discouraged because "+
					"\"@\" is traditionally used to replace \"$\" in commented-out "+
					"database source code.",
				"    ", " ")
			errFound = true
		}
		if strings.IndexByte(mt.TokenName, '?') >= 0 {
			sn := mt.Statement
			c.parser.AssignStmtFileAndLineNum(sn)
			m := &c.db.StmtMeta[sn]
			c.io.PrintLongLine(
				"?Warning: The token \""+mt.TokenName+"\" declared at line "+
					int64Str(m.LineNum)+" in file \""+m.FileName+
					"\" has a \"?\" character, which is discouraged because "+
					"\"?\" is sometimes used as a math token search wildcard.",
				"    ", " ")
			errFound = true
		}
	}

	// Check $a ax-* vs $p ax*
	for stmtNum := StmtId(1); stmtNum <= c.db.NumStatements; stmtNum++ {
		if c.db.Statements[stmtNum].Type != StmtA {
			continue
		}
		lbl := c.db.StmtMeta[stmtNum].LabelName
		if !c.db.MatchesLabelList(lbl, labelMatch, '*', '?') {
			continue
		}
		if !strings.HasPrefix(lbl, "ax-") {
			continue
		}
		alt := "ax" + lbl[3:]
		p1 := c.db.LookupLabel(alt)
		if p1 == -1 {
			continue
		}
		if verboseMode {
			c.io.Print("Comparing \"%s\" to \"%s\"...\n", alt, lbl)
		}
		mA := c.db.MathSpan(stmtNum)
		mP := c.db.MathSpan(p1)
		pLbl := c.db.StmtMeta[p1].LabelName
		if !spanEq(mA, mP) {
			c.io.PrintLongLine("?Warning: The assertions for statements \""+lbl+"\" and \""+pLbl+"\" are different.", "  ", " ")
			errFound = true
			continue
		}
		hA := c.db.ReqHypSpan(stmtNum)
		hP := c.db.ReqHypSpan(p1)
		if len(hA) != len(hP) {
			c.io.PrintLongLine("?Warning: Statement \""+lbl+"\" has "+intStr(len(hA))+
				" mandatory hypotheses but \""+pLbl+"\" has "+intStr(len(hP))+".", "  ", " ")
			errFound = true
			continue
		}
		if !spanEq(c.db.ReqDisjASpan(stmtNum), c.db.ReqDisjASpan(p1)) ||
			!spanEq(c.db.ReqDisjBSpan(stmtNum), c.db.ReqDisjBSpan(p1)) {
			c.io.PrintLongLine("?Warning: The mandatory distinct variable pairs for statements \""+
				lbl+"\" and \""+pLbl+"\" are different or have a different order.", "  ", " ")
			errFound = true
			continue
		}
		for p2 := 0; p2 < len(hA); p2++ {
			if !spanEq(c.db.MathSpan(hA[p2]), c.db.MathSpan(hP[p2])) {
				c.io.PrintLongLine("?Warning: The mandatory hypotheses of statements \""+
					lbl+"\" and \""+pLbl+"\" are different.", "  ", " ")
				errFound = true
				break
			}
		}
	}

	// Check line lengths, trailing spaces, and tabs directly in SourceBuf
	src := c.db.SourceBuf
	if len(src) > 0 {
		lnum := 0
		lstart := 0
		for p1 := 0; p1 < len(src); p1++ {
			ch := src[p1]
			if ch == 0 {
				c.io.Bug(260)
			}
			if ch == '\n' {
				lnum++
				if p1 > 0 && src[p1-1] == ' ' {
					c.io.PrintLongLine("?Warning: Line number "+intStr(lnum)+
						" ends with a space character, which is discouraged.", "    ", " ")
					errFound = true
				}
				lineLen := p1 - lstart
				if lineLen > c.io.ScreenWidth {
					c.io.PrintLongLine("?Warning: Line number "+intStr(lnum)+" has "+
						intStr(lineLen)+" characters (should have "+intStr(c.io.ScreenWidth)+" or less):",
						"    ", " ")
					showLen := 0
					if c.io.ScreenWidth > 7 {
						showLen = c.io.ScreenWidth - 7
					}
					if lstart+showLen > len(src) {
						showLen = len(src) - lstart
					}
					c.io.Print("    %s...\n", src[lstart:lstart+showLen])
					errFound = true
				}
				lstart = p1 + 1
			} else if ch == '\t' {
				c.io.PrintLongLine("?Warning: Line number "+intStr(lnum+1)+
					" contains a tab, which is discouraged.", "    ", " ")
				errFound = true
			}
		}
	}

	// Check $t comment content
	if c.tex != nil {
		c.tex.EraseTexDefs()
	}
	c.io.Print("Checking latexdef, htmldef, althtmldef...\n")
	if c.tex != nil {
		c.tex.HtmlFlag = false
		c.tex.AltHtmlFlag = false
		f := c.tex.ReadTexDefs(true, fileCheck)
		if f != 0 {
			errFound = true
		}
		if f != 2 {
			c.tex.HtmlFlag = true
			c.tex.AltHtmlFlag = false
			f = c.tex.ReadTexDefs(true, fileCheck)
			if f != 0 {
				errFound = true
			}
		}
		if f != 2 {
			c.tex.HtmlFlag = true
			c.tex.AltHtmlFlag = true
			f = c.tex.ReadTexDefs(true, fileCheck)
			if f != 0 {
				errFound = true
			}
		}
	}

	c.io.Print("Checking statement comments...\n")
	mostRecentDate := ""
	mostRecentStmt := StmtId(0)
	runSerialStmtComment := func(stmtNum StmtId) {
		t := c.db.Statements[stmtNum].Type
		lbl := c.db.StmtMeta[stmtNum].LabelName
		if c.db.GetContrib(stmtNum, GcContributor, c.io) == DefaultContributor {
			c.io.PrintLongLine("?Warning: Contributor \""+DefaultContributor+
				"\" should be updated in statement \""+lbl+"\".", "    ", " ")
			errFound = true
		}
		if c.db.GetContrib(stmtNum, GcReviser, c.io) == DefaultContributor {
			c.io.PrintLongLine("?Warning: Reviser \""+DefaultContributor+
				"\" should be updated in statement \""+lbl+"\".", "    ", " ")
			errFound = true
		}
		if dateCheck {
			ok := c.db.GetContrib(stmtNum, GcErrorCheckPrint, c.io)
			if len(ok) > 0 && ok[0] == 'F' {
				errFound = true
			}
			mr := c.db.GetContrib(stmtNum, GcMostRecentDate, c.io)
			if CompareDates(mostRecentDate, mr) == -1 {
				mostRecentDate = mr
				mostRecentStmt = stmtNum
			}
		}

		descr := c.db.GetDescription(stmtNum)
		c.cli.ShowStatement = stmtNum
		if c.tex != nil {
			c.tex.ShowStatement = stmtNum
			c.tex.SetTexFile(nil)
			if c.tex.PrintTexComment(descr, false, HtmlProcessEverything+HtmlErrorsOnly, fileCheck) {
				errFound = true
			}
		}

		if t == StmtA && c.db.GetMarkupFlag(stmtNum, MarkupProofDiscouraged) {
			c.io.PrintLongLine("?Warning: Statement \""+lbl+
				"\" is a $a but has a \"(Proof modification is discouraged.)\" tag.", "    ", " ")
			errFound = true
		}
		if len(lbl) >= 3 {
			suf := lbl[len(lbl)-3:]
			if suf == "OLD" || suf == "ALT" {
				if t == StmtP && !c.db.GetMarkupFlag(stmtNum, MarkupProofDiscouraged) {
					c.io.PrintLongLine("?Warning: Statement \""+lbl+"\" has suffix \""+suf+
						"\" but has no \"(Proof modification is discouraged.)\" tag.", "    ", " ")
					errFound = true
				}
				if !c.db.GetMarkupFlag(stmtNum, MarkupUsageDiscouraged) {
					c.io.PrintLongLine("?Warning: Statement \""+lbl+"\" has suffix \""+suf+
						"\" but has no \"(New usage is discouraged.)\" tag.", "    ", " ")
					errFound = true
				}
			}
		}
	}

	if !fileCheck && c.tex != nil {
		c.db.EnsureContribCache()
		c.db.EnsureMarkupCache()
		commentStmts := make([]StmtId, 0, int(c.db.NumStatements)/4)
		for stmtNum := StmtId(1); stmtNum <= c.db.NumStatements; stmtNum++ {
			t := c.db.Statements[stmtNum].Type
			if t != StmtA && t != StmtP {
				continue
			}
			if !c.db.MatchesLabelList(c.db.StmtMeta[stmtNum].LabelName, labelMatch, '*', '?') {
				continue
			}
			commentStmts = append(commentStmts, stmtNum)
		}
		numWorkers := runtime.GOMAXPROCS(0)
		if numWorkers > 8 {
			numWorkers = 8
		}
		if numWorkers > 1 && len(commentStmts) >= 128 {
			needsReplay := make([]byte, len(commentStmts))
			stmtMR := make([]string, len(commentStmts))
			var nextIdx atomic.Int64
			const chunk = 128
			nW := (len(commentStmts) + chunk - 1) / chunk
			if nW > numWorkers {
				nW = numWorkers
			}
			var wg sync.WaitGroup
			wg.Add(nW)
			for w := 0; w < nW; w++ {
				go func() {
					defer wg.Done()
					for {
						start := int(nextIdx.Add(chunk) - chunk)
						if start >= len(commentStmts) {
							break
						}
						end := start + chunk
						if end > len(commentStmts) {
							end = len(commentStmts)
						}
						for idx := start; idx < end; idx++ {
							stmtNum := commentStmts[idx]
							t := c.db.Statements[stmtNum].Type
							lbl := c.db.StmtMeta[stmtNum].LabelName
							descr := c.db.GetDescription(stmtNum)
							mr, defC, defR, contribOk := c.db.CheckContribFast(stmtNum, descr, dateCheck)
							ok := contribOk && !defC && !defR
							if ok {
								ok = c.tex.FastCheckTexComment(descr)
							}
							if ok && t == StmtA && c.db.GetMarkupFlag(stmtNum, MarkupProofDiscouraged) {
								ok = false
							}
							if ok && len(lbl) >= 3 {
								suf := lbl[len(lbl)-3:]
								if suf == "OLD" || suf == "ALT" {
									if t == StmtP && !c.db.GetMarkupFlag(stmtNum, MarkupProofDiscouraged) {
										ok = false
									}
									if !c.db.GetMarkupFlag(stmtNum, MarkupUsageDiscouraged) {
										ok = false
									}
								}
							}
							if dateCheck {
								stmtMR[idx] = mr
							}
							if !ok {
								needsReplay[idx] = 1
							}
						}
					}
				}()
			}
			wg.Wait()

			for idx, stmtNum := range commentStmts {
				if needsReplay[idx] != 0 {
					runSerialStmtComment(stmtNum)
				} else if dateCheck && CompareDates(mostRecentDate, stmtMR[idx]) == -1 {
					mostRecentDate = stmtMR[idx]
					mostRecentStmt = stmtNum
				}
			}
		} else {
			for _, stmtNum := range commentStmts {
				runSerialStmtComment(stmtNum)
			}
		}
	} else {
		for stmtNum := StmtId(1); stmtNum <= c.db.NumStatements; stmtNum++ {
			t := c.db.Statements[stmtNum].Type
			if t != StmtA && t != StmtP {
				continue
			}
			if !c.db.MatchesLabelList(c.db.StmtMeta[stmtNum].LabelName, labelMatch, '*', '?') {
				continue
			}
			runSerialStmtComment(stmtNum)
		}
	}

	if topDateCheck && c.db.NumStatements >= 1 {
		top := c.db.StmtMeta[1].LabelSection.View(c.db.SourceBuf)
		p1 := strings.Index(top, "Version of ")
		if p1 < 0 {
			c.io.PrintLongLine("?Warning: There is no \"Version of \" comment at the top of the file \""+
				c.io.InputFn+"\".", "    ", " ")
			errFound = true
		} else {
			dStart := p1 + 11
			var dateStr string
			if sp := strings.IndexByte(top[dStart:], ' '); sp >= 0 {
				dateStr = top[dStart : dStart+sp]
			} else {
				dateStr = top[dStart:]
			}
			_, _, _, invalid := ParseDate(dateStr)
			if invalid {
				c.io.PrintLongLine("?Warning: The Version date \""+dateStr+
					"\" at the top of file \""+c.io.InputFn+"\" is not a valid date.", "    ", " ")
				errFound = true
			} else if dateCheck && CompareDates(mostRecentDate, dateStr) == 1 {
				c.io.PrintLongLine("?Warning: The \"Version of\" date "+dateStr+
					" at the top of file \""+c.io.InputFn+
					"\" is less recent than the date "+mostRecentDate+
					" in the description of statement \""+c.db.StmtMeta[mostRecentStmt].LabelName+"\".",
					"    ", " ")
				errFound = true
			}
		}
	}

	c.io.Print("Checking section header comments...\n")
	if c.tex != nil {
		for stmtNum := StmtId(1); stmtNum <= c.db.NumStatements; stmtNum++ {
			t := c.db.Statements[stmtNum].Type
			if t != StmtA && t != StmtP {
				continue
			}
			if !c.db.MatchesLabelList(c.db.StmtMeta[stmtNum].LabelName, labelMatch, '*', '?') {
				continue
			}
			_, _, _, _, hugeCmt, bigCmt, smallCmt, tinyCmt, warned :=
				c.tex.GetSectionHeadings(stmtNum, false, false)
			if warned {
				errFound = true
			}
			c.cli.ShowStatement = stmtNum
			c.tex.ShowStatement = stmtNum
			c.tex.SetTexFile(nil)
			f := 0
			const bits = HtmlProcessEverything + HtmlErrorsOnly
			if hugeCmt != "" && c.tex.PrintTexComment(hugeCmt, false, bits, fileCheck) {
				f++
			}
			if bigCmt != "" && c.tex.PrintTexComment(bigCmt, false, bits, fileCheck) {
				f++
			}
			if smallCmt != "" && c.tex.PrintTexComment(smallCmt, false, bits, fileCheck) {
				f++
			}
			if tinyCmt != "" && c.tex.PrintTexComment(tinyCmt, false, bits, fileCheck) {
				f++
			}
			if f != 0 {
				c.io.Print("    (The warning above refers to a header above the referenced statement.)\n")
				errFound = true
			}
		}
	}

	c.io.Print("Checking bibliographic references...\n")
	if c.tex != nil && c.tex.WriteBibliography("mmbiblio.html", labelMatch, true, fileCheck) != 0 {
		errFound = true
	}

	if mathboxCheck && c.tex != nil {
		c.io.Print("Checking mathbox independence...\n")
		c.tex.AssignMathboxInfo()
		mboxes := len(c.tex.MathboxStart)
		mbStmt := c.tex.MathboxStmt

		type mbItem struct {
			pmbox int
			start StmtId
			pstmt StmtId
		}
		type mbResult struct {
			needSerial bool
			badRefs    []StmtId
		}
		var items []mbItem
		for pmbox := 2; pmbox <= mboxes; pmbox++ {
			start := c.tex.MathboxStart[pmbox-1]
			end := c.tex.MathboxEnd[pmbox-1]
			for pstmt := start; pstmt <= end; pstmt++ {
				if c.db.Statements[pstmt].Type == StmtP {
					items = append(items, mbItem{pmbox: pmbox, start: start, pstmt: pstmt})
				}
			}
		}

		numWorkers := runtime.GOMAXPROCS(0)
		if numWorkers > 8 {
			numWorkers = 8
		}
		results := make([]mbResult, len(items))
		if numWorkers > 1 && len(items) >= 64 {
			var nextIdx atomic.Int64
			const chunk = 64
			nW := (len(items) + chunk - 1) / chunk
			if nW > numWorkers {
				nW = numWorkers
			}
			var wg sync.WaitGroup
			wg.Add(nW)
			for w := 0; w < nW; w++ {
				go func() {
					defer wg.Done()
					var wp WorkingProof
					for {
						beg := int(nextIdx.Add(chunk) - chunk)
						if beg >= len(items) {
							break
						}
						fin := beg + chunk
						if fin > len(items) {
							fin = len(items)
						}
						for idx := beg; idx < fin; idx++ {
							it := items[idx]
							if !c.parser.ParseCompressedProofFast(it.pstmt, &wp) {
								results[idx].needSerial = true
								continue
							}
							for _, s := range wp.ProofString {
								if s < 0 {
									continue
								}
								if s == 0 {
									results[idx].needSerial = true
									results[idx].badRefs = nil
									break
								}
								if s > mbStmt && s < it.start {
									results[idx].badRefs = append(results[idx].badRefs, s)
								}
							}
						}
					}
				}()
			}
			wg.Wait()
		} else {
			for idx := range results {
				results[idx].needSerial = true
			}
		}

		curBox := -1
		var seenPairs map[uint64]struct{}
		emitMbWarning := func(pstmt, s StmtId) {
			key := (uint64(pstmt) << 32) | uint64(uint32(s))
			if _, dup := seenPairs[key]; dup {
				return
			}
			seenPairs[key] = struct{}{}
			mbox := c.tex.GetMathboxNum(s)
			if mbox == 0 {
				c.io.Bug(267)
			}
			pUser := c.tex.GetMathboxUser(pstmt)
			sUser := c.tex.GetMathboxUser(s)
			if !verboseMode {
				c.io.PrintLongLine(
					"?Warning: The proof of \""+c.db.StmtMeta[pstmt].LabelName+
						"\" in the mathbox for "+pUser+" references \""+
						c.db.StmtMeta[s].LabelName+"\" in the mathbox for "+sUser+".",
					"    ", " ")
			} else {
				c.parser.AssignStmtFileAndLineNum(s)
				c.parser.AssignStmtFileAndLineNum(pstmt)
				pm := &c.db.StmtMeta[pstmt]
				sm := &c.db.StmtMeta[s]
				c.io.PrintLongLine(
					"?Warning: The proof of statement \""+pm.LabelName+
						"\" in the mathbox for \""+pUser+"\" at line "+
						int64Str(pm.LineNum)+" in file \""+pm.FileName+
						"\" references statement \""+sm.LabelName+
						"\" in the mathbox for \""+sUser+"\" at line "+
						int64Str(sm.LineNum)+" in file \""+sm.FileName+
						"\".  (Use the / MATHBOX_SKIP qualifier to skip this check.)",
					"    ", " ")
			}
			errFound = true
		}

		for idx, it := range items {
			if it.pmbox != curBox {
				curBox = it.pmbox
				seenPairs = make(map[uint64]struct{})
			}
			if results[idx].needSerial {
				var proof ProofString
				if c.parser.ParseProof(it.pstmt) > 1 {
					proof = ProofString{ProofUnknown}
				} else {
					proof = c.db.WrkProof.ProofString
				}
				for _, s := range proof {
					if s < 0 {
						continue
					}
					if s == 0 {
						c.io.Bug(266)
					}
					if s > mbStmt && s < it.start {
						emitMbWarning(it.pstmt, s)
					}
				}
			} else {
				for _, s := range results[idx].badRefs {
					emitMbWarning(it.pstmt, s)
				}
			}
		}
	}

	if !errFound {
		c.io.Print("No errors were found.\n")
	}
	if c.tex != nil {
		c.tex.HtmlFlag = saveHtml
		c.tex.AltHtmlFlag = saveAltHtml
		c.tex.EraseTexDefs()
	}
}

// ProcessMarkup reads inputFileName, applies HTML/CSS markup conversion, and writes outputFileName.
func (c *Commands) ProcessMarkup(inputFileName, outputFileName string, processCss bool, actionBits int) {
	if c.io.OutputToString || c.io.PrintString.Len() > 0 {
		c.io.Bug(265)
	}
	if c.tex != nil && c.tex.ReadTexDefs(false, false) == 2 {
		return
	}

	c.io.Print("Reading \"%s\"...\n", inputFileName)
	content, ok := c.io.ReadFileToString(inputFileName, true)
	if !ok {
		return
	}

	c.io.Print("Creating \"%s\"...\n", outputFileName)
	css := ""
	if c.tex != nil {
		css = c.tex.HtmlCSS
	}
	if processCss && css != "" && !strings.Contains(content, css) {
		upper := Edit(content, EditUpperCase)
		if p := strings.Index(upper, "</HEAD>"); p >= 0 {
			content = content[:p] + css + "\n" + content[p:]
		}
	}

	outFile := c.io.FSafeOpen(outputFileName, "w", false)
	if outFile == nil {
		return
	}

	c.io.OutputToString = false
	c.io.PrintString.Reset()
	c.cli.ShowStatement = 0
	if c.tex != nil {
		c.tex.ShowStatement = 0
		c.tex.SetTexFile(outFile)
		c.tex.PrintTexComment(content, false, actionBits, true)
		c.tex.FlushTex()
		c.tex.SetTexFile(nil)
	}
	_ = outFile.Close()
}

// ShowDiscouraged lists all statements marked proof-modification- or new-usage-discouraged.
func (c *Commands) ShowDiscouraged() {
	notQuit := true
	for stmt := StmtId(1); stmt <= c.db.NumStatements && notQuit; stmt++ {
		t := c.db.Statements[stmt].Type
		if t != StmtP && t != StmtA {
			continue
		}
		lbl := c.db.StmtMeta[stmt].LabelName
		if t == StmtP && c.db.GetMarkupFlag(stmt, MarkupProofDiscouraged) {
			c.parser.ParseProof(stmt)
			notQuit = c.io.Print(
				"SHOW DISCOURAGED:  Proof modification of \"%s\" is discouraged (%d steps).\n",
				lbl, len(c.db.WrkProof.ProofString))
		}
		if c.db.GetMarkupFlag(stmt, MarkupUsageDiscouraged) {
			used := c.TraceUsage(stmt, false, 0)
			usageCount := 0
			lowStmt := c.db.NumStatements
			highStmt := StmtId(0)
			if used[0] != 0 {
				for s := stmt + 1; s <= c.db.NumStatements; s++ {
					if used[s] == 0 {
						continue
					}
					usageCount++
					if lowStmt > s {
						lowStmt = s
					}
					if highStmt < s {
						highStmt = s
					}
				}
			}
			notQuit = c.io.Print(
				"SHOW DISCOURAGED:  New usage of \"%s\" is discouraged (%d uses).\n",
				lbl, usageCount)
			if used[0] != 0 {
				for s := lowStmt; s <= highStmt; s++ {
					if used[s] == 0 {
						continue
					}
					notQuit = c.io.Print("SHOW DISCOURAGED:  \"%s\" is used by \"%s\".\n",
						lbl, c.db.StmtMeta[s].LabelName)
				}
			}
		}
	}
}

// GetStepNum resolves a relative or absolute proof step specification.
func (c *Commands) GetStepNum(relStep string, pfInProgress []StmtId, allFlag bool) int {
	caps := Edit(relStep, EditUpperCase)
	pfLen := len(pfInProgress)
	relVal := int(Val(caps))
	negFlag := false

	if relVal >= 0 && caps == intStr(relVal) {
		if relVal > pfLen || relVal < 1 {
			c.io.Print("?The step must be in the range from 1 to %d.\n", pfLen)
			return -1
		}
		return relVal
	} else if caps != "" && strings.HasPrefix("FIRST", caps) {
		negFlag = false
		relVal = 0
	} else if caps != "" && strings.HasPrefix("LAST", caps) {
		negFlag = true
		relVal = 0
	} else if caps != "" && caps[0] == '+' {
		negFlag = false
		if caps[1:] != intStr(relVal) {
			c.io.Print("?The characters after '+' are not a number.\n")
			return -1
		}
	} else if caps != "" && caps[0] == '-' {
		negFlag = true
		if caps[1:] != intStr(-relVal) {
			c.io.Print("?The characters after '-' are not a number.\n")
			return -1
		}
		relVal = -relVal
	} else if caps != "" && strings.HasPrefix("ALL", caps) {
		if !allFlag {
			c.io.Print("?You must specify FIRST, LAST, nn, +nn, or -nn.\n")
			return -1
		}
		return 0
	} else {
		if allFlag {
			c.io.Print("?You must specify FIRST, LAST, nn, +nn, -nn, or ALL.\n")
		} else {
			c.io.Print("?You must specify FIRST, LAST, nn, +nn, or -nn.\n")
		}
		return -1
	}

	essentialFlags := c.db.GetEssential(pfInProgress, c.io)
	actual := 0
	remaining := relVal + 1
	if negFlag {
		for i := pfLen; i >= 1; i-- {
			if essentialFlags[i-1] != 0 && pfInProgress[i-1] == ProofUnknown {
				remaining--
				if remaining == 0 {
					actual = i
					break
				}
			}
		}
	} else {
		for i := 1; i <= pfLen; i++ {
			if essentialFlags[i-1] != 0 && pfInProgress[i-1] == ProofUnknown {
				remaining--
				if remaining == 0 {
					actual = i
					break
				}
			}
		}
	}

	if actual == 0 {
		if relVal == 0 {
			c.io.Print("?There are no unknown essential steps.\n")
		} else {
			c.io.Print("?There are not at least %d unknown essential steps.\n", relVal+1)
		}
		return -1
	}
	return actual
}

// GetRelStepNums computes relative step indices (0, -1, -2, ...) for unknown essential steps.
func (c *Commands) GetRelStepNums(pfInProgress []StmtId) []int {
	pfLen := len(pfInProgress)
	relSteps := make([]int, pfLen)
	essentialFlags := c.db.GetEssential(pfInProgress, c.io)
	negOff := 0
	for i := pfLen; i >= 1; i-- {
		if essentialFlags[i-1] != 0 && pfInProgress[i-1] == ProofUnknown {
			relSteps[i-1] = negOff
			negOff--
		} else {
			relSteps[i-1] = i
		}
	}
	return relSteps
}

// GetStatementNum resolves a statement label (optionally wildcarded) to a single StmtId, or -1.
func (c *Commands) GetStatementNum(stmtName string, startStmt, maxStmt StmtId,
	aAllowed, pAllowed, eAllowed, fAllowed, efOnlyForMaxStmt, uniqueFlag bool) StmtId {
	hasWild := hasLabelWildcard(stmtName)
	matchesFound := 0
	matchStmt := StmtId(1)
	matchStmt2 := StmtId(1)
	laterMatchFound := false

	checkCandidate := func(stmt StmtId) bool {
		lbl := c.db.StmtMeta[stmt].LabelName
		if lbl == "" {
			return true
		}
		typ := c.db.Statements[stmt].Type
		if (!aAllowed && typ == StmtA) || (!pAllowed && typ == StmtP) ||
			(!eAllowed && typ == StmtE) || (!fAllowed && typ == StmtF) {
			return true
		}
		if hasWild {
			if !c.db.MatchesLabelList(lbl, stmtName, '*', '?') {
				return true
			}
		} else if lbl != stmtName {
			return true
		}
		if efOnlyForMaxStmt {
			if maxStmt > c.db.NumStatements {
				c.io.Bug(247)
			}
			if typ == StmtE || typ == StmtF {
				if !c.db.IsReqHyp(maxStmt, stmt) && !c.db.IsOptHyp(maxStmt, stmt) {
					return true
				}
			}
		}
		if stmt >= maxStmt {
			laterMatchFound = true
			return false
		}
		if matchesFound == 0 {
			matchStmt = stmt
		}
		if matchesFound == 1 {
			matchStmt2 = stmt
		}
		matchesFound++
		if !uniqueFlag || !hasWild {
			return false
		}
		return true
	}

	if !hasWild {
		s := c.db.LookupAnyLabel(stmtName)
		if s >= startStmt && s <= c.db.NumStatements {
			_ = checkCandidate(s)
		}
	} else {
		for stmt := startStmt; stmt <= c.db.NumStatements; stmt++ {
			if stmt >= maxStmt {
				if matchesFound > 0 {
					break
				}
				if !uniqueFlag {
					break
				}
			}
			if !checkCandidate(stmt) {
				break
			}
		}
	}

	if matchesFound == 0 {
		if !uniqueFlag {
			if startStmt == 1 {
				c.io.Print("?No statement label matches \"%s\".\n", stmtName)
			}
		} else if aAllowed && pAllowed && eAllowed && fAllowed && !efOnlyForMaxStmt {
			c.io.Print("?No statement label matches \"%s\".\n", stmtName)
		} else if !aAllowed && pAllowed && !eAllowed && !fAllowed {
			c.io.Print("?No $p statement label matches \"%s\".\n", stmtName)
		} else if !eAllowed && !fAllowed {
			if !laterMatchFound {
				c.io.Print("?No $a or $p statement label matches \"%s\".\n", stmtName)
			} else {
				c.io.Print("?You must specify a statement that occurs earlier than the one being proved.\n")
			}
		} else {
			if !laterMatchFound {
				c.io.PrintLongLine("?A statement label matching \""+stmtName+
					"\" was not found or is not a hypothesis of the statement being proved.", "", " ")
			} else {
				c.io.Print("?You must specify a statement that occurs earlier than the one being proved.\n")
			}
		}
	} else if matchesFound == 2 {
		c.io.PrintLongLine("?This command requires a unique label, but there are  2 matches for \""+
			stmtName+"\":  \""+c.db.StmtMeta[matchStmt].LabelName+"\" and \""+
			c.db.StmtMeta[matchStmt2].LabelName+"\".", "", " ")
	} else if matchesFound > 2 {
		c.io.PrintLongLine("?This command requires a unique label, but there are "+
			intStr(matchesFound)+" (allowed) matches for \""+stmtName+
			"\".  The first 2 are \""+c.db.StmtMeta[matchStmt].LabelName+
			"\" and \""+c.db.StmtMeta[matchStmt2].LabelName+
			"\".  Use SHOW LABELS \""+stmtName+"\" to see all non-$e matches.", "", " ")
	}

	if !uniqueFlag && matchesFound > 1 {
		c.io.Bug(248)
	}
	if matchesFound == 1 {
		return matchStmt
	}
	return -1
}

// OutputMidi writes a MIDI text transcription of a proof.
func (c *Commands) OutputMidi(plen int, indentationLevels []int, logicalFlags []byte, midiParameter, statementLabel string) {
	const (
		kTempo         = 48
		kMinNote       = 28
		kMaxNote       = 103
		kAllKeysFlag   = 1
		kWhiteKeysFlag = 2
		kBlackKeysFlag = 3
	)
	whiteKeys := [75]int{
		0, 2, 4, 5, 7, 9, 11, 12, 14, 16, 17, 19, 21, 23, 24, 26, 28, 29, 31, 33, 35,
		36, 38, 40, 41, 43, 45, 47, 48, 50, 52, 53, 55, 57, 59, 60, 62, 64, 65, 67, 69, 71,
		72, 74, 76, 77, 79, 81, 83, 84, 86, 88, 89, 91, 93, 95, 96, 98, 100, 101, 103, 105, 107,
		108, 110, 112, 113, 115, 117, 119, 120, 122, 124, 125, 127,
	}
	blackKeys := [53]int{
		1, 3, 6, 8, 10, 13, 15, 18, 20, 22, 25, 27, 30, 32, 34, 37, 39, 42, 44, 46,
		49, 51, 54, 56, 58, 61, 63, 66, 68, 70, 73, 75, 78, 80, 82, 85, 87, 90, 92, 94,
		97, 99, 102, 104, 106, 109, 111, 114, 116, 118, 121, 123, 126,
	}

	param := Edit(midiParameter, EditUpperCase)
	midiSyncopate := strings.IndexByte(param, 'S') >= 0
	midiHesitate := strings.IndexByte(param, 'H') >= 0
	midiTempo := kTempo
	if strings.IndexByte(param, 'F') >= 0 {
		midiTempo = 2 * kTempo
	} else if strings.IndexByte(param, 'M') >= 0 {
		midiTempo = 3 * kTempo / 2
	}
	kbType := kAllKeysFlag
	if strings.IndexByte(param, 'W') >= 0 {
		kbType = kWhiteKeysFlag
	} else if strings.IndexByte(param, 'B') >= 0 {
		kbType = kBlackKeysFlag
	}
	midiKeyInc := 5
	if strings.IndexByte(param, 'I') >= 0 {
		midiKeyInc = 2
	}

	absMinKey := kMinNote
	absMaxKey := kMaxNote
	kbOctave := 12
	var key2Midi [128]int
	if kbType == kAllKeysFlag {
		for i := 0; i < 128; i++ {
			key2Midi[i] = i
		}
	} else if kbType == kWhiteKeysFlag {
		for i := 0; i < 75; i++ {
			key2Midi[i] = whiteKeys[i]
		}
		kbOctave = 7
		for i := 0; i < 75; i++ {
			if key2Midi[i] >= absMinKey {
				absMinKey = i
				break
			}
		}
		for i := 74; i >= 0; i-- {
			if key2Midi[i] <= absMinKey {
				absMinKey = i
				break
			}
		}
		if absMaxKey >= 75 {
			absMaxKey = 74
		}
		if absMinKey >= 75 {
			absMinKey = 74
		}
	} else {
		for i := 0; i < 53; i++ {
			key2Midi[i] = blackKeys[i]
		}
		kbOctave = 5
		for i := 0; i < 53; i++ {
			if key2Midi[i] >= absMinKey {
				absMinKey = i
				break
			}
		}
		for i := 52; i >= 0; i-- {
			if key2Midi[i] <= absMinKey {
				absMinKey = i
				break
			}
		}
		if absMaxKey >= 53 {
			absMaxKey = 52
		}
		if absMinKey >= 53 {
			absMinKey = 52
		}
	}

	maxIndent := 0
	for step := 0; step < plen; step++ {
		if indentationLevels[step] > maxIndent {
			maxIndent = indentationLevels[step]
		}
	}
	midiBaseline := 0
	midiMinKey := 0
	midiMaxKey := 0
	for {
		midiKeyInc--
		midiBaseline = ((absMaxKey + absMinKey) / 2) - (((maxIndent * midiKeyInc) - kbOctave) / 2)
		midiMinKey = midiBaseline - kbOctave
		midiMaxKey = midiBaseline + (maxIndent * midiKeyInc)
		if !((midiMinKey < absMinKey || midiMaxKey > absMaxKey) && midiKeyInc > 0) {
			break
		}
	}

	midiFileName := c.db.StmtMeta[c.cli.ShowStatement].LabelName + ".txt"
	c.io.Print("Creating MIDI source file \"%s\"...", midiFileName)
	f := c.io.FSafeOpen(midiFileName, "w", false)
	if f == nil {
		c.io.Print("?Couldn't open %s\n", midiFileName)
		return
	}
	bw := bufio.NewWriterSize(f, 64*1024)

	fmt.Fprintf(bw, "MFile 0 1 %d\n", midiTempo)
	bw.WriteString("MTrk\n")
	metaText := "Theorem " + statementLabel + " " + midiParameter + makeSpaces(30)
	if len(metaText) > 38 {
		metaText = metaText[:38]
	}
	fmt.Fprintf(bw, "0 Meta Text \"%s\"\n", metaText)
	bw.WriteString("0 Meta Copyright \"Released to Public Domain by N. Megill\"\n")

	midiTime := 0
	prevFormula := 0
	prevLogical := 0
	for step := 0; step < plen; step++ {
		midiKey := (midiKeyInc * indentationLevels[step]) + midiBaseline
		if midiKey < 0 {
			midiKey = 0
		}
		if midiKey > absMaxKey {
			midiKey = absMaxKey
		}
		note := key2Midi[midiKey]
		if logicalFlags[step] == 0 {
			if prevFormula != note || !midiSyncopate {
				fmt.Fprintf(bw, "%d On ch=2 n=%d v=75\n", midiTime, note)
				fmt.Fprintf(bw, "%d On ch=2 n=%d v=0\n", midiTime+18, note)
				prevFormula = note
			} else if !midiHesitate {
				prevFormula = 0
			}
			midiTime += 24
		} else {
			note -= 12
			if note < 0 {
				note = 0
			}
			if prevLogical != 0 {
				fmt.Fprintf(bw, "%d On ch=1 n=%d v=0\n", midiTime, prevLogical)
			}
			fmt.Fprintf(bw, "%d On ch=1 n=%d v=100\n", midiTime, note)
			midiTime += 24
			prevLogical = note
		}
	}
	midiTime += 72
	fmt.Fprintf(bw, "%d On ch=1 n=%d v=0\n", midiTime, prevLogical)
	fmt.Fprintf(bw, "%d Meta TrkEnd\n", midiTime)
	bw.WriteString("TrkEnd\n")
	_ = bw.Flush()
	_ = f.Close()
	c.io.Print(" length = %d sec\n", midiTime/(2*midiTempo))
}

// ShowLabels prints matching statement labels in columns or one per line.
func (c *Commands) ShowLabels(labelMatch string, includeAll, linearFlag bool) {
	if includeAll {
		c.io.Print("The labels that match are shown with statement number, label, and type.\n")
	} else {
		c.io.Print("The assertions that match are shown with statement number, label, and type.\n")
	}
	const col = 20
	const minSpace = 2
	j := 0
	var line strings.Builder
	for i := StmtId(1); i <= c.db.NumStatements; i++ {
		lbl := c.db.StmtMeta[i].LabelName
		if lbl == "" {
			continue
		}
		t := c.db.Statements[i].Type
		if !includeAll && t != StmtP && t != StmtA {
			continue
		}
		if !c.db.MatchesLabelList(lbl, labelMatch, '*', '?') {
			continue
		}

		field := stmtStr(i) + " " + lbl + " $" + string(t)
		if line.Len() == 0 {
			j = 0
		}
		curLen := line.Len()
		k := j * col
		if curLen+minSpace > k {
			k = curLen + minSpace
		}
		if k+len(field) > c.io.ScreenWidth || linearFlag {
			if j == 0 {
				c.io.PrintLongLine(field, "", " ")
			} else {
				c.io.Print("%s\n", line.String())
				line.Reset()
				line.WriteString(field)
				j = 1
			}
		} else {
			if j == 0 {
				line.WriteString(field)
			} else {
				line.WriteString(makeSpaces(k - curLen))
				line.WriteString(field)
			}
			j++
		}
	}
	if line.Len() > 0 {
		c.io.Print("%s\n", line.String())
	}
}

// ShowSource displays the raw source text of the matching statement.
func (c *Commands) ShowSource(labelMatch string) {
	s := c.GetStatementNum(labelMatch, 1, c.db.NumStatements+1,
		true, true, true, true, false, true)
	if s == -1 {
		return
	}
	c.cli.ShowStatement = s
	out := Edit(c.parser.OutputStatement(s, 0), EditDiscardTrailingBlanks)
	if len(out) > 0 && out[len(out)-1] == '\n' {
		out = out[:len(out)-1]
	}
	c.io.PrintLongLine(out, "", "")
}

// SearchStatements searches statements (math expressions or comments) matching matchStr.
func (c *Commands) SearchStatements(labelMatch, matchStr string, includeAll, joinFlag, commentsFlag bool) {
	var pattern string
	useTokFast := false
	tokHasWild := false
	// Sentinels: -1 = any sequence ($ / $*), >= 0 = token equivalence class id
	var tokPat []int16
	var tokToClass []int16
	if commentsFlag {
		pattern = Edit(matchStr, EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks|EditUpperCase)
	} else {
		trimmed := Edit(matchStr, EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks)
		if !joinFlag && trimmed != "" {
			useTokFast = true
			nameToClass := make(map[string]int16)
			p := 0
			for p < len(trimmed) {
				spRel := strings.IndexByte(trimmed[p:], ' ')
				var tok string
				if spRel < 0 {
					tok = trimmed[p:]
				} else {
					tok = trimmed[p : p+spRel]
				}
				if tok == "$" || tok == "$*" {
					tokPat = append(tokPat, -1)
					tokHasWild = true
				} else if strings.IndexAny(tok, "$?") >= 0 {
					useTokFast = false
					break
				} else {
					cid, ok := nameToClass[tok]
					if !ok {
						if len(nameToClass) >= 30000 {
							useTokFast = false
							break
						}
						cid = int16(len(nameToClass))
						nameToClass[tok] = cid
					}
					tokPat = append(tokPat, cid)
				}
				if spRel < 0 {
					break
				}
				p += spRel + 1
			}
			if useTokFast && len(tokPat) > 0 && len(nameToClass) > 0 {
				tokToClass = make([]int16, c.db.NumMathTokens)
				for i := range tokToClass {
					tokToClass[i] = -2
				}
				foundClass := make([]bool, len(nameToClass))
				for tid := TokenId(0); tid < c.db.NumMathTokens; tid++ {
					if cid, ok := nameToClass[c.db.MathTokens[tid].TokenName]; ok {
						tokToClass[tid] = cid
						foundClass[cid] = true
					}
				}
				for _, f := range foundClass {
					if !f {
						return
					}
				}
			} else {
				useTokFast = false
			}
		}
		if !useTokFast {
			pattern = doubleSpaces(trimmed)
			pattern = strings.ReplaceAll(pattern, "$?", "\x03")
			pattern = strings.ReplaceAll(pattern, "?", "\x03")
			pattern = strings.ReplaceAll(pattern, " $* ", "\x02")
			pattern = strings.ReplaceAll(pattern, "$*", "\x02")
			pattern = strings.ReplaceAll(pattern, " $ ", "\x02")
			pattern = strings.ReplaceAll(pattern, "$", "\x02")
			pattern = "\x02 " + pattern + " \x02"
		}
	}

	matchTokSpan := func(span []TokenId) bool {
		plen := len(tokPat)
		slen := len(span)
		if !tokHasWild {
			if slen < plen {
				return false
			}
			limit := slen - plen
			p0 := tokPat[0]
			for i := 0; i <= limit; i++ {
				if tokToClass[span[i]] == p0 {
					ok := true
					for j := 1; j < plen; j++ {
						if tokToClass[span[i+j]] != tokPat[j] {
							ok = false
							break
						}
					}
					if ok {
						return true
					}
				}
			}
			return false
		}
		si, pi := 0, 0
		starPi, starSi := 0, 0
		for si < slen {
			if pi == plen {
				return true
			}
			if tokPat[pi] == -1 {
				pi++
				starPi = pi
				starSi = si
			} else if tokToClass[span[si]] == tokPat[pi] {
				pi++
				si++
			} else if starPi <= plen {
				pi = starPi
				starSi++
				si = starSi
			} else {
				return false
			}
		}
		for pi < plen && tokPat[pi] == -1 {
			pi++
		}
		return pi == plen
	}

	var doubled strings.Builder
	for i := StmtId(1); i <= c.db.NumStatements; i++ {
		lbl := c.db.StmtMeta[i].LabelName
		if lbl == "" {
			continue
		}
		t := c.db.Statements[i].Type
		if !includeAll && t != StmtP && t != StmtA {
			continue
		}
		if !c.db.MatchesLabelList(lbl, labelMatch, '*', '?') {
			continue
		}

		if commentsFlag {
			raw := c.db.GetDescription(i)
			upper := Edit(raw, EditDiscardCtrl|EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks|EditUpperCase)
			hit := strings.Index(upper, pattern)
			if hit < 0 {
				continue
			}
			clean := Edit(raw, EditDiscardCtrl|EditDiscardLeadingBlanks|EditReduceBlanks|EditDiscardTrailingBlanks)
			center := hit + len(pattern)/2 + 1
			maxFit := c.io.ScreenWidth - 7 - len(stmtStr(i)) - len(lbl)
			q := len(clean)
			var snippet string
			if q <= maxFit {
				snippet = clean
			} else if q-center <= maxFit/2 {
				start := q - maxFit + 3
				if start < 0 {
					start = 0
				}
				snippet = "..." + clean[start:]
			} else if center <= maxFit/2 {
				length := maxFit - 3
				if length < 0 {
					length = 0
				}
				snippet = clean[:length] + "..."
			} else {
				start := center - maxFit/2 - 1
				if start < 0 {
					start = 0
				}
				length := maxFit - 6
				if length < 0 {
					length = 0
				}
				if start+length > len(clean) {
					length = len(clean) - start
				}
				snippet = "..." + clean[start:start+length] + "..."
			}
			c.io.Print("%d %s $%c \"%s\"\n", i, lbl, t, snippet)
		} else if useTokFast {
			span := c.db.MathSpan(i)
			if !matchTokSpan(span) {
				continue
			}
			out := stmtStr(i) + " " + lbl + " $" + string(t) + " " + c.db.CvtMToString(span)
			c.io.PrintLongLine(out, "    ", " ")
		} else {
			work := c.db.CvtMToString(c.db.MathSpan(i))
			joined := false
			if joinFlag && (t == StmtP || t == StmtA) {
				req := c.db.ReqHypSpan(i)
				for j := len(req) - 1; j >= 0; j-- {
					h := req[j]
					if c.db.Statements[h].Type == StmtE {
						prefix := "$e " + c.db.CvtMToString(c.db.MathSpan(h))
						if !joined {
							prefix += " $" + string(t)
						}
						prefix += " "
						work = prefix + work
						joined = true
					}
				}
			}
			doubled.Reset()
			doubled.Grow(len(work) + len(work)/2 + 4)
			doubled.WriteByte(' ')
			for k := 0; k < len(work); k++ {
				ch := work[k]
				doubled.WriteByte(ch)
				if ch == ' ' {
					doubled.WriteByte(' ')
				}
			}
			doubled.WriteByte(' ')
			if !WildcardMatch(doubled.String(), pattern, '\x02', '\x03') {
				continue
			}
			out := stmtStr(i) + " " + lbl
			if !joined {
				out += " $" + string(t)
			}
			out += " " + work
			c.io.PrintLongLine(out, "    ", " ")
		}
	}
}

// FileSearch searches lines in fileName for searchStr (case-insensitive).
func (c *Commands) FileSearch(fileName, searchStr string, fromLine, toLine, searchWindow int) {
	f := c.io.FSafeOpen(fileName, "r", false)
	if f == nil {
		return
	}
	defer f.Close()
	if searchWindow > 0 {
		c.io.Print("Sorry, WINDOW has not been implemented yet.\n")
	}
	patUpper := Edit(searchStr, EditUpperCase)
	foundAny := false
	lineNum := 0
	matches := 0
	br := bufio.NewReaderSize(f, 64*1024)
	for {
		line, ok := c.io.CmdInput(br, "", false)
		if !ok {
			break
		}
		lineNum++
		if toLine != 0 && lineNum > toLine {
			break
		}
		if fromLine == 0 || lineNum >= fromLine {
			up := Edit(line, EditUpperCase)
			if strings.Contains(up, patUpper) {
				if !foundAny {
					foundAny = true
					c.io.Print("The line number in the file is shown before each line.\n")
				}
				matches++
				maxChars := 79 - len(intStr(lineNum)) - 3
				if maxChars < 0 {
					maxChars = 0
				}
				show := line
				if len(show) > maxChars {
					show = show[:maxChars]
				}
				if !c.io.Print("%d:  %s\n", lineNum, show) {
					break
				}
			}
		}
	}
	if !foundAny {
		c.io.Print("There were no matches.\n")
	} else if matches == 1 {
		c.io.Print("There was %d matching line in the file %s.\n", matches, fileName)
	} else {
		c.io.Print("There were %d matching lines in the file %s.\n", matches, fileName)
	}
}

// MoreFile prints the contents of fileName line by line.
func (c *Commands) MoreFile(fileName string) {
	f := c.io.FSafeOpen(fileName, "r", false)
	if f == nil {
		return
	}
	defer f.Close()
	br := bufio.NewReaderSize(f, 64*1024)
	for {
		line, ok := c.io.CmdInput(br, "", false)
		if !ok {
			break
		}
		if !c.io.Print("%s\n", line) {
			break
		}
	}
}

// ShowElapsedTime prints elapsed CPU/wall time since the previous call and total.
func (c *Commands) ShowElapsedTime() {
	timeTotal, timeIncr := c.io.GetRunTime()
	c.io.Print("Time since last SHOW ELAPSED_TIME command = %6.2f s; total = %6.2f s\n",
		timeIncr, timeTotal)
}
