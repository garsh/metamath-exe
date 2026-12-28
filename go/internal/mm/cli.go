package mm

import (
	"strings"
)

const defaultColumn = 16

// CommandLine implements tokenization, abbreviation matching, and grammar validation
// (mirroring cpp/src/cli.cpp).
type CommandLine struct {
	db *Database
	io *ConsoleIO

	RawArgs       []string
	RawArgCols    []int // 1-based column (including prompt)
	FullArg       []string
	FullArgString string
	CommandLine   string

	ShowStatement StmtId
	LogFileName   string
	TexFileName   string
	RootDirectory string

	PfasMode     bool
	ToolsMode    bool
	QueryMode    bool
	CommandEcho  bool
	MemoryStatus bool
	TexFileOpen  bool
	ProofChanged bool

	UserMaxProveFloat int
	UserMaxUnifTrials int
	MinSubstLen       int
	HentyFilter       bool
	UndoStackSize     int

	HighestRevisionFn func(fileName string, ioCtx *ConsoleIO) int
}

func NewCommandLine(db *Database, ioCtx *ConsoleIO) *CommandLine {
	return &CommandLine{
		db:                db,
		io:                ioCtx,
		UserMaxProveFloat: 50000,
		UserMaxUnifTrials: 100000,
		MinSubstLen:       1,
		HentyFilter:       true,
		UndoStackSize:     20,
	}
}

func (c *CommandLine) Reset() {
	c.RawArgs = c.RawArgs[:0]
	c.RawArgCols = c.RawArgCols[:0]
	c.FullArg = c.FullArg[:0]
	c.FullArgString = ""
}

func (c *CommandLine) ParseCommandLine(line string) {
	c.Reset()
	c.CommandLine = line
	ws := " \t\n"
	specials := "/="
	if c.ToolsMode {
		specials = ""
	}

	const (
		modeStart = iota
		modeEnd
		modeSQuote
		modeDQuote
	)
	mode := modeStart
	tokenStart := 0

	for p := 0; p < len(line); p++ {
		ch := line[p]
		switch mode {
		case modeStart:
			if strings.IndexByte(ws, ch) >= 0 {
				continue
			}
			if p == 0 && ch == '!' {
				goto finish
			}
			if strings.IndexByte(specials, ch) >= 0 {
				c.RawArgs = append(c.RawArgs, string(ch))
				c.RawArgCols = append(c.RawArgCols, p+1)
				continue
			}
			if ch == '\'' {
				mode = modeSQuote
				tokenStart = p + 1
				continue
			}
			if ch == '"' {
				mode = modeDQuote
				tokenStart = p + 1
				continue
			}
			mode = modeEnd
			tokenStart = p
		case modeEnd:
			if strings.IndexByte(ws, ch) >= 0 {
				c.RawArgs = append(c.RawArgs, line[tokenStart:p])
				c.RawArgCols = append(c.RawArgCols, tokenStart+1)
				mode = modeStart
				continue
			}
			if strings.IndexByte(specials, ch) >= 0 {
				c.RawArgs = append(c.RawArgs, line[tokenStart:p])
				c.RawArgCols = append(c.RawArgCols, tokenStart+1)
				c.RawArgs = append(c.RawArgs, string(ch))
				c.RawArgCols = append(c.RawArgCols, p+1)
				mode = modeStart
				continue
			}
			if ch == '\'' {
				c.RawArgs = append(c.RawArgs, line[tokenStart:p])
				c.RawArgCols = append(c.RawArgCols, tokenStart+1)
				mode = modeSQuote
				tokenStart = p + 1
				continue
			}
			if ch == '"' {
				c.RawArgs = append(c.RawArgs, line[tokenStart:p])
				c.RawArgCols = append(c.RawArgCols, tokenStart+1)
				mode = modeDQuote
				tokenStart = p + 1
				continue
			}
		case modeSQuote:
			if ch == '\'' {
				c.RawArgs = append(c.RawArgs, line[tokenStart:p])
				c.RawArgCols = append(c.RawArgCols, tokenStart+1)
				mode = modeStart
			}
		case modeDQuote:
			if ch == '"' {
				c.RawArgs = append(c.RawArgs, line[tokenStart:p])
				c.RawArgCols = append(c.RawArgCols, tokenStart+1)
				mode = modeStart
			}
		}
	}
	if mode != modeStart {
		c.RawArgs = append(c.RawArgs, line[tokenStart:])
		c.RawArgCols = append(c.RawArgCols, tokenStart+1)
	}

finish:
	promptLen := len(c.io.CommandPrompt)
	for i := range c.RawArgCols {
		c.RawArgCols[i] += promptLen
	}
}

func (c *CommandLine) CmdMatches(cmdString string) bool {
	idx := 0
	start := 0
	for {
		sp := strings.IndexByte(cmdString[start:], ' ')
		var tok string
		if sp < 0 {
			tok = cmdString[start:]
		} else {
			tok = cmdString[start : start+sp]
		}
		if idx >= len(c.FullArg) || c.FullArg[idx] != tok {
			return false
		}
		idx++
		if sp < 0 {
			return true
		}
		start += sp + 1
	}
}

func (c *CommandLine) LastArgMatches(argString string) bool {
	return len(c.FullArg) > 0 && c.FullArg[len(c.FullArg)-1] == argString
}

func (c *CommandLine) SwitchPos(swString string) int {
	for i := 0; i+1 < len(c.FullArg); i++ {
		if c.FullArg[i] == "/" && c.FullArg[i+1] == swString {
			return i + 1
		}
	}
	return 0
}

func (c *CommandLine) PrintCommandError(line string, arg int, errorMsg string) {
	if line == "" {
		c.io.Print("%s\n", errorMsg)
		return
	}
	col := 1
	if arg < len(c.RawArgCols) {
		col = c.RawArgCols[arg]
	}
	tokLen := 0
	if arg < len(c.RawArgs) {
		tokLen = len(c.RawArgs[arg])
	}
	var ptr []byte
	for j := 0; j < col-1 && j < len(line); j++ {
		ch := line[j]
		if ch == '\t' {
			ptr = append(ptr, '\t')
		} else if ch == '\n' {
			ptr = ptr[:0]
		} else {
			ptr = append(ptr, ' ')
		}
	}
	for j := 0; j < tokLen; j++ {
		ptr = append(ptr, '^')
	}
	ptr = append(ptr, '\n')
	c.io.PrintRaw(string(ptr))
	c.io.PrintLongLine(errorMsg, "", " ")
}

func (c *CommandLine) getFullArg(arg int, cmdList string) bool {
	errorLine := c.io.CommandPrompt + c.CommandLine
	defaultCmd := ""
	keyword := ""

	extractDefault := func() string {
		lt := Instr(1, cmdList, "<")
		gt := Instr(1, cmdList, ">")
		if lt > 0 && gt > lt {
			return Seg(cmdList, lt, gt)
		}
		return ""
	}

	if len(cmdList) > 0 && cmdList[0] == '#' {
		defaultCmd = extractDefault()
		if len(c.RawArgs) <= arg {
			c.QueryMode = true
			prompt := cmdList[2:]
			ans := c.io.CmdInput1(prompt)
			errorLine = prompt
			if ans == "" && len(defaultCmd) >= 2 {
				ans = defaultCmd[1 : len(defaultCmd)-1]
			}
			c.RawArgs = append(c.RawArgs, ans)
			c.RawArgCols = append(c.RawArgCols, len(prompt))
		}
		tmpArg := c.RawArgs[arg]
		if tmpArg == "" && len(defaultCmd) >= 2 {
			tmpArg = defaultCmd[1 : len(defaultCmd)-1]
		}
		numStr := FormatNum(Val(tmpArg))
		padded := numStr
		if len(tmpArg) > len(numStr) {
			padded = StrRepeat(len(tmpArg)-len(numStr), '0') + numStr
		}
		if padded != tmpArg {
			c.PrintCommandError(errorLine, arg, "?A number was expected here.")
			return false
		}
		keyword = numStr
	} else if len(cmdList) > 0 && (cmdList[0] == '*' || cmdList[0] == '&') {
		defaultCmd = extractDefault()
		if len(c.RawArgs) <= arg {
			if defaultCmd == "<$>" {
				c.FullArg = append(c.FullArg, "\x03")
				return true
			}
			c.QueryMode = true
			prompt := cmdList[2:]
			ans := c.io.CmdInput1(prompt)
			errorLine = prompt
			if ans == "" && len(defaultCmd) >= 2 {
				ans = defaultCmd[1 : len(defaultCmd)-1]
			}
			c.RawArgs = append(c.RawArgs, ans)
			c.RawArgCols = append(c.RawArgCols, len(prompt))
		}
		keyword = c.RawArgs[arg]
		if cmdList[0] == '*' {
			if len(keyword) > 0 && (keyword[0] == 'f' || keyword[0] == 'F') && strings.Contains(cmdList, " FIRST") {
				keyword = "FIRST"
			}
			if len(keyword) > 0 && (keyword[0] == 'l' || keyword[0] == 'L') && strings.Contains(cmdList, " LAST") {
				keyword = "LAST"
			}
			if len(keyword) > 0 && (keyword[0] == 'a' || keyword[0] == 'A') && strings.Contains(cmdList, " ALL") {
				keyword = "ALL"
			}
		}
		if keyword == "" && len(defaultCmd) >= 2 {
			keyword = defaultCmd[1 : len(defaultCmd)-1]
		}
		if cmdList[0] == '&' {
			path := c.RootDirectory + keyword
			if !fileExistsReadable(path) {
				c.PrintCommandError(errorLine, arg, "?Sorry, couldn't open the file \""+path+"\".")
				return false
			}
		}
	} else {
		opts := strings.Split(cmdList, "|")
		if len(opts) > 0 && len(opts[len(opts)-1]) > 0 && opts[len(opts)-1][0] == '<' {
			last := opts[len(opts)-1]
			if last == "<$>" {
				defaultCmd = "<nothing>"
			} else {
				defaultCmd = last
			}
			opts = opts[:len(opts)-1]
		}
		if len(opts) > 0 && opts[len(opts)-1] == "$" {
			opts[len(opts)-1] = "nothing"
		}
		if len(opts) == 0 {
			return false
		}

		var infoStr string
		if len(opts) == 1 {
			infoStr = opts[0]
		} else if len(opts) == 2 {
			infoStr = opts[0] + " or " + opts[1]
		} else {
			infoStr = strings.Join(opts[:len(opts)-1], ", ") + ", or " + opts[len(opts)-1]
		}

		if len(c.RawArgs) <= arg && (opts[len(opts)-1] != "nothing" || c.QueryMode) {
			prompt := infoStr
			if defaultCmd != "" {
				prompt += " " + defaultCmd
			}
			prompt += "? "
			c.QueryMode = true
			ans := ""
			if len(opts) != 1 {
				ans = c.io.CmdInput1(prompt)
			} else if cmdList == "$|<$>" {
				ans = opts[0]
				c.io.PrintRaw("The command so far is:  ")
				for i := 0; i < arg; i++ {
					c.io.Print("%s ", c.FullArg[i])
				}
				c.io.Print("%s\n", ans)
			}
			errorLine = prompt
			if ans == "" && len(defaultCmd) >= 2 {
				ans = defaultCmd[1 : len(defaultCmd)-1]
			}
			if ans != "nothing" {
				c.RawArgs = append(c.RawArgs, ans)
				c.RawArgCols = append(c.RawArgCols, len(prompt)+1)
			}
		}

		if len(c.RawArgs) <= arg {
			c.FullArg = append(c.FullArg, "\x03")
			return true
		}

		upArg := ToUpperAscii(c.RawArgs[arg])
		matchIdx := 0
		var matches []string
		for i, opt := range opts {
			if opt == upArg {
				matches = []string{opt}
				matchIdx = i
				break
			}
			if strings.HasPrefix(opt, upArg) {
				matches = append(matches, opt)
				matchIdx = i
			}
		}
		if len(matches) != 1 {
			if len(matches) == 0 {
				c.PrintCommandError(errorLine, arg, "?Expected "+infoStr+".")
			} else {
				var list string
				if len(matches) == 2 {
					list = matches[0] + " or " + matches[1]
				} else {
					list = strings.Join(matches[:len(matches)-1], ", ") + ", or " + matches[len(matches)-1]
				}
				c.PrintCommandError(errorLine, arg, "?Ambiguous keyword - please specify "+list+".")
			}
			return false
		}
		keyword = opts[matchIdx]
	}

	if keyword == "" && len(c.RawArgs) > arg && defaultCmd != "<>" {
		c.PrintCommandError("", arg, "?No default answer is available - please be explicit.")
		return false
	}
	c.FullArg = append(c.FullArg, keyword)
	return true
}

func (c *CommandLine) ProcessCommandLine() bool {
	c.QueryMode = false
	c.FullArg = c.FullArg[:0]

	parseSwitches := func(startIdx int, swList string, handleSwitch func(idx *int) bool, singleOnly bool) bool {
		i := startIdx
		for {
			i++
			if !c.getFullArg(i, "/|$|<$>") {
				return false
			}
			if c.LastArgMatches("/") {
				i++
				if !c.getFullArg(i, swList) {
					return false
				}
				if handleSwitch != nil && !handleSwitch(&i) {
					return false
				}
				if singleOnly {
					break
				}
			} else {
				break
			}
		}
		return true
	}

	needSource := func() bool {
		if !c.db.SourceHasBeenRead {
			c.io.PrintRaw("?No source file has been read in.  Use READ first.\n")
			return false
		}
		return true
	}

	defaultStmtPrompt := func(stmt StmtId) string {
		if stmt > 0 && stmt <= c.db.NumStatements {
			return " <" + c.db.StmtMeta[stmt].LabelName + ">"
		}
		return ""
	}

	ok := false
	if !c.ToolsMode {
		topList := "DBG|HELP|READ|WRITE|PROVE|MINIMIZE_ALL|SHOW|SEARCH|SAVE|SUBMIT|OPEN|CLOSE|" +
			"SET|FILE|BEEP|EXIT|QUIT|ERASE|VERIFY|MARKUP|MORE|TOOLS|MIDI|<HELP>"
		if c.PfasMode {
			topList = "DBG|HELP|WRITE|SHOW|SEARCH|SAVE|SUBMIT|OPEN|CLOSE|" +
				"SET|FILE|BEEP|EXIT|_EXIT_PA|QUIT|VERIFY|INITIALIZE|ASSIGN|REPLACE|" +
				"LET|UNIFY|IMPROVE|MINIMIZE_WITH|EXPAND|MATCH|DELETE|UNDO|REDO|" +
				"MARKUP|MORE|TOOLS|MIDI|<HELP>"
		}
		if !c.getFullArg(0, topList) {
			return false
		}

		if c.CmdMatches("HELP") {
			if !c.getFullArg(1, "LANGUAGE|PROOF_ASSISTANT|MM-PA|BEEP|EXIT|QUIT|READ|ERASE|"+
				"OPEN|CLOSE|SHOW|SEARCH|SET|VERIFY|SUBMIT|SYSTEM|PROVE|FILE|WRITE|"+
				"MARKUP|ASSIGN|REPLACE|MATCH|UNIFY|LET|INITIALIZE|DELETE|IMPROVE|"+
				"MINIMIZE_WITH|MINIMIZE_ALL|EXPAND|UNDO|REDO|SAVE|DEMO|INVOKE|CLI|EXPLORE|TEX|"+
				"LATEX|HTML|COMMENTS|BIBLIOGRAPHY|MORE|TOOLS|MIDI|$|<$>") {
				return false
			}
			if c.CmdMatches("HELP OPEN") || c.CmdMatches("HELP CLOSE") {
				ok = c.getFullArg(2, "LOG|TEX|<LOG>")
			} else if c.CmdMatches("HELP SHOW") {
				ok = c.getFullArg(2, "MEMORY|SETTINGS|LABELS|SOURCE|STATEMENT|PROOF|NEW_PROOF|USAGE|TRACE_BACK|ELAPSED_TIME|DISCOURAGED|<MEMORY>")
			} else if c.CmdMatches("HELP SET") {
				ok = c.getFullArg(2, "ECHO|SCROLL|WIDTH|HEIGHT|UNDO|UNIFICATION_TIMEOUT|DISCOURAGEMENT|CONTRIBUTOR|ROOT_DIRECTORY|EMPTY_SUBSTITUTION|SEARCH_LIMIT|JEREMY_HENTY_FILTER|<ECHO>")
			} else if c.CmdMatches("HELP VERIFY") {
				ok = c.getFullArg(2, "PROOF|MARKUP|<PROOF>")
			} else if c.CmdMatches("HELP WRITE") {
				ok = c.getFullArg(2, "SOURCE|THEOREM_LIST|BIBLIOGRAPHY|RECENT_ADDITIONS|<SOURCE>")
			} else if c.CmdMatches("HELP FILE") {
				ok = c.getFullArg(2, "SEARCH")
			} else if c.CmdMatches("HELP SAVE") {
				ok = c.getFullArg(2, "PROOF|NEW_PROOF|<PROOF>")
			} else {
				ok = true
			}
		} else if c.CmdMatches("READ") {
			if !c.getFullArg(1, "& What is the name of the source input file? ") {
				return false
			}
			ok = parseSwitches(1, "VERIFY|<VERIFY>", nil, true)
		} else if c.CmdMatches("WRITE") {
			if !c.getFullArg(1, "SOURCE|THEOREM_LIST|BIBLIOGRAPHY|RECENT_ADDITIONS|<SOURCE>") {
				return false
			}
			if !needSource() {
				return false
			}
			if c.CmdMatches("WRITE SOURCE") {
				if !c.getFullArg(2, "* What is the name of the source output file <"+c.io.InputFn+">? ") {
					return false
				}
				if c.io.InputFn == c.FullArg[2] {
					c.io.Print("The input file will be renamed %s~1.\n", c.io.InputFn)
				}
				ok = parseSwitches(2, "FORMAT|REWRAP|SPLIT|NO_VERSIONING|KEEP_INCLUDES|EXTRACT|<REWRAP>",
					func(idx *int) bool {
						if c.LastArgMatches("EXTRACT") {
							*idx++
							return c.getFullArg(*idx, "* What statement label? ")
						}
						return true
					}, false)
			} else if c.CmdMatches("WRITE THEOREM_LIST") {
				ok = parseSwitches(1, "THEOREMS_PER_PAGE|SHOW_LEMMAS|HTML|ALT_HTML|NO_VERSIONING|<THEOREMS_PER_PAGE>",
					func(idx *int) bool {
						if c.LastArgMatches("THEOREMS_PER_PAGE") {
							*idx++
							return c.getFullArg(*idx, "# How many theorems per page <100>? ")
						}
						return true
					}, false)
			} else if c.CmdMatches("WRITE BIBLIOGRAPHY") {
				if !c.getFullArg(2, "* What is the bibliography HTML input/output file <mmbiblio.html>? ") {
					return false
				}
				c.io.Print("The old file will be renamed %s~1.\n", c.FullArg[2])
				ok = true
			} else if c.CmdMatches("WRITE RECENT_ADDITIONS") {
				if !c.getFullArg(2, "* What is the Recent Additions HTML input/output file <mmrecent.html>? ") {
					return false
				}
				c.io.Print("The old file will be renamed %s~1.\n", c.FullArg[2])
				ok = parseSwitches(2, "LIMIT|HTML|ALT_HTML|<LIMIT>",
					func(idx *int) bool {
						if c.LastArgMatches("LIMIT") {
							*idx++
							return c.getFullArg(*idx, "# How many most recent theorems <100>? ")
						}
						return true
					}, false)
			}
		} else if c.CmdMatches("OPEN") {
			if !c.getFullArg(1, "LOG|TEX|<LOG>") {
				return false
			}
			if c.CmdMatches("OPEN LOG") {
				if c.io.LogFileOpen {
					c.io.PrintLongLine("?Sorry, the log file \""+c.LogFileName+
						"\" is currently open.  Type CLOSE LOG to close the current log if you want to open another one.", "", " ")
					return false
				}
				ok = c.getFullArg(2, "* What is the name of logging output file? ")
			} else if c.CmdMatches("OPEN TEX") {
				if !needSource() {
					return false
				}
				if c.TexFileOpen {
					c.io.PrintLongLine("?Sorry, the LaTeX file \""+c.TexFileName+
						"\" is currently open.  Type CLOSE TEX to close the current LaTeX file if you want to open another one.", "", " ")
					return false
				}
				if !c.getFullArg(2, "* What is the name of LaTeX output file? ") {
					return false
				}
				ok = parseSwitches(2, "NO_HEADER|OLD_TEX|<NO_HEADER>", nil, false)
			}
		} else if c.CmdMatches("CLOSE") {
			ok = c.getFullArg(1, "LOG|TEX|<LOG>")
		} else if c.CmdMatches("FILE") {
			if !c.getFullArg(1, "SEARCH") ||
				!c.getFullArg(2, "& What is the name of the file to search? ") ||
				!c.getFullArg(3, "* What is the string to search for? ") {
				return false
			}
			ok = parseSwitches(3, "FROM_LINE|TO_LINE|<FROM_LINE>",
				func(idx *int) bool {
					if c.LastArgMatches("FROM_LINE") {
						*idx++
						return c.getFullArg(*idx, "# From what line number <1>? ")
					}
					if c.LastArgMatches("TO_LINE") {
						*idx++
						return c.getFullArg(*idx, "# To what line number <999999>? ")
					}
					return true
				}, false)
		} else if c.CmdMatches("SHOW") {
			sl := "SETTINGS|LABELS|STATEMENT|SOURCE|PROOF|MEMORY|TRACE_BACK|USAGE|ELAPSED_TIME|DISCOURAGED|<SETTINGS>"
			if c.PfasMode {
				sl = "NEW_PROOF|SETTINGS|LABELS|STATEMENT|SOURCE|PROOF|MEMORY|TRACE_BACK|USAGE|ELAPSED_TIME|DISCOURAGED|<SETTINGS>"
			}
			if !c.getFullArg(1, sl) {
				return false
			}
			defArg := defaultStmtPrompt(c.ShowStatement)
			if c.CmdMatches("SHOW TRACE_BACK") {
				if !needSource() || !c.getFullArg(2, "* What is the statement label"+defArg+"? ") {
					return false
				}
				ok = parseSwitches(2, "ALL|ESSENTIAL|AXIOMS|TREE|DEPTH|COUNT_STEPS|MATCH|TO|<ALL>",
					func(idx *int) bool {
						if c.LastArgMatches("DEPTH") {
							*idx++
							return c.getFullArg(*idx, "# How many indentation levels <999>? ")
						}
						if c.LastArgMatches("MATCH") || c.LastArgMatches("TO") {
							*idx++
							return c.getFullArg(*idx, "* What statement label? ")
						}
						return true
					}, false)
			} else if c.CmdMatches("SHOW USAGE") {
				if !needSource() || !c.getFullArg(2, "* What is the statement label"+defArg+"? ") {
					return false
				}
				ok = parseSwitches(2, "DIRECT|RECURSIVE|ALL|<DIRECT>", nil, false)
			} else if c.CmdMatches("SHOW LABELS") {
				if !needSource() || !c.getFullArg(2, "* What are the labels to match (* = wildcard) <*>?") {
					return false
				}
				ok = parseSwitches(2, "ALL|LINEAR|<ALL>", nil, false)
			} else if c.CmdMatches("SHOW STATEMENT") {
				if !needSource() || !c.getFullArg(2, "* What is the statement label"+defArg+"? ") {
					return false
				}
				ok = parseSwitches(2, "FULL|COMMENT|TEX|OLD_TEX|HTML|ALT_HTML|TIME|BRIEF_HTML|BRIEF_ALT_HTML|MNEMONICS|NO_VERSIONING|<FULL>", nil, false)
			} else if c.CmdMatches("SHOW SOURCE") {
				if !needSource() {
					return false
				}
				ok = c.getFullArg(2, "* What is the statement label"+defArg+"? ")
			} else if c.CmdMatches("SHOW PROOF") {
				if !needSource() || !c.getFullArg(2, "* What is the statement label"+defArg+"? ") {
					return false
				}
				ok = parseSwitches(2,
					"ESSENTIAL|ALL|UNKNOWN|FROM_STEP|TO_STEP|DEPTH|REVERSE|VERBOSE|NORMAL|PACKED|"+
						"COMPRESSED|EXPLICIT|FAST|OLD_COMPRESSION|STATEMENT_SUMMARY|DETAILED_STEP|TEX|"+
						"OLD_TEX|HTML|LEMMON|START_COLUMN|NO_REPEATED_STEPS|RENUMBER|SIZE|<ESSENTIAL>",
					func(idx *int) bool {
						if c.LastArgMatches("FROM_STEP") {
							*idx++
							return c.getFullArg(*idx, "# From what step <1>? ")
						}
						if c.LastArgMatches("TO_STEP") {
							*idx++
							return c.getFullArg(*idx, "# To what step <9999>? ")
						}
						if c.LastArgMatches("DEPTH") {
							*idx++
							return c.getFullArg(*idx, "# How many indentation levels <999>? ")
						}
						if c.LastArgMatches("DETAILED_STEP") {
							*idx++
							return c.getFullArg(*idx, "# Display details of what step <1>? ")
						}
						if c.LastArgMatches("START_COLUMN") {
							*idx++
							return c.getFullArg(*idx, "# At what column should the formula start <"+FormatInt(defaultColumn)+">? ")
						}
						return true
					}, false)
			} else if c.CmdMatches("SHOW NEW_PROOF") {
				if !needSource() {
					return false
				}
				ok = parseSwitches(1,
					"ESSENTIAL|ALL|UNKNOWN|FROM_STEP|TO_STEP|DEPTH|REVERSE|VERBOSE|NORMAL|PACKED|"+
						"COMPRESSED|EXPLICIT|OLD_COMPRESSION|NOT_UNIFIED|TEX|HTML|LEMMON|START_COLUMN|"+
						"NO_REPEATED_STEPS|RENUMBER|<ESSENTIAL>",
					func(idx *int) bool {
						if c.LastArgMatches("FROM_STEP") {
							*idx++
							return c.getFullArg(*idx, "# From what step <1>? ")
						}
						if c.LastArgMatches("TO_STEP") {
							*idx++
							return c.getFullArg(*idx, "# To what step <9999>? ")
						}
						if c.LastArgMatches("DEPTH") {
							*idx++
							return c.getFullArg(*idx, "# How many indentation levels <999>? ")
						}
						if c.LastArgMatches("START_COLUMN") {
							*idx++
							return c.getFullArg(*idx, "# At what column should the formula start <"+FormatInt(defaultColumn)+">? ")
						}
						return true
					}, false)
			} else {
				ok = true
			}
		} else if c.CmdMatches("SEARCH") {
			if !needSource() ||
				!c.getFullArg(1, "* What are the labels to match (* = wildcard) <*>?") ||
				!c.getFullArg(2, "* Search for what math symbol string? ") {
				return false
			}
			ok = parseSwitches(2, "ALL|COMMENTS|JOIN|<ALL>", nil, false)
		} else if c.CmdMatches("SAVE") {
			list := "PROOF|<PROOF>"
			if c.PfasMode {
				list = "NEW_PROOF|PROOF|<NEW_PROOF>"
			}
			if !c.getFullArg(1, list) || !needSource() {
				return false
			}
			if c.CmdMatches("SAVE PROOF") {
				if !c.getFullArg(2, "* What is the statement label"+defaultStmtPrompt(c.ShowStatement)+"? ") {
					return false
				}
				ok = parseSwitches(2, "NORMAL|PACKED|COMPRESSED|EXPLICIT|FAST|OLD_COMPRESSION|TIME|<NORMAL>", nil, false)
			} else {
				ok = parseSwitches(1, "NORMAL|PACKED|COMPRESSED|EXPLICIT|OLD_COMPRESSION|OVERRIDE|<NORMAL>", nil, false)
			}
		} else if c.CmdMatches("PROVE") {
			if !needSource() {
				return false
			}
			if c.db.ProveStatement == 0 {
				c.db.ProveStatement = c.ShowStatement
			}
			if !c.getFullArg(1, "* What is the label of the statement you want to try proving"+defaultStmtPrompt(c.db.ProveStatement)+"? ") {
				return false
			}
			ok = parseSwitches(1, "OVERRIDE|<OVERRIDE>", nil, true)
		} else if c.CmdMatches("MINIMIZE_ALL") {
			if !needSource() {
				return false
			}
			if !c.getFullArg(1, "* What statement label match pattern <*>? ") {
				return false
			}
			ok = parseSwitches(1,
				"WITH|START|END|EXCEPT|ALLOW_NEW_AXIOMS|NO_NEW_AXIOMS_FROM|FORBID|"+
					"INCLUDE_MATHBOXES|OVERRIDE|DRY_RUN|BRIEF|VERBOSE|TIME|JOBS|<WITH>",
				func(idx *int) bool {
					if c.LastArgMatches("WITH") || c.LastArgMatches("EXCEPT") ||
						c.LastArgMatches("ALLOW_NEW_AXIOMS") || c.LastArgMatches("NO_NEW_AXIOMS_FROM") ||
						c.LastArgMatches("FORBID") {
						*idx++
						return c.getFullArg(*idx, "* What statement label match pattern? ")
					}
					if c.LastArgMatches("START") {
						*idx++
						return c.getFullArg(*idx, "* What starting statement label? ")
					}
					if c.LastArgMatches("END") {
						*idx++
						return c.getFullArg(*idx, "* What ending statement label? ")
					}
					if c.LastArgMatches("JOBS") {
						*idx++
						return c.getFullArg(*idx, "# How many worker threads? ")
					}
					return true
				}, false)
		} else if c.CmdMatches("MATCH") {
			if !c.getFullArg(1, "STEP|ALL|<ALL>") {
				return false
			}
			if c.CmdMatches("MATCH STEP") {
				if !c.getFullArg(2, "# What step number? ") {
					return false
				}
				ok = parseSwitches(2, "MAX_ESSENTIAL_HYP|<MAX_ESSENTIAL_HYP>",
					func(idx *int) bool {
						*idx++
						return c.getFullArg(*idx, "# Maximum number of essential hypotheses to allow for a match <0>? ")
					}, true)
			} else {
				ok = parseSwitches(1, "ESSENTIAL|MAX_ESSENTIAL_HYP|<ESSENTIAL>",
					func(idx *int) bool {
						if c.LastArgMatches("MAX_ESSENTIAL_HYP") {
							*idx++
							return c.getFullArg(*idx, "# Maximum number of essential hypotheses to allow for a match <0>? ")
						}
						return true
					}, false)
			}
		} else if c.CmdMatches("INITIALIZE") {
			if !c.getFullArg(1, "STEP|ALL|USER|<ALL>") {
				return false
			}
			if c.CmdMatches("INITIALIZE STEP") {
				ok = c.getFullArg(2, "# What step number? ")
			} else {
				ok = true
			}
		} else if c.CmdMatches("IMPROVE") {
			if !c.getFullArg(1, "* What step number, or FIRST, or LAST, or ALL <ALL>? ") {
				return false
			}
			ok = parseSwitches(1, "DEPTH|NO_DISTINCT|1|2|3|SUBPROOFS|OVERRIDE|INCLUDE_MATHBOXES|<DEPTH>",
				func(idx *int) bool {
					if c.LastArgMatches("DEPTH") {
						*idx++
						return c.getFullArg(*idx, "# What is maximum depth for searching statements with $e hypotheses <0>? ")
					}
					return true
				}, false)
		} else if c.CmdMatches("MINIMIZE_WITH") {
			if !c.getFullArg(1, "* What statement label? ") {
				return false
			}
			ok = parseSwitches(1, "VERBOSE|MAY_GROW|EXCEPT|OVERRIDE|INCLUDE_MATHBOXES|ALLOW_NEW_AXIOMS|NO_NEW_AXIOMS_FROM|FORBID|TIME|<VERBOSE>",
				func(idx *int) bool {
					if c.LastArgMatches("EXCEPT") || c.LastArgMatches("ALLOW_NEW_AXIOMS") ||
						c.LastArgMatches("NO_NEW_AXIOMS_FROM") || c.LastArgMatches("FORBID") {
						*idx++
						return c.getFullArg(*idx, "* What statement label match pattern? ")
					}
					return true
				}, false)
		} else if c.CmdMatches("EXPAND") {
			ok = c.getFullArg(1, "* What statement label? ")
		} else if c.CmdMatches("UNIFY") {
			if !c.getFullArg(1, "STEP|ALL|<ALL>") {
				return false
			}
			if c.CmdMatches("UNIFY STEP") {
				ok = c.getFullArg(2, "# What step number? ")
			} else {
				ok = parseSwitches(1, "INTERACTIVE|<INTERACTIVE>", nil, true)
			}
		} else if c.CmdMatches("DELETE") {
			if !c.getFullArg(1, "STEP|ALL|FLOATING_HYPOTHESES|<STEP>") {
				return false
			}
			if c.LastArgMatches("STEP") {
				ok = c.getFullArg(2, "# What step number? ")
			} else {
				ok = true
			}
		} else if c.CmdMatches("REPLACE") {
			if !c.getFullArg(1, "* What step number, or FIRST, or LAST <LAST>? ") ||
				!c.getFullArg(2, "* With what statement label? ") {
				return false
			}
			ok = parseSwitches(2, "OVERRIDE|<OVERRIDE>", nil, true)
		} else if c.CmdMatches("LET") {
			if !c.getFullArg(1, "STEP|VARIABLE|<STEP>") {
				return false
			}
			if c.CmdMatches("LET STEP") {
				if !c.getFullArg(2, "* What step number, or FIRST, or LAST <LAST>? ") {
					return false
				}
			} else {
				if !c.getFullArg(2, "* Assign what variable (format $nn)? ") {
					return false
				}
			}
			ok = c.getFullArg(3, "=|<=>") && c.getFullArg(4, "* With what math symbol string? ")
		} else if c.CmdMatches("ASSIGN") {
			if !c.getFullArg(1, "* What step number, or FIRST, or LAST <LAST>? ") ||
				!c.getFullArg(2, "* With what statement label? ") {
				return false
			}
			ok = parseSwitches(2, "NO_UNIFY|OVERRIDE|<NO_UNIFY>", nil, false)
		} else if c.CmdMatches("UNDO") || c.CmdMatches("REDO") || c.CmdMatches("ERASE") || c.CmdMatches("TOOLS") {
			ok = true
		} else if c.CmdMatches("SET") {
			if !c.getFullArg(1, "WIDTH|HEIGHT|UNDO|ECHO|SCROLL|DEBUG|MEMORY_STATUS|SEARCH_LIMIT|"+
				"UNIFICATION_TIMEOUT|DISCOURAGEMENT|CONTRIBUTOR|ROOT_DIRECTORY|"+
				"EMPTY_SUBSTITUTION|JEREMY_HENTY_FILTER|<WIDTH>") {
				return false
			}
			if c.CmdMatches("SET DEBUG") {
				if !c.getFullArg(2, "FLAG|OFF|<OFF>") {
					return false
				}
				if c.LastArgMatches("FLAG") {
					ok = c.getFullArg(3, "4|5|6|7|8|9|<5>")
				} else {
					ok = true
				}
			} else if c.CmdMatches("SET ECHO") {
				if c.CommandEcho {
					ok = c.getFullArg(2, "ON|OFF|<OFF>")
				} else {
					ok = c.getFullArg(2, "ON|OFF|<ON>")
				}
			} else if c.CmdMatches("SET SCROLL") {
				if c.io.ScrollMode {
					ok = c.getFullArg(2, "CONTINUOUS|PROMPTED|<CONTINUOUS>")
				} else {
					ok = c.getFullArg(2, "CONTINUOUS|PROMPTED|<PROMPTED>")
				}
			} else if c.CmdMatches("SET DISCOURAGEMENT") {
				if c.db.GlobalDiscouragement {
					ok = c.getFullArg(2, "ON|OFF|<OFF>")
				} else {
					ok = c.getFullArg(2, "ON|OFF|<ON>")
				}
			} else if c.CmdMatches("SET MEMORY_STATUS") {
				if c.MemoryStatus {
					ok = c.getFullArg(2, "ON|OFF|<OFF>")
				} else {
					ok = c.getFullArg(2, "ON|OFF|<ON>")
				}
			} else if c.CmdMatches("SET JEREMY_HENTY_FILTER") {
				if c.HentyFilter {
					ok = c.getFullArg(2, "ON|OFF|<OFF>")
				} else {
					ok = c.getFullArg(2, "ON|OFF|<ON>")
				}
			} else if c.CmdMatches("SET CONTRIBUTOR") {
				ok = c.getFullArg(2, "* What is the contributor name for SAVE (NEW_)PROOF <"+c.db.ContributorName+">? ")
			} else if c.CmdMatches("SET ROOT_DIRECTORY") {
				ok = c.getFullArg(2, "* What is the root directory path (use space if none) <"+c.RootDirectory+">? ")
			} else if c.CmdMatches("SET SEARCH_LIMIT") {
				ok = c.getFullArg(2, "# What is search limit for IMPROVE command <"+FormatInt(int64(c.UserMaxProveFloat))+">? ")
			} else if c.CmdMatches("SET UNIFICATION_TIMEOUT") {
				ok = c.getFullArg(2, "# What is maximum number of unification trials <"+FormatInt(int64(c.UserMaxUnifTrials))+">? ")
			} else if c.CmdMatches("SET WIDTH") {
				ok = c.getFullArg(2, "# What is maximum line length on your screen <"+FormatInt(int64(c.io.ScreenWidth))+">? ")
			} else if c.CmdMatches("SET HEIGHT") {
				ok = c.getFullArg(2, "# What is number of lines your screen displays <"+FormatInt(int64(c.io.ScreenHeight))+">? ")
			} else if c.CmdMatches("SET UNDO") {
				ok = c.getFullArg(2, "# What is the maximum number of UNDOs <"+FormatInt(int64(c.UndoStackSize))+">? ")
			} else if c.CmdMatches("SET EMPTY_SUBSTITUTION") {
				if c.MinSubstLen == 0 {
					ok = c.getFullArg(2, "ON|OFF|<OFF>")
				} else {
					ok = c.getFullArg(2, "ON|OFF|<ON>")
				}
			}
		} else if c.CmdMatches("MORE") {
			ok = c.getFullArg(1, "* What is the name of the file to display? ")
		} else if c.CmdMatches("VERIFY") {
			if !c.getFullArg(1, "PROOF|MARKUP|<PROOF>") || !needSource() {
				return false
			}
			if c.CmdMatches("VERIFY PROOF") {
				if !c.getFullArg(2, "* What are the labels to match (* = wildcard) <*>?") {
					return false
				}
				ok = parseSwitches(2, "SYNTAX_ONLY|<SYNTAX_ONLY>", nil, true)
			} else if c.CmdMatches("VERIFY MARKUP") {
				if !c.getFullArg(2, "* What are the labels to match (* = wildcard) <*>?") {
					return false
				}
				ok = parseSwitches(2, "DATE_SKIP|FILE_SKIP|TOP_DATE_SKIP|VERBOSE|FILE_CHECK|TOP_DATE_CHECK|UNDERSCORE_SKIP|MATHBOX_SKIP|<DATE_SKIP>", nil, false)
			}
		} else if c.CmdMatches("DBG") {
			ok = c.getFullArg(1, "* What is the debugging string? ")
		} else if c.CmdMatches("MARKUP") {
			if !needSource() ||
				!c.getFullArg(1, "* What is the name of the input file with markup? ") ||
				!c.getFullArg(2, "* What is the name of the HTML output file? ") {
				return false
			}
			ok = parseSwitches(2, "HTML|ALT_HTML|SYMBOLS|LABELS|NUMBER_AFTER_LABEL|BIB_REFS|UNDERSCORES|CSS|<ALT_HTML>", nil, false)
		} else if c.CmdMatches("MIDI") {
			if !needSource() || !c.getFullArg(1, "* Statement label to create MIDI for (* matches any substring) <*>?") {
				return false
			}
			ok = parseSwitches(1, "PARAMETER|<PARAMETER>",
				func(idx *int) bool {
					*idx++
					return c.getFullArg(*idx, "* What is the parameter string <FSH>?")
				}, true)
		} else if c.CmdMatches("EXIT") || c.CmdMatches("QUIT") || c.CmdMatches("_EXIT_PA") {
			ok = parseSwitches(0, "FORCE|<FORCE>", nil, true)
		} else if c.CmdMatches("SUBMIT") {
			if !c.getFullArg(1, "& What is the name of command file to run <mm.cmd>? ") {
				return false
			}
			ok = parseSwitches(1, "SILENT|<SILENT>", nil, true)
		} else if c.CmdMatches("BEEP") {
			ok = true
		}
	} else {
		if !c.getFullArg(0, "HELP|SUBMIT|ADD|DELETE|SUBSTITUTE|S|SWAP|CLEAN|INSERT|BREAK|BUILD|MATCH|SORT|"+
			"UNDUPLICATE|DUPLICATE|UNIQUE|REVERSE|RIGHT|PARALLEL|NUMBER|COUNT|COPY|C|TYPE|T|"+
			"TAG|UPDATE|BEEP|B|EXIT|QUIT|<HELP>") {
			return false
		}
		if c.CmdMatches("HELP") {
			ok = c.getFullArg(1, "ADD|DELETE|SUBSTITUTE|S|SWAP|CLEAN|INSERT|BREAK|BUILD|MATCH|SORT|"+
				"UNDUPLICATE|DUPLICATE|UNIQUE|REVERSE|RIGHT|PARALLEL|NUMBER|COUNT|"+
				"TYPE|T|TAG|UPDATE|BEEP|B|EXIT|QUIT|COPY|C|SUBMIT|SYSTEM|CLI|$|<$>")
		} else if c.CmdMatches("ADD") || c.CmdMatches("TAG") {
			if !c.getFullArg(1, "& Input/output file? ") ||
				!c.getFullArg(2, "* String to add to beginning of each line <>? ") ||
				!c.getFullArg(3, "* String to add to end of each line <>? ") {
				return false
			}
			if c.CmdMatches("TAG") {
				if !c.getFullArg(4, "* String to match to start range (null = any line) <>? ") ||
					!c.getFullArg(5, "# Which occurrence of start match to start range <1>? ") ||
					!c.getFullArg(6, "* String to match to end range (null = any line) <>? ") ||
					!c.getFullArg(7, "# Which occurrence of end match to end range <1>? ") {
					return false
				}
			}
			ok = true
		} else if c.CmdMatches("DELETE") {
			ok = c.getFullArg(1, "& Input/output file? ") &&
				c.getFullArg(2, "* String from which to start deleting (CR = beginning of line) <>? ") &&
				c.getFullArg(3, "* String at which to stop deleting (CR = end of line) <>? ")
		} else if c.CmdMatches("CLEAN") {
			ok = c.getFullArg(1, "& Input/output file? ") &&
				c.getFullArg(2, "* Subcommand(s) (D,B,E,R,Q,T,U,P,G,C,L,V) <B,E,R>? ")
		} else if c.CmdMatches("SWAP") {
			ok = c.getFullArg(1, "& Input/output file? ") &&
				c.getFullArg(2, "* Character string to match between the halves to be swapped? ")
		} else if c.CmdMatches("SUBSTITUTE") || c.CmdMatches("S") {
			ok = c.getFullArg(1, "& Input/output file? ") &&
				c.getFullArg(2, "* String to replace? ") &&
				c.getFullArg(3, "* Replace it with <>? ") &&
				c.getFullArg(4, "* Which occurrence in the line (1,2,... or ALL or EACH) <1>? ") &&
				c.getFullArg(5, "* Additional match required on line (null = match all) <>? ")
		} else if c.CmdMatches("INSERT") {
			ok = c.getFullArg(1, "& Input/output file? ") &&
				c.getFullArg(2, "* String to insert in each line <!>? ") &&
				c.getFullArg(3, "# Column at which to insert the string <1>? ")
		} else if c.CmdMatches("BREAK") {
			ok = c.getFullArg(1, "& Input/output file? ") &&
				c.getFullArg(2, "* Special characters to use as token delimiters <()[],=:;{}>? ")
		} else if c.CmdMatches("MATCH") {
			ok = c.getFullArg(1, "& Input/output file? ") &&
				c.getFullArg(2, "* String to match on each line (null = any non-blank line) <>? ") &&
				c.getFullArg(3, "* Output those lines containing the string (Y) or those not (N) <Y>? ")
		} else if c.CmdMatches("SORT") {
			ok = c.getFullArg(1, "& Input/output file? ") &&
				c.getFullArg(2, "* String to start key on each line (null string = column 1) <>? ")
		} else if c.CmdMatches("UNDUPLICATE") || c.CmdMatches("DUPLICATE") || c.CmdMatches("UNIQUE") ||
			c.CmdMatches("REVERSE") || c.CmdMatches("BUILD") || c.CmdMatches("RIGHT") {
			ok = c.getFullArg(1, "& Input/output file? ")
		} else if c.CmdMatches("COUNT") {
			ok = c.getFullArg(1, "& Input file? ") && c.getFullArg(2, "* String to count <;>? ")
		} else if c.CmdMatches("COPY") || c.CmdMatches("C") {
			ok = c.getFullArg(1, "* Comma-separated list of input files? ") &&
				c.getFullArg(2, "* Output file? ")
		} else if c.CmdMatches("NUMBER") {
			ok = c.getFullArg(1, "* Output file <n.tmp>? ") &&
				c.getFullArg(2, "# First number <1>? ") &&
				c.getFullArg(3, "# Last number <10>? ") &&
				c.getFullArg(4, "# Increment <1>? ")
		} else if c.CmdMatches("TYPE") || c.CmdMatches("T") {
			ok = c.getFullArg(1, "& File to display on the screen? ") &&
				c.getFullArg(2, "* Num. lines to type or ALL (nothing = 10) <$>? ")
		} else if c.CmdMatches("UPDATE") {
			c.io.PrintRaw("Warning: Do not comment out code - delete it before running UPDATE!  If\n")
			c.io.PrintRaw("rerunning UPDATE, do not tamper with \"start/end of deleted section\" comments!\n")
			c.io.PrintRaw("Edit out tag on header comment line!  Review the output file!\n")
			if !c.getFullArg(1, "& Original (reference) program input file? ") ||
				!c.getFullArg(2, "& Edited program input file? ") ||
				!c.getFullArg(3, "* Edited program output file with revisions tagged <"+c.FullArg[2]+">? ") {
				return false
			}
			if c.FullArg[2] == c.FullArg[3] {
				c.io.Print("The input file will be renamed %s~1.\n", c.FullArg[2])
			}
			nextRev := 1
			if c.HighestRevisionFn != nil {
				nextRev = c.HighestRevisionFn(c.FullArg[1], c.io) + 1
			}
			ok = c.getFullArg(4, "* Revision tag for added lines </* #"+FormatInt(int64(nextRev))+" */>? ") &&
				c.getFullArg(5, "# Successive lines required for match (more = better sync) <3>? ")
		} else if c.CmdMatches("PARALLEL") {
			if !c.getFullArg(1, "& Left file? ") || !c.getFullArg(2, "& Right file? ") {
				return false
			}
			ok = c.getFullArg(3, "* Output file <"+c.FullArg[1]+">? ") &&
				c.getFullArg(4, "* String to insert between the 2 input lines <>? ")
		} else if c.CmdMatches("SUBMIT") {
			if !c.getFullArg(1, "& What is the name of command file to run <tools.cmd>? ") {
				return false
			}
			ok = parseSwitches(1, "SILENT|<SILENT>", nil, true)
		} else if c.CmdMatches("BEEP") || c.CmdMatches("B") || c.CmdMatches("EXIT") || c.CmdMatches("QUIT") {
			ok = true
		}
	}

	if !ok {
		return false
	}

	if len(c.FullArg) > 0 && c.FullArg[len(c.FullArg)-1] == "\x03" {
		c.FullArg = c.FullArg[:len(c.FullArg)-1]
	}
	if len(c.FullArg) > len(c.RawArgs) {
		c.io.Bug(1102)
		return false
	}
	if len(c.FullArg) < len(c.RawArgs) {
		c.PrintCommandError(c.io.CommandPrompt+c.CommandLine, len(c.FullArg),
			"?Too many arguments.  Use quotes around arguments with special characters and around Unix file names with \"/\"s.")
		return false
	}
	c.FullArgString = strings.Join(c.FullArg, " ")
	return true
}
