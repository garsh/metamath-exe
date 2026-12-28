package mm

import (
	"bufio"
	"fmt"
	"os"
	"os/exec"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"unsafe"
)

const (
	mVersion        = "0.200.pre 17-Aug-2026"
	theoremsPerPage = 100
	recentCount     = 100
	startYear       = 93

	sessionGreenTitleColor     = "\"#006633\""
	sessionMintBackgroundColor = "\"#EEFFFA\""
	sessionPurplishBiblioColor = "\"#FAEEFF\""
	sessionSandboxColor        = "\"#FFFFD9\""

	sessionProcessSymbols        = 2
	sessionProcessLabels         = 4
	sessionAddColoredLabelNumber = 8
	sessionProcessBibRefs        = 16
	sessionProcessUnderscores    = 32
	sessionConvertToHtml         = 64
	sessionMetamathComment       = 128
	sessionProcessEverything     = sessionProcessSymbols + sessionProcessLabels +
		sessionAddColoredLabelNumber + sessionProcessBibRefs +
		sessionProcessUnderscores + sessionConvertToHtml +
		sessionMetamathComment
)

func needsQuoting(s string) bool {
	return s == "" || strings.ContainsAny(s, " \t\"'")
}

func quoteArg(s string) string {
	if !needsQuoting(s) {
		return s
	}
	if strings.ContainsRune(s, '"') {
		return "'" + s + "'"
	}
	return "\"" + s + "\""
}

// Run executes the Metamath interactive session (mirroring cpp/src/main.cpp).
func Run(args []string) int {
	s := newSession()
	defer s.io.Close()
	s.run(args)
	return 0
}

type session struct {
	db               *Database
	io               *ConsoleIO
	cli              *CommandLine
	parser           *Parser
	verifier         *Verifier
	unifier          *Unifier
	pa               *ProofAssistant
	tex              *TexHtmlRenderer
	cmds             *Commands
	texFile          *os.File
	cachedCompStmt   StmtId
	cachedCompSource ProofString
	cachedCompStr    string
}

func (s *session) clearCachedComp() {
	s.cachedCompStmt = 0
	s.cachedCompSource = nil
	s.cachedCompStr = ""
}

func newSession() *session {
	db := NewDatabase()
	ioCtx := NewConsoleIO()
	cli := NewCommandLine(db, ioCtx)
	parser := NewParser(db, ioCtx)
	verifier := NewVerifier(db, parser, ioCtx)
	unifier := NewUnifier(db, ioCtx)
	pa := NewProofAssistant(db, parser, verifier, unifier, ioCtx)
	tex := NewTexHtmlRenderer(db, parser, ioCtx)
	cmds := NewCommands(db, parser, verifier, cli, ioCtx)

	db.ContributorName = DefaultContributor
	db.ProofDiscouragedMarkup = ProofDiscouragedMarkup
	db.UsageDiscouragedMarkup = UsageDiscouragedMarkup

	cli.HighestRevisionFn = HighestRevision

	pa.InDiffMathboxesFn = tex.InDiffMathboxes
	pa.GetMathboxUserFn = tex.GetMathboxUser

	cmds.SetTex(tex)
	cmds.SetPA(pa)

	return &session{
		db:       db,
		io:       ioCtx,
		cli:      cli,
		parser:   parser,
		verifier: verifier,
		unifier:  unifier,
		pa:       pa,
		tex:      tex,
		cmds:     cmds,
	}
}

func (s *session) stmtLabel(id StmtId) string {
	return s.db.StmtMeta[id].LabelName
}

func (s *session) syncSettingsToSubsystems() {
	s.unifier.MinSubstLen = s.cli.MinSubstLen
	s.unifier.UserMaxUnifTrials = s.cli.UserMaxUnifTrials
	s.unifier.HentyFilter = s.cli.HentyFilter
	s.pa.UserMaxProveFloat = s.cli.UserMaxProveFloat
	s.pa.MaxUndoStackSize = s.cli.UndoStackSize
}

func (s *session) closeTexFile() {
	if s.tex.TexFileOpen {
		s.tex.FlushTex()
		s.tex.CloseTex()
	}
	s.texFile = nil
	s.tex.TexFileOpen = false
	s.cli.TexFileOpen = false
}

func (s *session) run(args []string) {
	pad := ""
	if len(mVersion) < 27 {
		pad = strings.Repeat(" ", 27-len(mVersion))
	}
	s.io.Print("Metamath - Version %s%s", mVersion, pad)
	s.io.Print("Type HELP for help, EXIT to exit.\n")

	argc := len(args)
	argsProcessed := 0
	commandProcessedFlag := false
	defaultScrollMode := true
	texHeaderFlag := false
	proofSavedFlag := false

	for {
		s.io.ErrorCount = 0
		s.cmds.MidiFlag = false
		s.syncSettingsToSubsystems()

		if !s.cli.ToolsMode {
			if s.cli.PfasMode {
				s.io.CommandPrompt = "MM-PA> "
			} else {
				s.io.CommandPrompt = "MM> "
			}
		} else {
			if s.io.ListMode {
				s.io.CommandPrompt = "Tools> "
			} else {
				s.io.CommandPrompt = "TOOLS> "
			}
		}

		s.cli.CommandLine = ""
		if !commandProcessedFlag && argc > 1 && argsProcessed < argc-1 &&
			len(s.io.SubmitStack) == 0 {
			argsProcessed++
			s.io.ScrollMode = false
			s.cli.CommandLine = args[argsProcessed]
			if argc == 2 && !strings.ContainsRune(s.cli.CommandLine, ' ') {
				if strings.ContainsAny(s.cli.CommandLine, "\"'") {
					s.cli.CommandLine = "READ " + s.cli.CommandLine
				} else {
					s.cli.CommandLine = "READ \"" + s.cli.CommandLine + "\""
				}
			}
			s.io.Print("%s%s\n", s.io.CommandPrompt, s.cli.CommandLine)
		} else {
			s.cli.CommandLine = s.io.CmdInput1(s.io.CommandPrompt)
		}

		if argsProcessed == argc && !commandProcessedFlag {
			commandProcessedFlag = true
			s.io.ScrollMode = defaultScrollMode
		}
		if argsProcessed == argc-1 {
			argsProcessed++
		}

		// Operating system escape command starting with ' or "
		if len(s.cli.CommandLine) > 0 &&
			(s.cli.CommandLine[0] == '\'' || s.cli.CommandLine[0] == '"') {
			cmdStr := s.cli.CommandLine[1:]
			if len(cmdStr) > 0 && s.cli.CommandLine[0] == s.cli.CommandLine[len(s.cli.CommandLine)-1] {
				cmdStr = cmdStr[:len(cmdStr)-1]
			}
			s.io.Flush()
			cmd := exec.Command("/bin/sh", "-c", cmdStr)
			cmd.Stdin = os.Stdin
			cmd.Stdout = os.Stdout
			cmd.Stderr = os.Stderr
			_ = cmd.Run()
			continue
		}

		s.cli.ParseCommandLine(s.cli.CommandLine)
		if len(s.cli.RawArgs) == 0 {
			continue
		}
		if !s.cli.ProcessCommandLine() {
			continue
		}

		if s.cli.CommandEcho || (s.cli.ToolsMode && s.io.ListFile != nil) {
			var sb strings.Builder
			for i, arg := range s.cli.FullArg {
				if i > 0 {
					sb.WriteByte(' ')
				}
				sb.WriteString(quoteArg(arg))
			}
			echoed := sb.String()
			if s.cli.ToolsMode && s.io.ListFile != nil {
				if s.io.ListWriter != nil {
					_, _ = fmt.Fprintf(s.io.ListWriter, "%s\n", echoed)
					_ = s.io.ListWriter.Flush()
				} else {
					_, _ = fmt.Fprintf(s.io.ListFile, "%s\n", echoed)
				}
			}
			if s.cli.CommandEcho {
				s.io.PrintLongLine("!"+echoed, "~", " ")
			}
		}

		if s.cli.CmdMatches("BEEP") || s.cli.CmdMatches("B") {
			s.io.Print("%c", 7)
			continue
		}

		if s.cli.CmdMatches("HELP") {
			topic := strings.Join(s.cli.FullArg, " ")
			PrintHelp(s.io, s.cli, topic)
			continue
		}

		if s.cli.CmdMatches("SET SCROLL") {
			if s.cli.CmdMatches("SET SCROLL CONTINUOUS") {
				defaultScrollMode = false
				s.io.ScrollMode = false
				s.io.Print("Continuous scrolling is now in effect.\n")
			} else {
				defaultScrollMode = true
				s.io.ScrollMode = true
				s.io.Print("Prompted scrolling is now in effect.\n")
			}
			continue
		}

		if s.cli.CmdMatches("EXIT") || s.cli.CmdMatches("QUIT") ||
			s.cli.CmdMatches("_EXIT_PA") {
			if s.cli.CmdMatches("_EXIT_PA") {
				if !s.cli.PfasMode || (s.cli.ToolsMode && !s.io.ListMode) {
					s.io.Bug(1127)
				}
			}
			if s.cli.ToolsMode && !s.io.ListMode {
				if s.cli.PfasMode {
					s.io.Print("Exiting the Text Tools.  Type EXIT again to exit the Proof Assistant.\n")
				} else {
					s.io.Print("Exiting the Text Tools.  Type EXIT again to exit Metamath.\n")
				}
				s.cli.ToolsMode = false
				continue
			}
			if s.cli.PfasMode {
				if s.cli.ProofChanged &&
					(s.pa.ProcessUndoStack(UndoGetStatus, "", 0) != 0 || proofSavedFlag) {
					s.io.Print("Warning:  You have not saved changes to the proof of \"%s\".\n",
						s.stmtLabel(s.db.ProveStatement))
					if s.cli.SwitchPos("FORCE") == 0 {
						ans := s.io.CmdInput1("Do you want to EXIT anyway (Y, N) <N>? ")
						if len(ans) == 0 || (ans[0] != 'y' && ans[0] != 'Y') {
							s.io.Print("Use SAVE NEW_PROOF to save the proof.\n")
							continue
						}
					} else {
						s.io.Print("Do you want to EXIT anyway (Y, N) <N>? Y\n")
					}
				}
				s.cli.ProofChanged = false
				s.pa.ProcessUndoStack(UndoInit, "", 0)
				s.clearCachedComp()
				proofSavedFlag = false
				s.pa.Pip.Clear()
				s.cli.PfasMode = false
				s.io.Print("Exiting the Proof Assistant.  Type EXIT again to exit Metamath.\n")
				continue
			}
			if s.db.SourceChanged {
				s.io.Print("Warning:  You have not saved changes to the source.\n")
				if s.cli.SwitchPos("FORCE") == 0 {
					ans := s.io.CmdInput1("Do you want to EXIT anyway (Y, N) <N>? ")
					if len(ans) == 0 || (ans[0] != 'y' && ans[0] != 'Y') {
						s.io.Print("Use WRITE SOURCE to save the changes.\n")
						continue
					}
				} else {
					s.io.Print("Do you want to EXIT anyway (Y, N) <N>? Y\n")
				}
				s.db.SourceChanged = false
			}
			if s.tex.TexFileOpen {
				modeStr := "LaTeX"
				if s.tex.HtmlFlag {
					modeStr = "HTML"
				}
				s.io.Print("The %s file \"%s\" was closed.\n", modeStr, s.tex.TexFileName)
				s.tex.PrintTexTrailer(texHeaderFlag)
				s.closeTexFile()
			}
			if s.io.LogFileOpen {
				s.io.Print("The log file \"%s\" was closed %s %s.\n",
					s.cli.LogFileName, CurrentDate(), CurrentTime())
				if s.io.LogWriter != nil {
					_ = s.io.LogWriter.Flush()
				}
				if s.io.LogFile != nil {
					_ = s.io.LogFile.Close()
				}
				s.io.LogFile = nil
				s.io.LogWriter = nil
				s.io.LogFileOpen = false
			}
			s.cmds.EraseSource()
			return
		}

		if s.cli.CmdMatches("SUBMIT") {
			s.handleSubmit()
			continue
		}

		if s.cli.ToolsMode {
			ExecuteToolsCommand(s.io, s.cli)
			continue
		}

		if s.cli.CmdMatches("TOOLS") {
			s.io.Print("Entering the Text Tools utilities.  Type HELP for help, EXIT to exit.\n")
			s.cli.ToolsMode = true
			continue
		}

		if s.cli.CmdMatches("READ") {
			s.handleRead()
			continue
		}

		if s.cli.CmdMatches("WRITE SOURCE") {
			s.io.OutputFn = s.cli.FullArg[2]
			r := byte(0)
			if s.cli.SwitchPos("REWRAP") > 0 {
				r = 2
			} else if s.cli.SwitchPos("FORMAT") > 0 {
				r = 1
			}
			extractList := ""
			if extPos := s.cli.SwitchPos("EXTRACT"); extPos > 0 {
				extractList = s.cli.FullArg[extPos+1]
				if r > 0 || s.cli.SwitchPos("SPLIT") > 0 || s.cli.SwitchPos("KEEP_INCLUDES") > 0 {
					s.io.Print("?You may not use / SPLIT, / REWRAP, or / KEEP_INCLUDES with / EXTRACT.\n")
					continue
				}
			}
			s.cmds.WriteSource(r, s.cli.SwitchPos("SPLIT") > 0,
				s.cli.SwitchPos("NO_VERSIONING") > 0,
				s.cli.SwitchPos("KEEP_INCLUDES") > 0, extractList)
			s.db.SourceChanged = false
			continue
		}

		if s.cli.CmdMatches("WRITE THEOREM_LIST") {
			tpp := theoremsPerPage
			if tpPos := s.cli.SwitchPos("THEOREMS_PER_PAGE"); tpPos != 0 {
				tpp = int(Val(s.cli.FullArg[tpPos+1]))
			}
			showLemmas := s.cli.SwitchPos("SHOW_LEMMAS") != 0
			noVersioning := s.cli.SwitchPos("NO_VERSIONING") != 0
			s.tex.HtmlFlag = true
			if s.cli.SwitchPos("HTML") != 0 {
				if s.cli.SwitchPos("ALT_HTML") != 0 {
					s.io.Print("?Please specify only one of / HTML and / ALT_HTML.\n")
					continue
				}
				s.tex.AltHtmlFlag = false
			} else if s.cli.SwitchPos("ALT_HTML") != 0 {
				s.tex.AltHtmlFlag = true
			}
			if s.tex.ReadTexDefs(false, true) == 2 {
				continue
			}
			s.tex.WriteTheoremList(tpp, showLemmas, noVersioning)
			continue
		}

		if s.cli.CmdMatches("WRITE BIBLIOGRAPHY") {
			s.tex.WriteBibliography(s.cli.FullArg[2], "*", false, true)
			continue
		}

		if s.cli.CmdMatches("WRITE RECENT_ADDITIONS") {
			s.handleWriteRecentAdditions()
			continue
		}

		if s.cli.CmdMatches("SHOW LABELS") {
			s.cmds.ShowLabels(s.cli.FullArg[2], s.cli.SwitchPos("ALL") != 0,
				s.cli.SwitchPos("LINEAR") != 0)
			continue
		}

		if s.cli.CmdMatches("SHOW DISCOURAGED") {
			s.cmds.ShowDiscouraged()
			continue
		}

		if s.cli.CmdMatches("SHOW SOURCE") {
			s.cmds.ShowSource(s.cli.FullArg[2])
			continue
		}

		if s.cli.CmdMatches("SHOW STATEMENT") &&
			(s.cli.SwitchPos("HTML") != 0 || s.cli.SwitchPos("BRIEF_HTML") != 0 ||
				s.cli.SwitchPos("ALT_HTML") != 0 || s.cli.SwitchPos("BRIEF_ALT_HTML") != 0) {
			s.handleShowStatementHtml()
			continue
		}

		if s.cli.CmdMatches("SHOW STATEMENT") && s.cli.SwitchPos("MNEMONICS") != 0 {
			s.handleShowStatementMnemonics()
			continue
		}

		if s.cli.CmdMatches("SHOW STATEMENT") && s.cli.SwitchPos("HTML") == 0 {
			s.handleShowStatementTextOrTex()
			continue
		}

		if s.cli.CmdMatches("SHOW SETTINGS") {
			s.handleShowSettings(defaultScrollMode)
			continue
		}

		if s.cli.CmdMatches("SHOW MEMORY") {
			s.io.Print("At least 32000000 bytes of memory are free.\n")
			continue
		}

		if s.cli.CmdMatches("SHOW ELAPSED_TIME") {
			s.cmds.ShowElapsedTime()
			continue
		}

		if s.cli.CmdMatches("SHOW TRACE_BACK") {
			s.handleShowTraceBack()
			continue
		}

		if s.cli.CmdMatches("SHOW USAGE") {
			s.handleShowUsage()
			continue
		}

		if s.cli.CmdMatches("SHOW PROOF") || s.cli.CmdMatches("SHOW NEW_PROOF") ||
			s.cli.CmdMatches("SAVE PROOF") || s.cli.CmdMatches("SAVE NEW_PROOF") ||
			s.cli.CmdMatches("MIDI") {
			s.handleShowOrSaveProof(&proofSavedFlag)
			continue
		}

		if s.cli.CmdMatches("PROVE") {
			s.handleProve(&proofSavedFlag)
			continue
		}

		if s.cli.CmdMatches("UNDO") {
			s.pa.ProcessUndoStack(UndoDo, "", 0)
			s.cli.ProofChanged = true
			s.showNewProofUnknown()
			continue
		}

		if s.cli.CmdMatches("REDO") {
			s.pa.ProcessUndoStack(UndoRedo, "", 0)
			s.cli.ProofChanged = true
			s.showNewProofUnknown()
			continue
		}

		if s.cli.CmdMatches("UNIFY") {
			s.handleUnify()
			continue
		}

		if s.cli.CmdMatches("MATCH") {
			s.handleMatch()
			continue
		}

		if s.cli.CmdMatches("LET") {
			s.handleLet()
			continue
		}

		if s.cli.CmdMatches("ASSIGN") {
			s.handleAssign()
			continue
		}

		if s.cli.CmdMatches("REPLACE") {
			s.handleReplace()
			continue
		}

		if s.cli.CmdMatches("IMPROVE") {
			s.handleImprove()
			continue
		}

		if s.cli.CmdMatches("MINIMIZE_WITH") {
			s.handleMinimizeWith()
			continue
		}

		if s.cli.CmdMatches("EXPAND") {
			s.handleExpand()
			continue
		}

		if s.cli.CmdMatches("DELETE STEP") || s.cli.CmdMatches("DELETE ALL") {
			s.handleDeleteStep()
			continue
		}

		if s.cli.CmdMatches("DELETE FLOATING_HYPOTHESES") {
			s.handleDeleteFloatingHyps()
			continue
		}

		if s.cli.CmdMatches("INITIALIZE") {
			s.handleInitialize()
			continue
		}

		if s.cli.CmdMatches("SEARCH") {
			s.cmds.SearchStatements(s.cli.FullArg[1], s.cli.FullArg[2],
				s.cli.SwitchPos("ALL") != 0,
				s.cli.SwitchPos("JOIN") != 0,
				s.cli.SwitchPos("COMMENTS") != 0)
			continue
		}

		if s.handleSetCommand() {
			continue
		}

		if s.cli.CmdMatches("OPEN LOG") {
			s.cli.LogFileName = s.cli.FullArg[2]
			f := s.io.FSafeOpen(s.cli.LogFileName, "w", false)
			if f == nil {
				continue
			}
			s.io.LogFile = f
			s.io.LogWriter = bufio.NewWriter(f)
			s.io.LogFileOpen = true
			s.io.Print("The log file \"%s\" was opened %s %s.\n",
				s.cli.LogFileName, CurrentDate(), CurrentTime())
			continue
		}

		if s.cli.CmdMatches("CLOSE LOG") {
			if !s.io.LogFileOpen {
				s.io.Print("?Sorry, there is no log file currently open.\n")
			} else {
				s.io.Print("The log file \"%s\" was closed %s %s.\n",
					s.cli.LogFileName, CurrentDate(), CurrentTime())
				if s.io.LogWriter != nil {
					_ = s.io.LogWriter.Flush()
				}
				if s.io.LogFile != nil {
					_ = s.io.LogFile.Close()
				}
				s.io.LogFile = nil
				s.io.LogWriter = nil
				s.io.LogFileOpen = false
			}
			s.cli.LogFileName = ""
			continue
		}

		if s.cli.CmdMatches("OPEN TEX") {
			if s.tex.TexDefsRead && s.tex.HtmlFlag {
				s.io.Print("?You cannot use both LaTeX and HTML in the same session.\n")
				s.io.Print("?You must EXIT and restart Metamath to switch to the other.\n")
				continue
			}
			s.tex.TexFileName = s.cli.FullArg[2]
			s.cli.TexFileName = s.tex.TexFileName
			texHeaderFlag = s.cli.SwitchPos("NO_HEADER") == 0
			s.tex.OldTexFlag = s.cli.SwitchPos("OLD_TEX") != 0
			f := s.io.FSafeOpen(s.tex.TexFileName, "w", false)
			if f == nil {
				continue
			}
			s.texFile = f
			s.tex.SetTexFile(f)
			s.tex.TexFileOpen = true
			s.cli.TexFileOpen = true
			modeStr := "LaTeX"
			if s.tex.HtmlFlag {
				modeStr = "HTML"
			}
			s.io.Print("Created %s output file \"%s\".\n", modeStr, s.tex.TexFileName)
			s.tex.ShowStatement = s.cli.ShowStatement
			s.tex.PrintTexHeader(texHeaderFlag)
			s.tex.OldTexFlag = false
			continue
		}

		if s.cli.CmdMatches("CLOSE TEX") {
			if !s.tex.TexFileOpen {
				s.io.Print("?Sorry, there is no LaTeX file currently open.\n")
			} else {
				s.io.Print("The LaTeX output file \"%s\" has been closed.\n",
					s.tex.TexFileName)
				s.tex.PrintTexTrailer(texHeaderFlag)
				s.closeTexFile()
			}
			s.tex.TexFileName = ""
			s.cli.TexFileName = ""
			continue
		}

		if s.cli.CmdMatches("MORE") {
			s.cmds.MoreFile(s.cli.FullArg[1])
			continue
		}

		if s.cli.CmdMatches("FILE SEARCH") {
			fromLine := 0
			if fPos := s.cli.SwitchPos("FROM_LINE"); fPos != 0 {
				fromLine = int(Val(s.cli.FullArg[fPos+1]))
			}
			toLine := 0
			if tPos := s.cli.SwitchPos("TO_LINE"); tPos != 0 {
				toLine = int(Val(s.cli.FullArg[tPos+1]))
			}
			win := 0
			if wPos := s.cli.SwitchPos("WINDOW"); wPos != 0 {
				win = int(Val(s.cli.FullArg[wPos+1]))
			}
			s.cmds.FileSearch(s.cli.FullArg[2], s.cli.FullArg[3], fromLine, toLine, win)
			continue
		}

		if s.cli.CmdMatches("SET DEBUG FLAG") {
			s.io.Print("Notice:  The DEBUG mode is intended for development use only.\n")
			s.io.Print("The printout will not be meaningful to the user.\n")
			continue
		}

		if s.cli.CmdMatches("SET DEBUG OFF") {
			s.io.Print("The DEBUG mode has been turned off.\n")
			continue
		}

		if s.cli.CmdMatches("ERASE") {
			if s.db.SourceChanged {
				s.io.Print("Warning:  You have not saved changes to the source.\n")
				ans := s.io.CmdInput1("Do you want to ERASE anyway (Y, N) <N>? ")
				if len(ans) == 0 || (ans[0] != 'y' && ans[0] != 'Y') {
					s.io.Print("Use WRITE SOURCE to save the changes.\n")
					continue
				}
				s.db.SourceChanged = false
			}
			s.cmds.EraseSource()
			s.clearCachedComp()
			s.db.SourceHasBeenRead = false
			s.cli.ShowStatement = 0
			s.db.ProveStatement = 0
			s.cli.PfasMode = false
			s.cli.ProofChanged = false
			proofSavedFlag = false
			s.io.Print("Metamath has been reset to the starting state.\n")
			continue
		}

		if s.cli.CmdMatches("VERIFY PROOF") {
			s.cmds.VerifyProofs(s.cli.FullArg[2], s.cli.SwitchPos("SYNTAX_ONLY") == 0)
			continue
		}

		if s.cli.CmdMatches("VERIFY MARKUP") {
			s.cmds.VerifyMarkup(s.cli.FullArg[2],
				s.cli.SwitchPos("DATE_SKIP") == 0,
				s.cli.SwitchPos("TOP_DATE_CHECK") != 0,
				s.cli.SwitchPos("FILE_CHECK") != 0,
				s.cli.SwitchPos("UNDERSCORE_SKIP") == 0,
				s.cli.SwitchPos("MATHBOX_SKIP") == 0,
				s.cli.SwitchPos("VERBOSE") != 0)
			continue
		}

		if s.cli.CmdMatches("MARKUP") {
			s.tex.HtmlFlag = true
			s.tex.AltHtmlFlag = s.cli.SwitchPos("ALT_HTML") != 0
			if (s.cli.SwitchPos("HTML") != 0) == (s.cli.SwitchPos("ALT_HTML") != 0) {
				s.io.Print("?Please specify exactly one of / HTML and / ALT_HTML.\n")
				continue
			}
			bits := 0
			if s.cli.SwitchPos("SYMBOLS") != 0 {
				bits += sessionProcessSymbols
			}
			if s.cli.SwitchPos("LABELS") != 0 {
				bits += sessionProcessLabels
			}
			if s.cli.SwitchPos("NUMBER_AFTER_LABEL") != 0 {
				bits += sessionAddColoredLabelNumber
			}
			if s.cli.SwitchPos("BIB_REFS") != 0 {
				bits += sessionProcessBibRefs
			}
			if s.cli.SwitchPos("UNDERSCORES") != 0 {
				bits += sessionProcessUnderscores
			}
			s.cmds.ProcessMarkup(s.cli.FullArg[1], s.cli.FullArg[2],
				s.cli.SwitchPos("CSS") != 0, bits)
			continue
		}

		s.io.Print("?This command has not been implemented.\n")
	}
}

func (s *session) showNewProofUnknown() {
	s.cmds.TypeProof(s.db.ProveStatement, true, 0, 0, 0, true, false, true, false,
		false, false, 0, false, false, false)
}

func (s *session) handleSubmit() {
	if len(s.io.SubmitStack) >= MaxCommandFileNesting {
		s.io.Flush()
		fmt.Printf("?The SUBMIT nesting level has been exceeded.\n")
		return
	}
	f := s.io.FSafeOpen(s.cli.FullArg[1], "r", false)
	if f == nil {
		return
	}
	silent := s.cli.SwitchPos("SILENT") != 0 || s.io.CommandFileSilentFlag
	frame := SubmitFrame{
		File:     f,
		Reader:   bufio.NewReader(f),
		FileName: s.cli.FullArg[1],
		Silent:   silent,
	}
	s.io.SubmitStack = append(s.io.SubmitStack, frame)
	s.io.CommandFileSilentFlag = frame.Silent
	if !s.io.CommandFileSilentFlag {
		s.io.Print("Taking command lines from file \"%s\"...\n", frame.FileName)
	}
}

func (s *session) handleRead() {
	if s.db.SourceHasBeenRead {
		s.io.PrintLongLine("?Sorry, reading of more than one source file is not allowed.  "+
			"The file \""+s.io.InputFn+"\" has already been READ in.  "+
			"You may type ERASE to start over.  Note that additional source "+
			"files may be included in the source file with \"$[ <filename> $]\".",
			"  ", " ")
		return
	}
	s.io.InputFn = s.cli.FullArg[1]
	fullPath := s.cli.RootDirectory + s.io.InputFn
	probe := s.io.FSafeOpen(fullPath, "r", false)
	if probe == nil {
		return
	}
	_ = probe.Close()

	minSubstZero := false
	s.parser.ReadDatabase(s.io.InputFn, s.cli.RootDirectory, &minSubstZero)
	if minSubstZero {
		s.cli.MinSubstLen = 0
		s.unifier.MinSubstLen = 0
	}
	if s.cli.SwitchPos("VERIFY") != 0 {
		s.cmds.VerifyProofs("*", true)
	}
	if s.db.SourceHasBeenRead {
		if s.io.ErrorCount == 0 {
			msg := "No errors were found."
			if s.cli.SwitchPos("VERIFY") == 0 {
				msg += "  However, proofs were not checked.  Type VERIFY PROOF *" +
					" if you want to check them."
			}
			s.io.PrintLongLine(msg, "", " ")
		} else {
			s.io.Print("\n")
			if s.io.ErrorCount == 1 {
				s.io.Print("One error was found.\n")
			} else {
				s.io.Print("%d errors were found.\n", s.io.ErrorCount)
			}
		}
	}
}

func (s *session) handleWriteRecentAdditions() {
	limit := recentCount
	if limPos := s.cli.SwitchPos("LIMIT"); limPos != 0 {
		limit = int(Val(s.cli.FullArg[limPos+1]))
	}
	s.tex.HtmlFlag = true
	if s.cli.SwitchPos("HTML") != 0 {
		if s.cli.SwitchPos("ALT_HTML") != 0 {
			s.io.Print("?Please specify only one of / HTML and / ALT_HTML.\n")
			return
		}
		s.tex.AltHtmlFlag = false
	} else if s.cli.SwitchPos("ALT_HTML") != 0 {
		s.tex.AltHtmlFlag = true
	}
	if s.tex.ReadTexDefs(false, true) == 2 {
		return
	}

	fileName := s.cli.FullArg[2]
	probe := s.io.FSafeOpen(fileName, "r", false)
	if probe == nil {
		return
	}
	_ = probe.Close()
	outFile := s.io.FSafeOpen(fileName, "w", false)
	if outFile == nil {
		return
	}
	bakName := fileName + "~1"
	inFile := s.io.FSafeOpen(bakName, "r", false)
	if inFile == nil {
		s.io.Bug(1117)
	}
	inReader := bufio.NewReader(inFile)

	prevTexOpen := s.tex.TexFileOpen
	restoreTex := func() {
		s.tex.SetTexFile(s.texFile)
		s.tex.TexFileOpen = prevTexOpen
	}

	errFlag := false
	for {
		line, ok := s.io.CmdInput(inReader, "", false)
		if !ok {
			s.io.Print("?Error: Could not find \"<!-- #START# -->\" line in input file \"%s\".\n",
				fileName)
			errFlag = true
			break
		}
		if strings.HasPrefix(line, "<!-- last updated -->") {
			line = "<!-- last updated --> <I>Last updated on " + CurrentDate() + " at " +
				CurrentTime() + " ET.</I>"
		}
		_, _ = fmt.Fprintf(outFile, "%s\n", line)
		if line == "<!-- #START# -->" {
			break
		}
	}

	written := 0
	if !errFlag {
		dd, mm, yyyy, _ := ParseDate(CurrentDate())
		for written < limit && yyyy > startYear+1900-1 {
			dateStr := BuildDate(dd, mm, yyyy)
			for stmt := s.db.NumStatements; stmt >= 1; stmt-- {
				t := s.db.Statements[stmt].Type
				if t != StmtP && t != StmtA {
					continue
				}
				mr := s.db.GetContrib(stmt, GcMostRecentDate, s.io)
				if mr != dateStr {
					continue
				}
				written++
				descr := s.db.GetDescription(stmt)
				pink := s.tex.PinkHTML(stmt)
				tr := "<TR>"
				if stmt >= s.tex.ExtHtmlStmt {
					if stmt < s.tex.MathboxStmt {
						tr = "<TR BGCOLOR=" + sessionPurplishBiblioColor + ">"
					} else {
						tr = "<TR BGCOLOR=" + sessionSandboxColor + ">"
					}
				}
				s.io.PrintString.Reset()
				s.io.OutputToString = true
				s.io.Print("\n")
				lbl := s.stmtLabel(stmt)
				s.io.PrintLongLine(tr+"<TD NOWRAP>"+mr+"</TD><TD ALIGN=CENTER><A HREF=\""+
					lbl+".html\">"+lbl+"</A>"+pink+"</TD><TD ALIGN=LEFT>",
					" ", "\"")
				s.tex.ShowStatement = stmt
				s.io.OutputToString = false
				s.tex.SetTexFile(outFile)
				s.tex.PrintTexComment(descr, false, sessionProcessEverything, true)
				s.tex.FlushTex()
				restoreTex()
				s.io.OutputToString = true
				tr2 := ">"
				if stmt >= s.tex.ExtHtmlStmt {
					if stmt < s.tex.MathboxStmt {
						tr2 = " BGCOLOR=" + sessionPurplishBiblioColor + ">"
					} else {
						tr2 = " BGCOLOR=" + sessionSandboxColor + ">"
					}
				}
				s.io.PrintLongLine("</TD></TR><TR"+tr2+"<TD COLSPAN=3 ALIGN=CENTER>"+
					s.tex.GetTexOrHtmlHypAndAssertion(stmt)+"</TD></TR>",
					" ", "\"")
				s.io.OutputToString = false
				_, _ = outFile.WriteString(s.io.PrintString.String())
				s.io.PrintString.Reset()
				if written >= limit {
					break
				}
				s.io.OutputToString = true
				s.io.PrintLongLine("<TR BGCOLOR=white><TD COLSPAN=3><FONT SIZE=-3>&nbsp;</FONT></TD></TR>",
					" ", "\"")
				for q := stmt - 1; q >= 1; q-- {
					qt := s.db.Statements[q].Type
					if qt == StmtP || qt == StmtA {
						s.io.Print("<!-- For script: previous = %s -->\n", s.stmtLabel(q))
						break
					}
				}
				s.io.Print("<!-- For script: current = %s -->\n", lbl)
				for q := stmt + 1; q <= s.db.NumStatements; q++ {
					qt := s.db.Statements[q].Type
					if qt == StmtP || qt == StmtA {
						s.io.Print("<!-- For script: next = %s -->\n", s.stmtLabel(q))
						break
					}
				}
				s.io.OutputToString = false
				_, _ = outFile.WriteString(s.io.PrintString.String())
				s.io.PrintString.Reset()
			}
			if dd > 1 {
				dd--
			} else {
				dd = 31
				if mm > 1 {
					mm--
				} else {
					mm = 12
					yyyy--
				}
			}
		}
		for {
			line, ok := s.io.CmdInput(inReader, "", false)
			if !ok {
				s.io.Print("?Error: Could not find \"<!-- #END# -->\" line in input file \"%s\".\n",
					fileName)
				errFlag = true
				break
			}
			if line == "<!-- #END# -->" {
				_, _ = fmt.Fprintf(outFile, "%s\n", line)
				break
			}
		}
	}
	if !errFlag {
		for {
			line, ok := s.io.CmdInput(inReader, "", false)
			if !ok {
				break
			}
			if strings.HasPrefix(line, "This page was last updated on ") {
				line = "This page was last updated on " + CurrentDate() + "."
			}
			_, _ = fmt.Fprintf(outFile, "%s\n", line)
		}
		s.io.Print("The %d most recent theorem(s) were written.\n", written)
	}

	_ = inFile.Close()
	_ = outFile.Close()
	if errFlag {
		_ = os.Remove(fileName)
		_ = os.Rename(bakName, fileName)
		s.io.Print("?The file \"%s\" was not modified.\n", fileName)
	}
}

func (s *session) handleShowStatementHtml() {
	noVersioning := s.cli.SwitchPos("NO_VERSIONING") != 0
	printTime := s.cli.SwitchPos("TIME") != 0
	expectedArgs := 5
	if noVersioning {
		expectedArgs += 2
	}
	if printTime {
		expectedArgs += 2
	}
	if len(s.cli.RawArgs) != expectedArgs {
		s.io.PrintLongLine("?The HTML qualifiers may not be combined with"+
			" others except / NO_VERSIONING and / TIME.\n",
			"  ", " ")
		return
	}

	s.tex.HtmlFlag = true
	briefHtml := s.cli.SwitchPos("BRIEF_HTML") != 0 || s.cli.SwitchPos("BRIEF_ALT_HTML") != 0
	if briefHtml && s.cli.FullArg[2] != "*" {
		s.io.Print("?For BRIEF_HTML or BRIEF_ALT_HTML, the label must be \"*\"\n")
		return
	}
	s.tex.AltHtmlFlag = s.cli.SwitchPos("ALT_HTML") != 0 || s.cli.SwitchPos("BRIEF_ALT_HTML") != 0

	foundAny := false
	exactSingle := !briefHtml && strings.IndexAny(s.cli.FullArg[2], "*?,") < 0
	startS := StmtId(1)
	endS := s.db.NumStatements
	if strings.HasPrefix(s.cli.FullArg[2], "*") || briefHtml {
		startS = -2
	} else if exactSingle {
		hit := s.db.LookupLabel(s.cli.FullArg[2])
		if hit < 1 {
			startS = 1
			endS = 0
		} else {
			startS = hit
			endS = hit
		}
	}
	for stmt := startS; stmt <= endS; stmt++ {
		if stmt > 0 && briefHtml {
			break
		}
		if stmt > 0 {
			if !exactSingle {
				lbl := s.stmtLabel(stmt)
				if lbl == "" || !s.db.MatchesLabelList(lbl, s.cli.FullArg[2], '*', '?') {
					continue
				}
			}
			t := s.db.Statements[stmt].Type
			if t != StmtA && t != StmtP {
				continue
			}
		}
		foundAny = true
		if stmt > 0 {
			s.cli.ShowStatement = stmt
		} else {
			s.cli.ShowStatement = 1
		}
		s.tex.ShowStatement = s.cli.ShowStatement
		s.tex.HtmlFlag = true
		switch stmt {
		case -2:
			s.tex.TexFileName = "mmascii.html"
		case -1:
			s.tex.TexFileName = "mmtheoremsall.html"
		case 0:
			s.tex.TexFileName = "mmdefinitions.html"
		default:
			s.tex.TexFileName = s.stmtLabel(s.cli.ShowStatement) + ".html"
		}
		s.io.Print("Creating HTML file \"%s\"...\n", s.tex.TexFileName)
		f := s.io.FSafeOpen(s.tex.TexFileName, "w", noVersioning)
		if f == nil {
			return
		}
		s.texFile = f
		s.tex.SetTexFile(f)
		s.tex.TexFileOpen = true
		s.tex.PrintTexHeader(stmt > 0)
		if !s.tex.TexDefsRead {
			s.io.Print("?HTML generation was aborted due to the error above.\n")
			s.tex.PrintTexTrailer(true)
			s.closeTexFile()
			s.tex.TexFileName = ""
			break
		}

		if stmt <= 0 {
			s.tex.FlushTex()
			s.io.OutputToString = true
			if stmt == -2 {
				s.io.PrintLongLine("<CENTER><FONT COLOR="+sessionGreenTitleColor+
					"><B>Symbol to ASCII Correspondence for Text-Only Browsers"+
					" (in order of appearance in $c and $v statements"+
					" in the database)</B></FONT></CENTER><P>",
					"", "\"")
			}
			if !briefHtml {
				s.io.Print("<CENTER>\n")
			}
			s.io.Print("<TABLE BORDER CELLSPACING=0 BGCOLOR=%s\n", sessionMintBackgroundColor)
			if stmt == -2 {
				s.io.Print("SUMMARY=\"Symbol to ASCII correspondences\">\n")
				s.io.Print("<TR ALIGN=LEFT><TD><B>\n")
				s.io.Print("Symbol</B></TD><TD><B>ASCII\n")
			} else if stmt == -1 {
				s.io.Print("SUMMARY=\"List of theorems\">\n")
				s.io.Print("<CAPTION><B>List of Theorems</B></CAPTION><TR ALIGN=LEFT><TD><B>\n")
				s.io.Print("Ref</B></TD><TD><B>Description\n")
			} else {
				s.io.Print("SUMMARY=\"List of syntax, axioms and definitions\">\n")
				s.io.PrintLongLine("<CAPTION><B>List of Syntax, Axioms (<FONT COLOR="+
					sessionGreenTitleColor+">ax-</FONT>) and"+
					" Definitions (<FONT COLOR="+sessionGreenTitleColor+">df-</FONT>)"+
					"</B></CAPTION><TR ALIGN=LEFT><TD><B>",
					"", "\"")
				s.io.PrintLongLine("Ref</B></TD><TD><B>"+
					"Expression (see link for any distinct variable requirements)",
					"", "\"")
			}
			s.io.Print("</B></TD></TR>\n")

			seenTokens := " "
			bgcolor := sessionMintBackgroundColor
			for i := StmtId(1); i <= s.db.NumStatements; i++ {
				if stmt != -2 && (i == s.tex.ExtHtmlStmt || i == s.tex.MathboxStmt) {
					title := "User Mathboxes"
					if i == s.tex.ExtHtmlStmt {
						bgcolor = sessionPurplishBiblioColor
						title = s.tex.ExtHtmlTitle
					} else {
						bgcolor = sessionSandboxColor
					}
					s.io.PrintLongLine("<TR BGCOLOR="+bgcolor+
						"><TD COLSPAN=2 ALIGN=CENTER><A NAME=\"startext\"></A>"+
						"The list of syntax, axioms (ax-) and definitions (df-) for"+
						" the <B><FONT COLOR="+sessionGreenTitleColor+">"+title+
						"</FONT></B> starts here</TD></TR>",
						"", "\"")
				}
				t := s.db.Statements[i].Type
				if (stmt == -1 && t != StmtP) || (stmt == 0 && t != StmtA) ||
					(stmt == -2 && t != StmtC && t != StmtV) {
					continue
				}
				if stmt == -2 {
					for _, tid := range s.db.MathSpan(i) {
						tok := s.db.MathTokens[tid].TokenName
						key := " " + tok + " "
						if strings.Contains(seenTokens, key) {
							continue
						}
						seenTokens += tok + " "
						rendered := s.tex.TokenToTex(tok, i)
						if rendered == "" {
							continue
						}
						var esc strings.Builder
						esc.Grow(len(tok))
						for j := 0; j < len(tok); j++ {
							switch tok[j] {
							case '&':
								esc.WriteString("&amp;")
							case '<':
								esc.WriteString("&lt;")
							case '>':
								esc.WriteString("&gt;")
							default:
								esc.WriteByte(tok[j])
							}
						}
						row := "<TR ALIGN=LEFT><TD>"
						if s.tex.AltHtmlFlag {
							row += "<SPAN " + s.tex.HtmlFont + ">"
						}
						row += rendered
						if s.tex.AltHtmlFlag {
							row += "</SPAN>"
						}
						row += "&nbsp;</TD><TD><TT>" + esc.String() + "</TT></TD></TR>"
						s.io.PrintLongLine(row, "", "\"")
					}
				} else {
					body := ""
					if stmt == 0 || briefHtml {
						body = s.tex.GetTexOrHtmlHypAndAssertion(i) + "</TD></TR>"
					}
					iLbl := s.stmtLabel(i)
					var prefix string
					if briefHtml {
						pink := int(s.db.StmtMeta[i].PinkNumber)
						pg := ((pink - 1) / theoremsPerPage) + 1
						pgStr := ""
						if pg != 1 {
							pgStr = strconv.Itoa(pg)
						}
						prefix = "<TR ALIGN=LEFT><TD ALIGN=LEFT><FONT COLOR=ORANGE>" +
							strconv.Itoa(pink) + "</FONT> <FONT COLOR=GREEN><A HREF=\"mmtheorems" +
							pgStr + ".html#" + iLbl + "\">" + iLbl + "</A></FONT> "
					} else {
						prefix = "<TR BGCOLOR=" + bgcolor +
							" ALIGN=LEFT><TD><A HREF=\"" + iLbl + ".html\">" + iLbl + "</A>" +
							s.tex.PinkHTML(i) + "</TD><TD>"
					}
					s.io.Print("\n")
					s.io.PrintLongLine(prefix+body, "", "\"")
					if stmt == -1 && !briefHtml {
						d := s.db.GetDescription(i)
						if len(d) > 29 {
							d = d[:26] + "..."
						}
						s.io.PrintLongLine(d+"</TD></TR>", "", "\"")
					}
				}
				_, _ = f.WriteString(s.io.PrintString.String())
				s.io.PrintString.Reset()
			}
			s.io.OutputToString = false
		} else {
			if printTime {
				_, _ = s.io.GetRunTime()
			}
			s.cmds.TypeStatement(s.cli.ShowStatement, false, false, true, true)
			if printTime {
				_, dt := s.io.GetRunTime()
				s.io.Print("SHOW STATEMENT run time = %6.2f sec for \"%s\"\n",
					dt, s.tex.TexFileName)
			}
		}

		s.tex.PrintTexTrailer(true)
		s.closeTexFile()
		s.tex.TexFileName = ""
	}

	if !foundAny {
		s.io.PrintLongLine("?There is no statement whose label matches \""+
			s.cli.FullArg[2]+"\".  "+
			"Use SHOW LABELS for a list of valid labels.",
			"", " ")
	}
}

func (s *session) handleShowStatementMnemonics() {
	s.tex.HtmlFlag = true
	s.tex.AltHtmlFlag = true
	if s.tex.ReadTexDefs(false, true) == 2 {
		return
	}
	s.tex.TexFileName = "mnemosyne.txt"
	f := s.io.FSafeOpen(s.tex.TexFileName, "w", false)
	if f == nil {
		return
	}
	s.texFile = f
	s.tex.SetTexFile(f)
	s.io.Print("Creating Mnemosyne file \"%s\"...\n", s.tex.TexFileName)

	for stmt := StmtId(1); stmt <= s.db.NumStatements; stmt++ {
		lbl := s.stmtLabel(stmt)
		if lbl == "" || !s.db.MatchesLabelList(lbl, s.cli.FullArg[2], '*', '?') {
			continue
		}
		t := s.db.Statements[stmt].Type
		if t != StmtA && t != StmtP {
			continue
		}
		s.cli.ShowStatement = stmt
		s.tex.ShowStatement = stmt
		_, _ = fmt.Fprintf(f,
			"<CENTER><B><FONT SIZE=\"+1\"> <FONT COLOR=%s SIZE = \"+3\">%s"+
				"</FONT></FONT></B></CENTER><TABLE>",
			sessionGreenTitleColor, lbl)
		for _, h := range s.db.ReqHypSpan(stmt) {
			if s.db.Statements[h].Type != StmtE {
				continue
			}
			_, _ = fmt.Fprintf(f,
				"<TR ALIGN=LEFT><TD><FONT SIZE=\"+2\">%s</FONT></TD><TD><FONT SIZE=\"+2\">%s</FONT></TD>",
				s.stmtLabel(h), s.tex.GetTexLongMath(s.db.MathSpan(h), h))
		}
		_, _ = fmt.Fprintf(f,
			"</TABLE><BR><FONT SIZE=\"+2\">What is the conclusion?</FONT><FONT SIZE=\"+3\">%s</FONT>\n",
			s.tex.GetTexLongMath(s.db.MathSpan(stmt), stmt))
	}
	s.closeTexFile()
	s.tex.TexFileName = ""
}

func (s *session) handleShowStatementTextOrTex() {
	texFlag := s.cli.SwitchPos("TEX") != 0 || s.cli.SwitchPos("OLD_TEX") != 0 ||
		s.cli.SwitchPos("HTML") != 0
	briefFlag := true
	s.tex.OldTexFlag = false
	if s.cli.SwitchPos("TEX") != 0 {
		briefFlag = false
	}
	if s.cli.SwitchPos("OLD_TEX") != 0 {
		briefFlag = false
		s.tex.OldTexFlag = true
	}
	if s.cli.SwitchPos("FULL") != 0 {
		briefFlag = false
	}
	commentOnlyFlag := false
	if s.cli.SwitchPos("COMMENT") != 0 {
		commentOnlyFlag = true
		briefFlag = true
	}
	if s.cli.SwitchPos("FULL") != 0 {
		briefFlag = false
		commentOnlyFlag = false
	}

	if texFlag {
		if !s.tex.TexFileOpen {
			modeStr := "LaTeX"
			if s.tex.HtmlFlag {
				modeStr = "HTML"
			}
			s.io.Print("?You have not opened a %s file.  Use the OPEN TEX command first.\n", modeStr)
			return
		}
		if !s.tex.TexDefsRead {
			modeStr := "LaTeX"
			if s.tex.HtmlFlag {
				modeStr = "HTML"
			}
			s.io.Print("?Error: Cannot output %s because the $t command could not be read.\n", modeStr)
			return
		}
		if commentOnlyFlag || briefFlag {
			s.io.Print("?TEX qualifier should be used alone\n")
			return
		}
	}

	hasWild := strings.ContainsAny(s.cli.FullArg[2], "*?")
	foundAny := false
	for stmt := StmtId(1); stmt <= s.db.NumStatements; stmt++ {
		lbl := s.stmtLabel(stmt)
		if lbl == "" || !s.db.MatchesLabelList(lbl, s.cli.FullArg[2], '*', '?') {
			continue
		}
		if (briefFlag || commentOnlyFlag || texFlag) && hasWild {
			t := s.db.Statements[stmt].Type
			if t != StmtP && t != StmtA {
				continue
			}
		}
		if foundAny && !texFlag {
			if !s.io.Print("%s\n", strings.Repeat("-", s.io.ScreenWidth)) {
				break
			}
		}
		if texFlag {
			s.io.Print("Outputting statement \"%s\"...\n", lbl)
		}
		foundAny = true
		s.cli.ShowStatement = stmt
		s.tex.ShowStatement = stmt
		s.cmds.TypeStatement(stmt, briefFlag, commentOnlyFlag, texFlag, s.tex.HtmlFlag)
	}

	if !foundAny {
		s.io.PrintLongLine("?There is no statement whose label matches \""+
			s.cli.FullArg[2]+"\".  "+
			"Use SHOW LABELS for a list of valid labels.",
			"", " ")
		return
	}
	if texFlag && !s.tex.HtmlFlag {
		s.io.Print("The LaTeX source was written to \"%s\".\n", s.tex.TexFileName)
		s.tex.OldTexFlag = false
	}
}

func (s *session) handleShowSettings(defaultScrollMode bool) {
	s.io.Print("Metamath settings on %s at %s:\n", CurrentDate(), CurrentTime())
	onOff := func(b bool) string {
		if b {
			return "ON"
		}
		return "OFF"
	}
	s.io.Print("(SET ECHO...) Command ECHO is %s.\n", onOff(s.cli.CommandEcho))
	scrollStr := "CONTINUOUS"
	if defaultScrollMode {
		scrollStr = "PROMPTED"
	}
	s.io.Print("(SET SCROLL...) SCROLLing mode is %s.\n", scrollStr)
	s.io.Print("(SET WIDTH...) Screen display WIDTH is %d.\n", s.io.ScreenWidth)
	s.io.Print("(SET HEIGHT...) Screen display HEIGHT is %d.\n", s.io.ScreenHeight+1)
	if s.db.SourceHasBeenRead {
		s.io.Print("(READ...) %d statements have been read from \"%s\".\n",
			s.db.NumStatements, s.io.InputFn)
	} else {
		s.io.Print("(READ...) No source file has been read in yet.\n")
	}
	s.io.Print("(SET ROOT_DIRECTORY...) Root directory is \"%s\".\n", s.cli.RootDirectory)
	s.io.Print("(SET DISCOURAGEMENT...) Blocking based on \"discouraged\" tags is %s.\n",
		onOff(s.db.GlobalDiscouragement))
	s.io.Print("(SET CONTRIBUTOR...) The current contributor is \"%s\".\n",
		s.db.ContributorName)
	if s.cli.PfasMode {
		s.io.Print("(PROVE...) The statement you are proving is \"%s\".\n",
			s.stmtLabel(s.db.ProveStatement))
	}
	s.io.Print("(SET UNDO...) The maximum number of UNDOs is %d.\n",
		s.pa.ProcessUndoStack(UndoGetSize, "", 0))
	s.io.Print("(SET UNIFICATION_TIMEOUT...) The unification timeout parameter is %d.\n",
		s.cli.UserMaxUnifTrials)
	s.io.Print("(SET SEARCH_LIMIT...) The SEARCH_LIMIT for the IMPROVE command is %d.\n",
		s.cli.UserMaxProveFloat)
	if s.cli.MinSubstLen != 0 {
		s.io.Print("(SET EMPTY_SUBSTITUTION...) EMPTY_SUBSTITUTION is not allowed (OFF).\n")
	} else {
		s.io.Print("(SET EMPTY_SUBSTITUTION...) EMPTY_SUBSTITUTION is allowed (ON).\n")
	}
	s.io.Print("(SET JEREMY_HENTY_FILTER...) The Henty filter is turned %s.\n",
		onOff(s.cli.HentyFilter))
	if s.cli.ShowStatement != 0 {
		s.io.Print("(SHOW...) The default statement for SHOW commands is \"%s\".\n",
			s.stmtLabel(s.cli.ShowStatement))
	}
	if s.io.LogFileOpen {
		s.io.Print("(OPEN LOG...) The log file \"%s\" is open.\n", s.cli.LogFileName)
	} else {
		s.io.Print("(OPEN LOG...) No log file is currently open.\n")
	}
	if s.tex.TexFileOpen {
		modeStr := "LaTeX"
		if s.tex.HtmlFlag {
			modeStr = "HTML"
		}
		s.io.Print("The %s file \"%s\" is open.\n", modeStr, s.tex.TexFileName)
	}
	outMode := "TEX (LaTeX)"
	if s.tex.HtmlFlag {
		if s.tex.AltHtmlFlag {
			outMode = "ALT_HTML"
		} else {
			outMode = "HTML"
		}
	}
	s.io.Print("(SHOW STATEMENT.../[TEX,HTML,ALT_HTML]) Current output mode is %s.\n", outMode)
	s.io.Print("The program is compiled for a %d-bit CPU.\n", 8*int(unsafe.Sizeof(int(0))))
	s.io.Print("sizeof(short)=%d, sizeof(int)=%d, sizeof(long)=%d, sizeof(size_t)=%d.\n",
		int(unsafe.Sizeof(int16(0))),
		int(unsafe.Sizeof(int32(0))),
		int(unsafe.Sizeof(int(0))),
		int(unsafe.Sizeof(uintptr(0))))
}

func (s *session) handleShowTraceBack() {
	essentialFlag := s.cli.SwitchPos("ESSENTIAL") != 0
	if s.cli.SwitchPos("ALL") != 0 {
		essentialFlag = false
	}
	axiomFlag := s.cli.SwitchPos("AXIOMS") != 0
	endIndent := 0
	if dPos := s.cli.SwitchPos("DEPTH"); dPos != 0 {
		endIndent = int(Val(s.cli.FullArg[dPos+1]))
	}
	countStepsFlag := s.cli.SwitchPos("COUNT_STEPS") != 0
	treeFlag := s.cli.SwitchPos("TREE") != 0
	mPos := s.cli.SwitchPos("MATCH")
	matchList := ""
	if mPos != 0 {
		matchList = s.cli.FullArg[mPos+1]
	}
	toPos := s.cli.SwitchPos("TO")
	traceToList := ""
	if toPos != 0 {
		traceToList = s.cli.FullArg[toPos+1]
	}

	if treeFlag {
		if axiomFlag {
			s.io.Print("(Note:  The AXIOMS switch is ignored in TREE mode.)\n")
		}
		if countStepsFlag {
			s.io.Print("(Note:  The COUNT_STEPS switch is ignored in TREE mode.)\n")
		}
		if mPos != 0 {
			s.io.Print("(Note: The MATCH list is ignored in TREE mode.)\n")
		}
	} else {
		if endIndent != 0 {
			s.io.Print("(Note:  The DEPTH is ignored if the TREE switch is not used.)\n")
		}
		if countStepsFlag && mPos != 0 {
			s.io.Print("(Note: The MATCH list is ignored in COUNT_STEPS mode.)\n")
		}
	}

	s.cli.ShowStatement = 0
	var countCache CountStepsCache
	for i := StmtId(1); i <= s.db.NumStatements; i++ {
		if s.db.Statements[i].Type != StmtP {
			continue
		}
		if !s.db.MatchesLabelList(s.stmtLabel(i), s.cli.FullArg[2], '*', '?') {
			continue
		}
		s.cli.ShowStatement = i
		if treeFlag {
			s.cmds.TraceProofTree(i, essentialFlag, endIndent)
		} else if countStepsFlag {
			s.cmds.CountStepsCached(i, essentialFlag, &countCache)
		} else if s.cmds.TraceProof(i, essentialFlag, axiomFlag, matchList, traceToList,
			false, true) == -1 {
			break
		}
	}
	if s.cli.ShowStatement == 0 {
		s.io.PrintLongLine("?There are no $p labels matching \""+s.cli.FullArg[2]+
			"\".  See HELP SHOW TRACE_BACK for matching rules.",
			"", " ")
	}
}

func (s *session) handleShowUsage() {
	includeAll := s.cli.SwitchPos("ALL") != 0
	hasWild := strings.ContainsAny(s.cli.FullArg[2], "*?")
	recursiveFlag := s.cli.SwitchPos("RECURSIVE") != 0
	if s.cli.SwitchPos("DIRECT") != 0 {
		recursiveFlag = false
	}

	s.cli.ShowStatement = 0
	s.cmds.ensureUsageIndex()
	allUsers := s.db.usageDirect
	var seenGen []uint32
	var curGen uint32
	var bfsQueue []StmtId
	var matchedUsers []StmtId
	if recursiveFlag {
		seenGen = make([]uint32, s.db.NumStatements+1)
		bfsQueue = make([]StmtId, 0, 64)
		matchedUsers = make([]StmtId, 0, 64)
	}
	for i := StmtId(1); i <= s.db.NumStatements; i++ {
		lbl := s.stmtLabel(i)
		if lbl == "" {
			continue
		}
		t := s.db.Statements[i].Type
		if !includeAll && t != StmtP && t != StmtA && hasWild {
			continue
		}
		if !s.db.MatchesLabelList(lbl, s.cli.FullArg[2], '*', '?') {
			continue
		}
		s.cli.ShowStatement = i

		var usersView []StmtId
		if !recursiveFlag {
			if int(i) < len(allUsers) {
				usersView = allUsers[i]
			}
		} else {
			matchedUsers = matchedUsers[:0]
			if int(i) < len(allUsers) {
				curGen++
				if curGen == 0 {
					clear(seenGen)
					curGen = 1
				}
				bfsQueue = bfsQueue[:0]
				seenGen[i] = curGen
				bfsQueue = append(bfsQueue, i)
				for qi := 0; qi < len(bfsQueue); qi++ {
					u := bfsQueue[qi]
					if int(u) >= len(allUsers) {
						continue
					}
					for _, st := range allUsers[u] {
						if seenGen[st] == curGen {
							continue
						}
						seenGen[st] = curGen
						matchedUsers = append(matchedUsers, st)
						bfsQueue = append(bfsQueue, st)
					}
				}
				slices.Sort(matchedUsers)
			}
			usersView = matchedUsers
		}

		k := len(usersView)
		if k == 0 {
			s.io.PrintLongLine("Statement \""+lbl+
				"\" is not referenced in the proof of any statement.",
				"", " ")
			s.io.Print("  (None)\n")
		} else {
			phrase := "\" is directly referenced in"
			if recursiveFlag {
				phrase = "\" directly or indirectly affects"
			}
			tail := " the proofs of " + strconv.Itoa(k) + " statements:"
			if k == 1 {
				tail = " the proof of 1 statement:"
			}
			s.io.PrintLongLine("Statement \""+lbl+phrase+tail, "", " ")
			line := " "
			for _, j := range usersView {
				jLbl := s.stmtLabel(j)
				if len(line)+1+len(jLbl) > s.io.ScreenWidth {
					s.io.Print("%s\n", line)
					line = " "
				}
				line += " " + jLbl
			}
			if len(line) > 1 {
				s.io.Print("%s\n", line)
			}
		}
	}
	if s.cli.ShowStatement == 0 {
		s.io.PrintLongLine("?There are no labels matching \""+s.cli.FullArg[2]+
			"\".  See HELP SHOW USAGE for matching rules.",
			"", " ")
	}
}

func (s *session) handleShowOrSaveProof(proofSavedFlag *bool) {
	if s.cli.SwitchPos("HTML") != 0 {
		s.io.Print("?HTML qualifier is obsolete - use SHOW STATEMENT * / HTML\n")
		return
	}
	if s.cli.CmdMatches("SAVE NEW_PROOF") &&
		s.db.GetMarkupFlag(s.db.ProveStatement, MarkupProofDiscouraged) {
		if s.cli.SwitchPos("OVERRIDE") == 0 && s.db.GlobalDiscouragement {
			s.io.Print(">>> ?Error: Attempt to overwrite a proof whose modification is discouraged.\n")
			s.io.Print(">>> Use SAVE NEW_PROOF ... / OVERRIDE if you really want to do this.\n")
			return
		}
		s.io.Print(">>> ?Warning: You are overwriting a proof whose modification is discouraged.\n")
	}

	pipFlag := !(s.cli.CmdMatches("SHOW PROOF") || s.cli.CmdMatches("SAVE PROOF"))
	saveFlag := !s.cli.CmdMatches("SHOW")
	printTime := s.cli.SwitchPos("TIME") != 0
	oldComp := s.cli.SwitchPos("OLD_COMPRESSION") != 0
	if oldComp && s.cli.SwitchPos("COMPRESSED") == 0 {
		s.io.Print("?/ OLD_COMPRESSION must be accompanied by / COMPRESSED.\n")
		return
	}
	fastFlag := s.cli.SwitchPos("FAST") != 0
	if fastFlag && s.cli.SwitchPos("COMPRESSED") == 0 && s.cli.SwitchPos("PACKED") == 0 {
		s.io.Print("?/ FAST must be accompanied by / COMPRESSED or / PACKED.\n")
		return
	}
	if s.cli.SwitchPos("EXPLICIT") != 0 {
		if s.cli.SwitchPos("COMPRESSED") != 0 {
			s.io.Print("?/ COMPRESSED and / EXPLICIT may not be used together.\n")
			return
		}
		if s.cli.SwitchPos("NORMAL") != 0 {
			s.io.Print("?/ NORMAL and / EXPLICIT may not be used together.\n")
			return
		}
	}
	if s.cli.SwitchPos("NORMAL") != 0 && s.cli.SwitchPos("COMPRESSED") != 0 {
		s.io.Print("?/ NORMAL and / COMPRESSED may not be used together.\n")
		return
	}

	startStep := 0
	if fPos := s.cli.SwitchPos("FROM_STEP"); fPos != 0 {
		startStep = int(Val(s.cli.FullArg[fPos+1]))
	}
	endStep := 0
	if tPos := s.cli.SwitchPos("TO_STEP"); tPos != 0 {
		endStep = int(Val(s.cli.FullArg[tPos+1]))
	}
	endIndent := 0
	if dPos := s.cli.SwitchPos("DEPTH"); dPos != 0 {
		endIndent = int(Val(s.cli.FullArg[dPos+1]))
	}
	allFlag := s.cli.SwitchPos("ALL") != 0
	if allFlag && s.cli.SwitchPos("ESSENTIAL") != 0 {
		s.io.Print("?You may not specify both / ESSENTIAL and / ALL.\n")
		return
	}
	essentialFlag := !allFlag
	renumberFlag := s.cli.SwitchPos("RENUMBER") != 0
	unknownFlag := s.cli.SwitchPos("UNKNOWN") != 0
	notUnifiedFlag := s.cli.SwitchPos("NOT_UNIFIED") != 0
	reverseFlag := s.cli.SwitchPos("REVERSE") != 0
	noIndentFlag := s.cli.SwitchPos("LEMMON") != 0
	splitColumn := defaultColumn
	if colPos := s.cli.SwitchPos("START_COLUMN"); colPos != 0 {
		splitColumn = int(Val(s.cli.FullArg[colPos+1]))
	}
	skipRepeated := s.cli.SwitchPos("NO_REPEATED_STEPS") != 0
	if skipRepeated && !noIndentFlag {
		s.io.Print("?You must specify / LEMMON with / NO_REPEATED_STEPS\n")
		return
	}
	texFlag := s.cli.SwitchPos("TEX") != 0 || s.cli.SwitchPos("HTML") != 0 ||
		s.cli.SwitchPos("OLD_TEX") != 0
	s.tex.OldTexFlag = s.cli.SwitchPos("OLD_TEX") != 0

	labelMatch := ""
	if s.cli.CmdMatches("MIDI") {
		s.cmds.MidiFlag = true
		pipFlag = false
		saveFlag = false
		labelMatch = s.cli.FullArg[1]
		if pPos := s.cli.SwitchPos("PARAMETER"); pPos != 0 {
			s.cmds.MidiParam = s.cli.FullArg[pPos+1]
		} else {
			s.cmds.MidiParam = ""
		}
	} else {
		s.cmds.MidiFlag = false
		if !pipFlag {
			labelMatch = s.cli.FullArg[2]
		}
	}

	if texFlag && !s.tex.TexFileOpen {
		modeStr := "LaTeX"
		openCmd := "TEX"
		if s.tex.HtmlFlag {
			modeStr = "HTML"
			openCmd = "HTML"
		}
		s.io.Print("?You have not opened a %s file.  Use the OPEN %s command first.\n",
			modeStr, openCmd)
		return
	}

	detailStep := 0
	if detPos := s.cli.SwitchPos("DETAILED_STEP"); detPos != 0 {
		detailStep = int(Val(s.cli.FullArg[detPos+1]))
		if detailStep == 0 {
			detailStep = -1
		}
	}

	if s.cli.SwitchPos("COMPRESSED") != 0 && fastFlag && labelMatch == "*" {
		s.io.Print("Reformatting and saving (but not recompressing) all proofs...\n")
	}

	foundAny := false
	for stmt := StmtId(1); stmt <= s.db.NumStatements; stmt++ {
		if !pipFlag {
			if s.db.Statements[stmt].Type != StmtP {
				continue
			}
			if !s.db.MatchesLabelList(s.stmtLabel(stmt), labelMatch, '*', '?') {
				continue
			}
			s.cli.ShowStatement = stmt
		}
		foundAny = true

		if detailStep != 0 {
			s.cmds.ShowDetailStep(s.cli.ShowStatement, detailStep)
			continue
		}
		if s.cli.SwitchPos("STATEMENT_SUMMARY") != 0 {
			s.tex.ShowStatement = s.cli.ShowStatement
			s.cmds.ProofStmtSumm(s.cli.ShowStatement, essentialFlag, texFlag)
			continue
		}
		if s.cli.SwitchPos("SIZE") != 0 {
			ps := s.db.StmtMeta[s.cli.ShowStatement].ProofSection.View(s.db.SourceBuf)
			n := strings.Index(ps, "$.")
			if n < 0 {
				n = len(ps)
			}
			s.io.Print("The proof source for \"%s\" has %d characters.\n",
				s.stmtLabel(s.cli.ShowStatement), n)
			continue
		}

		if s.cli.SwitchPos("PACKED") != 0 || s.cli.SwitchPos("NORMAL") != 0 ||
			s.cli.SwitchPos("COMPRESSED") != 0 || s.cli.SwitchPos("EXPLICIT") != 0 || saveFlag {
			if saveFlag && printTime {
				_, _ = s.io.GetRunTime()
			}
			outStmt := s.cli.ShowStatement
			if pipFlag {
				outStmt = s.db.ProveStatement
			}
			explicitTargets := s.cli.SwitchPos("EXPLICIT") != 0
			indent := 2 + s.db.GetSourceIndentation(outStmt)
			var pf ProofString
			if !pipFlag {
				s.parser.ParseProof(s.cli.ShowStatement)
				if s.db.WrkProof.ErrorSeverity > 1 {
					s.io.Print("?The proof has a severe error and cannot be displayed or saved.\n")
					continue
				}
				if fastFlag {
					pf = s.db.WrkProof.ProofString
				} else {
					pf = UnsquishProof(s.db, s.db.WrkProof.ProofString, s.io)
				}
			} else {
				pf = s.pa.Pip.Proof
			}
			useCachedComp := pipFlag && s.cli.SwitchPos("COMPRESSED") != 0 && !fastFlag && !oldComp &&
				outStmt == s.cachedCompStmt && slices.Equal(pf, s.cachedCompSource)
			if !useCachedComp && (s.cli.SwitchPos("PACKED") != 0 || s.cli.SwitchPos("COMPRESSED") != 0) && !fastFlag {
				pf = SquishProof(s.db, pf, s.io)
			}
			var formatted string
			if useCachedComp {
				formatted = s.cachedCompStr
			} else if s.cli.SwitchPos("COMPRESSED") != 0 {
				formatted = CompressProof(s.db, pf, outStmt, oldComp, s.io)
			} else {
				formatted = s.db.CvtRToString(pf, explicitTargets, outStmt, s.io)
			}

			if saveFlag {
				if s.io.PrintString.Len() != 0 {
					s.io.Bug(1114)
				}
				s.io.PrintString.Reset()
				s.io.OutputToString = true
			} else {
				if !s.io.Print("Proof of \"%s\":\n", s.stmtLabel(outStmt)) {
					break
				}
				s.io.Print("---------Clip out the proof below this line to put it in the source file:\n")
			}
			pad := strings.Repeat(" ", indent)
			brk := " "
			if s.cli.SwitchPos("COMPRESSED") != 0 {
				brk = "& "
			}
			s.io.PrintLongLine(pad+formatted+" $.", pad, brk)

			if !slices.Contains(pf, ProofUnknown) {
				contrib := s.db.GetContrib(outStmt, GcContributor, s.io)
				if contrib == "" {
					d1, d2 := s.db.GetProofDate(outStmt)
					revDate := ""
					if d2 != "" {
						revDate = d1
						d1 = d2
					}
					if d1 == "" {
						d1 = CurrentDate()
					}
					tag := "\n" + strings.Repeat(" ", indent+1) +
						"(Contributed by " + s.db.ContributorName + ", " + d1 + ".) "
					if revDate != "" {
						tag += "\n" + strings.Repeat(" ", indent+1) +
							"(Revised by " + DefaultContributor + ", " + revDate + ".) "
					}
					meta := &s.db.StmtMeta[outStmt]
					labelSec := meta.LabelSection.View(s.db.SourceBuf)
					if endCmt := strings.LastIndex(labelSec, "$)"); endCmt >= 0 && saveFlag {
						labelSec = labelSec[:endCmt] + tag + labelSec[endCmt:]
						meta.LabelSection.SetOwned(labelSec)
						_ = s.db.GetContrib(outStmt, GcResetStmt, s.io)
					}
				}
			}

			if saveFlag {
				wasProofChanged := s.cli.ProofChanged
				s.db.SourceChanged = true
				s.cli.ProofChanged = false
				if s.pa.ProcessUndoStack(UndoGetStatus, "", 0) != 0 {
					*proofSavedFlag = true
				}
				saved := "\n" + s.io.PrintString.String()
				s.io.PrintString.Reset()
				s.io.OutputToString = false
				if !strings.HasSuffix(saved, " $.\n") {
					s.io.Bug(1128)
				}
				saved = saved[:len(saved)-3]
				s.db.StmtMeta[outStmt].ProofSection.SetOwned(saved)
				s.db.InvalidateUsageIndex()
				if s.db.AxiomTrace().Ready {
					if pipFlag {
						if wasProofChanged {
							s.db.UpdateAxiomTraceForStmt(outStmt, s.pa.Pip.Proof, s.io)
						}
					} else if fastFlag {
						s.db.InvalidateAxiomTraceIndex()
					}
				}
				if !pipFlag {
					if !(fastFlag && labelMatch == "*") {
						s.io.PrintLongLine("The proof of \""+s.stmtLabel(outStmt)+
							"\" has been reformatted and saved internally.",
							"", " ")
					}
				} else {
					s.io.PrintLongLine("The new proof of \""+s.stmtLabel(outStmt)+
						"\" has been saved internally.",
						"", " ")
				}
				if printTime {
					_, dt := s.io.GetRunTime()
					s.io.Print("SAVE PROOF run time = %6.2f sec for \"%s\"\n", dt,
						s.stmtLabel(outStmt))
				}
			} else {
				s.io.Print("---------The proof of \"%s\" (%d bytes) ends above this line.\n",
					s.stmtLabel(outStmt), len(formatted))
			}
			if pipFlag {
				break
			}
			continue
		}

		outStmt := s.cli.ShowStatement
		if pipFlag {
			outStmt = s.db.ProveStatement
		}
		if texFlag {
			s.io.OutputToString = true
			if !s.tex.HtmlFlag {
				if !s.tex.OldTexFlag {
					s.io.Print("\\begin{proof}\n\\begin{align}\n")
				} else {
					s.io.PrintRaw("\n\\vspace{1ex} %1\n")
					s.io.PrintLongLine("Proof of {\\tt "+s.tex.AsciiToTt(s.stmtLabel(outStmt))+"}:",
						"", " ")
					s.io.Print("\n\n")
				}
			} else {
				s.io.Bug(1118)
			}
			s.io.OutputToString = false
			if s.texFile != nil {
				s.tex.FlushTex()
				_, _ = s.texFile.WriteString(s.io.PrintString.String())
			}
			s.io.PrintString.Reset()
		} else if !pipFlag && strings.ContainsAny(labelMatch, "*?") {
			if !s.io.Print("Proof of \"%s\":\n", s.stmtLabel(outStmt)) {
				break
			}
		}

		if texFlag {
			s.io.Print("Outputting proof of \"%s\"...\n", s.stmtLabel(outStmt))
		}
		s.tex.ShowStatement = s.cli.ShowStatement
		renum := renumberFlag
		noInd := noIndentFlag
		if texFlag {
			renum = true
			noInd = true
		}
		s.cmds.TypeProof(outStmt, pipFlag, startStep, endStep, endIndent, essentialFlag,
			renum, unknownFlag, notUnifiedFlag, reverseFlag, noInd, splitColumn,
			skipRepeated, texFlag, s.tex.HtmlFlag)
		if texFlag {
			if !s.tex.HtmlFlag {
				if !s.tex.OldTexFlag {
					s.io.OutputToString = true
					s.io.Print("\\end{align}\n\\end{proof}\n\n")
					s.io.OutputToString = false
					if s.texFile != nil {
						s.tex.FlushTex()
						_, _ = s.texFile.WriteString(s.io.PrintString.String())
					}
					s.io.PrintString.Reset()
				}
			} else {
				s.io.OutputToString = true
				s.io.Print("</TABLE>\n</CENTER>\n")
				s.io.OutputToString = false
			}
		}
		if pipFlag {
			break
		}
	}

	if !foundAny {
		target := s.cli.FullArg[2]
		if s.cli.CmdMatches("MIDI") {
			target = s.cli.FullArg[1]
		}
		s.io.PrintLongLine("?There is no $p statement whose label matches \""+
			target+"\".  Use SHOW LABELS to see list of valid labels.",
			"", " ")
	} else {
		if saveFlag {
			s.io.Print("Remember to use WRITE SOURCE to save changes permanently.\n")
		}
		if texFlag {
			s.io.Print("The LaTeX source was written to \"%s\".\n", s.tex.TexFileName)
			s.tex.OldTexFlag = false
		}
	}
}

func (s *session) handleProve(proofSavedFlag *bool) {
	stmt := s.cmds.GetStatementNum(s.cli.FullArg[1], 1, s.db.NumStatements+1,
		false, true, false, false, false, true)
	if stmt == -1 {
		return
	}
	s.db.ProveStatement = stmt
	overrideFlag := s.cli.SwitchPos("OVERRIDE") != 0 || !s.db.GlobalDiscouragement
	if s.db.GetMarkupFlag(stmt, MarkupProofDiscouraged) && !overrideFlag {
		s.io.Print(">>> ?Error: Modification of this statement's proof is discouraged.\n")
		s.io.Print(">>> You must use PROVE ... / OVERRIDE to work on it.\n")
		return
	}
	s.io.Print("Entering the Proof Assistant.  HELP PROOF_ASSISTANT for help, EXIT to exit.\n")
	s.cli.PfasMode = true
	*proofSavedFlag = false
	s.parser.ParseProof(stmt)
	s.verifier.VerifyProof(stmt, false)
	var startPf ProofString
	if s.db.WrkProof.ErrorSeverity > 1 {
		s.io.Print("The starting proof has a severe error.  It will not be used.\n")
		startPf = ProofString{ProofUnknown}
		s.verifier.CleanWrkProof()
		s.pa.InitProofStruct(startPf, stmt)
	} else if s.db.WrkProof.ErrorSeverity == 0 {
		startPf = slices.Clone(s.db.WrkProof.ProofString)
		s.verifier.CleanWrkProof()
		s.pa.InitProofStructFast(startPf, stmt)
	} else {
		startPf = slices.Clone(s.db.WrkProof.ProofString)
		s.verifier.CleanWrkProof()
		s.pa.InitProofStruct(startPf, stmt)
	}
	s.io.Print("You will be working on statement (from \"SHOW STATEMENT %s\"):\n",
		s.stmtLabel(stmt))
	s.cmds.TypeStatement(stmt, true, false, false, false)
	if !slices.Contains(s.pa.Pip.Proof, ProofUnknown) {
		s.io.Print("Note:  The proof you are starting with is already complete.\n")
	} else {
		s.io.Print("Unknown step summary (from \"SHOW NEW_PROOF / UNKNOWN\"):\n")
		s.showNewProofUnknown()
	}
	if s.db.GetMarkupFlag(stmt, MarkupProofDiscouraged) {
		s.io.Print(">>> ?Warning: Modification of this statement's proof is discouraged.\n")
	}
	s.pa.ProcessUndoStack(UndoInit, "", 0)
	s.clearCachedComp()
	s.pa.ProcessUndoStack(UndoPush, "", 0)
}

func (s *session) handleUnify() {
	m := len(s.pa.Pip.Proof)
	s.pa.ProofChangedFlag = false
	if s.cli.CmdMatches("UNIFY STEP") {
		step := int(Val(s.cli.FullArg[2]))
		if step > m || step < 1 {
			s.io.Print("?The step must be in the range from 1 to %d.\n", m)
			return
		}
		s.pa.InteractiveUnifyStep(step-1, 1)
		s.pa.AutoUnify(true)
		if s.pa.ProofChangedFlag {
			s.cli.ProofChanged = true
			s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
		}
		return
	}

	if s.cli.SwitchPos("INTERACTIVE") == 0 {
		s.pa.AutoUnify(true)
		if !s.pa.ProofChangedFlag {
			s.io.Print("No new unifications were made.\n")
		} else {
			s.io.Print("Steps were unified.  SHOW NEW_PROOF / NOT_UNIFIED to see any remaining.\n")
			s.cli.ProofChanged = true
			s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
		}
	} else {
		anyPass := false
		for {
			s.pa.ProofChangedFlag = false
			s.pa.AutoUnify(false)
			for step := m - 1; step >= 0; step-- {
				s.pa.InteractiveUnifyStep(step, 0)
			}
			s.pa.AutoUnify(true)
			if !s.pa.ProofChangedFlag {
				if !anyPass {
					s.io.Print("No new unifications were made.\n")
				} else {
					s.io.Print("Steps were unified.  SHOW NEW_PROOF / NOT_UNIFIED to see any remaining.\n")
					s.cli.ProofChanged = true
					s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
				}
				break
			}
			anyPass = true
		}
	}
	s.showNewProofUnknown()
}

func (s *session) handleMatch() {
	maxEssential := -1
	if mePos := s.cli.SwitchPos("MAX_ESSENTIAL_HYP"); mePos != 0 {
		maxEssential = int(Val(s.cli.FullArg[mePos+1]))
	}
	if s.cli.CmdMatches("MATCH STEP") {
		step := int(Val(s.cli.FullArg[2]))
		m := len(s.pa.Pip.Proof)
		if step > m || step < 1 {
			s.io.Print("?The step must be in the range from 1 to %d.\n", m)
			return
		}
		if s.pa.Pip.Proof[step-1] != ProofUnknown {
			s.io.Print("?Step %d is already assigned.  Only unknown steps can be matched.\n", step)
			return
		}
		s.pa.InteractiveMatch(step-1, maxEssential)
		n := len(s.pa.Pip.Proof)
		if n != m {
			if step != m {
				s.io.PrintLongLine("Steps "+strconv.Itoa(step)+":"+strconv.Itoa(m)+
					" are now "+strconv.Itoa(step-m+n)+":"+strconv.Itoa(n)+".",
					"", " ")
			} else {
				s.io.PrintLongLine("Step "+strconv.Itoa(m)+" is now step "+
					strconv.Itoa(n)+".",
					"", " ")
			}
		}
		s.pa.AutoUnify(true)
		s.cli.ProofChanged = true
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
		return
	}

	m := len(s.pa.Pip.Proof)
	earliest := 0
	s.pa.ProofChangedFlag = false
	essOnly := s.cli.SwitchPos("ESSENTIAL") != 0
	var essFlags []byte
	if essOnly {
		essFlags = s.db.GetEssential(s.pa.Pip.Proof, s.io)
	}
	for step := m; step > 0; step-- {
		if s.pa.Pip.Proof[step-1] != ProofUnknown {
			continue
		}
		if essOnly && essFlags[step-1] == 0 {
			continue
		}
		s.pa.InteractiveMatch(step-1, maxEssential)
		if s.pa.ProofChangedFlag {
			earliest = step
			s.pa.ProofChangedFlag = false
		}
		s.io.Print("\n")
	}
	if earliest != 0 {
		s.pa.ProofChangedFlag = true
		s.cli.ProofChanged = true
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
		s.io.Print("Steps %d and above have been renumbered.\n", earliest)
	}
	s.pa.AutoUnify(true)
}

func (s *session) handleLet() {
	s.io.ErrorCount = 0
	expr := s.parser.ParseMathTokens(s.cli.FullArg[4], s.db.ProveStatement)
	if s.io.ErrorCount != 0 {
		s.io.ErrorCount = 0
		return
	}
	if s.cli.CmdMatches("LET VARIABLE") {
		target := s.cli.FullArg[2]
		if target == "" || target[0] != '$' {
			s.io.Print("?The target variable must be of the form \"$<integer>\", e.g. \"$23\".\n")
			return
		}
		n := TokenId(Val(target[1:]))
		if n < 1 || n > s.pa.PipDummyVars {
			s.io.Print("?The target variable must be between $1 and $%d.\n", s.pa.PipDummyVars)
			return
		}
		s.pa.ReplaceDummyVar(n, expr)
		s.pa.AutoUnify(true)
		s.pa.ProofChangedFlag = true
		s.cli.ProofChanged = true
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
	} else if s.cli.CmdMatches("LET STEP") {
		step := s.cmds.GetStepNum(s.cli.FullArg[2], s.pa.Pip.Proof, false)
		if step == -1 {
			return
		}
		if s.pa.CheckMStringMatch(expr, step-1) == 0 {
			s.io.PrintLongLine("?Step "+strconv.Itoa(step)+" cannot be unified with \""+
				s.db.CvtMToString(expr)+"\".",
				" ", " ")
			return
		}
		s.pa.Pip.User[step-1] = expr
		s.pa.AutoUnify(true)
		s.pa.ProofChangedFlag = true
		s.cli.ProofChanged = true
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
	}
	s.showNewProofUnknown()
}

func (s *session) handleAssign() {
	step := s.cmds.GetStepNum(s.cli.FullArg[1], s.pa.Pip.Proof, false)
	if step == -1 {
		return
	}
	overrideFlag := s.cli.SwitchPos("OVERRIDE") != 0 || !s.db.GlobalDiscouragement
	k := s.cmds.GetStatementNum(s.cli.FullArg[2], 1, s.db.ProveStatement,
		true, true, true, true, true, true)
	if k == -1 {
		return
	}
	if s.db.GetMarkupFlag(k, MarkupUsageDiscouraged) {
		if !overrideFlag {
			s.io.Print(">>> ?Error: Attempt to assign a statement whose usage is discouraged.\n")
			s.io.Print(">>> Use ASSIGN ... / OVERRIDE if you really want to do this.\n")
			return
		}
		s.io.Print(">>> ?Warning: You are assigning a statement whose usage is discouraged.\n")
	}
	m := len(s.pa.Pip.Proof)
	if s.pa.Pip.Proof[step-1] != ProofUnknown {
		s.io.Print("?Step %d is already assigned.  You can only assign unknown steps.\n", step)
		return
	}
	if s.pa.CheckStmtMatch(k, step-1) == 0 {
		s.io.Print("?Statement \"%s\" cannot be unified with step %d.\n",
			s.stmtLabel(k), step)
		return
	}
	s.pa.AssignStatement(k, step-1)
	n := len(s.pa.Pip.Proof)
	s.pa.AutoUnify(true)
	if s.cli.SwitchPos("NO_UNIFY") == 0 {
		s.pa.InteractiveUnifyStep(step-m+n-1, 2)
	}
	s.tex.AssignMathboxInfo()
	if s.tex.InDiffMathboxes(k, s.db.ProveStatement) {
		s.io.PrintLongLine("\""+s.stmtLabel(k)+"\" is in the mathbox for "+
			s.tex.GetMathboxUser(k)+".",
			"", " ")
	}
	s.showNewProofUnknown()
	s.pa.ProofChangedFlag = true
	s.cli.ProofChanged = true
	s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
}

func (s *session) handleReplace() {
	overrideFlag := s.cli.SwitchPos("OVERRIDE") != 0 || !s.db.GlobalDiscouragement
	step := s.cmds.GetStepNum(s.cli.FullArg[1], s.pa.Pip.Proof, false)
	if step == -1 {
		return
	}
	stmt := s.cmds.GetStatementNum(s.cli.FullArg[2], 1, s.db.ProveStatement,
		true, true, false, false, true, true)
	if stmt == -1 {
		return
	}
	if s.db.GetMarkupFlag(stmt, MarkupUsageDiscouraged) {
		if !overrideFlag {
			s.io.Print(">>> ?Error: Attempt to assign a statement whose usage is discouraged.\n")
			s.io.Print(">>> Use REPLACE ... / OVERRIDE if you really want to do this.\n")
			return
		}
		s.io.Print(">>> ?Warning: You are assigning a statement whose usage is discouraged.\n")
	}
	m := len(s.pa.Pip.Proof)
	hadUnknown := slices.Contains(s.pa.Pip.Proof, ProofUnknown)
	if s.pa.CheckStmtMatch(stmt, step-1) == 0 {
		s.io.Print("?Statement \"%s\" cannot be unified with step %d.\n",
			s.stmtLabel(stmt), step)
		return
	}
	dvIso := s.pa.CheckDummyVarIsolation(step - 1)
	ovInt := 0
	if overrideFlag {
		ovInt = 1
	}
	repl := s.pa.ReplaceStatement(stmt, step-1, s.db.ProveStatement, false, false, true, 1,
		ovInt, true)
	if len(repl) == 0 {
		s.io.Print("?Hypotheses of statement \"%s\" do not match known proof steps.\n",
			s.stmtLabel(stmt))
		return
	}
	q := s.pa.SubproofLen(s.pa.Pip.Proof, step-1)
	s.pa.DeleteSubProof(step - 1)
	s.pa.AddSubProof(repl, step-q)
	s.pa.AssignKnownSubProofs()
	for j := 0; j < len(s.pa.Pip.Proof); j++ {
		if len(s.pa.Pip.Source[j]) == 0 {
			s.pa.InitStep(j)
		}
	}
	s.pa.AutoUnify(hadUnknown)

	n := len(s.pa.Pip.Proof)
	if slices.Contains(s.pa.Pip.Proof, ProofUnknown) {
		lbl := s.stmtLabel(stmt)
		if m == n {
			s.io.Print("Step %d was replaced with statement %s.\n", step, lbl)
		} else if step != m {
			s.io.PrintLongLine("Step "+strconv.Itoa(step)+" was replaced with statement "+
				lbl+".  Steps "+strconv.Itoa(step)+":"+strconv.Itoa(m)+
				" are now "+strconv.Itoa(step-m+n)+":"+strconv.Itoa(n)+".",
				"", " ")
		} else {
			s.io.PrintLongLine("Step "+strconv.Itoa(step)+" was replaced with statement "+
				lbl+".  Step "+strconv.Itoa(m)+" is now step "+strconv.Itoa(n)+".",
				"", " ")
		}
	}
	s.pa.ProofChangedFlag = true
	s.cli.ProofChanged = true
	s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
	if dvIso == 2 {
		s.io.PrintLongLine("Assignments to shared working variables ($nn) are guesses.  If "+
			"incorrect, UNDO then assign them manually with LET "+
			"and try REPLACE again.",
			"", " ")
	}
	s.showNewProofUnknown()
}

func (s *session) handleImprove() {
	improveDepth := 0
	if dPos := s.cli.SwitchPos("DEPTH"); dPos != 0 {
		improveDepth = int(Val(s.cli.FullArg[dPos+1]))
	}
	noDistinct := s.cli.SwitchPos("NO_DISTINCT") != 0
	searchAlg := 1
	if s.cli.SwitchPos("1") != 0 {
		searchAlg = 1
	}
	if s.cli.SwitchPos("2") != 0 {
		searchAlg = 2
	}
	if s.cli.SwitchPos("3") != 0 {
		searchAlg = 3
	}
	searchUnkSub := s.cli.SwitchPos("SUBPROOFS") != 0
	mathboxFlag := s.cli.SwitchPos("INCLUDE_MATHBOXES") != 0
	s.tex.AssignMathboxInfo()
	overrideFlag := 0
	if s.cli.SwitchPos("OVERRIDE") != 0 || !s.db.GlobalDiscouragement {
		overrideFlag = 1
	}

	step := s.cmds.GetStepNum(s.cli.FullArg[1], s.pa.Pip.Proof, true)
	if step == -1 {
		return
	}

	if step != 0 {
		m := len(s.pa.Pip.Proof)
		q := s.pa.SubproofLen(s.pa.Pip.Proof, step-1)
		hasUnk := false
		for idx := step - q; idx < step; idx++ {
			if s.pa.Pip.Proof[idx] == ProofUnknown {
				hasUnk = true
				break
			}
		}
		if !hasUnk {
			s.io.Print("?Step %d already has a proof and cannot be improved.\n", step)
			return
		}
		dvIso := s.pa.CheckDummyVarIsolation(step - 1)
		if dvIso == 2 {
			s.io.Print("?Step %d target has shared dummy variables and cannot be improved.\n", step)
			return
		}
		var found ProofString
		if dvIso == 0 {
			found = s.pa.ProveFloating(s.pa.Pip.Target[step-1], s.db.ProveStatement,
				improveDepth, step-1, noDistinct, overrideFlag, mathboxFlag)
		}
		if len(found) == 0 && (searchAlg == 2 || searchAlg == 3) {
			found = s.pa.ProveByReplacement(s.db.ProveStatement, step-1, noDistinct,
				dvIso != 0, searchAlg == 3, improveDepth, overrideFlag, mathboxFlag)
		}
		if len(found) == 0 {
			s.io.Print("A proof for step %d was not found.\n", step)
			return
		}
		if q > 1 {
			s.pa.DeleteSubProof(step - 1)
		}
		s.pa.AddSubProof(found, step-q)
		s.pa.AssignKnownSteps(step-q, len(found))
		n := len(s.pa.Pip.Proof)
		if m == n {
			s.io.Print("A 1-step proof was found for step %d.\n", step)
		} else if step != m || q != 1 {
			s.io.PrintLongLine("A "+strconv.Itoa(n-m+1)+"-step proof was found for step "+
				strconv.Itoa(step)+".  Steps "+strconv.Itoa(step)+":"+strconv.Itoa(m)+
				" are now "+strconv.Itoa(step-q+1-m+n)+":"+strconv.Itoa(n)+".",
				"", " ")
		} else {
			s.io.PrintLongLine("A "+strconv.Itoa(n-m+1)+"-step proof was found for step "+
				strconv.Itoa(step)+".  Step "+strconv.Itoa(m)+" is now step "+
				strconv.Itoa(n)+".",
				"", " ")
		}
		s.pa.AutoUnify(true)
		s.cli.ProofChanged = true
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
		s.showNewProofUnknown()
		return
	}

	if !slices.Contains(s.pa.Pip.Proof, ProofUnknown) {
		s.io.Print("The proof is already complete.\n")
		return
	}

	earliest := 0
	s.pa.ProofChangedFlag = false
	for iter := 1; iter <= 4; iter++ {
		if iter == 1 && (searchAlg == 2 || searchAlg == 3) {
			s.io.Print("Pass 1:  Trying to match cut-free statements...\n")
		}
		if iter == 2 {
			if searchAlg == 2 {
				s.io.Print("Pass 2:  Trying to match all statements...\n")
			} else {
				s.io.Print("Pass 2:  Trying to match all statements, with cut-free hypothesis matches...\n")
			}
		}
		if iter == 3 && searchUnkSub {
			s.io.Print("Pass 3:  Trying to replace incomplete subproofs...\n")
		}
		if iter == 4 {
			if searchUnkSub {
				s.io.Print("Pass 4:  Repeating pass 1...\n")
			} else {
				s.io.Print("Pass 3:  Repeating pass 1...\n")
			}
		}
		if iter == 3 && !searchUnkSub {
			continue
		}

		m := len(s.pa.Pip.Proof)
		for st := m; st > 0; st-- {
			sIdx := st - 1
			isUnk := s.pa.Pip.Proof[sIdx] == ProofUnknown
			if (iter == 1 || searchAlg == 1) && !isUnk &&
				slices.Equal(s.pa.Pip.Target[sIdx], s.pa.Pip.Source[sIdx]) {
				continue
			}
			q := s.pa.SubproofLen(s.pa.Pip.Proof, st-1)
			hasUnk := false
			for idx := st - q; idx < st; idx++ {
				if s.pa.Pip.Proof[idx] == ProofUnknown {
					hasUnk = true
					break
				}
			}
			if !hasUnk {
				continue
			}
			dvIso := s.pa.CheckDummyVarIsolation(st - 1)
			if dvIso == 2 {
				continue
			}

			var found ProofString
			if dvIso == 0 && (iter == 1 || iter == 4) {
				found = s.pa.ProveFloating(s.pa.Pip.Target[sIdx], s.db.ProveStatement,
					improveDepth, st-1, noDistinct, overrideFlag, mathboxFlag)
			}
			if len(found) == 0 && (searchAlg == 2 || searchAlg == 3) &&
				((iter == 2 && isUnk) || (iter == 3 && !isUnk)) {
				found = s.pa.ProveByReplacement(s.db.ProveStatement, st-1, noDistinct,
					dvIso != 0, searchAlg == 3, improveDepth, overrideFlag, mathboxFlag)
			}
			if len(found) == 0 {
				continue
			}

			if q > 1 {
				s.pa.DeleteSubProof(st - 1)
			}
			s.pa.AddSubProof(found, st-q)
			s.pa.AssignKnownSteps(st-q, len(found))
			s.io.Print("A proof of length %d was found for step %d.\n", len(found), st)
			earliest = st - q + 1
			s.pa.ProofChangedFlag = true
			st = st - q + 1
		}

		if s.pa.ProofChangedFlag {
			s.pa.AutoUnify(false)
		}
		if !s.pa.ProofChangedFlag && ((iter == 2 && !searchUnkSub) || iter == 3 || searchAlg == 1) {
			s.io.Print("No new subproofs were found.\n")
			break
		}
		if s.pa.ProofChangedFlag {
			s.cli.ProofChanged = true
		}
		if !slices.Contains(s.pa.Pip.Proof, ProofUnknown) {
			break
		}
		if searchAlg == 1 {
			break
		}
	}

	if s.pa.ProofChangedFlag {
		if earliest > 0 {
			s.io.Print("Steps %d and above have been renumbered.\n", earliest)
		}
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
	}
	if !slices.Contains(s.pa.Pip.Proof, ProofUnknown) {
		s.pa.AutoUnify(true)
	}
	if s.pa.ProofChangedFlag {
		s.showNewProofUnknown()
	}
}

func (s *session) handleMinimizeWith() {
	printTime := s.cli.SwitchPos("TIME") != 0
	if printTime {
		_, _ = s.io.GetRunTime()
	}

	prntStatus := 0
	verbose := s.cli.SwitchPos("VERBOSE") != 0
	mayGrow := s.cli.SwitchPos("MAY_GROW") != 0
	exceptPos := s.cli.SwitchPos("EXCEPT")
	allowPos := s.cli.SwitchPos("ALLOW_NEW_AXIOMS")
	allowList := ""
	if allowPos != 0 {
		allowList = s.cli.FullArg[allowPos+1]
	}
	noNewPos := s.cli.SwitchPos("NO_NEW_AXIOMS_FROM")
	noNewList := ""
	if noNewPos != 0 {
		noNewList = s.cli.FullArg[noNewPos+1]
	}
	forbidPos := s.cli.SwitchPos("FORBID")
	forbidList := ""
	if forbidPos != 0 {
		forbidList = s.cli.FullArg[forbidPos+1]
	}
	mathboxFlag := s.cli.SwitchPos("INCLUDE_MATHBOXES") != 0
	overrideFlag := s.cli.SwitchPos("OVERRIDE") != 0 || !s.db.GlobalDiscouragement
	hasWild := strings.ContainsAny(s.cli.FullArg[1], "*?~%,")
	matchAll := s.cli.FullArg[1] == "*"

	s.pa.ProofChangedFlag = false
	s.tex.AssignMathboxInfo()
	proveStmt := s.db.ProveStatement
	thisMathboxStart := s.tex.MathboxStmt
	if proveStmt > s.tex.MathboxStmt {
		mbNum := s.tex.GetMathboxNum(proveStmt)
		if mbNum <= 0 {
			s.io.Bug(1116)
		}
		thisMathboxStart = s.tex.MathboxStart[mbNum-1]
	}

	saveOrig := s.pa.Pip.Clone()
	var origPipIdx *pipIndex
	var save1stPass ProofInProgress
	origCompReady := false
	origComp := ""
	curComp := ""
	forwardComp := ""
	origCompLen := 0
	oldCompLen := 0
	forwardCompLen := 0
	forwardLen := 0
	ensureOrigComp := func() {
		if origCompReady {
			return
		}
		origComp = CompressProof(s.db, SquishProof(s.db, saveOrig.Proof, s.io), proveStmt, false, s.io)
		origCompLen = len(origComp)
		oldCompLen = origCompLen
		curComp = origComp
		origCompReady = true
	}
	var traceProofFlags []byte
	traceTrialFlags := make([]byte, s.db.NumStatements+1)
	var dummyUnproved []StmtId

	saveOrigHasUnknown := slices.Contains(saveOrig.Proof, ProofUnknown)
	useFastAxiomTrace := !s.db.HasDuplicateLabels && !saveOrigHasUnknown && s.cmds.EnsureAxiomTraceIndex()
	var targetAxWords []uint64
	var targetAxP0, targetAxP1 uint64
	if useFastAxiomTrace {
		s.db.PrepareAxiomMask(allowList, noNewList)
		targetAxWords, targetAxP0, targetAxP1 = s.db.ComputeProofAxiomBits(saveOrig.Proof, nil, s.io)
	}
	var usesForbid []byte
	useFastForbid := false
	if forbidList != "" && !s.db.HasDuplicateLabels {
		usesForbid, useFastForbid = s.cmds.BuildForbidVector(forbidList)
	}

	s.pa.SetProveFloatMemo(true, proveStmt)
	defer s.pa.SetProveFloatMemo(false, 0)

	s.io.Print("Bytes refer to compressed proof size, steps to uncompressed length.\n")

	verifyTrialDisjoint := func(compProof string) bool {
		saved := s.db.StmtMeta[proveStmt].ProofSection
		s.db.StmtMeta[proveStmt].ProofSection.SetOwned(" " + compProof + " $.")
		s.db.InvalidateUsageIndex()
		s.io.OutputToString = true
		s.io.PrintString.Reset()
		s.parser.ParseProof(proveStmt)
		s.verifier.VerifyProof(proveStmt, false)
		severe := s.db.WrkProof.ErrorSeverity > 1
		hasDv := strings.Contains(s.io.PrintString.String(),
			"There is a disjoint variable ($d) violation")
		s.io.OutputToString = false
		s.io.PrintString.Reset()
		s.verifier.CleanWrkProof()
		s.db.StmtMeta[proveStmt].ProofSection = saved
		return !severe && !hasDv
	}

	for pass := 1; pass <= 2; pass++ {
		forwFlag := true
		if pass == 1 {
			if hasWild {
				s.io.Print("Scanning forward through statements...\n")
			}
			forwFlag = true
		} else {
			if mayGrow || !s.pa.ProofChangedFlag || !hasWild {
				break
			}
			s.io.Print("Scanning backward through statements...\n")
			forwFlag = false
			save1stPass = s.pa.Pip.Clone()
			forwardLen = len(s.pa.Pip.Proof)
			forwardCompLen = oldCompLen
			forwardComp = curComp
			curComp = origComp
			s.pa.Pip = saveOrig.Clone()
			if origPipIdx != nil {
				s.pa.RestorePipIndexSnapshot(origPipIdx)
			} else {
				s.pa.InvalidatePipIndex()
			}
		}

		saveRevert := s.pa.Pip.Clone()
		var saveRevertPipIdx *pipIndex
		oldCompLen = origCompLen

		numWorkers := runtime.GOMAXPROCS(0)
		useParallel := hasWild && !mayGrow && numWorkers > 1 && len(s.pa.Pip.Proof) >= 64
		var workers []*ProofAssistant
		var workerHits []MinimizeHit
		workersSynced := false
		if useParallel {
			workers = make([]*ProofAssistant, numWorkers)
			workerHits = make([]MinimizeHit, numWorkers)
			s.db.EnsureAssertionIndex()
			s.unifier.ensureConstAndBracketCaches()
			s.unifier.ensureBracketClass()
		}

		isEligible := func(k StmtId) (StmtId, byte, string, bool) {
			if !mathboxFlag && k >= s.tex.MathboxStmt && k < thisMathboxStart {
				return k, 0, "", false
			}
			t := s.db.Statements[k].Type
			if t != StmtP && t != StmtA {
				return k, t, "", false
			}
			kLbl := s.stmtLabel(k)
			if !matchAll && !s.db.MatchesLabelList(kLbl, s.cli.FullArg[1], '*', '?') {
				return k, t, kLbl, false
			}
			if exceptPos != 0 && s.db.MatchesLabelList(kLbl, s.cli.FullArg[exceptPos+1], '*', '?') {
				return k, t, kLbl, false
			}
			if forbidList != "" && s.db.MatchesLabelList(kLbl, forbidList, '*', '?') {
				return k, t, kLbl, false
			}
			if useFastForbid && t == StmtP && usesForbid[k] != 0 {
				return k, t, kLbl, false
			}
			if useFastAxiomTrace && !s.db.CandidateAxiomsOk(k, targetAxWords, targetAxP0, targetAxP1) {
				return k, t, kLbl, false
			}
			if !overrideFlag && s.db.GetMarkupFlag(k, MarkupUsageDiscouraged) {
				return k, t, kLbl, false
			}
			return k, t, kLbl, true
		}

		kStart, kEnd, kStep := StmtId(1), proveStmt, StmtId(1)
		if !forwFlag {
			kStart, kEnd, kStep = proveStmt-1, 0, -1
		}
		inRange := func(k StmtId) bool {
			return (forwFlag && k < kEnd) || (!forwFlag && k > kEnd)
		}

		exactLabelList := !s.db.HasDuplicateLabels && !strings.ContainsAny(s.cli.FullArg[1], "*?~%")
		var eligible []StmtId
		eligPos := 0
		if exactLabelList {
			nEntries := NumEntries(s.cli.FullArg[1])
			eligible = make([]StmtId, 0, nEntries)
			for ei := 1; ei <= nEntries; ei++ {
				sk := s.db.LookupLabel(Entry(ei, s.cli.FullArg[1]))
				if sk < 1 || sk >= proveStmt {
					continue
				}
				if _, _, _, ok := isEligible(sk); ok {
					eligible = append(eligible, sk)
				}
			}
			if forwFlag {
				slices.Sort(eligible)
			} else {
				slices.SortFunc(eligible, func(a, b StmtId) int {
					if a > b {
						return -1
					}
					if a < b {
						return 1
					}
					return 0
				})
			}
			eligible = slices.Compact(eligible)
		}
		useEligibleList := exactLabelList || useParallel || (hasWild && !mayGrow && !s.db.HasDuplicateLabels)
		useCandIndex := false
		var candHasCon []byte
		var candHasHypCon []byte
		var candConclMask, candDepthMask, candHypMask uint64
		var candBucketMaxSl []int32
		var candActiveBuckets []uint32
		var candDepthBuf []uint16
		var candUidMaxSl []int32
		var bcRef []byte
		bmOn := false

		scanTargetKeys := func() bool {
			expanded := false
			ci := s.db.MinCandIdx()
			pidx := s.pa.PipIdxSnapshot()
			nToks := int(s.db.NumMathTokens)
			isVar := s.db.TokenIsVar
			isVarLen := len(isVar)
			mathToks := s.db.MathTokens
			isCon := func(tok TokenId) bool {
				if tok < 0 || int(tok) >= nToks {
					return false
				}
				if int(tok) < isVarLen {
					return isVar[tok] == 0
				}
				return mathToks[tok].TokenType == TokCon
			}
			if len(candHasCon) != nToks {
				candHasCon = make([]byte, nToks)
				candHasHypCon = make([]byte, nToks)
				candBucketMaxSl = make([]int32, len(ci.Buckets))
				for i := range candBucketMaxSl {
					candBucketMaxSl[i] = -1
				}
				candActiveBuckets = candActiveBuckets[:0]
				candConclMask, candDepthMask, candHypMask = 0, 0, 0
				expanded = true
			}
			numU := len(pidx.uniqueTarget)
			if cap(candUidMaxSl) < numU {
				candUidMaxSl = make([]int32, numU)
			} else {
				candUidMaxSl = candUidMaxSl[:numU]
				clear(candUidMaxSl)
			}
			for step := 0; step < len(s.pa.Pip.Proof); step++ {
				if pidx.stepHasDummy[step] {
					continue
				}
				uid := pidx.stepUniqueId[step]
				if uid < 0 {
					continue
				}
				sl := int32(pidx.stepSublen[step])
				if sl > candUidMaxSl[uid] {
					candUidMaxSl[uid] = sl
				}
			}
			for uid := 0; uid < numU; uid++ {
				slen := candUidMaxSl[uid]
				if slen == 0 {
					continue
				}
				tgt := pidx.uniqueTarget[uid]
				candDepthBuf = ComputeBracketDepths(tgt, bcRef, bmOn, candDepthBuf)
				for i, tok := range tgt {
					if !isCon(tok) {
						continue
					}
					if candHasCon[tok] == 0 {
						candHasCon[tok] = 1
						expanded = true
					}
					if candHasHypCon[tok] == 0 {
						candHasHypCon[tok] = 1
						expanded = true
					}
					bit := uint64(1) << (uint64(tok) & 63)
					candConclMask |= bit
					candHypMask |= bit
					d := candDepthBuf[i]
					if d != DepthUnknown {
						if bmOn {
							candDepthMask |= HashConDepthBit(tok, d)
						}
						if bid, ok := ci.KeyToBucket[PackConDepthKey(tok, d)]; ok {
							if candBucketMaxSl[bid] < 0 {
								candActiveBuckets = append(candActiveBuckets, bid)
								candBucketMaxSl[bid] = slen
								expanded = true
							} else if slen > candBucketMaxSl[bid] {
								candBucketMaxSl[bid] = slen
								expanded = true
							}
						}
					}
				}
			}
			for _, h := range s.db.ReqHypSpan(proveStmt) {
				hms := s.db.MathSpan(h)
				candDepthBuf = ComputeBracketDepths(hms, bcRef, bmOn, candDepthBuf)
				for i, tok := range hms {
					if !isCon(tok) {
						continue
					}
					candHasHypCon[tok] = 1
					candHypMask |= uint64(1) << (uint64(tok) & 63)
					d := candDepthBuf[i]
					if d != DepthUnknown {
						if bid, ok := ci.KeyToBucket[PackConDepthKey(tok, d)]; ok {
							if candBucketMaxSl[bid] < 0 {
								candActiveBuckets = append(candActiveBuckets, bid)
								candBucketMaxSl[bid] = 0
								expanded = true
							}
						}
					}
				}
			}
			return expanded
		}

		fillFromCandIndex := func(afterStmt StmtId, useAfter bool, out []StmtId) []StmtId {
			ci := s.db.MinCandIdx()
			consData := ci.ConsPool
			out = out[:0]
			checkEntry := func(e *CandEntry, bMaxSl int32) {
				if e.Stmt >= proveStmt {
					return
				}
				if useAfter {
					if (forwFlag && e.Stmt <= afterStmt) || (!forwFlag && e.Stmt >= afterStmt) {
						return
					}
				}
				if e.KeyFromEHyp == 0 && bMaxSl <= int32(e.MinReplLen) {
					return
				}
				if e.RareCon2 >= 0 && candHasCon[e.RareCon2] == 0 {
					return
				}
				if e.RareECon >= 0 && candHasHypCon[e.RareECon] == 0 {
					return
				}
				if e.ConclMask&^candConclMask != 0 {
					return
				}
				if bmOn && e.DepthConclMask&^candDepthMask != 0 {
					return
				}
				if e.EHypMask&^candHypMask != 0 {
					return
				}
				if useFastAxiomTrace && !s.db.CandidateAxiomsOk(e.Stmt, targetAxWords, targetAxP0, targetAxP1) {
					return
				}
				for i := uint16(0); i < e.ConclConsLen; i++ {
					if candHasCon[consData[int(e.ConclConsOff)+int(i)]] == 0 {
						return
					}
				}
				for i := uint16(0); i < e.EHypConsLen; i++ {
					if candHasHypCon[consData[int(e.EHypConsOff)+int(i)]] == 0 {
						return
					}
				}
				if _, _, _, ok := isEligible(e.Stmt); !ok {
					return
				}
				out = append(out, e.Stmt)
			}
			for _, bid := range candActiveBuckets {
				bMaxSl := candBucketMaxSl[bid]
				b := ci.Buckets[bid]
				for i := range b {
					if b[i].Stmt >= proveStmt {
						break
					}
					checkEntry(&b[i], bMaxSl)
				}
			}
			for i := range ci.Fallback {
				if ci.Fallback[i].Stmt >= proveStmt {
					break
				}
				checkEntry(&ci.Fallback[i], int32(1<<30))
			}
			if forwFlag {
				slices.Sort(out)
			} else {
				slices.SortFunc(out, func(a, b StmtId) int {
					if a > b {
						return -1
					}
					if a < b {
						return 1
					}
					return 0
				})
			}
			return out
		}

		if !exactLabelList && hasWild && !mayGrow && !s.db.HasDuplicateLabels {
			s.db.EnsureAssertionIndex()
			s.unifier.ensureConstAndBracketCaches()
			s.unifier.ensureBracketClass()
			bmOn = s.unifier.BracketMatchOn()
			bcRef = s.unifier.BracketClass()
			s.db.EnsureMinimizeCandIndex(bcRef, bmOn)
			s.pa.ensurePipIndex()
			if pass == 1 && origPipIdx == nil && !s.pa.ProofChangedFlag {
				origPipIdx = s.pa.PipIdxSnapshot()
			}
			if p := s.pa.PipIdxSnapshot(); p != nil && len(p.dummySteps) == 0 {
				useCandIndex = true
				scanTargetKeys()
				eligible = fillFromCandIndex(0, false, eligible)
				if len(eligible) == 0 && prntStatus == 0 {
					for sk := StmtId(1); sk < proveStmt; sk++ {
						if _, _, _, ok := isEligible(sk); ok {
							prntStatus = 1
							break
						}
					}
				}
			}
		}
		if !exactLabelList && !useCandIndex && useEligibleList {
			eligible = make([]StmtId, 0, int(proveStmt)/3)
			for sk := kStart; inRange(sk); sk += kStep {
				if _, _, _, ok := isEligible(sk); ok {
					eligible = append(eligible, sk)
				}
			}
		}
		tinyExactSkip := exactLabelList && !mayGrow && len(eligible) <= 4

		for k := kStart; inRange(k); {
			var t byte
			var kLbl string
			var firstHit MinimizeHit
			if useEligibleList {
				if eligPos >= len(eligible) {
					break
				}
				if prntStatus == 0 {
					prntStatus = 1
				}
				rem := len(eligible) - eligPos
				if useParallel && len(s.pa.Pip.Proof) >= 64 && rem >= 8 {
					s.db.EnsureAssertionIndex()
					if TokenId(s.db.maxAssertionReqVars)+s.pa.PipDummyVars > s.db.DummyVars {
						s.pa.DeclareDummyVars(TokenId(s.db.maxAssertionReqVars) + s.pa.PipDummyVars - s.db.DummyVars)
						workersSynced = false
					}
					s.unifier.ensureConstAndBracketCaches()
					s.unifier.ensureBracketClass()
					s.pa.ensurePipIndex()
					if pass == 1 && origPipIdx == nil && !s.pa.ProofChangedFlag {
						origPipIdx = s.pa.PipIdxSnapshot()
					}
					if !workersSynced {
						for wi := 0; wi < numWorkers; wi++ {
							if workers[wi] == nil {
								workers[wi] = NewMinimizeWorker(s.pa)
							} else {
								workers[wi].SyncMinimizeWorker(s.pa)
							}
						}
						workersSynced = true
					}
					nW := numWorkers
					if rem < nW {
						nW = rem
					}
					for wi := 0; wi < nW; wi++ {
						workerHits[wi] = MinimizeHit{}
					}
					var nextIdx atomic.Int32
					nextIdx.Store(int32(eligPos))
					var earliestHit atomic.Int32
					earliestHit.Store(int32(len(eligible)))
					var hitMu sync.Mutex
					var hitWorker int
					var wg sync.WaitGroup
					for wi := 0; wi < nW; wi++ {
						wg.Add(1)
						go func(workerIdx int, w *ProofAssistant) {
							defer wg.Done()
							for {
								idx := int(nextIdx.Add(1) - 1)
								if idx >= len(eligible) || idx >= int(earliestHit.Load()) {
									return
								}
								cand := eligible[idx]
								if ok, localHit := w.ScreenCandidateHit(cand, proveStmt); ok {
									for {
										cur := int(earliestHit.Load())
										if idx >= cur || earliestHit.CompareAndSwap(int32(cur), int32(idx)) {
											break
										}
									}
									if idx == int(earliestHit.Load()) {
										hitMu.Lock()
										if idx == int(earliestHit.Load()) {
											workerHits[workerIdx] = localHit
											hitWorker = workerIdx
										}
										hitMu.Unlock()
									}
									return
								}
							}
						}(wi, workers[wi])
					}
					wg.Wait()
					hit := int(earliestHit.Load())
					if hit >= len(eligible) {
						break
					}
					k = eligible[hit]
					eligPos = hit + 1
					if workerHits[hitWorker].Valid {
						firstHit = workerHits[hitWorker]
					}
				} else {
					k = eligible[eligPos]
					eligPos++
				}
				t = s.db.Statements[k].Type
				kLbl = s.stmtLabel(k)
				if tinyExactSkip && len(s.pa.Pip.Proof) <= 1+len(s.db.ReqHypSpan(k)) {
					continue
				}
			} else {
				var ok bool
				_, t, kLbl, ok = isEligible(k)
				if !ok {
					k += kStep
					continue
				}
				if prntStatus == 0 {
					prntStatus = 1
				}
			}

			if useParallel {
				saveRevertPipIdx = s.pa.PipIdxSnapshot()
			}
			m := len(s.pa.Pip.Proof)
			// MAY_GROW can replace a subproof with different steps of the same
			// length, so only that path needs the before-image. The default path
			// commits a replacement only when the subproof gets shorter.
			var beforePf ProofString
			if mayGrow {
				beforePf = slices.Clone(s.pa.Pip.Proof)
			}
			changed := s.pa.MinimizeProofWithFirstHit(k, proveStmt, mayGrow, firstHit)
			n := len(s.pa.Pip.Proof)
			if !changed || (mayGrow && slices.Equal(s.pa.Pip.Proof, beforePf)) {
				k += kStep
				continue
			}

			restoreOnRevert := func() {
				s.pa.Pip = saveRevert.Clone()
				if saveRevertPipIdx != nil {
					s.pa.RestorePipIndexSnapshot(saveRevertPipIdx)
					for wi := 0; wi < numWorkers; wi++ {
						if workers[wi] != nil {
							workers[wi].Pip = s.pa.Pip
							workers[wi].pipIdx = saveRevertPipIdx
						}
					}
				} else {
					s.pa.InvalidatePipIndex()
					workersSynced = false
				}
			}

			if !useFastForbid && forbidList != "" && t == StmtP {
				if s.cmds.TraceProof(k, false, false, forbidList, "", true, false) != 0 {
					restoreOnRevert()
					k += kStep
					continue
				}
			}

			if !useFastAxiomTrace {
				if len(traceProofFlags) == 0 {
					traceProofFlags = make([]byte, s.db.NumStatements+1)
					s.cmds.TraceProofWorkFromProof(proveStmt, saveRevert.Proof, true, "", traceProofFlags, &dummyUnproved)
				}
				s.cmds.TraceProofWork(k, true, "", traceTrialFlags, &dummyUnproved)
				okAxioms := true
				for i := StmtId(1); i < proveStmt; i++ {
					if s.db.Statements[i].Type != StmtA {
						continue
					}
					if traceProofFlags[i] != 0 {
						continue
					}
					iLbl := s.stmtLabel(i)
					if s.db.MatchesLabelList(iLbl, allowList, '*', '?') &&
						!s.db.MatchesLabelList(iLbl, noNewList, '*', '?') {
						continue
					}
					if traceTrialFlags[i] != 0 {
						okAxioms = false
						break
					}
				}
				if !okAxioms {
					restoreOnRevert()
					k += kStep
					continue
				}
			}

			newComp := ""
			newCompLen := 0
			hasReqDv := len(s.db.ReqDisjASpan(k)) > 0
			if !mayGrow {
				ensureOrigComp()
				newComp = CompressProof(s.db, SquishProof(s.db, s.pa.Pip.Proof, s.io), proveStmt, false, s.io)
				newCompLen = len(newComp)
				if newCompLen > oldCompLen {
					if verbose {
						s.io.Print("Reverting \"%s\": Uncompressed steps:  old = %d, new = %d\n",
							kLbl, m, n)
						s.io.Print("    but compressed size:  old = %d bytes, new = %d bytes\n",
							oldCompLen, newCompLen)
					}
					restoreOnRevert()
					k += kStep
					continue
				}
			}

			if hasReqDv {
				dc := s.verifier.CheckDisjointVars(proveStmt, s.pa.Pip.Proof)
				dvOk := dc == DisjointOk
				if dc == DisjointNeedsFallback {
					if newComp == "" {
						newComp = CompressProof(s.db, SquishProof(s.db, s.pa.Pip.Proof, s.io), proveStmt, false, s.io)
					}
					dvOk = verifyTrialDisjoint(newComp)
				}
				if !dvOk {
					restoreOnRevert()
					k += kStep
					continue
				}
			}

			if s.db.GetMarkupFlag(k, MarkupUsageDiscouraged) {
				if !overrideFlag {
					s.io.Bug(1126)
				}
				s.io.Print(">>> ?Warning: Overriding discouraged usage of \"%s\".\n", kLbl)
			}

			proveLbl := s.stmtLabel(proveStmt)
			if !mayGrow {
				if newCompLen < oldCompLen {
					s.io.Print("Proof of \"%s\" decreased from %d to %d bytes using \"%s\".\n",
						proveLbl, oldCompLen, newCompLen, kLbl)
				} else {
					if newCompLen > oldCompLen {
						s.io.Bug(1123)
					}
					s.io.Print("Proof of \"%s\" stayed at %d bytes using \"%s\".\n",
						proveLbl, oldCompLen, kLbl)
					s.io.Print("    (Uncompressed steps decreased from %d to %d).\n", m, n)
				}
				oldCompLen = newCompLen
				curComp = newComp
			}
			if n < m && (mayGrow || verbose) {
				indentPrefix := "    "
				if mayGrow {
					indentPrefix = ""
				}
				s.io.Print("%sProof of \"%s\" decreased from %d to %d steps using \"%s\".\n",
					indentPrefix, proveLbl, m, n, kLbl)
			}
			if m < n {
				s.io.Print("Proof of \"%s\" increased from %d to %d steps using \"%s\".\n",
					proveLbl, m, n, kLbl)
			}
			if m == n {
				s.io.Print("Proof of \"%s\" remained at %d steps using \"%s\".\n",
					proveLbl, m, kLbl)
			}
			s.tex.AssignMathboxInfo()
			if s.tex.InDiffMathboxes(k, proveStmt) {
				s.io.PrintLongLine("\""+kLbl+"\" is in the mathbox for "+
					s.tex.GetMathboxUser(k)+".",
					"  ", " ")
			}
			prntStatus = 2
			s.pa.ProofChangedFlag = true
			saveRevert = s.pa.Pip.Clone()
			workersSynced = false
			if useCandIndex {
				s.pa.ensurePipIndex()
				if len(s.pa.PipIdxSnapshot().dummySteps) == 0 {
					if scanTargetKeys() {
						eligible = fillFromCandIndex(k, true, eligible)
						eligPos = 0
					}
				} else {
					useCandIndex = false
					eligible = eligible[:0]
					for sk := k + kStep; inRange(sk); sk += kStep {
						if _, _, _, ok := isEligible(sk); ok {
							eligible = append(eligible, sk)
						}
					}
					eligPos = 0
				}
			}
			k += kStep
		}

		if s.pa.ProofChangedFlag && pass == 2 {
			if verbose {
				s.io.Print("Forward vs. backward: %d vs. %d bytes; %d vs. %d steps\n",
					forwardCompLen, oldCompLen, forwardLen, len(s.pa.Pip.Proof))
			}
			if oldCompLen < forwardCompLen ||
				(oldCompLen == forwardCompLen && len(s.pa.Pip.Proof) < forwardLen) {
				s.io.Print("The backward scan results were used.\n")
			} else {
				s.pa.Pip = save1stPass.Clone()
				s.pa.InvalidatePipIndex()
				curComp = forwardComp
				s.io.Print("The forward scan results were used.\n")
			}
		}
	}

	if !mayGrow && origCompReady && curComp != "" {
		s.cachedCompStmt = proveStmt
		s.cachedCompSource = slices.Clone(s.pa.Pip.Proof)
		s.cachedCompStr = curComp
	} else {
		s.clearCachedComp()
	}

	if prntStatus == 1 && !mayGrow {
		s.io.Print("No shorter proof was found.\n")
	}
	if prntStatus == 1 && mayGrow {
		s.io.Print("The proof was not changed.\n")
	}
	if prntStatus == 0 {
		prefix := "(allowed) "
		if overrideFlag {
			prefix = ""
		}
		s.io.Print("?No earlier %s$p or $a label matches \"%s\".\n",
			prefix, s.cli.FullArg[1])
	}
	if !mathboxFlag && proveStmt >= s.tex.MathboxStmt {
		s.io.Print("(Other mathboxes were not checked.  Use / INCLUDE_MATHBOXES to include them.)\n")
	}
	if printTime {
		_, dt := s.io.GetRunTime()
		s.io.Print("MINIMIZE_WITH run time = %7.2f sec for \"%s\"\n", dt,
			s.stmtLabel(proveStmt))
	}
	if s.pa.ProofChangedFlag {
		s.cli.ProofChanged = true
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
	}
}

func (s *session) handleExpand() {
	s.pa.ProofChangedFlag = false
	cur := slices.Clone(s.pa.Pip.Proof)
	curSize := CompressedProofSize(s.db, cur, s.db.ProveStatement, s.io)
	for i := s.db.ProveStatement - 1; i >= 1; i-- {
		if s.db.Statements[i].Type != StmtP {
			continue
		}
		lbl := s.stmtLabel(i)
		if !s.db.MatchesLabelList(lbl, s.cli.FullArg[1], '*', '?') {
			continue
		}
		next := s.pa.ExpandProof(cur, i)
		if !slices.Equal(next, cur) {
			s.pa.ProofChangedFlag = true
			nextSize := CompressedProofSize(s.db, next, s.db.ProveStatement, s.io)
			var delta string
			if curSize == nextSize {
				delta = "stayed at " + strconv.Itoa(curSize)
			} else if curSize < nextSize {
				delta = "increased from " + strconv.Itoa(curSize) + " to " + strconv.Itoa(nextSize)
			} else {
				delta = " decreased from " + strconv.Itoa(curSize) + " to " + strconv.Itoa(nextSize)
			}
			s.io.PrintLongLine("Proof of \""+s.stmtLabel(s.db.ProveStatement)+"\" "+delta+
				" bytes after expanding \""+lbl+"\".",
				" ", " ")
			curSize = nextSize
			cur = next
		}
	}
	if s.pa.ProofChangedFlag {
		s.cli.ProofChanged = true
		s.pa.InitProofStruct(cur, s.db.ProveStatement)
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
	} else {
		s.io.Print("No expansion occurred.  The proof was not changed.\n")
	}
}

func (s *session) handleDeleteStep() {
	m := len(s.pa.Pip.Proof)
	step := m
	if s.cli.CmdMatches("DELETE STEP") {
		step = int(Val(s.cli.FullArg[2]))
	}
	if step > m || step < 1 {
		s.io.Print("?The step must be in the range from 1 to %d.\n", m)
		return
	}
	if s.pa.Pip.Proof[step-1] == ProofUnknown {
		s.io.Print("?Step %d is unknown and cannot be deleted.\n", step)
		return
	}
	s.pa.DeleteSubProof(step - 1)
	n := len(s.pa.Pip.Proof)
	if m == n {
		s.io.Print("Step %d was deleted.\n", step)
	} else if n > 1 {
		s.io.PrintLongLine("A "+strconv.Itoa(m-n+1)+"-step subproof at step "+
			strconv.Itoa(step)+" was deleted.  Steps "+strconv.Itoa(step)+
			":"+strconv.Itoa(m)+" are now "+
			strconv.Itoa(step-m+n)+":"+strconv.Itoa(n)+".",
			"", " ")
	} else {
		s.io.Print("The entire proof was deleted.\n")
	}
	s.showNewProofUnknown()
	s.cli.ProofChanged = true
	s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
}

func (s *session) handleDeleteFloatingHyps() {
	ess := s.db.GetEssential(s.pa.Pip.Proof, s.io)
	m := len(s.pa.Pip.Proof)
	earliest := 0
	s.pa.ProofChangedFlag = false
	for step := m; step > 0; step-- {
		idx := step - 1
		if ess[idx] == 1 || s.pa.Pip.Proof[idx] == ProofUnknown {
			continue
		}
		q := s.pa.SubproofLen(s.pa.Pip.Proof, step-1)
		s.pa.DeleteSubProof(step - 1)
		earliest = step - q + 1
		s.pa.ProofChangedFlag = true
		step = step - q + 1
	}
	if s.pa.ProofChangedFlag {
		s.io.Print("All floating-hypothesis steps were deleted.\n")
		if earliest != 0 {
			s.io.Print("Steps %d and above have been renumbered.\n", earliest)
		}
		s.showNewProofUnknown()
		s.cli.ProofChanged = true
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
	} else {
		s.io.Print("?There are no floating-hypothesis steps to delete.\n")
	}
}

func (s *session) handleInitialize() {
	if s.cli.CmdMatches("INITIALIZE ALL") {
		s.pa.PipDummyVars = 0
		for j := 0; j < len(s.pa.Pip.Proof); j++ {
			s.pa.InitStep(j)
		}
		s.pa.AssignKnownSubProofs()
		s.io.Print("All steps have been initialized.\n")
		s.cli.ProofChanged = true
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
		return
	}
	if s.cli.CmdMatches("INITIALIZE USER") {
		for i := range s.pa.Pip.User {
			s.pa.Pip.User[i] = nil
		}
		s.io.Print("All LET STEP user assignments have been initialized (i.e. deleted).\n")
		s.cli.ProofChanged = true
		s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
		return
	}
	step := int(Val(s.cli.FullArg[2]))
	m := len(s.pa.Pip.Proof)
	if step > m || step < 1 {
		s.io.Print("?The step must be in the range from 1 to %d.\n", m)
		return
	}
	s.pa.InitStep(step - 1)
	s.pa.Pip.User[step-1] = nil
	s.io.Print("Step %d and its hypotheses have been initialized.\n", step)
	s.cli.ProofChanged = true
	s.pa.ProcessUndoStack(UndoPush, s.cli.FullArgString, 0)
}

func (s *session) handleSetCommand() bool {
	if s.cli.CmdMatches("SET ECHO") {
		if s.cli.CmdMatches("SET ECHO ON") {
			s.cli.CommandEcho = true
			s.io.Print("!SET ECHO ON\n")
			s.io.Print("Command line echoing is now turned on.\n")
		} else {
			s.cli.CommandEcho = false
			s.io.Print("Command line echoing is now turned off.\n")
		}
		return true
	}
	if s.cli.CmdMatches("SET MEMORY_STATUS") {
		if s.cli.CmdMatches("SET MEMORY_STATUS ON") {
			s.io.Print("Memory status display has been turned on.\n")
			s.io.Print("This command is intended for debugging purposes only.\n")
			s.cli.MemoryStatus = true
		} else {
			s.cli.MemoryStatus = false
			s.io.Print("Memory status display has been turned off.\n")
		}
		return true
	}
	if s.cli.CmdMatches("SET JEREMY_HENTY_FILTER") {
		if s.cli.CmdMatches("SET JEREMY_HENTY_FILTER ON") {
			s.io.Print("The unification equivalence filter has been turned on.\n")
			s.io.Print("This command is intended for debugging purposes only.\n")
			s.cli.HentyFilter = true
		} else {
			s.io.Print("This command is intended for debugging purposes only.\n")
			s.io.Print("The unification equivalence filter has been turned off.\n")
			s.cli.HentyFilter = false
		}
		s.unifier.HentyFilter = s.cli.HentyFilter
		return true
	}
	if s.cli.CmdMatches("SET EMPTY_SUBSTITUTION") {
		if s.cli.CmdMatches("SET EMPTY_SUBSTITUTION ON") {
			s.cli.MinSubstLen = 0
			s.unifier.MinSubstLen = 0
			s.io.Print("Substitutions with empty symbol sequences is now allowed.\n")
		} else {
			s.cli.MinSubstLen = 1
			s.unifier.MinSubstLen = 1
			s.io.PrintLongLine("The ability to substitute empty expressions"+
				" for variables  has been turned off.  Note that this may"+
				" make the Proof Assistant too restrictive in some cases.",
				"", " ")
		}
		return true
	}
	if s.cli.CmdMatches("SET SEARCH_LIMIT") {
		lim := int(Val(s.cli.FullArg[2]))
		s.io.Print("IMPROVE search limit has been changed from %d to %d\n",
			s.cli.UserMaxProveFloat, lim)
		s.cli.UserMaxProveFloat = lim
		s.pa.UserMaxProveFloat = lim
		return true
	}
	if s.cli.CmdMatches("SET WIDTH") {
		w := int(Val(s.cli.FullArg[2]))
		if w < 3 {
			w = 3
		}
		old := s.io.ScreenWidth
		s.io.ScreenWidth = w
		s.io.Print("Screen width has been changed from %d to %d.\n", old, w)
		return true
	}
	if s.cli.CmdMatches("SET HEIGHT") {
		h := int(Val(s.cli.FullArg[2]))
		if h < 2 {
			h = 2
		}
		old := s.io.ScreenHeight
		s.io.ScreenHeight = h - 1
		s.io.Print("Screen height has been changed from %d to %d.\n", old+1, h)
		return true
	}
	if s.cli.CmdMatches("SET DISCOURAGEMENT") {
		switch s.cli.FullArg[2] {
		case "ON":
			s.db.GlobalDiscouragement = true
			s.io.Print("\"(...is discouraged.)\" markup tags are now honored.\n")
		case "OFF":
			s.io.Print("\"(...is discouraged.)\" markup tags are no longer honored.\n")
			s.io.Print(">>> ?Warning: This setting is intended for advanced users only.  Please turn\n")
			s.io.Print(">>> it back ON if you are not intimately familiar with this database.\n")
			s.db.GlobalDiscouragement = false
		default:
			s.io.Bug(1129)
		}
		return true
	}
	if s.cli.CmdMatches("SET CONTRIBUTOR") {
		s.io.Print("\"Contributed by...\" name was changed from \"%s\" to \"%s\"\n",
			s.db.ContributorName, s.cli.FullArg[2])
		s.db.ContributorName = s.cli.FullArg[2]
		return true
	}
	if s.cli.CmdMatches("SET ROOT_DIRECTORY") {
		prev := s.cli.RootDirectory
		next := Edit(s.cli.FullArg[2], EditDiscardAllBlanks)
		if next != "" {
			if strings.ContainsRune(next, '\\') ||
				strings.ContainsRune(s.io.InputFn, '\\') ||
				strings.ContainsRune(s.io.OutputFn, '\\') {
				if next[len(next)-1] != '\\' {
					next += "\\"
				}
			} else if next[len(next)-1] != '/' {
				next += "/"
			}
		}
		s.cli.RootDirectory = next
		if prev != s.cli.RootDirectory {
			s.io.Print("Root directory was changed from \"%s\" to \"%s\"\n",
				prev, s.cli.RootDirectory)
		}
		return true
	}
	if s.cli.CmdMatches("SET UNDO") {
		sz := int(Val(s.cli.FullArg[2]))
		if sz < 0 {
			sz = 0
		}
		cur := s.pa.ProcessUndoStack(UndoGetSize, "", 0)
		if cur != sz {
			s.io.Print("The maximum number of UNDOs was changed from %d to %d\n", cur, sz)
			s.pa.ProcessUndoStack(UndoNewSize, "", sz)
			s.cli.UndoStackSize = sz
			if s.cli.PfasMode {
				s.pa.ProcessUndoStack(UndoPush, "", 0)
			}
		} else {
			s.io.Print("The maximum number of UNDOs was not changed.\n")
		}
		return true
	}
	if s.cli.CmdMatches("SET UNIFICATION_TIMEOUT") {
		lim := int(Val(s.cli.FullArg[2]))
		s.io.Print("Unification timeout has been changed from %d to %d\n",
			s.cli.UserMaxUnifTrials, lim)
		s.cli.UserMaxUnifTrials = lim
		s.unifier.UserMaxUnifTrials = lim
		return true
	}
	return false
}
