#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <mutex>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

#include "cli.hpp"
#include "commands.hpp"
#include "compress.hpp"
#include "database.hpp"
#include "help.hpp"
#include "io.hpp"
#include "parser.hpp"
#include "proof_asst.hpp"
#include "str_util.hpp"
#include "tex_html.hpp"
#include "tools_mode.hpp"
#include "unifier.hpp"
#include "verifier.hpp"

namespace mm {

namespace {

constexpr std::string_view kMVersion = "0.200.pre 17-Aug-2026";
constexpr long kDefaultColumn = 16;
constexpr long kTheoremsPerPage = 100;
constexpr long kRecentCount = 100;
constexpr long kStartYear = 93;

bool needsQuoting(std::string_view s) {
  return s.empty() || s.find_first_of(" \t\"'") != std::string_view::npos;
}

std::string quoteArg(std::string_view s) {
  if (!needsQuoting(s)) return std::string(s);
  if (s.find('"') != std::string_view::npos) {
    return "'" + std::string(s) + "'";
  }
  return "\"" + std::string(s) + "\"";
}

class Session {
 public:
  Session()
      : cli_(db_, io_),
        parser_(db_, io_),
        verifier_(db_, parser_, io_),
        unifier_(db_, io_),
        pa_(db_, parser_, verifier_, unifier_, io_),
        tex_(db_, parser_, io_),
        cmds_(db_, parser_, verifier_, cli_, io_) {
    db_.contributorName = kDefaultContributor;
    db_.proofDiscouragedMarkup = kProofDiscouragedMarkup;
    db_.usageDiscouragedMarkup = kUsageDiscouragedMarkup;

    cli_.highestRevisionFn = &mm::highestRevision;

    pa_.inDiffMathboxesFn = [this](StmtId cand, StmtId target) -> bool {
      return tex_.inDiffMathboxes(cand, target);
    };
    pa_.getMathboxUserFn = [this](StmtId stmt) -> std::string {
      return tex_.getMathboxUser(stmt);
    };

    wireCommandHooks();
  }

  void run(int argc, char* argv[]) {
    std::string pad;
    if (kMVersion.size() < 27) pad.assign(27 - kMVersion.size(), ' ');
    io_.print("Metamath - Version %.*s%s", static_cast<int>(kMVersion.size()),
              kMVersion.data(), pad.c_str());
    io_.print("Type HELP for help, EXIT to exit.\n");

    long argsProcessed = 0;
    bool commandProcessedFlag = false;
    bool defaultScrollMode = true;
    bool texHeaderFlag = false;
    bool proofSavedFlag = false;

    while (true) {
      io_.errorCount = 0;
      cmds_.midiFlag = false;
      syncSettingsToSubsystems();

      if (!cli_.toolsMode) {
        io_.commandPrompt = cli_.pfasMode ? "MM-PA> " : "MM> ";
      } else {
        io_.commandPrompt = io_.listMode ? "Tools> " : "TOOLS> ";
      }

      cli_.commandLine.clear();
      if (!commandProcessedFlag && argc > 1 && argsProcessed < argc - 1 &&
          io_.submitStack.empty()) {
        ++argsProcessed;
        io_.scrollMode = false;
        cli_.commandLine = argv[argsProcessed];
        if (argc == 2 && cli_.commandLine.find(' ') == std::string::npos) {
          if (cli_.commandLine.find('"') != std::string::npos ||
              cli_.commandLine.find('\'') != std::string::npos) {
            cli_.commandLine = "READ " + cli_.commandLine;
          } else {
            cli_.commandLine = "READ \"" + cli_.commandLine + "\"";
          }
        }
        io_.print("%s%s\n", io_.commandPrompt.c_str(), cli_.commandLine.c_str());
      } else {
        cli_.commandLine = io_.cmdInput1(io_.commandPrompt);
      }

      if (argsProcessed == argc && !commandProcessedFlag) {
        commandProcessedFlag = true;
        io_.scrollMode = defaultScrollMode;
      }
      if (argsProcessed == argc - 1) {
        ++argsProcessed;
      }

      // Operating system escape command starting with ' or "
      if (!cli_.commandLine.empty() &&
          (cli_.commandLine.front() == '\'' || cli_.commandLine.front() == '"')) {
        if (!std::system(nullptr)) {
          io_.print("?This computer does not accept an operating system command.\n");
          continue;
        }
        std::string cmd = cli_.commandLine.substr(1);
        if (!cmd.empty() && cli_.commandLine.front() == cli_.commandLine.back()) {
          cmd.pop_back();
        }
        const int rc = std::system(cmd.c_str());
        (void)rc;
        continue;
      }

      cli_.parseCommandLine(cli_.commandLine);
      if (cli_.rawArgs.empty()) continue;
      if (!cli_.processCommandLine()) continue;

      if (cli_.commandEcho || (cli_.toolsMode && io_.listFilePtr != nullptr)) {
        std::string echoed;
        for (std::size_t i = 0; i < cli_.fullArg.size(); ++i) {
          if (i > 0) echoed.push_back(' ');
          echoed += quoteArg(cli_.fullArg[i]);
        }
        if (cli_.toolsMode && io_.listFilePtr != nullptr) {
          std::fprintf(io_.listFilePtr, "%s\n", echoed.c_str());
        }
        if (cli_.commandEcho) {
          io_.printLongLine("!" + echoed, "~", " ");
        }
      }

      if (cli_.cmdMatches("BEEP") || cli_.cmdMatches("B")) {
        io_.print("%c", 7);
        continue;
      }

      if (cli_.cmdMatches("HELP")) {
        std::string topic;
        for (std::size_t i = 0; i < cli_.fullArg.size(); ++i) {
          if (i > 0) topic.push_back(' ');
          topic += cli_.fullArg[i];
        }
        printHelp(io_, cli_, topic);
        continue;
      }

      if (cli_.cmdMatches("SET SCROLL")) {
        if (cli_.cmdMatches("SET SCROLL CONTINUOUS")) {
          defaultScrollMode = false;
          io_.scrollMode = false;
          io_.print("Continuous scrolling is now in effect.\n");
        } else {
          defaultScrollMode = true;
          io_.scrollMode = true;
          io_.print("Prompted scrolling is now in effect.\n");
        }
        continue;
      }

      if (cli_.cmdMatches("EXIT") || cli_.cmdMatches("QUIT") ||
          cli_.cmdMatches("_EXIT_PA")) {
        if (cli_.cmdMatches("_EXIT_PA")) {
          if (!cli_.pfasMode || (cli_.toolsMode && !io_.listMode)) io_.bug(1127);
        }
        if (cli_.toolsMode && !io_.listMode) {
          io_.print(cli_.pfasMode
                        ? "Exiting the Text Tools.  Type EXIT again to exit the Proof Assistant.\n"
                        : "Exiting the Text Tools.  Type EXIT again to exit Metamath.\n");
          cli_.toolsMode = false;
          continue;
        }
        if (cli_.pfasMode) {
          if (cli_.proofChanged &&
              (pa_.processUndoStack(UndoAction::GetStatus) != 0 || proofSavedFlag)) {
            io_.print("Warning:  You have not saved changes to the proof of \"%s\".\n",
                      stmtLabel(db_.proveStatement).c_str());
            if (cli_.switchPos("FORCE") == 0) {
              const std::string ans = io_.cmdInput1("Do you want to EXIT anyway (Y, N) <N>? ");
              if (ans.empty() || (ans[0] != 'y' && ans[0] != 'Y')) {
                io_.print("Use SAVE NEW_PROOF to save the proof.\n");
                continue;
              }
            } else {
              io_.print("Do you want to EXIT anyway (Y, N) <N>? Y\n");
            }
          }
          cli_.proofChanged = false;
          pa_.processUndoStack(UndoAction::Init);
          clearCachedComp();
          proofSavedFlag = false;
          pa_.pip.clear();
          cli_.pfasMode = false;
          io_.print("Exiting the Proof Assistant.  Type EXIT again to exit Metamath.\n");
          continue;
        }
        if (db_.sourceChanged) {
          io_.print("Warning:  You have not saved changes to the source.\n");
          if (cli_.switchPos("FORCE") == 0) {
            const std::string ans = io_.cmdInput1("Do you want to EXIT anyway (Y, N) <N>? ");
            if (ans.empty() || (ans[0] != 'y' && ans[0] != 'Y')) {
              io_.print("Use WRITE SOURCE to save the changes.\n");
              continue;
            }
          } else {
            io_.print("Do you want to EXIT anyway (Y, N) <N>? Y\n");
          }
          db_.sourceChanged = false;
        }
        if (tex_.texFileOpen) {
          io_.print("The %s file \"%s\" was closed.\n",
                    tex_.htmlFlag ? "HTML" : "LaTeX", tex_.texFileName.c_str());
          tex_.printTexTrailer(texHeaderFlag);
          if (tex_.texFilePtr) std::fclose(tex_.texFilePtr);
          tex_.texFilePtr = nullptr;
          tex_.texFileOpen = false;
          cli_.texFileOpen = false;
        }
        if (io_.logFileOpen) {
          io_.print("The log file \"%s\" was closed %s %s.\n",
                    cli_.logFileName.c_str(), currentDate().c_str(),
                    currentTime().c_str());
          if (io_.logFilePtr) std::fclose(io_.logFilePtr);
          io_.logFilePtr = nullptr;
          io_.logFileOpen = false;
        }
        cmds_.eraseSource();
        return;
      }

      if (cli_.cmdMatches("SUBMIT")) {
        handleSubmit();
        continue;
      }

      if (cli_.toolsMode) {
        executeToolsCommand(io_, cli_);
        continue;
      }

      if (cli_.cmdMatches("TOOLS")) {
        io_.print("Entering the Text Tools utilities.  Type HELP for help, EXIT to exit.\n");
        cli_.toolsMode = true;
        continue;
      }

      if (cli_.cmdMatches("READ")) {
        handleRead();
        continue;
      }

      if (cli_.cmdMatches("WRITE SOURCE")) {
        io_.outputFn = cli_.fullArg[2];
        char r = 0;
        if (cli_.switchPos("REWRAP") > 0) r = 2;
        else if (cli_.switchPos("FORMAT") > 0) r = 1;
        std::string extractList;
        const long extPos = cli_.switchPos("EXTRACT");
        if (extPos > 0) {
          extractList = cli_.fullArg[static_cast<std::size_t>(extPos + 1)];
          if (r > 0 || cli_.switchPos("SPLIT") > 0 || cli_.switchPos("KEEP_INCLUDES") > 0) {
            io_.print("?You may not use / SPLIT, / REWRAP, or / KEEP_INCLUDES with / EXTRACT.\n");
            continue;
          }
        }
        cmds_.writeSource(r, cli_.switchPos("SPLIT") > 0,
                          cli_.switchPos("NO_VERSIONING") > 0,
                          cli_.switchPos("KEEP_INCLUDES") > 0, extractList);
        db_.sourceChanged = false;
        continue;
      }

      if (cli_.cmdMatches("WRITE THEOREM_LIST")) {
        const long tpPos = cli_.switchPos("THEOREMS_PER_PAGE");
        const long theoremsPerPage =
            tpPos != 0 ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(tpPos + 1)]))
                       : kTheoremsPerPage;
        const bool showLemmas = cli_.switchPos("SHOW_LEMMAS") != 0;
        const bool noVersioning = cli_.switchPos("NO_VERSIONING") != 0;
        tex_.htmlFlag = true;
        if (cli_.switchPos("HTML") != 0) {
          if (cli_.switchPos("ALT_HTML") != 0) {
            io_.print("?Please specify only one of / HTML and / ALT_HTML.\n");
            continue;
          }
          tex_.altHtmlFlag = false;
        } else if (cli_.switchPos("ALT_HTML") != 0) {
          tex_.altHtmlFlag = true;
        }
        if (tex_.readTexDefs(false, true) == 2) continue;
        tex_.writeTheoremList(theoremsPerPage, showLemmas, noVersioning);
        continue;
      }

      if (cli_.cmdMatches("WRITE BIBLIOGRAPHY")) {
        tex_.writeBibliography(cli_.fullArg[2], "*", false, true);
        continue;
      }

      if (cli_.cmdMatches("WRITE RECENT_ADDITIONS")) {
        handleWriteRecentAdditions();
        continue;
      }

      if (cli_.cmdMatches("SHOW LABELS")) {
        cmds_.showLabels(cli_.fullArg[2], cli_.switchPos("ALL") != 0,
                         cli_.switchPos("LINEAR") != 0);
        continue;
      }

      if (cli_.cmdMatches("SHOW DISCOURAGED")) {
        cmds_.showDiscouraged();
        continue;
      }

      if (cli_.cmdMatches("SHOW SOURCE")) {
        cmds_.showSource(cli_.fullArg[2]);
        continue;
      }

      if (cli_.cmdMatches("SHOW STATEMENT") &&
          (cli_.switchPos("HTML") || cli_.switchPos("BRIEF_HTML") ||
           cli_.switchPos("ALT_HTML") || cli_.switchPos("BRIEF_ALT_HTML"))) {
        handleShowStatementHtml();
        continue;
      }

      if (cli_.cmdMatches("SHOW STATEMENT") && cli_.switchPos("MNEMONICS")) {
        handleShowStatementMnemonics();
        continue;
      }

      if (cli_.cmdMatches("SHOW STATEMENT") && !cli_.switchPos("HTML")) {
        handleShowStatementTextOrTex();
        continue;
      }

      if (cli_.cmdMatches("SHOW SETTINGS")) {
        handleShowSettings(defaultScrollMode);
        continue;
      }

      if (cli_.cmdMatches("SHOW MEMORY")) {
        io_.print("At least 32000000 bytes of memory are free.\n");
        continue;
      }

      if (cli_.cmdMatches("SHOW ELAPSED_TIME")) {
        cmds_.showElapsedTime();
        continue;
      }

      if (cli_.cmdMatches("SHOW TRACE_BACK")) {
        handleShowTraceBack();
        continue;
      }

      if (cli_.cmdMatches("SHOW USAGE")) {
        handleShowUsage();
        continue;
      }

      if (cli_.cmdMatches("SHOW PROOF") || cli_.cmdMatches("SHOW NEW_PROOF") ||
          cli_.cmdMatches("SAVE PROOF") || cli_.cmdMatches("SAVE NEW_PROOF") ||
          cli_.cmdMatches("MIDI")) {
        handleShowOrSaveProof(proofSavedFlag);
        continue;
      }

      if (cli_.cmdMatches("PROVE")) {
        handleProve(proofSavedFlag);
        continue;
      }

      if (cli_.cmdMatches("MINIMIZE_ALL")) {
        handleMinimizeAll();
        continue;
      }

      if (cli_.cmdMatches("UNDO")) {
        pa_.processUndoStack(UndoAction::Undo);
        cli_.proofChanged = true;
        showNewProofUnknown();
        continue;
      }

      if (cli_.cmdMatches("REDO")) {
        pa_.processUndoStack(UndoAction::Redo);
        cli_.proofChanged = true;
        showNewProofUnknown();
        continue;
      }

      if (cli_.cmdMatches("UNIFY")) {
        handleUnify();
        continue;
      }

      if (cli_.cmdMatches("MATCH")) {
        handleMatch();
        continue;
      }

      if (cli_.cmdMatches("LET")) {
        handleLet();
        continue;
      }

      if (cli_.cmdMatches("ASSIGN")) {
        handleAssign();
        continue;
      }

      if (cli_.cmdMatches("REPLACE")) {
        handleReplace();
        continue;
      }

      if (cli_.cmdMatches("IMPROVE")) {
        handleImprove();
        continue;
      }

      if (cli_.cmdMatches("MINIMIZE_WITH")) {
        handleMinimizeWith();
        continue;
      }

      if (cli_.cmdMatches("EXPAND")) {
        handleExpand();
        continue;
      }

      if (cli_.cmdMatches("DELETE STEP") || cli_.cmdMatches("DELETE ALL")) {
        handleDeleteStep();
        continue;
      }

      if (cli_.cmdMatches("DELETE FLOATING_HYPOTHESES")) {
        handleDeleteFloatingHyps();
        continue;
      }

      if (cli_.cmdMatches("INITIALIZE")) {
        handleInitialize();
        continue;
      }

      if (cli_.cmdMatches("SEARCH")) {
        cmds_.searchStatements(cli_.fullArg[1], cli_.fullArg[2],
                               cli_.switchPos("ALL") != 0,
                               cli_.switchPos("JOIN") != 0,
                               cli_.switchPos("COMMENTS") != 0);
        continue;
      }

      if (handleSetCommand()) continue;

      if (cli_.cmdMatches("OPEN LOG")) {
        cli_.logFileName = cli_.fullArg[2];
        io_.logFilePtr = io_.fSafeOpen(cli_.logFileName, "w", false);
        if (!io_.logFilePtr) continue;
        io_.logFileOpen = true;
        io_.print("The log file \"%s\" was opened %s %s.\n",
                  cli_.logFileName.c_str(), currentDate().c_str(),
                  currentTime().c_str());
        continue;
      }

      if (cli_.cmdMatches("CLOSE LOG")) {
        if (!io_.logFileOpen) {
          io_.print("?Sorry, there is no log file currently open.\n");
        } else {
          io_.print("The log file \"%s\" was closed %s %s.\n",
                    cli_.logFileName.c_str(), currentDate().c_str(),
                    currentTime().c_str());
          if (io_.logFilePtr) std::fclose(io_.logFilePtr);
          io_.logFilePtr = nullptr;
          io_.logFileOpen = false;
        }
        cli_.logFileName.clear();
        continue;
      }

      if (cli_.cmdMatches("OPEN TEX")) {
        if (tex_.texDefsRead && tex_.htmlFlag) {
          io_.print("?You cannot use both LaTeX and HTML in the same session.\n");
          io_.print("?You must EXIT and restart Metamath to switch to the other.\n");
          continue;
        }
        tex_.texFileName = cli_.fullArg[2];
        cli_.texFileName = tex_.texFileName;
        texHeaderFlag = (cli_.switchPos("NO_HEADER") == 0);
        tex_.oldTexFlag = (cli_.switchPos("OLD_TEX") != 0);
        tex_.texFilePtr = io_.fSafeOpen(tex_.texFileName, "w", false);
        if (!tex_.texFilePtr) continue;
        tex_.texFileOpen = true;
        cli_.texFileOpen = true;
        io_.print("Created %s output file \"%s\".\n",
                  tex_.htmlFlag ? "HTML" : "LaTeX", tex_.texFileName.c_str());
        tex_.showStatement = cli_.showStatement;
        tex_.printTexHeader(texHeaderFlag);
        tex_.oldTexFlag = false;
        continue;
      }

      if (cli_.cmdMatches("CLOSE TEX")) {
        if (!tex_.texFileOpen) {
          io_.print("?Sorry, there is no LaTeX file currently open.\n");
        } else {
          io_.print("The LaTeX output file \"%s\" has been closed.\n",
                    tex_.texFileName.c_str());
          tex_.printTexTrailer(texHeaderFlag);
          if (tex_.texFilePtr) std::fclose(tex_.texFilePtr);
          tex_.texFilePtr = nullptr;
          tex_.texFileOpen = false;
          cli_.texFileOpen = false;
        }
        tex_.texFileName.clear();
        cli_.texFileName.clear();
        continue;
      }

      if (cli_.cmdMatches("MORE")) {
        cmds_.moreFile(cli_.fullArg[1]);
        continue;
      }

      if (cli_.cmdMatches("FILE SEARCH")) {
        const long fPos = cli_.switchPos("FROM_LINE");
        const long tPos = cli_.switchPos("TO_LINE");
        const long wPos = cli_.switchPos("WINDOW");
        const long fromLine = fPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(fPos + 1)])) : 0;
        const long toLine = tPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(tPos + 1)])) : 0;
        const long win = wPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(wPos + 1)])) : 0;
        cmds_.fileSearch(cli_.fullArg[2], cli_.fullArg[3], fromLine, toLine, win);
        continue;
      }

      if (cli_.cmdMatches("SET DEBUG FLAG")) {
        io_.print("Notice:  The DEBUG mode is intended for development use only.\n");
        io_.print("The printout will not be meaningful to the user.\n");
        continue;
      }

      if (cli_.cmdMatches("SET DEBUG OFF")) {
        io_.print("The DEBUG mode has been turned off.\n");
        continue;
      }

      if (cli_.cmdMatches("ERASE")) {
        if (db_.sourceChanged) {
          io_.print("Warning:  You have not saved changes to the source.\n");
          const std::string ans = io_.cmdInput1("Do you want to ERASE anyway (Y, N) <N>? ");
          if (ans.empty() || (ans[0] != 'y' && ans[0] != 'Y')) {
            io_.print("Use WRITE SOURCE to save the changes.\n");
            continue;
          }
          db_.sourceChanged = false;
        }
        cmds_.eraseSource();
        clearCachedComp();
        db_.sourceHasBeenRead = false;
        cli_.showStatement = 0;
        db_.proveStatement = 0;
        cli_.pfasMode = false;
        cli_.proofChanged = false;
        proofSavedFlag = false;
        io_.print("Metamath has been reset to the starting state.\n");
        continue;
      }

      if (cli_.cmdMatches("VERIFY PROOF")) {
        cmds_.verifyProofs(cli_.fullArg[2], cli_.switchPos("SYNTAX_ONLY") == 0);
        continue;
      }

      if (cli_.cmdMatches("VERIFY MARKUP")) {
        cmds_.verifyMarkup(cli_.fullArg[2],
                           cli_.switchPos("DATE_SKIP") == 0,
                           cli_.switchPos("TOP_DATE_CHECK") != 0,
                           cli_.switchPos("FILE_CHECK") != 0,
                           cli_.switchPos("UNDERSCORE_SKIP") == 0,
                           cli_.switchPos("MATHBOX_SKIP") == 0,
                           cli_.switchPos("VERBOSE") != 0);
        continue;
      }

      if (cli_.cmdMatches("MARKUP")) {
        tex_.htmlFlag = true;
        tex_.altHtmlFlag = (cli_.switchPos("ALT_HTML") != 0);
        if ((cli_.switchPos("HTML") != 0) == (cli_.switchPos("ALT_HTML") != 0)) {
          io_.print("?Please specify exactly one of / HTML and / ALT_HTML.\n");
          continue;
        }
        long bits = 0;
        if (cli_.switchPos("SYMBOLS") != 0) bits += kProcessSymbols;
        if (cli_.switchPos("LABELS") != 0) bits += kProcessLabels;
        if (cli_.switchPos("NUMBER_AFTER_LABEL") != 0) bits += kAddColoredLabelNumber;
        if (cli_.switchPos("BIB_REFS") != 0) bits += kProcessBibrefs;
        if (cli_.switchPos("UNDERSCORES") != 0) bits += kProcessUnderscores;
        cmds_.processMarkup(cli_.fullArg[1], cli_.fullArg[2],
                            cli_.switchPos("CSS") != 0, bits);
        continue;
      }

      io_.print("?This command has not been implemented.\n");
    }
  }

 private:
  const std::string& stmtLabel(StmtId id) const {
    return db_.stmtMeta[static_cast<std::size_t>(id)].labelName;
  }

  void syncSettingsToSubsystems() {
    unifier_.minSubstLen = cli_.minSubstLen;
    unifier_.userMaxUnifTrials = cli_.userMaxUnifTrials;
    unifier_.hentyFilter = cli_.hentyFilter;
    pa_.userMaxProveFloat = cli_.userMaxProveFloat;
    pa_.maxUndoStackSize = cli_.undoStackSize;
  }

  void wireCommandHooks() {
    auto& h = cmds_.hooks;
    h.getHtmlFlag = [this] { return tex_.htmlFlag; };
    h.setHtmlFlag = [this](bool v) { tex_.htmlFlag = v; };
    h.getAltHtmlFlag = [this] { return tex_.altHtmlFlag; };
    h.setAltHtmlFlag = [this](bool v) { tex_.altHtmlFlag = v; };
    h.getOldTexFlag = [this] { return tex_.oldTexFlag; };
    h.setOldTexFlag = [this](bool v) { tex_.oldTexFlag = v; };
    h.getTexDefsRead = [this] { return tex_.texDefsRead; };
    h.getTexFilePtr = [this] { return tex_.texFilePtr; };
    h.setTexFilePtr = [this](std::FILE* fp) { tex_.texFilePtr = fp; };
    h.getHtmlHome = [this]() -> std::string_view { return tex_.htmlHome; };
    h.getHtmlVarColor = [this]() -> std::string_view { return tex_.htmlVarColor; };
    h.getHtmlFont = [this]() -> std::string_view { return tex_.htmlFont; };
    h.getHtmlCss = [this]() -> std::string_view { return tex_.htmlCSS; };
    h.getExtHtmlStmt = [this] { return tex_.extHtmlStmt; };
    h.getExtHtmlTitle = [this]() -> std::string_view { return tex_.extHtmlTitle; };

    h.eraseTexDefs = [this] { tex_.eraseTexDefs(); };
    h.readTexDefs = [this](bool errorsOnly, bool gifCheck) {
      return static_cast<char>(tex_.readTexDefs(errorsOnly, gifCheck));
    };
    h.pinkHtml = [this](StmtId stmt) { return tex_.pinkHTML(stmt); };
    h.tokenToTex = [this](std::string_view tok, StmtId stmt) {
      return tex_.tokenToTex(tok, stmt);
    };
    h.printTexComment = [this](std::string_view cmt, bool center, long bits, bool fc) {
      tex_.showStatement = cli_.showStatement;
      return static_cast<char>(tex_.printTexComment(cmt, center, bits, fc) ? 1 : 0);
    };
    h.fastCheckTexComment = [this](std::string_view cmt) {
      return tex_.fastCheckTexComment(cmt);
    };
    h.printTexLongMath = [this](std::span<const TokenId> math, std::string_view sp,
                                std::string_view cp, StmtId hyp, long ind) {
      tex_.showStatement = cli_.showStatement;
      tex_.printTexLongMath(math, sp, cp, hyp, ind);
    };
    h.getTexOrHtmlHypAndAssertion = [this](StmtId stmt) {
      return tex_.getTexOrHtmlHypAndAssertion(stmt);
    };
    h.getTexLongMath = [this](std::span<const TokenId> math, StmtId stmt) {
      return tex_.getTexLongMath(math, stmt);
    };
    h.getSectionHeadings = [this](StmtId stmt, std::string& hh, std::string& bh,
                                  std::string& sh, std::string& th, std::string& hhc,
                                  std::string& bhc, std::string& shc, std::string& thc,
                                  bool fine, bool full) {
      return static_cast<char>(
          tex_.getSectionHeadings(stmt, hh, bh, sh, th, hhc, bhc, shc, thc, fine, full) ? 1 : 0);
    };
    h.writeBibliography = [this](const std::string& bf, std::string_view lm,
                                 bool eo, bool fc) {
      return static_cast<char>(tex_.writeBibliography(bf, lm, eo, fc));
    };

    h.assignMathboxInfo = [this] { tex_.assignMathboxInfo(); };
    h.resetMathboxInfo = [this] { tex_.resetMathboxInfo(); };
    h.getMathboxUser = [this](StmtId stmt) { return tex_.getMathboxUser(stmt); };
    h.getMathboxNum = [this](StmtId stmt) { return tex_.getMathboxNum(stmt); };
    h.getMathboxStmt = [this] { return tex_.mathboxStmt; };
    h.getMathboxCount = [this] { return static_cast<long>(tex_.mathboxUser.size()); };
    h.getMathboxStart = [this](long idx) {
      return tex_.mathboxStart[static_cast<std::size_t>(idx)];
    };
    h.getMathboxEnd = [this](long idx) {
      return tex_.mathboxEnd[static_cast<std::size_t>(idx)];
    };

    h.proveFloating = [this](std::span<const TokenId> m, StmtId st, long d, long step,
                             bool nd, int ov, bool mb) {
      return pa_.proveFloating(m, st, d, step, nd, ov, mb);
    };
    h.getPipView = [this]() -> PipView {
      return {pa_.pip.proof, pa_.pip.source, pa_.pip.target, pa_.pip.user};
    };
    h.onEraseSource = [this] {
      unifier_.resetDatabaseCache();
      pa_.resetAll();
      tex_.extHtmlStmt = 0;
    };
  }

  void showNewProofUnknown() {
    cmds_.typeProof(db_.proveStatement, true, 0, 0, 0, true, false, true, false,
                    false, false, 0, false, false, false);
  }

  void handleSubmit() {
    if (io_.submitStack.size() >= kMaxCommandFileNesting) {
      std::printf("?The SUBMIT nesting level has been exceeded.\n");
      return;
    }
    std::FILE* fp = io_.fSafeOpen(cli_.fullArg[1], "r", false);
    if (!fp) return;
    SubmitFrame frame;
    frame.fp = fp;
    frame.fileName = cli_.fullArg[1];
    frame.silent = (cli_.switchPos("SILENT") != 0) || io_.commandFileSilentFlag;
    io_.submitStack.push_back(std::move(frame));
    io_.commandFileSilentFlag = io_.submitStack.back().silent;
    if (!io_.commandFileSilentFlag) {
      io_.print("Taking command lines from file \"%s\"...\n",
                io_.submitStack.back().fileName.c_str());
    }
  }

  void handleRead() {
    if (db_.sourceHasBeenRead) {
      io_.printLongLine("?Sorry, reading of more than one source file is not allowed.  "
                        "The file \"" +
                            io_.inputFn +
                            "\" has already been READ in.  "
                            "You may type ERASE to start over.  Note that additional source "
                            "files may be included in the source file with \"$[ <filename> $]\".",
                        "  ", " ");
      return;
    }
    io_.inputFn = cli_.fullArg[1];
    const std::string fullPath = cli_.rootDirectory + io_.inputFn;
    std::FILE* probe = io_.fSafeOpen(fullPath, "r", false);
    if (!probe) return;
    std::fclose(probe);

    bool minSubstZero = false;
    parser_.readDatabase(io_.inputFn, cli_.rootDirectory, minSubstZero);
    if (minSubstZero) {
      cli_.minSubstLen = 0;
      unifier_.minSubstLen = 0;
    }
    if (cli_.switchPos("VERIFY")) {
      cmds_.verifyProofs("*", true);
    }
    if (db_.sourceHasBeenRead) {
      if (io_.errorCount == 0) {
        std::string msg = "No errors were found.";
        if (!cli_.switchPos("VERIFY")) {
          msg += "  However, proofs were not checked.  Type VERIFY PROOF *"
                 " if you want to check them.";
        }
        io_.printLongLine(msg, "", " ");
      } else {
        io_.print("\n");
        if (io_.errorCount == 1) io_.print("One error was found.\n");
        else io_.print("%ld errors were found.\n", static_cast<long>(io_.errorCount));
      }
    }
  }

  void handleWriteRecentAdditions() {
    const long limPos = cli_.switchPos("LIMIT");
    const long limit =
        limPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(limPos + 1)]))
               : kRecentCount;
    tex_.htmlFlag = true;
    if (cli_.switchPos("HTML") != 0) {
      if (cli_.switchPos("ALT_HTML") != 0) {
        io_.print("?Please specify only one of / HTML and / ALT_HTML.\n");
        return;
      }
      tex_.altHtmlFlag = false;
    } else if (cli_.switchPos("ALT_HTML") != 0) {
      tex_.altHtmlFlag = true;
    }
    if (tex_.readTexDefs(false, true) == 2) return;

    const std::string& fileName = cli_.fullArg[2];
    std::FILE* probe = io_.fSafeOpen(fileName, "r", false);
    if (!probe) return;
    std::fclose(probe);
    std::FILE* outFp = io_.fSafeOpen(fileName, "w", false);
    if (!outFp) return;
    const std::string bakName = fileName + "~1";
    std::FILE* inFp = io_.fSafeOpen(bakName, "r", false);
    if (!inFp) io_.bug(1117);

    bool err = false;
    while (true) {
      auto lineOpt = io_.cmdInput(inFp, nullptr);
      if (!lineOpt) {
        io_.print("?Error: Could not find \"<!-- #START# -->\" line in input file \"%s\".\n",
                  fileName.c_str());
        err = true;
        break;
      }
      std::string line = std::move(*lineOpt);
      if (startsWith(line, "<!-- last updated -->")) {
        line = "<!-- last updated --> <I>Last updated on " + currentDate() + " at " +
               currentTime() + " ET.</I>";
      }
      std::fprintf(outFp, "%s\n", line.c_str());
      if (line == "<!-- #START# -->") break;
    }

    long dd = 0, mm = 0, yyyy = 0;
    long written = 0;
    if (!err) {
      parseDate(currentDate(), dd, mm, yyyy);
      std::string dateStr;
      while (written < limit && yyyy > kStartYear + 1900 - 1) {
        dateStr = buildDate(dd, mm, yyyy);
        for (StmtId stmt = db_.numStatements; stmt >= 1; --stmt) {
          const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
          if (t != kStmtP && t != kStmtA) continue;
          const std::string mr = db_.getContrib(stmt, kGcMostRecentDate, io_);
          if (mr != dateStr) continue;
          ++written;
          const std::string descr = db_.getDescription(stmt);
          const std::string pink = tex_.pinkHTML(stmt);
          std::string tr = "<TR>";
          if (stmt >= tex_.extHtmlStmt) {
            tr = (stmt < tex_.mathboxStmt)
                     ? ("<TR BGCOLOR=" + std::string(PURPLISH_BIBLIO_COLOR) + ">")
                     : ("<TR BGCOLOR=" + std::string(SANDBOX_COLOR) + ">");
          }
          io_.printString.clear();
          io_.outputToString = true;
          io_.print("\n");
          io_.printLongLine(tr + "<TD NOWRAP>" + mr + "</TD><TD ALIGN=CENTER><A HREF=\"" +
                                stmtLabel(stmt) + ".html\">" + stmtLabel(stmt) + "</A>" + pink +
                                "</TD><TD ALIGN=LEFT>",
                            " ", "\"");
          tex_.showStatement = stmt;
          io_.outputToString = false;
          tex_.texFilePtr = outFp;
          tex_.printTexComment(descr, false, kProcessEverything, true);
          tex_.texFilePtr = nullptr;
          io_.outputToString = true;
          std::string tr2 = ">";
          if (stmt >= tex_.extHtmlStmt) {
            tr2 = (stmt < tex_.mathboxStmt)
                      ? (" BGCOLOR=" + std::string(PURPLISH_BIBLIO_COLOR) + ">")
                      : (" BGCOLOR=" + std::string(SANDBOX_COLOR) + ">");
          }
          io_.printLongLine("</TD></TR><TR" + tr2 + "<TD COLSPAN=3 ALIGN=CENTER>" +
                                tex_.getTexOrHtmlHypAndAssertion(stmt) + "</TD></TR>",
                            " ", "\"");
          io_.outputToString = false;
          std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
          io_.printString.clear();
          if (written >= limit) break;
          io_.outputToString = true;
          io_.printLongLine("<TR BGCOLOR=white><TD COLSPAN=3><FONT SIZE=-3>&nbsp;</FONT></TD></TR>",
                            " ", "\"");
          for (StmtId q = stmt - 1; q >= 1; --q) {
            const char qt = db_.statements[static_cast<std::size_t>(q)].type;
            if (qt == kStmtP || qt == kStmtA) {
              io_.print("<!-- For script: previous = %s -->\n", stmtLabel(q).c_str());
              break;
            }
          }
          io_.print("<!-- For script: current = %s -->\n", stmtLabel(stmt).c_str());
          for (StmtId q = stmt + 1; q <= db_.numStatements; ++q) {
            const char qt = db_.statements[static_cast<std::size_t>(q)].type;
            if (qt == kStmtP || qt == kStmtA) {
              io_.print("<!-- For script: next = %s -->\n", stmtLabel(q).c_str());
              break;
            }
          }
          io_.outputToString = false;
          std::fwrite(io_.printString.data(), 1, io_.printString.size(), outFp);
          io_.printString.clear();
        }
        if (dd > 1) --dd;
        else {
          dd = 31;
          if (mm > 1) --mm;
          else {
            mm = 12;
            --yyyy;
          }
        }
      }
      while (true) {
        auto lineOpt = io_.cmdInput(inFp, nullptr);
        if (!lineOpt) {
          io_.print("?Error: Could not find \"<!-- #END# -->\" line in input file \"%s\".\n",
                    fileName.c_str());
          err = true;
          break;
        }
        if (*lineOpt == "<!-- #END# -->") {
          std::fprintf(outFp, "%s\n", lineOpt->c_str());
          break;
        }
      }
    }
    if (!err) {
      while (auto lineOpt = io_.cmdInput(inFp, nullptr)) {
        std::string line = std::move(*lineOpt);
        if (startsWith(line, "This page was last updated on ")) {
          line = "This page was last updated on " + currentDate() + ".";
        }
        std::fprintf(outFp, "%s\n", line.c_str());
      }
      io_.print("The %ld most recent theorem(s) were written.\n", written);
    }

    std::fclose(inFp);
    std::fclose(outFp);
    if (err) {
      std::remove(fileName.c_str());
      std::rename(bakName.c_str(), fileName.c_str());
      io_.print("?The file \"%s\" was not modified.\n", fileName.c_str());
    }
  }

  void handleShowStatementHtml() {
    const bool noVersioning = (cli_.switchPos("NO_VERSIONING") != 0);
    const bool printTime = (cli_.switchPos("TIME") != 0);
    std::size_t expectedArgs = 5;
    if (noVersioning) expectedArgs += 2;
    if (printTime) expectedArgs += 2;
    if (cli_.rawArgs.size() != expectedArgs) {
      io_.printLongLine("?The HTML qualifiers may not be combined with"
                        " others except / NO_VERSIONING and / TIME.\n",
                        "  ", " ");
      return;
    }

    tex_.htmlFlag = true;
    const bool briefHtml = (cli_.switchPos("BRIEF_HTML") != 0 ||
                            cli_.switchPos("BRIEF_ALT_HTML") != 0);
    if (briefHtml && cli_.fullArg[2] != "*") {
      io_.print("?For BRIEF_HTML or BRIEF_ALT_HTML, the label must be \"*\"\n");
      return;
    }
    tex_.altHtmlFlag = (cli_.switchPos("ALT_HTML") != 0 ||
                        cli_.switchPos("BRIEF_ALT_HTML") != 0);

    bool foundAny = false;
    const bool exactSingle =
        !briefHtml && cli_.fullArg[2].find_first_of("*?,") == std::string::npos;
    StmtId startS = (startsWith(cli_.fullArg[2], "*") || briefHtml) ? -2 : 1;
    StmtId endS = db_.numStatements;
    if (exactSingle) {
      const StmtId hit = db_.lookupLabel(cli_.fullArg[2]);
      if (hit < 1) {
        startS = 1;
        endS = 0;
      } else {
        startS = hit;
        endS = hit;
      }
    }
    for (StmtId s = startS; s <= endS; ++s) {
      if (s > 0 && briefHtml) break;
      if (s > 0) {
        if (!exactSingle) {
          const std::string& lbl = stmtLabel(s);
          if (lbl.empty() || !db_.matchesLabelList(lbl, cli_.fullArg[2])) continue;
        }
        const char t = db_.statements[static_cast<std::size_t>(s)].type;
        if (t != kStmtA && t != kStmtP) continue;
      }
      foundAny = true;
      cli_.showStatement = (s > 0) ? s : 1;
      tex_.showStatement = cli_.showStatement;
      tex_.htmlFlag = true;
      switch (s) {
        case -2: tex_.texFileName = "mmascii.html"; break;
        case -1: tex_.texFileName = "mmtheoremsall.html"; break;
        case 0: tex_.texFileName = "mmdefinitions.html"; break;
        default: tex_.texFileName = stmtLabel(cli_.showStatement) + ".html"; break;
      }
      io_.print("Creating HTML file \"%s\"...\n", tex_.texFileName.c_str());
      tex_.texFilePtr = io_.fSafeOpen(tex_.texFileName, "w", noVersioning);
      if (!tex_.texFilePtr) return;
      tex_.texFileOpen = true;
      tex_.printTexHeader(s > 0);
      if (!tex_.texDefsRead) {
        io_.print("?HTML generation was aborted due to the error above.\n");
        tex_.printTexTrailer(true);
        std::fclose(tex_.texFilePtr);
        tex_.texFilePtr = nullptr;
        tex_.texFileOpen = false;
        tex_.texFileName.clear();
        break;
      }

      if (s <= 0) {
        io_.outputToString = true;
        if (s == -2) {
          io_.printLongLine("<CENTER><FONT COLOR=" + std::string(GREEN_TITLE_COLOR) +
                                "><B>Symbol to ASCII Correspondence for Text-Only Browsers"
                                " (in order of appearance in $c and $v statements"
                                " in the database)</B></FONT></CENTER><P>",
                            "", "\"");
        }
        if (!briefHtml) io_.print("<CENTER>\n");
        io_.print("<TABLE BORDER CELLSPACING=0 BGCOLOR=%.*s\n",
                  static_cast<int>(MINT_BACKGROUND_COLOR.size()),
                  MINT_BACKGROUND_COLOR.data());
        if (s == -2) {
          io_.print("SUMMARY=\"Symbol to ASCII correspondences\">\n");
          io_.print("<TR ALIGN=LEFT><TD><B>\n");
          io_.print("Symbol</B></TD><TD><B>ASCII\n");
        } else if (s == -1) {
          io_.print("SUMMARY=\"List of theorems\">\n");
          io_.print("<CAPTION><B>List of Theorems</B></CAPTION><TR ALIGN=LEFT><TD><B>\n");
          io_.print("Ref</B></TD><TD><B>Description\n");
        } else {
          io_.print("SUMMARY=\"List of syntax, axioms and definitions\">\n");
          io_.printLongLine("<CAPTION><B>List of Syntax, Axioms (<FONT COLOR=" +
                                std::string(GREEN_TITLE_COLOR) + ">ax-</FONT>) and"
                                " Definitions (<FONT COLOR=" +
                                std::string(GREEN_TITLE_COLOR) + ">df-</FONT>)"
                                "</B></CAPTION><TR ALIGN=LEFT><TD><B>",
                            "", "\"");
          io_.printLongLine("Ref</B></TD><TD><B>"
                            "Expression (see link for any distinct variable requirements)",
                            "", "\"");
        }
        io_.print("</B></TD></TR>\n");

        std::string seenTokens = " ";
        std::string_view bgcolor = MINT_BACKGROUND_COLOR;
        for (StmtId i = 1; i <= db_.numStatements; ++i) {
          if (s != -2 && (i == tex_.extHtmlStmt || i == tex_.mathboxStmt)) {
            bgcolor = (i == tex_.extHtmlStmt) ? PURPLISH_BIBLIO_COLOR : SANDBOX_COLOR;
            io_.printLongLine("<TR BGCOLOR=" + std::string(bgcolor) +
                                  "><TD COLSPAN=2 ALIGN=CENTER><A NAME=\"startext\"></A>"
                                  "The list of syntax, axioms (ax-) and definitions (df-) for"
                                  " the <B><FONT COLOR=" +
                                  std::string(GREEN_TITLE_COLOR) + ">" +
                                  (i == tex_.extHtmlStmt ? tex_.extHtmlTitle : "User Mathboxes") +
                                  "</FONT></B> starts here</TD></TR>",
                              "", "\"");
          }
          const char t = db_.statements[static_cast<std::size_t>(i)].type;
          if ((s == -1 && t != kStmtP) || (s == 0 && t != kStmtA) ||
              (s == -2 && t != kStmtC && t != kStmtV)) {
            continue;
          }
          if (s == -2) {
            for (TokenId tid : db_.mathSpan(i)) {
              const std::string& tok = db_.mathTokens[static_cast<std::size_t>(tid)].tokenName;
              const std::string key = " " + tok + " ";
              if (seenTokens.find(key) != std::string::npos) continue;
              seenTokens += tok + " ";
              const std::string rendered = tex_.tokenToTex(tok, i);
              if (rendered.empty()) continue;
              std::string esc;
              esc.reserve(tok.size());
              for (char c : tok) {
                if (c == '&') esc += "&amp;";
                else if (c == '<') esc += "&lt;";
                else if (c == '>') esc += "&gt;";
                else esc.push_back(c);
              }
              std::string row = "<TR ALIGN=LEFT><TD>";
              if (tex_.altHtmlFlag) row += "<SPAN " + tex_.htmlFont + ">";
              row += rendered;
              if (tex_.altHtmlFlag) row += "</SPAN>";
              row += "&nbsp;</TD><TD><TT>" + esc + "</TT></TD></TR>";
              io_.printLongLine(row, "", "\"");
            }
          } else {
            std::string body;
            if (s == 0 || briefHtml) {
              body = tex_.getTexOrHtmlHypAndAssertion(i) + "</TD></TR>";
            }
            const std::string& iLbl = stmtLabel(i);
            std::string prefix;
            if (briefHtml) {
              const long pink = db_.stmtMeta[static_cast<std::size_t>(i)].pinkNumber;
              const long pg = ((pink - 1) / kTheoremsPerPage) + 1;
              prefix = "<TR ALIGN=LEFT><TD ALIGN=LEFT><FONT COLOR=ORANGE>" +
                       std::to_string(pink) + "</FONT> <FONT COLOR=GREEN><A HREF=\"mmtheorems" +
                       (pg == 1 ? "" : std::to_string(pg)) + ".html#" + iLbl + "\">" + iLbl +
                       "</A></FONT> ";
            } else {
              prefix = "<TR BGCOLOR=" + std::string(bgcolor) +
                       " ALIGN=LEFT><TD><A HREF=\"" + iLbl + ".html\">" + iLbl + "</A>" +
                       tex_.pinkHTML(i) + "</TD><TD>";
            }
            io_.print("\n");
            io_.printLongLine(prefix + body, "", "\"");
            if (s == -1 && !briefHtml) {
              std::string d = db_.getDescription(i);
              if (d.size() > 29) d = d.substr(0, 26) + "...";
              io_.printLongLine(d + "</TD></TR>", "", "\"");
            }
          }
          std::fwrite(io_.printString.data(), 1, io_.printString.size(), tex_.texFilePtr);
          io_.printString.clear();
        }
        io_.outputToString = false;
      } else {
        double dt = 0.0;
        if (printTime) io_.getRunTime(dt);
        cmds_.typeStatement(cli_.showStatement, false, false, true, true);
        if (printTime) {
          io_.getRunTime(dt);
          io_.print("SHOW STATEMENT run time = %6.2f sec for \"%s\"\n",
                    dt, tex_.texFileName.c_str());
        }
      }

      tex_.printTexTrailer(true);
      std::fclose(tex_.texFilePtr);
      tex_.texFilePtr = nullptr;
      tex_.texFileOpen = false;
      tex_.texFileName.clear();
    }

    if (!foundAny) {
      io_.printLongLine("?There is no statement whose label matches \"" +
                            cli_.fullArg[2] + "\".  "
                            "Use SHOW LABELS for a list of valid labels.",
                        "", " ");
    }
  }

  void handleShowStatementMnemonics() {
    tex_.htmlFlag = true;
    tex_.altHtmlFlag = true;
    if (tex_.readTexDefs(false, true) == 2) return;
    tex_.texFileName = "mnemosyne.txt";
    tex_.texFilePtr = io_.fSafeOpen(tex_.texFileName, "w", false);
    if (!tex_.texFilePtr) return;
    io_.print("Creating Mnemosyne file \"%s\"...\n", tex_.texFileName.c_str());

    for (StmtId s = 1; s <= db_.numStatements; ++s) {
      const std::string& lbl = stmtLabel(s);
      if (lbl.empty() || !db_.matchesLabelList(lbl, cli_.fullArg[2])) continue;
      const char t = db_.statements[static_cast<std::size_t>(s)].type;
      if (t != kStmtA && t != kStmtP) continue;
      cli_.showStatement = s;
      tex_.showStatement = s;
      std::fprintf(tex_.texFilePtr,
                   "<CENTER><B><FONT SIZE=\"+1\"> <FONT COLOR=%.*s SIZE = \"+3\">%s"
                   "</FONT></FONT></B></CENTER><TABLE>",
                   static_cast<int>(GREEN_TITLE_COLOR.size()), GREEN_TITLE_COLOR.data(),
                   lbl.c_str());
      for (StmtId h : db_.reqHypSpan(s)) {
        if (db_.statements[static_cast<std::size_t>(h)].type != kStmtE) continue;
        std::fprintf(tex_.texFilePtr,
                     "<TR ALIGN=LEFT><TD><FONT SIZE=\"+2\">%s</FONT></TD><TD><FONT SIZE=\"+2\">%s</FONT></TD>",
                     stmtLabel(h).c_str(),
                     tex_.getTexLongMath(db_.mathSpan(h), h).c_str());
      }
      std::fprintf(tex_.texFilePtr,
                   "</TABLE><BR><FONT SIZE=\"+2\">What is the conclusion?</FONT><FONT SIZE=\"+3\">%s</FONT>\n",
                   tex_.getTexLongMath(db_.mathSpan(s), s).c_str());
    }
    std::fclose(tex_.texFilePtr);
    tex_.texFilePtr = nullptr;
    tex_.texFileOpen = false;
    tex_.texFileName.clear();
  }

  void handleShowStatementTextOrTex() {
    const bool texFlag = (cli_.switchPos("TEX") || cli_.switchPos("OLD_TEX") ||
                          cli_.switchPos("HTML"));
    bool briefFlag = true;
    tex_.oldTexFlag = false;
    if (cli_.switchPos("TEX")) briefFlag = false;
    if (cli_.switchPos("OLD_TEX")) {
      briefFlag = false;
      tex_.oldTexFlag = true;
    }
    if (cli_.switchPos("FULL")) briefFlag = false;
    bool commentOnlyFlag = false;
    if (cli_.switchPos("COMMENT")) {
      commentOnlyFlag = true;
      briefFlag = true;
    }
    if (cli_.switchPos("FULL")) {
      briefFlag = false;
      commentOnlyFlag = false;
    }

    if (texFlag) {
      if (!tex_.texFileOpen) {
        io_.print("?You have not opened a %s file.  Use the OPEN TEX command first.\n",
                  tex_.htmlFlag ? "HTML" : "LaTeX");
        return;
      }
      if (!tex_.texDefsRead) {
        io_.print("?Error: Cannot output %s because the $t command could not be read.\n",
                  tex_.htmlFlag ? "HTML" : "LaTeX");
        return;
      }
      if (commentOnlyFlag || briefFlag) {
        io_.print("?TEX qualifier should be used alone\n");
        return;
      }
    }

    const bool hasWild = cli_.fullArg[2].find_first_of("*?") != std::string::npos;
    bool foundAny = false;
    for (StmtId s = 1; s <= db_.numStatements; ++s) {
      const std::string& lbl = stmtLabel(s);
      if (lbl.empty() || !db_.matchesLabelList(lbl, cli_.fullArg[2])) continue;
      if ((briefFlag || commentOnlyFlag || texFlag) && hasWild) {
        const char t = db_.statements[static_cast<std::size_t>(s)].type;
        if (t != kStmtP && t != kStmtA) continue;
      }
      if (foundAny && !texFlag) {
        if (!io_.print("%s\n", std::string(static_cast<std::size_t>(io_.screenWidth), '-').c_str())) {
          break;
        }
      }
      if (texFlag) io_.print("Outputting statement \"%s\"...\n", lbl.c_str());
      foundAny = true;
      cli_.showStatement = s;
      tex_.showStatement = s;
      cmds_.typeStatement(s, briefFlag, commentOnlyFlag, texFlag, tex_.htmlFlag);
    }

    if (!foundAny) {
      io_.printLongLine("?There is no statement whose label matches \"" +
                            cli_.fullArg[2] + "\".  "
                            "Use SHOW LABELS for a list of valid labels.",
                        "", " ");
      return;
    }
    if (texFlag && !tex_.htmlFlag) {
      io_.print("The LaTeX source was written to \"%s\".\n", tex_.texFileName.c_str());
      tex_.oldTexFlag = false;
    }
  }

  void handleShowSettings(bool defaultScrollMode) {
    io_.print("Metamath settings on %s at %s:\n", currentDate().c_str(),
              currentTime().c_str());
    io_.print("(SET ECHO...) Command ECHO is %s.\n", cli_.commandEcho ? "ON" : "OFF");
    io_.print("(SET SCROLL...) SCROLLing mode is %s.\n",
              defaultScrollMode ? "PROMPTED" : "CONTINUOUS");
    io_.print("(SET WIDTH...) Screen display WIDTH is %ld.\n", io_.screenWidth);
    io_.print("(SET HEIGHT...) Screen display HEIGHT is %ld.\n", io_.screenHeight + 1);
    if (db_.sourceHasBeenRead) {
      io_.print("(READ...) %ld statements have been read from \"%s\".\n",
                static_cast<long>(db_.numStatements), io_.inputFn.c_str());
    } else {
      io_.print("(READ...) No source file has been read in yet.\n");
    }
    io_.print("(SET ROOT_DIRECTORY...) Root directory is \"%s\".\n",
              cli_.rootDirectory.c_str());
    io_.print("(SET DISCOURAGEMENT...) Blocking based on \"discouraged\" tags is %s.\n",
              db_.globalDiscouragement ? "ON" : "OFF");
    io_.print("(SET CONTRIBUTOR...) The current contributor is \"%s\".\n",
              db_.contributorName.c_str());
    if (cli_.pfasMode) {
      io_.print("(PROVE...) The statement you are proving is \"%s\".\n",
                stmtLabel(db_.proveStatement).c_str());
    }
    io_.print("(SET UNDO...) The maximum number of UNDOs is %ld.\n",
              pa_.processUndoStack(UndoAction::GetSize));
    io_.print("(SET UNIFICATION_TIMEOUT...) The unification timeout parameter is %ld.\n",
              cli_.userMaxUnifTrials);
    io_.print("(SET SEARCH_LIMIT...) The SEARCH_LIMIT for the IMPROVE command is %ld.\n",
              cli_.userMaxProveFloat);
    if (cli_.minSubstLen) {
      io_.print("(SET EMPTY_SUBSTITUTION...) EMPTY_SUBSTITUTION is not allowed (OFF).\n");
    } else {
      io_.print("(SET EMPTY_SUBSTITUTION...) EMPTY_SUBSTITUTION is allowed (ON).\n");
    }
    io_.print("(SET JEREMY_HENTY_FILTER...) The Henty filter is turned %s.\n",
              cli_.hentyFilter ? "ON" : "OFF");
    if (cli_.showStatement) {
      io_.print("(SHOW...) The default statement for SHOW commands is \"%s\".\n",
                stmtLabel(cli_.showStatement).c_str());
    }
    if (io_.logFileOpen) {
      io_.print("(OPEN LOG...) The log file \"%s\" is open.\n", cli_.logFileName.c_str());
    } else {
      io_.print("(OPEN LOG...) No log file is currently open.\n");
    }
    if (tex_.texFileOpen) {
      io_.print("The %s file \"%s\" is open.\n", tex_.htmlFlag ? "HTML" : "LaTeX",
                tex_.texFileName.c_str());
    }
    io_.print("(SHOW STATEMENT.../[TEX,HTML,ALT_HTML]) Current output mode is %s.\n",
              tex_.htmlFlag ? (tex_.altHtmlFlag ? "ALT_HTML" : "HTML") : "TEX (LaTeX)");
    io_.print("The program is compiled for a %ld-bit CPU.\n",
              static_cast<long>(8 * sizeof(long)));
    io_.print("sizeof(short)=%ld, sizeof(int)=%ld, sizeof(long)=%ld, sizeof(size_t)=%ld.\n",
              static_cast<long>(sizeof(short)), static_cast<long>(sizeof(int)),
              static_cast<long>(sizeof(long)), static_cast<long>(sizeof(std::size_t)));
  }

  void handleShowTraceBack() {
    bool essentialFlag = cli_.switchPos("ESSENTIAL") != 0;
    if (cli_.switchPos("ALL") != 0) essentialFlag = false;
    const bool axiomFlag = cli_.switchPos("AXIOMS") != 0;
    const long dPos = cli_.switchPos("DEPTH");
    const long endIndent =
        dPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(dPos + 1)])) : 0;
    const bool countStepsFlag = cli_.switchPos("COUNT_STEPS") != 0;
    const bool treeFlag = cli_.switchPos("TREE") != 0;
    const long mPos = cli_.switchPos("MATCH");
    const std::string matchList =
        mPos ? cli_.fullArg[static_cast<std::size_t>(mPos + 1)] : std::string();
    const long toPos = cli_.switchPos("TO");
    const std::string traceToList =
        toPos ? cli_.fullArg[static_cast<std::size_t>(toPos + 1)] : std::string();

    if (treeFlag) {
      if (axiomFlag) io_.print("(Note:  The AXIOMS switch is ignored in TREE mode.)\n");
      if (countStepsFlag) io_.print("(Note:  The COUNT_STEPS switch is ignored in TREE mode.)\n");
      if (mPos) io_.print("(Note: The MATCH list is ignored in TREE mode.)\n");
    } else {
      if (endIndent != 0) io_.print("(Note:  The DEPTH is ignored if the TREE switch is not used.)\n");
      if (countStepsFlag && mPos) io_.print("(Note: The MATCH list is ignored in COUNT_STEPS mode.)\n");
    }

    cli_.showStatement = 0;
    Commands::CountStepsCache countCache;
    for (StmtId i = 1; i <= db_.numStatements; ++i) {
      if (db_.statements[static_cast<std::size_t>(i)].type != kStmtP) continue;
      if (!db_.matchesLabelList(stmtLabel(i), cli_.fullArg[2])) continue;
      cli_.showStatement = i;
      if (treeFlag) {
        cmds_.traceProofTree(i, essentialFlag, endIndent);
      } else if (countStepsFlag) {
        cmds_.countStepsCached(i, essentialFlag, countCache);
      } else if (cmds_.traceProof(i, essentialFlag, axiomFlag, matchList, traceToList,
                                  false, true) == -1) {
        break;
      }
    }
    if (cli_.showStatement == 0) {
      io_.printLongLine("?There are no $p labels matching \"" + cli_.fullArg[2] +
                            "\".  See HELP SHOW TRACE_BACK for matching rules.",
                        "", " ");
    }
  }

  void handleShowUsage() {
    const bool includeAll = cli_.switchPos("ALL") != 0;
    const bool hasWild = cli_.fullArg[2].find_first_of("*?") != std::string::npos;
    bool recursiveFlag = cli_.switchPos("RECURSIVE") != 0;
    if (cli_.switchPos("DIRECT") != 0) recursiveFlag = false;

    cli_.showStatement = 0;
    cmds_.ensureUsageIndex();
    const auto& allUsers = db_.usageDirect();
    std::vector<uint32_t> seenGen;
    uint32_t curGen = 0;
    std::vector<StmtId> bfsQueue;
    std::vector<StmtId> matchedUsers;
    if (recursiveFlag) {
      seenGen.assign(static_cast<std::size_t>(db_.numStatements) + 1, 0);
      bfsQueue.reserve(64);
      matchedUsers.reserve(64);
    }
    for (StmtId i = 1; i <= db_.numStatements; ++i) {
      const std::string& lbl = stmtLabel(i);
      if (lbl.empty()) continue;
      const char t = db_.statements[static_cast<std::size_t>(i)].type;
      if (!includeAll && t != kStmtP && t != kStmtA && hasWild) continue;
      if (!db_.matchesLabelList(lbl, cli_.fullArg[2])) continue;
      cli_.showStatement = i;

      std::span<const StmtId> usersView;
      if (!recursiveFlag) {
        if (static_cast<std::size_t>(i) < allUsers.size()) {
          usersView = allUsers[static_cast<std::size_t>(i)];
        }
      } else {
        matchedUsers.clear();
        if (static_cast<std::size_t>(i) < allUsers.size()) {
          if (++curGen == 0) {
            std::fill(seenGen.begin(), seenGen.end(), 0);
            curGen = 1;
          }
          bfsQueue.clear();
          seenGen[static_cast<std::size_t>(i)] = curGen;
          bfsQueue.push_back(i);
          for (std::size_t qi = 0; qi < bfsQueue.size(); ++qi) {
            const StmtId u = bfsQueue[qi];
            if (static_cast<std::size_t>(u) >= allUsers.size()) continue;
            for (StmtId s : allUsers[static_cast<std::size_t>(u)]) {
              if (seenGen[static_cast<std::size_t>(s)] == curGen) continue;
              seenGen[static_cast<std::size_t>(s)] = curGen;
              matchedUsers.push_back(s);
              bfsQueue.push_back(s);
            }
          }
          std::sort(matchedUsers.begin(), matchedUsers.end());
        }
        usersView = matchedUsers;
      }

      const long k = static_cast<long>(usersView.size());
      if (k == 0) {
        io_.printLongLine("Statement \"" + lbl +
                              "\" is not referenced in the proof of any statement.",
                          "", " ");
        io_.print("  (None)\n");
      } else {
        const std::string_view phrase =
            recursiveFlag ? "\" directly or indirectly affects"
                          : "\" is directly referenced in";
        io_.printLongLine("Statement \"" + lbl + std::string(phrase) +
                              (k == 1 ? " the proof of 1 statement:"
                                      : (" the proofs of " + std::to_string(k) + " statements:")),
                          "", " ");
        std::string line = " ";
        for (StmtId j : usersView) {
          const std::string& jLbl = stmtLabel(j);
          if (static_cast<long>(line.size() + 1 + jLbl.size()) > io_.screenWidth) {
            io_.print("%s\n", line.c_str());
            line = " ";
          }
          line.push_back(' ');
          line += jLbl;
        }
        if (line.size() > 1) io_.print("%s\n", line.c_str());
      }
    }
    if (cli_.showStatement == 0) {
      io_.printLongLine("?There are no labels matching \"" + cli_.fullArg[2] +
                            "\".  See HELP SHOW USAGE for matching rules.",
                        "", " ");
    }
  }

  void handleShowOrSaveProof(bool& proofSavedFlag) {
    if (cli_.switchPos("HTML")) {
      io_.print("?HTML qualifier is obsolete - use SHOW STATEMENT * / HTML\n");
      return;
    }
    if (cli_.cmdMatches("SAVE NEW_PROOF") &&
        db_.getMarkupFlag(db_.proveStatement, kMarkupProofDiscouraged)) {
      if (cli_.switchPos("OVERRIDE") == 0 && db_.globalDiscouragement) {
        io_.print(">>> ?Error: Attempt to overwrite a proof whose modification is discouraged.\n");
        io_.print(">>> Use SAVE NEW_PROOF ... / OVERRIDE if you really want to do this.\n");
        return;
      }
      io_.print(">>> ?Warning: You are overwriting a proof whose modification is discouraged.\n");
    }

    bool pipFlag = !(cli_.cmdMatches("SHOW PROOF") || cli_.cmdMatches("SAVE PROOF"));
    bool saveFlag = !cli_.cmdMatches("SHOW");
    const bool printTime = cli_.switchPos("TIME") != 0;
    const bool oldComp = cli_.switchPos("OLD_COMPRESSION") != 0;
    if (oldComp && !cli_.switchPos("COMPRESSED")) {
      io_.print("?/ OLD_COMPRESSION must be accompanied by / COMPRESSED.\n");
      return;
    }
    const bool fastFlag = cli_.switchPos("FAST") != 0;
    if (fastFlag && !cli_.switchPos("COMPRESSED") && !cli_.switchPos("PACKED")) {
      io_.print("?/ FAST must be accompanied by / COMPRESSED or / PACKED.\n");
      return;
    }
    if (cli_.switchPos("EXPLICIT")) {
      if (cli_.switchPos("COMPRESSED")) {
        io_.print("?/ COMPRESSED and / EXPLICIT may not be used together.\n");
        return;
      }
      if (cli_.switchPos("NORMAL")) {
        io_.print("?/ NORMAL and / EXPLICIT may not be used together.\n");
        return;
      }
    }
    if (cli_.switchPos("NORMAL") && cli_.switchPos("COMPRESSED")) {
      io_.print("?/ NORMAL and / COMPRESSED may not be used together.\n");
      return;
    }

    const long fPos = cli_.switchPos("FROM_STEP");
    const long tPos = cli_.switchPos("TO_STEP");
    const long dPos = cli_.switchPos("DEPTH");
    const long startStep = fPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(fPos + 1)])) : 0;
    const long endStep = tPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(tPos + 1)])) : 0;
    const long endIndent = dPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(dPos + 1)])) : 0;
    const bool allFlag = cli_.switchPos("ALL") != 0;
    if (allFlag && cli_.switchPos("ESSENTIAL")) {
      io_.print("?You may not specify both / ESSENTIAL and / ALL.\n");
      return;
    }
    const bool essentialFlag = !allFlag;
    const bool renumberFlag = cli_.switchPos("RENUMBER") != 0;
    const bool unknownFlag = cli_.switchPos("UNKNOWN") != 0;
    const bool notUnifiedFlag = cli_.switchPos("NOT_UNIFIED") != 0;
    const bool reverseFlag = cli_.switchPos("REVERSE") != 0;
    const bool noIndentFlag = cli_.switchPos("LEMMON") != 0;
    const long colPos = cli_.switchPos("START_COLUMN");
    const long splitColumn = colPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(colPos + 1)])) : kDefaultColumn;
    const bool skipRepeated = cli_.switchPos("NO_REPEATED_STEPS") != 0;
    if (skipRepeated && !noIndentFlag) {
      io_.print("?You must specify / LEMMON with / NO_REPEATED_STEPS\n");
      return;
    }
    const bool texFlag = (cli_.switchPos("TEX") || cli_.switchPos("HTML") ||
                          cli_.switchPos("OLD_TEX"));
    tex_.oldTexFlag = cli_.switchPos("OLD_TEX") != 0;

    std::string labelMatch;
    if (cli_.cmdMatches("MIDI")) {
      cmds_.midiFlag = true;
      pipFlag = false;
      saveFlag = false;
      labelMatch = cli_.fullArg[1];
      const long pPos = cli_.switchPos("PARAMETER");
      cmds_.midiParam = pPos ? cli_.fullArg[static_cast<std::size_t>(pPos + 1)] : std::string();
    } else {
      cmds_.midiFlag = false;
      if (!pipFlag) labelMatch = cli_.fullArg[2];
    }

    if (texFlag && !tex_.texFileOpen) {
      io_.print("?You have not opened a %s file.  Use the OPEN %s command first.\n",
                tex_.htmlFlag ? "HTML" : "LaTeX",
                tex_.htmlFlag ? "HTML" : "TEX");
      return;
    }

    long detailStep = 0;
    const long detPos = cli_.switchPos("DETAILED_STEP");
    if (detPos) {
      detailStep = static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(detPos + 1)]));
      if (detailStep == 0) detailStep = -1;
    }

    if (cli_.switchPos("COMPRESSED") && fastFlag && labelMatch == "*") {
      io_.print("Reformatting and saving (but not recompressing) all proofs...\n");
    }

    bool foundAny = false;
    for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
      if (!pipFlag) {
        if (db_.statements[static_cast<std::size_t>(stmt)].type != kStmtP) continue;
        if (!db_.matchesLabelList(stmtLabel(stmt), labelMatch)) continue;
        cli_.showStatement = stmt;
      }
      foundAny = true;

      if (detailStep != 0) {
        cmds_.showDetailStep(cli_.showStatement, detailStep);
        continue;
      }
      if (cli_.switchPos("STATEMENT_SUMMARY")) {
        tex_.showStatement = cli_.showStatement;
        cmds_.proofStmtSumm(cli_.showStatement, essentialFlag, texFlag);
        continue;
      }
      if (cli_.switchPos("SIZE")) {
        const std::string_view ps =
            db_.stmtMeta[static_cast<std::size_t>(cli_.showStatement)].proofSection.view(db_.sourceBuf);
        const std::size_t endPos = ps.find("$.");
        const std::size_t n = (endPos == std::string_view::npos) ? ps.size() : endPos;
        io_.print("The proof source for \"%s\" has %ld characters.\n",
                  stmtLabel(cli_.showStatement).c_str(), static_cast<long>(n));
        continue;
      }

      if (cli_.switchPos("PACKED") || cli_.switchPos("NORMAL") ||
          cli_.switchPos("COMPRESSED") || cli_.switchPos("EXPLICIT") || saveFlag) {
        double dt = 0.0;
        if (saveFlag && printTime) io_.getRunTime(dt);
        const StmtId outStmt = pipFlag ? db_.proveStatement : cli_.showStatement;
        const bool explicitTargets = cli_.switchPos("EXPLICIT") != 0;
        const long indent = 2 + db_.getSourceIndentation(outStmt);
        ProofString pf;
        if (!pipFlag) {
          parser_.parseProof(cli_.showStatement);
          if (db_.wrkProof.errorSeverity > 1) {
            io_.print("?The proof has a severe error and cannot be displayed or saved.\n");
            continue;
          }
          pf = fastFlag ? db_.wrkProof.proofString
                        : unsquishProof(db_, db_.wrkProof.proofString, io_);
        } else {
          pf = pa_.pip.proof;
        }
        const bool useCachedComp =
            pipFlag && cli_.switchPos("COMPRESSED") && !fastFlag && !oldComp &&
            outStmt == cachedCompStmt_ && pf == cachedCompSource_;
        if (!useCachedComp &&
            (cli_.switchPos("PACKED") || cli_.switchPos("COMPRESSED")) && !fastFlag) {
          pf = squishProof(db_, pf, io_);
        }
        const std::string formatted =
            useCachedComp
                ? cachedCompStr_
                : (cli_.switchPos("COMPRESSED")
                       ? compressProof(db_, pf, outStmt, oldComp, io_)
                       : db_.cvtRToString(pf, explicitTargets, outStmt, io_));

        if (saveFlag) {
          if (!io_.printString.empty()) io_.bug(1114);
          io_.printString.clear();
          io_.outputToString = true;
        } else {
          if (!io_.print("Proof of \"%s\":\n", stmtLabel(outStmt).c_str())) break;
          io_.print("---------Clip out the proof below this line to put it in the source file:\n");
        }
        const std::string pad(static_cast<std::size_t>(indent), ' ');
        io_.printLongLine(pad + formatted + " $.", pad,
                          cli_.switchPos("COMPRESSED") ? "& " : " ");

        if (std::find(pf.begin(), pf.end(), kProofUnknown) == pf.end()) {
          const std::string contrib = db_.getContrib(outStmt, kGcContributor, io_);
          if (contrib.empty()) {
            std::string d1, d2;
            db_.getProofDate(outStmt, d1, d2);
            std::string revDate;
            if (!d2.empty()) {
              revDate = d1;
              d1 = d2;
            }
            if (d1.empty()) d1 = currentDate();
            std::string tag = "\n" + std::string(static_cast<std::size_t>(indent + 1), ' ') +
                              "(Contributed by " + db_.contributorName + ", " + d1 + ".) ";
            if (!revDate.empty()) {
              tag += "\n" + std::string(static_cast<std::size_t>(indent + 1), ' ') +
                     "(Revised by " + std::string(kDefaultContributor) + ", " + revDate + ".) ";
            }
            StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(outStmt)];
            std::string labelSec(meta.labelSection.view(db_.sourceBuf));
            const std::size_t endCmt = labelSec.rfind("$)");
            if (endCmt != std::string::npos && saveFlag) {
              labelSec.insert(endCmt, tag);
              meta.labelSection.setOwned(std::move(labelSec));
              (void)db_.getContrib(outStmt, kGcResetStmt, io_);
            }
          }
        }

        if (saveFlag) {
          const bool wasProofChanged = cli_.proofChanged;
          db_.sourceChanged = true;
          cli_.proofChanged = false;
          if (pa_.processUndoStack(UndoAction::GetStatus) != 0) proofSavedFlag = true;
          std::string saved = "\n" + io_.printString;
          io_.printString.clear();
          io_.outputToString = false;
          if (!endsWith(saved, " $.\n")) io_.bug(1128);
          saved.resize(saved.size() - 3);
          db_.stmtMeta[static_cast<std::size_t>(outStmt)].proofSection.setOwned(std::move(saved));
          db_.invalidateUsageIndex();
          if (db_.axiomTraceIndex().ready) {
            if (pipFlag) {
              if (wasProofChanged) {
                db_.updateAxiomTraceForStmt(outStmt, pa_.pip.proof, io_);
              }
            } else if (fastFlag) {
              db_.invalidateAxiomTraceIndex();
            }
          }
          if (!pipFlag) {
            if (!(fastFlag && labelMatch == "*")) {
              io_.printLongLine("The proof of \"" + stmtLabel(outStmt) +
                                    "\" has been reformatted and saved internally.",
                                "", " ");
            }
          } else {
            io_.printLongLine("The new proof of \"" + stmtLabel(outStmt) +
                                  "\" has been saved internally.",
                              "", " ");
          }
          if (printTime) {
            io_.getRunTime(dt);
            io_.print("SAVE PROOF run time = %6.2f sec for \"%s\"\n", dt,
                      stmtLabel(outStmt).c_str());
          }
        } else {
          io_.print("---------The proof of \"%s\" (%ld bytes) ends above this line.\n",
                    stmtLabel(outStmt).c_str(), static_cast<long>(formatted.size()));
        }
        if (pipFlag) break;
        continue;
      }

      const StmtId outStmt = pipFlag ? db_.proveStatement : cli_.showStatement;
      if (texFlag) {
        io_.outputToString = true;
        if (!tex_.htmlFlag) {
          if (!tex_.oldTexFlag) {
            io_.print("\\begin{proof}\n\\begin{align}\n");
          } else {
            io_.print("\n\\vspace{1ex} %%1\n");
            io_.printLongLine("Proof of {\\tt " + tex_.asciiToTt(stmtLabel(outStmt)) + "}:",
                              "", " ");
            io_.print("\n\n");
          }
        } else {
          io_.bug(1118);
        }
        io_.outputToString = false;
        if (tex_.texFilePtr) {
          std::fwrite(io_.printString.data(), 1, io_.printString.size(), tex_.texFilePtr);
        }
        io_.printString.clear();
      } else if (!pipFlag && labelMatch.find_first_of("*?") != std::string::npos) {
        if (!io_.print("Proof of \"%s\":\n", stmtLabel(outStmt).c_str())) break;
      }

      if (texFlag) io_.print("Outputting proof of \"%s\"...\n", stmtLabel(outStmt).c_str());
      tex_.showStatement = cli_.showStatement;
      cmds_.typeProof(outStmt, pipFlag, startStep, endStep, endIndent, essentialFlag,
                      texFlag ? true : renumberFlag, unknownFlag, notUnifiedFlag,
                      reverseFlag, texFlag ? true : noIndentFlag, splitColumn,
                      skipRepeated, texFlag, tex_.htmlFlag);
      if (texFlag) {
        if (!tex_.htmlFlag) {
          if (!tex_.oldTexFlag) {
            io_.outputToString = true;
            io_.print("\\end{align}\n\\end{proof}\n\n");
            io_.outputToString = false;
            if (tex_.texFilePtr) {
              std::fwrite(io_.printString.data(), 1, io_.printString.size(), tex_.texFilePtr);
            }
            io_.printString.clear();
          }
        } else {
          io_.outputToString = true;
          io_.print("</TABLE>\n</CENTER>\n");
          io_.outputToString = false;
        }
      }
      if (pipFlag) break;
    }

    if (!foundAny) {
      io_.printLongLine("?There is no $p statement whose label matches \"" +
                            (cli_.cmdMatches("MIDI") ? cli_.fullArg[1] : cli_.fullArg[2]) +
                            "\".  Use SHOW LABELS to see list of valid labels.",
                        "", " ");
    } else {
      if (saveFlag) io_.print("Remember to use WRITE SOURCE to save changes permanently.\n");
      if (texFlag) {
        io_.print("The LaTeX source was written to \"%s\".\n", tex_.texFileName.c_str());
        tex_.oldTexFlag = false;
      }
    }
  }

  void handleProve(bool& proofSavedFlag) {
    const StmtId s = cmds_.getStatementNum(cli_.fullArg[1], 1, db_.numStatements + 1,
                                           false, true, false, false, false, true);
    if (s == -1) return;
    db_.proveStatement = s;
    const bool overrideFlag = (cli_.switchPos("OVERRIDE") != 0) || !db_.globalDiscouragement;
    if (db_.getMarkupFlag(s, kMarkupProofDiscouraged) && !overrideFlag) {
      io_.print(">>> ?Error: Modification of this statement's proof is discouraged.\n");
      io_.print(">>> You must use PROVE ... / OVERRIDE to work on it.\n");
      return;
    }
    io_.print("Entering the Proof Assistant.  HELP PROOF_ASSISTANT for help, EXIT to exit.\n");
    cli_.pfasMode = true;
    proofSavedFlag = false;
    parser_.parseProof(s);
    verifier_.verifyProof(s);
    ProofString startPf;
    if (db_.wrkProof.errorSeverity > 1) {
      io_.print("The starting proof has a severe error.  It will not be used.\n");
      startPf.push_back(kProofUnknown);
      verifier_.cleanWrkProof();
      pa_.initProofStruct(startPf, s);
    } else if (db_.wrkProof.errorSeverity == 0) {
      startPf = db_.wrkProof.proofString;
      verifier_.cleanWrkProof();
      pa_.initProofStructFast(startPf, s);
    } else {
      startPf = db_.wrkProof.proofString;
      verifier_.cleanWrkProof();
      pa_.initProofStruct(startPf, s);
    }
    io_.print("You will be working on statement (from \"SHOW STATEMENT %s\"):\n",
              stmtLabel(s).c_str());
    cmds_.typeStatement(s, true, false, false, false);
    if (std::find(pa_.pip.proof.begin(), pa_.pip.proof.end(), kProofUnknown) ==
        pa_.pip.proof.end()) {
      io_.print("Note:  The proof you are starting with is already complete.\n");
    } else {
      io_.print("Unknown step summary (from \"SHOW NEW_PROOF / UNKNOWN\"):\n");
      showNewProofUnknown();
    }
    if (db_.getMarkupFlag(s, kMarkupProofDiscouraged)) {
      io_.print(">>> ?Warning: Modification of this statement's proof is discouraged.\n");
    }
    pa_.processUndoStack(UndoAction::Init);
    clearCachedComp();
    pa_.processUndoStack(UndoAction::Push);
  }

  void handleUnify() {
    const long m = static_cast<long>(pa_.pip.proof.size());
    pa_.proofChangedFlag = false;
    if (cli_.cmdMatches("UNIFY STEP")) {
      const long s = static_cast<long>(val(cli_.fullArg[2]));
      if (s > m || s < 1) {
        io_.print("?The step must be in the range from 1 to %ld.\n", m);
        return;
      }
      pa_.interactiveUnifyStep(s - 1, 1);
      pa_.autoUnify(true);
      if (pa_.proofChangedFlag) {
        cli_.proofChanged = true;
        pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
      }
      return;
    }

    if (!cli_.switchPos("INTERACTIVE")) {
      pa_.autoUnify(true);
      if (!pa_.proofChangedFlag) {
        io_.print("No new unifications were made.\n");
      } else {
        io_.print("Steps were unified.  SHOW NEW_PROOF / NOT_UNIFIED to see any remaining.\n");
        cli_.proofChanged = true;
        pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
      }
    } else {
      bool anyPass = false;
      while (true) {
        pa_.proofChangedFlag = false;
        pa_.autoUnify(false);
        for (long s = m - 1; s >= 0; --s) {
          pa_.interactiveUnifyStep(s, 0);
        }
        pa_.autoUnify(true);
        if (!pa_.proofChangedFlag) {
          if (!anyPass) {
            io_.print("No new unifications were made.\n");
          } else {
            io_.print("Steps were unified.  SHOW NEW_PROOF / NOT_UNIFIED to see any remaining.\n");
            cli_.proofChanged = true;
            pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
          }
          break;
        }
        anyPass = true;
      }
    }
    showNewProofUnknown();
  }

  void handleMatch() {
    const long mePos = cli_.switchPos("MAX_ESSENTIAL_HYP");
    const long maxEssential =
        mePos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(mePos + 1)])) : -1;
    if (cli_.cmdMatches("MATCH STEP")) {
      const long s = static_cast<long>(val(cli_.fullArg[2]));
      const long m = static_cast<long>(pa_.pip.proof.size());
      if (s > m || s < 1) {
        io_.print("?The step must be in the range from 1 to %ld.\n", m);
        return;
      }
      if (pa_.pip.proof[static_cast<std::size_t>(s - 1)] != kProofUnknown) {
        io_.print("?Step %ld is already assigned.  Only unknown steps can be matched.\n", s);
        return;
      }
      pa_.interactiveMatch(s - 1, maxEssential);
      const long n = static_cast<long>(pa_.pip.proof.size());
      if (n != m) {
        if (s != m) {
          io_.printLongLine("Steps " + std::to_string(s) + ":" + std::to_string(m) +
                                " are now " + std::to_string(s - m + n) + ":" +
                                std::to_string(n) + ".",
                            "", " ");
        } else {
          io_.printLongLine("Step " + std::to_string(m) + " is now step " +
                                std::to_string(n) + ".",
                            "", " ");
        }
      }
      pa_.autoUnify(true);
      cli_.proofChanged = true;
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
      return;
    }

    const long m = static_cast<long>(pa_.pip.proof.size());
    long earliest = 0;
    pa_.proofChangedFlag = false;
    const bool essOnly = cli_.switchPos("ESSENTIAL") != 0;
    const std::vector<char> essFlags =
        essOnly ? db_.getEssential(pa_.pip.proof, io_) : std::vector<char>();
    for (long s = m; s > 0; --s) {
      if (pa_.pip.proof[static_cast<std::size_t>(s - 1)] != kProofUnknown) continue;
      if (essOnly && !essFlags[static_cast<std::size_t>(s - 1)]) continue;
      pa_.interactiveMatch(s - 1, maxEssential);
      if (pa_.proofChangedFlag) {
        earliest = s;
        pa_.proofChangedFlag = false;
      }
      io_.print("\n");
    }
    if (earliest) {
      pa_.proofChangedFlag = true;
      cli_.proofChanged = true;
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
      io_.print("Steps %ld and above have been renumbered.\n", earliest);
    }
    pa_.autoUnify(true);
  }

  void handleLet() {
    io_.errorCount = 0;
    const MathString expr = parser_.parseMathTokens(cli_.fullArg[4], db_.proveStatement);
    if (io_.errorCount != 0) {
      io_.errorCount = 0;
      return;
    }
    if (cli_.cmdMatches("LET VARIABLE")) {
      const std::string& target = cli_.fullArg[2];
      if (target.empty() || target[0] != '$') {
        io_.print("?The target variable must be of the form \"$<integer>\", e.g. \"$23\".\n");
        return;
      }
      const long n = static_cast<long>(val(std::string_view(target).substr(1)));
      if (n < 1 || n > pa_.pipDummyVars) {
        io_.print("?The target variable must be between $1 and $%ld.\n",
                  static_cast<long>(pa_.pipDummyVars));
        return;
      }
      pa_.replaceDummyVar(static_cast<TokenId>(n), expr);
      pa_.autoUnify(true);
      pa_.proofChangedFlag = true;
      cli_.proofChanged = true;
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
    } else if (cli_.cmdMatches("LET STEP")) {
      const long s = cmds_.getStepNum(cli_.fullArg[2], pa_.pip.proof, false);
      if (s == -1) return;
      if (!pa_.checkMStringMatch(expr, s - 1)) {
        io_.printLongLine("?Step " + std::to_string(s) + " cannot be unified with \"" +
                              db_.cvtMToString(expr) + "\".",
                          " ", " ");
        return;
      }
      pa_.pip.user[static_cast<std::size_t>(s - 1)] = expr;
      pa_.autoUnify(true);
      pa_.proofChangedFlag = true;
      cli_.proofChanged = true;
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
    }
    showNewProofUnknown();
  }

  void handleAssign() {
    const long s = cmds_.getStepNum(cli_.fullArg[1], pa_.pip.proof, false);
    if (s == -1) return;
    const bool overrideFlag = (cli_.switchPos("OVERRIDE") != 0) || !db_.globalDiscouragement;
    const StmtId k = cmds_.getStatementNum(cli_.fullArg[2], 1, db_.proveStatement,
                                           true, true, true, true, true, true);
    if (k == -1) return;
    if (db_.getMarkupFlag(k, kMarkupUsageDiscouraged)) {
      if (!overrideFlag) {
        io_.print(">>> ?Error: Attempt to assign a statement whose usage is discouraged.\n");
        io_.print(">>> Use ASSIGN ... / OVERRIDE if you really want to do this.\n");
        return;
      }
      io_.print(">>> ?Warning: You are assigning a statement whose usage is discouraged.\n");
    }
    const long m = static_cast<long>(pa_.pip.proof.size());
    if (pa_.pip.proof[static_cast<std::size_t>(s - 1)] != kProofUnknown) {
      io_.print("?Step %ld is already assigned.  You can only assign unknown steps.\n", s);
      return;
    }
    if (!pa_.checkStmtMatch(k, s - 1)) {
      io_.print("?Statement \"%s\" cannot be unified with step %ld.\n",
                stmtLabel(k).c_str(), s);
      return;
    }
    pa_.assignStatement(k, s - 1);
    const long n = static_cast<long>(pa_.pip.proof.size());
    pa_.autoUnify(true);
    if (cli_.switchPos("NO_UNIFY") == 0) {
      pa_.interactiveUnifyStep(s - m + n - 1, 2);
    }
    tex_.assignMathboxInfo();
    if (tex_.inDiffMathboxes(k, db_.proveStatement)) {
      io_.printLongLine("\"" + stmtLabel(k) + "\" is in the mathbox for " +
                            tex_.getMathboxUser(k) + ".",
                        "", " ");
    }
    showNewProofUnknown();
    pa_.proofChangedFlag = true;
    cli_.proofChanged = true;
    pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
  }

  void handleReplace() {
    const bool overrideFlag = (cli_.switchPos("OVERRIDE") != 0) || !db_.globalDiscouragement;
    const long step = cmds_.getStepNum(cli_.fullArg[1], pa_.pip.proof, false);
    if (step == -1) return;
    const StmtId stmt = cmds_.getStatementNum(cli_.fullArg[2], 1, db_.proveStatement,
                                              true, true, false, false, true, true);
    if (stmt == -1) return;
    if (db_.getMarkupFlag(stmt, kMarkupUsageDiscouraged)) {
      if (!overrideFlag) {
        io_.print(">>> ?Error: Attempt to assign a statement whose usage is discouraged.\n");
        io_.print(">>> Use REPLACE ... / OVERRIDE if you really want to do this.\n");
        return;
      }
      io_.print(">>> ?Warning: You are assigning a statement whose usage is discouraged.\n");
    }
    const long m = static_cast<long>(pa_.pip.proof.size());
    const bool hadUnknown =
        std::find(pa_.pip.proof.begin(), pa_.pip.proof.end(), kProofUnknown) !=
        pa_.pip.proof.end();
    if (!pa_.checkStmtMatch(stmt, step - 1)) {
      io_.print("?Statement \"%s\" cannot be unified with step %ld.\n",
                stmtLabel(stmt).c_str(), step);
      return;
    }
    const char dvIso = pa_.checkDummyVarIsolation(step - 1);
    const ProofString repl =
        pa_.replaceStatement(stmt, step - 1, db_.proveStatement, false, false, true, 1,
                             overrideFlag ? 1 : 0, true);
    if (repl.empty()) {
      io_.print("?Hypotheses of statement \"%s\" do not match known proof steps.\n",
                stmtLabel(stmt).c_str());
      return;
    }
    const long q = pa_.subproofLen(pa_.pip.proof, step - 1);
    pa_.deleteSubProof(step - 1);
    pa_.addSubProof(repl, step - q);
    pa_.assignKnownSubProofs();
    for (long j = 0; j < static_cast<long>(pa_.pip.proof.size()); ++j) {
      if (pa_.pip.source[static_cast<std::size_t>(j)].empty()) pa_.initStep(j);
    }
    pa_.autoUnify(hadUnknown);

    const long n = static_cast<long>(pa_.pip.proof.size());
    if (std::find(pa_.pip.proof.begin(), pa_.pip.proof.end(), kProofUnknown) !=
        pa_.pip.proof.end()) {
      if (m == n) {
        io_.print("Step %ld was replaced with statement %s.\n", step, stmtLabel(stmt).c_str());
      } else if (step != m) {
        io_.printLongLine("Step " + std::to_string(step) + " was replaced with statement " +
                              stmtLabel(stmt) + ".  Steps " + std::to_string(step) + ":" +
                              std::to_string(m) + " are now " + std::to_string(step - m + n) +
                              ":" + std::to_string(n) + ".",
                          "", " ");
      } else {
        io_.printLongLine("Step " + std::to_string(step) + " was replaced with statement " +
                              stmtLabel(stmt) + ".  Step " + std::to_string(m) +
                              " is now step " + std::to_string(n) + ".",
                          "", " ");
      }
    }
    pa_.proofChangedFlag = true;
    cli_.proofChanged = true;
    pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
    if (dvIso == 2) {
      io_.printLongLine("Assignments to shared working variables ($nn) are guesses.  If "
                        "incorrect, UNDO then assign them manually with LET "
                        "and try REPLACE again.",
                        "", " ");
    }
    showNewProofUnknown();
  }

  void handleImprove() {
    const long dPos = cli_.switchPos("DEPTH");
    const long improveDepth =
        dPos ? static_cast<long>(val(cli_.fullArg[static_cast<std::size_t>(dPos + 1)])) : 0;
    const bool noDistinct = cli_.switchPos("NO_DISTINCT") != 0;
    int searchAlg = 1;
    if (cli_.switchPos("1")) searchAlg = 1;
    if (cli_.switchPos("2")) searchAlg = 2;
    if (cli_.switchPos("3")) searchAlg = 3;
    const bool searchUnkSub = cli_.switchPos("SUBPROOFS") != 0;
    const bool mathboxFlag = cli_.switchPos("INCLUDE_MATHBOXES") != 0;
    tex_.assignMathboxInfo();
    const int overrideFlag = ((cli_.switchPos("OVERRIDE") != 0) || !db_.globalDiscouragement) ? 1 : 0;

    const long s = cmds_.getStepNum(cli_.fullArg[1], pa_.pip.proof, true);
    if (s == -1) return;

    if (s != 0) {
      const long m = static_cast<long>(pa_.pip.proof.size());
      const long q = pa_.subproofLen(pa_.pip.proof, s - 1);
      bool hasUnk = false;
      for (long idx = s - q; idx < s; ++idx) {
        if (pa_.pip.proof[static_cast<std::size_t>(idx)] == kProofUnknown) {
          hasUnk = true;
          break;
        }
      }
      if (!hasUnk) {
        io_.print("?Step %ld already has a proof and cannot be improved.\n", s);
        return;
      }
      const char dvIso = pa_.checkDummyVarIsolation(s - 1);
      if (dvIso == 2) {
        io_.print("?Step %ld target has shared dummy variables and cannot be improved.\n", s);
        return;
      }
      ProofString found;
      if (dvIso == 0) {
        found = pa_.proveFloating(pa_.pip.target[static_cast<std::size_t>(s - 1)],
                                  db_.proveStatement, improveDepth, s - 1, noDistinct,
                                  overrideFlag, mathboxFlag);
      }
      if (found.empty() && (searchAlg == 2 || searchAlg == 3)) {
        found = pa_.proveByReplacement(db_.proveStatement, s - 1, noDistinct, dvIso != 0,
                                       searchAlg == 3, improveDepth, overrideFlag, mathboxFlag);
      }
      if (found.empty()) {
        io_.print("A proof for step %ld was not found.\n", s);
        return;
      }
      if (q > 1) pa_.deleteSubProof(s - 1);
      pa_.addSubProof(found, s - q);
      pa_.assignKnownSteps(s - q, static_cast<long>(found.size()));
      const long n = static_cast<long>(pa_.pip.proof.size());
      if (m == n) {
        io_.print("A 1-step proof was found for step %ld.\n", s);
      } else if (s != m || q != 1) {
        io_.printLongLine("A " + std::to_string(n - m + 1) + "-step proof was found for step " +
                              std::to_string(s) + ".  Steps " + std::to_string(s) + ":" +
                              std::to_string(m) + " are now " +
                              std::to_string(s - q + 1 - m + n) + ":" + std::to_string(n) + ".",
                          "", " ");
      } else {
        io_.printLongLine("A " + std::to_string(n - m + 1) + "-step proof was found for step " +
                              std::to_string(s) + ".  Step " + std::to_string(m) +
                              " is now step " + std::to_string(n) + ".",
                          "", " ");
      }
      pa_.autoUnify(true);
      cli_.proofChanged = true;
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
      showNewProofUnknown();
      return;
    }

    if (std::find(pa_.pip.proof.begin(), pa_.pip.proof.end(), kProofUnknown) ==
        pa_.pip.proof.end()) {
      io_.print("The proof is already complete.\n");
      return;
    }

    long earliest = 0;
    pa_.proofChangedFlag = false;
    for (int iter = 1; iter <= 4; ++iter) {
      if (iter == 1 && (searchAlg == 2 || searchAlg == 3)) {
        io_.print("Pass 1:  Trying to match cut-free statements...\n");
      }
      if (iter == 2) {
        io_.print(searchAlg == 2
                      ? "Pass 2:  Trying to match all statements...\n"
                      : "Pass 2:  Trying to match all statements, with cut-free hypothesis matches...\n");
      }
      if (iter == 3 && searchUnkSub) {
        io_.print("Pass 3:  Trying to replace incomplete subproofs...\n");
      }
      if (iter == 4) {
        io_.print(searchUnkSub ? "Pass 4:  Repeating pass 1...\n"
                               : "Pass 3:  Repeating pass 1...\n");
      }
      if (iter == 3 && !searchUnkSub) continue;

      const long m = static_cast<long>(pa_.pip.proof.size());
      for (long step = m; step > 0; --step) {
        const auto sIdx = static_cast<std::size_t>(step - 1);
        const bool isUnk = (pa_.pip.proof[sIdx] == kProofUnknown);
        if ((iter == 1 || searchAlg == 1) && !isUnk &&
            pa_.pip.target[sIdx] == pa_.pip.source[sIdx]) {
          continue;
        }
        const long q = pa_.subproofLen(pa_.pip.proof, step - 1);
        bool hasUnk = false;
        for (long idx = step - q; idx < step; ++idx) {
          if (pa_.pip.proof[static_cast<std::size_t>(idx)] == kProofUnknown) {
            hasUnk = true;
            break;
          }
        }
        if (!hasUnk) continue;
        const char dvIso = pa_.checkDummyVarIsolation(step - 1);
        if (dvIso == 2) continue;

        ProofString found;
        if (dvIso == 0 && (iter == 1 || iter == 4)) {
          found = pa_.proveFloating(pa_.pip.target[sIdx], db_.proveStatement,
                                    improveDepth, step - 1, noDistinct, overrideFlag,
                                    mathboxFlag);
        }
        if (found.empty() && (searchAlg == 2 || searchAlg == 3) &&
            ((iter == 2 && isUnk) || (iter == 3 && !isUnk))) {
          found = pa_.proveByReplacement(db_.proveStatement, step - 1, noDistinct,
                                         dvIso != 0, searchAlg == 3, improveDepth,
                                         overrideFlag, mathboxFlag);
        }
        if (found.empty()) continue;

        if (q > 1) pa_.deleteSubProof(step - 1);
        pa_.addSubProof(found, step - q);
        pa_.assignKnownSteps(step - q, static_cast<long>(found.size()));
        io_.print("A proof of length %ld was found for step %ld.\n",
                  static_cast<long>(found.size()), step);
        earliest = step - q + 1;
        pa_.proofChangedFlag = true;
        step = step - q + 1;
      }

      if (pa_.proofChangedFlag) pa_.autoUnify(false);
      if (!pa_.proofChangedFlag && ((iter == 2 && !searchUnkSub) || iter == 3 || searchAlg == 1)) {
        io_.print("No new subproofs were found.\n");
        break;
      }
      if (pa_.proofChangedFlag) cli_.proofChanged = true;
      if (std::find(pa_.pip.proof.begin(), pa_.pip.proof.end(), kProofUnknown) ==
          pa_.pip.proof.end()) {
        break;
      }
      if (searchAlg == 1) break;
    }

    if (pa_.proofChangedFlag) {
      if (earliest > 0) io_.print("Steps %ld and above have been renumbered.\n", earliest);
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
    }
    if (std::find(pa_.pip.proof.begin(), pa_.pip.proof.end(), kProofUnknown) ==
        pa_.pip.proof.end()) {
      pa_.autoUnify(true);
    }
    if (pa_.proofChangedFlag) showNewProofUnknown();
  }

  bool formatAndSaveCompressedProof(StmtId outStmt, const ProofString& pf,
                                    const std::string& compProof, bool updateAxTrace,
                                    uint64_t* outShrunkP0 = nullptr,
                                    uint64_t* outShrunkP1 = nullptr) {
    if (outShrunkP0) *outShrunkP0 = 0;
    if (outShrunkP1) *outShrunkP1 = 0;
    const long indent = 2 + db_.getSourceIndentation(outStmt);
    if (!io_.printString.empty()) io_.bug(1114);
    io_.printString.clear();
    io_.outputToString = true;
    const std::string pad(static_cast<std::size_t>(indent), ' ');
    io_.printLongLine(pad + compProof + " $.", pad, "& ");

    if (std::find(pf.begin(), pf.end(), kProofUnknown) == pf.end()) {
      const std::string contrib = db_.getContrib(outStmt, kGcContributor, io_);
      if (contrib.empty()) {
        std::string d1, d2;
        db_.getProofDate(outStmt, d1, d2);
        std::string revDate;
        if (!d2.empty()) {
          revDate = d1;
          d1 = d2;
        }
        if (d1.empty()) d1 = currentDate();
        std::string tag = "\n" + std::string(static_cast<std::size_t>(indent + 1), ' ') +
                          "(Contributed by " + db_.contributorName + ", " + d1 + ".) ";
        if (!revDate.empty()) {
          tag += "\n" + std::string(static_cast<std::size_t>(indent + 1), ' ') +
                 "(Revised by " + std::string(kDefaultContributor) + ", " + revDate + ".) ";
        }
        StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(outStmt)];
        std::string labelSec(meta.labelSection.view(db_.sourceBuf));
        const std::size_t endCmt = labelSec.rfind("$)");
        if (endCmt != std::string::npos) {
          labelSec.insert(endCmt, tag);
          meta.labelSection.setOwned(std::move(labelSec));
          (void)db_.getContrib(outStmt, kGcResetStmt, io_);
        }
      }
    }

    db_.sourceChanged = true;
    std::string saved = "\n" + io_.printString;
    io_.printString.clear();
    io_.outputToString = false;
    if (!endsWith(saved, " $.\n")) io_.bug(1128);
    saved.resize(saved.size() - 3);
    db_.stmtMeta[static_cast<std::size_t>(outStmt)].proofSection.setOwned(std::move(saved));
    db_.invalidateUsageIndex();
    if (updateAxTrace && db_.axiomTraceIndex().ready) {
      return db_.updateAxiomTraceForStmt(outStmt, pf, io_, outShrunkP0, outShrunkP1);
    }
    return false;
  }

  struct MinimizeOptions {
    std::string candPattern;
    std::string exceptList;
    std::string allowList;
    std::string noNewList;
    std::string forbidList;
    bool verbose = false;
    bool mayGrow = false;
    bool mathboxFlag = false;
    bool overrideFlag = false;
    bool matchAll = false;
    bool hasWild = false;
    bool emitHeader = true;
    bool allowInnerParallel = true;
    std::size_t maxInnerWorkers = 0;  // 0 = hardware_concurrency
    bool isOuterWorker = false;
    bool useFastAxiomTrace = false;
    bool useFastForbid = false;
    const std::vector<uint8_t>* usesForbid = nullptr;
  };

  struct MinimizeResult {
    bool changed = false;
    bool origCompReady = false;
    long origCompLen = 0;
    long finalCompLen = 0;
    long origSteps = 0;
    long finalSteps = 0;
    std::string finalComp;
    int prntStatus = 0;
    bool hadAxiomReject = false;
    bool hadForbidReject = false;
    bool needsSerialFallback = false;
    uint64_t rejAxP0 = 0;
    uint64_t rejAxP1 = 0;
    uint64_t targetAxP0 = 0;
    uint64_t targetAxP1 = 0;
    std::vector<StmtId> rejAxCands;
  };

  void minimizeSingleTheorem(ProofAssistant& pa, Verifier& ver, Unifier& unif, ConsoleIO& io,
                             StmtId proveStmt, const MinimizeOptions& opts, MinimizeResult& out) {
    out = MinimizeResult{};
    int prntStatus = 0;
    const bool verbose = opts.verbose;
    const bool mayGrow = opts.mayGrow;
    const std::string& allowList = opts.allowList;
    const std::string& noNewList = opts.noNewList;
    const std::string& forbidList = opts.forbidList;
    const std::string& exceptList = opts.exceptList;
    const std::string& candPattern = opts.candPattern;
    const bool mathboxFlag = opts.mathboxFlag;
    const bool overrideFlag = opts.overrideFlag;
    const bool hasWild = opts.hasWild;
    const bool matchAll = opts.matchAll;

    const StmtId prevOverride = pa.activeProveStmt();
    pa.setProveStmtOverride(proveStmt);
    struct OverrideGuard {
      ProofAssistant& pa;
      StmtId prev;
      ~OverrideGuard() { pa.setProveStmtOverride(prev); }
    } overrideGuard{pa, prevOverride};

    pa.proofChangedFlag = false;
    if (!opts.isOuterWorker) tex_.assignMathboxInfo();
    StmtId thisMathboxStart = tex_.mathboxStmt;
    if (proveStmt > tex_.mathboxStmt) {
      const long mbNum = tex_.getMathboxNum(proveStmt);
      if (mbNum <= 0) io.bug(1116);
      thisMathboxStart = tex_.mathboxStart[static_cast<std::size_t>(mbNum - 1)];
    }

    const ProofString origProof = pa.pip.proof;
    ProofInProgress saveOrig;
    bool saveOrigReady = false;
    out.origSteps = static_cast<long>(origProof.size());
    std::shared_ptr<const PipIndex> origPipIdx;
    ProofInProgress save1stPass;
    bool origCompReady = false;
    std::string origComp;
    std::string curComp;
    std::string forwardComp;
    long origCompLen = 0;
    long oldCompLen = 0;
    long forwardCompLen = 0;
    long forwardLen = 0;
    auto ensureOrigComp = [&]() {
      if (origCompReady) return;
      origComp = compressProof(db_, squishProof(db_, origProof, io), proveStmt, false, io);
      origCompLen = static_cast<long>(origComp.size());
      oldCompLen = origCompLen;
      curComp = origComp;
      origCompReady = true;
    };
    std::vector<uint8_t> traceProofFlags;
    std::vector<uint8_t> traceTrialFlags;
    std::vector<StmtId> dummyUnproved;

    const bool useFastAxiomTrace = opts.useFastAxiomTrace;
    std::vector<uint64_t> targetAxWords;
    uint64_t targetAxP0 = 0, targetAxP1 = 0;
    if (useFastAxiomTrace) {
      db_.computeProofAxiomBits(origProof, targetAxWords, targetAxP0, targetAxP1, io);
      out.targetAxP0 = targetAxP0;
      out.targetAxP1 = targetAxP1;
    }
    const bool useFastForbid = opts.useFastForbid && opts.usesForbid != nullptr;
    static const std::vector<uint8_t> kEmptyForbid;
    const std::vector<uint8_t>& usesForbid = useFastForbid ? *opts.usesForbid : kEmptyForbid;
    if (opts.isOuterWorker && (!useFastAxiomTrace || (!forbidList.empty() && !useFastForbid))) {
      out.needsSerialFallback = true;
      return;
    }

    pa.setProveFloatMemo(true, proveStmt);
    struct MemoGuard {
      ProofAssistant& pa;
      ~MemoGuard() { pa.setProveFloatMemo(false, 0); }
    } memoGuard{pa};

    if (opts.emitHeader) {
      io.print("Bytes refer to compressed proof size, steps to uncompressed length.\n");
    }

    auto verifyTrialDisjoint = [&](const std::string& compProof) -> bool {
      SectionSlice saved = db_.stmtMeta[static_cast<std::size_t>(proveStmt)].proofSection;
      db_.stmtMeta[static_cast<std::size_t>(proveStmt)].proofSection.setOwned(" " + compProof + " $.");
      db_.invalidateUsageIndex();
      io_.outputToString = true;
      io_.printString.clear();
      parser_.parseProof(proveStmt);
      verifier_.verifyProof(proveStmt);
      const bool severe = db_.wrkProof.errorSeverity > 1;
      const bool hasDv = io_.printString.find("There is a disjoint variable ($d) violation") !=
                         std::string::npos;
      io_.outputToString = false;
      io_.printString.clear();
      verifier_.cleanWrkProof();
      db_.stmtMeta[static_cast<std::size_t>(proveStmt)].proofSection = std::move(saved);
      return !severe && !hasDv;
    };

    for (int pass = 1; pass <= 2; ++pass) {
      bool forwFlag = true;
      if (pass == 1) {
        if (hasWild) io.print("Scanning forward through statements...\n");
        forwFlag = true;
      } else {
        if (mayGrow || !pa.proofChangedFlag || !hasWild) break;
        io.print("Scanning backward through statements...\n");
        forwFlag = false;
        save1stPass = pa.pip;
        forwardLen = static_cast<long>(pa.pip.proof.size());
        forwardCompLen = oldCompLen;
        forwardComp = curComp;
        curComp = origComp;
        pa.pip = saveOrig;
        if (origPipIdx) {
          pa.restorePipIndexSnapshot(origPipIdx);
        } else {
          pa.invalidatePipIndex();
        }
      }

      ProofInProgress saveRevert;
      bool saveRevertValid = false;
      std::shared_ptr<const PipIndex> saveRevertPipIdx;
      oldCompLen = origCompLen;

      const unsigned int hw = std::thread::hardware_concurrency();
      const std::size_t defaultWorkers = hw > 0 ? static_cast<std::size_t>(hw) : 1;
      const std::size_t numWorkers =
          opts.maxInnerWorkers > 0 ? opts.maxInnerWorkers : defaultWorkers;
      const bool useParallel =
          opts.allowInnerParallel && hasWild && !mayGrow &&
          numWorkers > 1 && pa.pip.proof.size() >= 64;

      auto passesNonAxFilters = [&](StmtId k) -> bool {
        if (!mathboxFlag && k >= tex_.mathboxStmt && k < thisMathboxStart) return false;
        const char t = db_.statements[static_cast<std::size_t>(k)].type;
        if (t != kStmtP && t != kStmtA) return false;
        const std::string& kLbl = stmtLabel(k);
        if (!matchAll && !db_.matchesLabelList(kLbl, candPattern)) return false;
        if (!exceptList.empty() && db_.matchesLabelList(kLbl, exceptList)) return false;
        if (!forbidList.empty() && db_.matchesLabelList(kLbl, forbidList)) return false;
        if (!overrideFlag && db_.getMarkupFlag(k, kMarkupUsageDiscouraged)) return false;
        return true;
      };

      auto isEligible = [&](StmtId k, char& outType) -> bool {
        if (!passesNonAxFilters(k)) return false;
        const char t = db_.statements[static_cast<std::size_t>(k)].type;
        if (useFastForbid && t == kStmtP && usesForbid[static_cast<std::size_t>(k)]) {
          out.hadForbidReject = true;
          return false;
        }
        if (useFastAxiomTrace && !db_.candidateAxiomsOk(k, targetAxWords, targetAxP0, targetAxP1)) {
          out.hadAxiomReject = true;
          if (opts.isOuterWorker) {
            out.rejAxCands.push_back(k);
            uint64_t m0 = 0, m1 = 0;
            if (db_.candidateMissingAxiomProj2(k, targetAxP0, targetAxP1, m0, m1)) {
              out.rejAxP0 |= m0;
              out.rejAxP1 |= m1;
            }
          }
          return false;
        }
        outType = t;
        return true;
      };

      const StmtId kStart = forwFlag ? 1 : (proveStmt - 1);
      const StmtId kEnd = forwFlag ? proveStmt : 0;
      const StmtId kStep = forwFlag ? 1 : -1;
      auto inRange = [&](StmtId k) noexcept {
        return forwFlag ? (k < kEnd) : (k > kEnd);
      };

      const bool exactLabelList =
          !db_.hasDuplicateLabels &&
          candPattern.find_first_of("*?~%") == std::string::npos;

      // Pre-collect eligible candidates for the pass when running in parallel or exact-label mode.
      std::vector<StmtId> eligible;
      std::size_t eligPos = 0;
      std::vector<std::unique_ptr<MinimizeWorker>> workers;
      std::vector<ProofAssistant::MinimizeHit> workerHits;
      bool workersSynced = false;

      // Persistent thread pool (keeps glibc tcache hot across hits and batches).
      struct MinPool {
        std::vector<std::thread> threads;
        std::mutex mu;
        std::condition_variable cvStart;
        std::condition_variable cvDone;
        uint64_t epoch = 0;
        std::size_t doneCount = 0;
        std::size_t activeWorkers = 0;
        bool stop = false;
        const std::vector<StmtId>* cands = nullptr;
        std::size_t startIdx = 0;
        StmtId targetStmt = 0;
        std::atomic<std::size_t> nextIdx{0};
        std::atomic<std::size_t> earliestHit{0};
        std::atomic<std::size_t> hitWorker{0};
        std::vector<std::unique_ptr<MinimizeWorker>>* workers = nullptr;
        std::vector<ProofAssistant::MinimizeHit>* hits = nullptr;

        ~MinPool() {
          {
            std::lock_guard<std::mutex> lk(mu);
            stop = true;
            ++epoch;
          }
          cvStart.notify_all();
          for (std::thread& th : threads) {
            if (th.joinable()) th.join();
          }
        }

        void start(std::size_t nW) {
          threads.reserve(nW);
          for (std::size_t wi = 0; wi < nW; ++wi) {
            threads.emplace_back([this, wi]() {
              uint64_t myEpoch = 0;
              for (;;) {
                std::unique_lock<std::mutex> lk(mu);
                cvStart.wait(lk, [&]() { return epoch != myEpoch; });
                myEpoch = epoch;
                if (stop) return;
                if (wi >= activeWorkers) {
                  continue;
                }
                const auto& candVec = *cands;
                const std::size_t total = candVec.size();
                const StmtId tgt = targetStmt;
                MinimizeWorker& w = *(*workers)[wi];
                ProofAssistant::MinimizeHit& myHit = (*hits)[wi];
                lk.unlock();

                for (;;) {
                  const std::size_t idx = nextIdx.fetch_add(1, std::memory_order_relaxed);
                  if (idx >= total || idx >= earliestHit.load(std::memory_order_acquire)) break;
                  const StmtId cand = candVec[idx];
                  ProofAssistant::MinimizeHit localHit;
                  if (w.screenCandidate(cand, tgt, &localHit)) {
                    std::size_t cur = earliestHit.load(std::memory_order_relaxed);
                    while (idx < cur &&
                           !earliestHit.compare_exchange_weak(
                               cur, idx, std::memory_order_acq_rel, std::memory_order_relaxed)) {
                    }
                    if (idx == earliestHit.load(std::memory_order_acquire)) {
                      // Store hit safely under mutex so winning worker preserves it.
                      std::lock_guard<std::mutex> hlk(mu);
                      if (idx == earliestHit.load(std::memory_order_relaxed)) {
                        myHit = std::move(localHit);
                        hitWorker.store(wi, std::memory_order_relaxed);
                      }
                    }
                    break;
                  }
                }

                {
                  std::lock_guard<std::mutex> dlk(mu);
                  if (++doneCount == activeWorkers) {
                    cvDone.notify_one();
                  }
                }
              }
            });
          }
        }

        std::size_t run(const std::vector<StmtId>& candVec, std::size_t start, StmtId tgt,
                        std::size_t nW, std::vector<std::unique_ptr<MinimizeWorker>>& ws,
                        std::vector<ProofAssistant::MinimizeHit>& hs) {
          const std::size_t total = candVec.size();
          for (auto& h : hs) h.clear();
          {
            std::lock_guard<std::mutex> lk(mu);
            cands = &candVec;
            startIdx = start;
            targetStmt = tgt;
            activeWorkers = nW;
            doneCount = 0;
            workers = &ws;
            hits = &hs;
            nextIdx.store(start, std::memory_order_relaxed);
            earliestHit.store(total, std::memory_order_relaxed);
            hitWorker.store(nW, std::memory_order_relaxed);
            ++epoch;
          }
          cvStart.notify_all();
          std::unique_lock<std::mutex> lk(mu);
          cvDone.wait(lk, [&]() { return doneCount == activeWorkers; });
          return earliestHit.load(std::memory_order_acquire);
        }
      };

      std::unique_ptr<MinPool> pool;
      if (exactLabelList) {
        const long nEntries = numEntries(candPattern);
        eligible.reserve(static_cast<std::size_t>(nEntries));
        for (long ei = 1; ei <= nEntries; ++ei) {
          const std::string_view name = entryView(ei, candPattern);
          const StmtId sk = db_.lookupLabel(name);
          if (sk < 1 || sk >= proveStmt) continue;
          char tmpT = 0;
          if (isEligible(sk, tmpT)) eligible.push_back(sk);
        }
        if (forwFlag) {
          std::sort(eligible.begin(), eligible.end());
        } else {
          std::sort(eligible.begin(), eligible.end(), std::greater<StmtId>());
        }
        eligible.erase(std::unique(eligible.begin(), eligible.end()), eligible.end());
      }
      const bool useEligibleList = exactLabelList || useParallel || (hasWild && !mayGrow && !db_.hasDuplicateLabels);
      bool useCandIndex = false;
      std::vector<uint8_t> candHasCon;
      std::vector<uint8_t> candHasHypCon;
      uint64_t candConclMask = 0;
      uint64_t candDepthMask = 0;
      uint64_t candHypMask = 0;
      std::vector<int32_t> candBucketMaxSl;
      std::vector<uint32_t> candActiveBuckets;
      std::vector<uint16_t> candDepthBuf;
      std::vector<int32_t> candUidMaxSl;
      const auto& bcRef = unif.bracketClassRef();
      bool bmOn = false;

      auto scanTargetKeys = [&](bool& outExpanded) {
        outExpanded = false;
        const auto& ci = db_.minimizeCandIndex();
        const PipIndex& pidx = *pa.pipIdxSnapshot();
        const std::size_t nToks = static_cast<std::size_t>(db_.numMathTokens);
        const uint8_t* isVar = db_.tokenIsVar.data();
        const std::size_t isVarSz = db_.tokenIsVar.size();
        auto isCon = [&](TokenId tok) noexcept {
          if (tok < 0 || static_cast<std::size_t>(tok) >= nToks) return false;
          const std::size_t ut = static_cast<std::size_t>(tok);
          return ut < isVarSz ? (isVar[ut] == 0) : (db_.mathTokens[ut].tokenType == kTokCon);
        };
        if (candHasCon.size() != nToks) {
          candHasCon.assign(nToks, 0);
          candHasHypCon.assign(nToks, 0);
          candBucketMaxSl.assign(ci.buckets.size(), -1);
          candActiveBuckets.clear();
          candConclMask = 0;
          candDepthMask = 0;
          candHypMask = 0;
          outExpanded = true;
        }
        const std::size_t numU = pidx.uniqueRepStep.size();
        candUidMaxSl.assign(numU, 0);
        for (std::size_t step = 0; step < pa.pip.proof.size(); ++step) {
          if (pidx.stepHasDummy[step]) continue;
          const int32_t uid = pidx.stepUniqueId[step];
          if (uid < 0) continue;
          const int32_t sl = static_cast<int32_t>(pidx.stepSublen[step]);
          if (sl > candUidMaxSl[static_cast<std::size_t>(uid)]) {
            candUidMaxSl[static_cast<std::size_t>(uid)] = sl;
          }
        }
        for (std::size_t uid = 0; uid < numU; ++uid) {
          const int32_t slen = candUidMaxSl[uid];
          if (slen == 0) continue;
          const std::span<const TokenId> tgt =
              pa.pip.target[static_cast<std::size_t>(pidx.uniqueRepStep[uid])];
          Database::computeBracketDepths(tgt, bcRef, bmOn, candDepthBuf);
          for (std::size_t i = 0; i < tgt.size(); ++i) {
            const TokenId tok = tgt[i];
            if (!isCon(tok)) continue;
            const std::size_t ut = static_cast<std::size_t>(tok);
            if (!candHasCon[ut]) {
              candHasCon[ut] = 1;
              outExpanded = true;
            }
            if (!candHasHypCon[ut]) {
              candHasHypCon[ut] = 1;
              outExpanded = true;
            }
            const uint64_t bit = uint64_t{1} << (static_cast<uint64_t>(tok) & 63U);
            candConclMask |= bit;
            candHypMask |= bit;
            const uint16_t d = candDepthBuf[i];
            if (d != Database::kDepthUnknown) {
              if (bmOn) candDepthMask |= Database::hashConDepthBit(tok, d);
              auto it = ci.keyToBucket.find(Database::packConDepthKey(tok, d));
              if (it != ci.keyToBucket.end()) {
                const uint32_t bid = it->second;
                if (candBucketMaxSl[bid] < 0) {
                  candActiveBuckets.push_back(bid);
                  candBucketMaxSl[bid] = slen;
                  outExpanded = true;
                } else if (slen > candBucketMaxSl[bid]) {
                  candBucketMaxSl[bid] = slen;
                  outExpanded = true;
                }
              }
            }
          }
        }
        for (StmtId h : db_.reqHypSpan(proveStmt)) {
          const auto hms = db_.mathSpan(h);
          Database::computeBracketDepths(hms, bcRef, bmOn, candDepthBuf);
          for (std::size_t i = 0; i < hms.size(); ++i) {
            const TokenId tok = hms[i];
            if (!isCon(tok)) continue;
            const std::size_t ut = static_cast<std::size_t>(tok);
            candHasHypCon[ut] = 1;
            candHypMask |= uint64_t{1} << (static_cast<uint64_t>(tok) & 63U);
            const uint16_t d = candDepthBuf[i];
            if (d != Database::kDepthUnknown) {
              auto it = ci.keyToBucket.find(Database::packConDepthKey(tok, d));
              if (it != ci.keyToBucket.end()) {
                const uint32_t bid = it->second;
                if (candBucketMaxSl[bid] < 0) {
                  candActiveBuckets.push_back(bid);
                  candBucketMaxSl[bid] = 0;
                  outExpanded = true;
                }
              }
            }
          }
        }
      };

      auto fillFromCandIndex = [&](StmtId afterStmt, bool useAfter, std::vector<StmtId>& outCands) {
        const auto& ci = db_.minimizeCandIndex();
        const TokenId* consData = ci.consPool.data();
        outCands.clear();
        auto checkEntry = [&](const Database::CandEntry& e, int32_t bMaxSl) {
          if (e.stmt >= proveStmt) return;
          if (useAfter) {
            if (forwFlag ? (e.stmt <= afterStmt) : (e.stmt >= afterStmt)) return;
          }
          if (!e.keyFromEHyp && bMaxSl <= static_cast<int32_t>(e.minReplLen)) return;
          if (e.rareCon2 >= 0 && !candHasCon[static_cast<std::size_t>(e.rareCon2)]) return;
          if (e.rareECon >= 0 && !candHasHypCon[static_cast<std::size_t>(e.rareECon)]) return;
          if ((e.conclMask & ~candConclMask) != 0) return;
          if (bmOn && (e.depthConclMask & ~candDepthMask) != 0) return;
          if ((e.eHypMask & ~candHypMask) != 0) return;
          for (uint16_t i = 0; i < e.conclConsLen; ++i) {
            if (!candHasCon[static_cast<std::size_t>(consData[e.conclConsOff + i])]) return;
          }
          for (uint16_t i = 0; i < e.eHypConsLen; ++i) {
            if (!candHasHypCon[static_cast<std::size_t>(consData[e.eHypConsOff + i])]) return;
          }
          if (useFastAxiomTrace &&
              !db_.candidateAxiomsOk(e.stmt, targetAxWords, targetAxP0, targetAxP1)) {
            if (passesNonAxFilters(e.stmt)) {
              out.hadAxiomReject = true;
              if (opts.isOuterWorker) {
                out.rejAxCands.push_back(e.stmt);
                uint64_t m0 = 0, m1 = 0;
                if (db_.candidateMissingAxiomProj2(e.stmt, targetAxP0, targetAxP1, m0, m1)) {
                  out.rejAxP0 |= m0;
                  out.rejAxP1 |= m1;
                }
              }
            }
            return;
          }
          char tmpT = 0;
          if (!isEligible(e.stmt, tmpT)) return;
          outCands.push_back(e.stmt);
        };
        for (uint32_t bid : candActiveBuckets) {
          const int32_t bMaxSl = candBucketMaxSl[bid];
          for (const auto& e : ci.buckets[bid]) {
            if (e.stmt >= proveStmt) break;
            checkEntry(e, bMaxSl);
          }
        }
        for (const auto& e : ci.fallback) {
          if (e.stmt >= proveStmt) break;
          checkEntry(e, INT32_MAX);
        }
        if (forwFlag) {
          std::sort(outCands.begin(), outCands.end());
        } else {
          std::sort(outCands.begin(), outCands.end(), std::greater<StmtId>());
        }
      };

      if (!exactLabelList && hasWild && !mayGrow && !db_.hasDuplicateLabels) {
        if (!opts.isOuterWorker) {
          db_.ensureAssertionIndex();
          unif.ensureConstAndBracketCaches();
          unif.ensureBracketClass();
          bmOn = unif.bracketMatchOn();
          db_.ensureMinimizeCandIndex(unif.bracketClassRef(), bmOn);
        } else {
          bmOn = unif.bracketMatchOn();
        }
        pa.ensurePipIndex();
        if (pass == 1 && !origPipIdx && !pa.proofChangedFlag) {
          origPipIdx = pa.pipIdxSnapshot();
        }
        if (pa.pipIdxSnapshot() && pa.pipIdxSnapshot()->dummySteps.empty()) {
          useCandIndex = true;
          bool dummyExp = false;
          scanTargetKeys(dummyExp);
          fillFromCandIndex(0, false, eligible);
          if (eligible.empty() && prntStatus == 0) {
            for (StmtId sk = 1; sk < proveStmt; ++sk) {
              char tmpT = 0;
              if (isEligible(sk, tmpT)) {
                prntStatus = 1;
                break;
              }
            }
          }
        }
      }
      if (!exactLabelList && !useCandIndex && useEligibleList) {
        eligible.reserve(static_cast<std::size_t>(proveStmt) / 3);
        for (StmtId sk = kStart; inRange(sk); sk += kStep) {
          char tmpT = 0;
          if (isEligible(sk, tmpT)) eligible.push_back(sk);
        }
      }
      if (useParallel && eligible.size() >= 8) {
        workers.resize(numWorkers);
        workerHits.resize(numWorkers);
        db_.ensureAssertionIndex();
        unif.ensureConstAndBracketCaches();
        unif.ensureBracketClass();
        pool = std::make_unique<MinPool>();
        pool->start(numWorkers);
      }

      const bool tinyExactSkip = exactLabelList && !mayGrow && eligible.size() <= 4;

      for (StmtId k = kStart; inRange(k);) {
        char t = 0;
        ProofAssistant::MinimizeHit firstHit;
        if (useEligibleList) {
          if (eligPos >= eligible.size()) break;
          if (prntStatus == 0) prntStatus = 1;
          if (useParallel && pool && pa.pip.proof.size() >= 64 &&
              (eligible.size() - eligPos) >= 8) {
            db_.ensureAssertionIndex();
            const long needDummies = db_.maxAssertionReqVars() + pa.pipDummyVars;
            if (needDummies > db_.dummyVars) {
              pa.declareDummyVars(static_cast<TokenId>(needDummies - db_.dummyVars));
              workersSynced = false;
            }
            unif.ensureConstAndBracketCaches();
            unif.ensureBracketClass();
            pa.ensurePipIndex();
            if (pass == 1 && !origPipIdx && !pa.proofChangedFlag) {
              origPipIdx = pa.pipIdxSnapshot();
            }
            if (!workersSynced) {
              for (std::size_t wi = 0; wi < numWorkers; ++wi) {
                if (!workers[wi]) {
                  workers[wi] = pa.makeMinimizeWorker();
                } else {
                  workers[wi]->syncFrom(pa);
                }
              }
              workersSynced = true;
            }

            const std::size_t rem = eligible.size() - eligPos;
            const std::size_t nW = std::min(numWorkers, rem);
            const std::size_t hit = pool->run(eligible, eligPos, proveStmt, nW, workers, workerHits);
            if (hit >= eligible.size()) {
              break;
            }
            k = eligible[hit];
            eligPos = hit + 1;
            const std::size_t hwIdx = pool->hitWorker.load(std::memory_order_relaxed);
            if (hwIdx < nW && workerHits[hwIdx].valid) {
              firstHit = std::move(workerHits[hwIdx]);
            }
          } else {
            k = eligible[eligPos++];
          }
          t = db_.statements[static_cast<std::size_t>(k)].type;
          if (tinyExactSkip &&
              static_cast<long>(pa.pip.proof.size()) <=
                  1 + static_cast<long>(db_.reqHypSpan(k).size())) {
            continue;
          }
        } else {
          if (!isEligible(k, t)) {
            k += kStep;
            continue;
          }
          if (prntStatus == 0) prntStatus = 1;
        }
        const std::string& kLbl = stmtLabel(k);

        std::vector<ProofAssistant::MinimizeEdit> firstBatch;
        if (!firstHit.valid) {
          if (!mayGrow && !useParallel) {
            pa.ensurePipIndex();
            if (pa.pipIdxSnapshot() && pa.pipIdxSnapshot()->dummySteps.empty()) {
              if (!pa.findMinimizeBatch(k, proveStmt, firstBatch)) {
                if (opts.isOuterWorker && pa.takeWorkerNeedsFallback()) {
                  out.needsSerialFallback = true;
                  return;
                }
                k += kStep;
                continue;
              }
              if (opts.isOuterWorker && pa.takeWorkerNeedsFallback()) {
                out.needsSerialFallback = true;
                return;
              }
            } else {
              if (!pa.findMinimizeStep(k, proveStmt, false,
                                       firstHit.step, firstHit.sublen, firstHit.newSub)) {
                if (opts.isOuterWorker && pa.takeWorkerNeedsFallback()) {
                  out.needsSerialFallback = true;
                  return;
                }
                k += kStep;
                continue;
              }
              if (opts.isOuterWorker && pa.takeWorkerNeedsFallback()) {
                out.needsSerialFallback = true;
                return;
              }
              firstHit.valid = true;
            }
          } else {
            if (!pa.findMinimizeStep(k, proveStmt, mayGrow,
                                     firstHit.step, firstHit.sublen, firstHit.newSub)) {
              if (opts.isOuterWorker && pa.takeWorkerNeedsFallback()) {
                out.needsSerialFallback = true;
                return;
              }
              k += kStep;
              continue;
            }
            if (opts.isOuterWorker && pa.takeWorkerNeedsFallback()) {
              out.needsSerialFallback = true;
              return;
            }
            firstHit.valid = true;
          }
        }
        if (!saveOrigReady) {
          saveOrig = pa.pip;
          saveOrigReady = true;
        }
        if (!saveRevertValid) {
          saveRevert = pa.pip;
          saveRevertValid = true;
          saveRevertPipIdx = pa.pipIdxSnapshot();
        }
        const long m = static_cast<long>(pa.pip.proof.size());
        // MAY_GROW can replace a subproof with different steps of the same
        // length, so only that path needs the before-image. The default path
        // commits a replacement only when the subproof gets shorter.
        ProofString beforePf;
        if (mayGrow) beforePf = pa.pip.proof;
        const bool changed =
            !firstBatch.empty()
                ? pa.minimizeProofWithBatch(k, proveStmt, firstBatch)
                : pa.minimizeProof(k, proveStmt, mayGrow, firstHit.valid ? &firstHit : nullptr);
        if (opts.isOuterWorker && pa.takeWorkerNeedsFallback()) {
          out.needsSerialFallback = true;
          return;
        }
        const long n = static_cast<long>(pa.pip.proof.size());
        if (!changed || (mayGrow && pa.pip.proof == beforePf)) {
          k += kStep;
          continue;
        }

        if (!useFastForbid && !forbidList.empty() && t == kStmtP) {
          if (cmds_.traceProof(k, false, false, forbidList, "", true, false) != 0) {
            pa.pip = saveRevert;
            if (saveRevertPipIdx) {
              pa.restorePipIndexSnapshot(saveRevertPipIdx);
            } else {
              pa.invalidatePipIndex();
              workersSynced = false;
            }
            k += kStep;
            continue;
          }
        }

        if (!useFastAxiomTrace) {
          if (traceProofFlags.empty()) {
            cmds_.traceProofWork(proveStmt, true, "", traceProofFlags, dummyUnproved,
                                 saveRevert.proof);
          }
          cmds_.traceProofWork(k, true, "", traceTrialFlags, dummyUnproved);
          bool okAxioms = true;
          for (StmtId i = 1; i < proveStmt; ++i) {
            if (db_.statements[static_cast<std::size_t>(i)].type != kStmtA) continue;
            if (traceProofFlags[static_cast<std::size_t>(i)]) continue;
            const std::string& iLbl = stmtLabel(i);
            if (db_.matchesLabelList(iLbl, allowList) &&
                !db_.matchesLabelList(iLbl, noNewList)) {
              continue;
            }
            if (traceTrialFlags[static_cast<std::size_t>(i)]) {
              okAxioms = false;
              break;
            }
          }
          if (!okAxioms) {
            pa.pip = saveRevert;
            if (saveRevertPipIdx) {
              pa.restorePipIndexSnapshot(saveRevertPipIdx);
            } else {
              pa.invalidatePipIndex();
              workersSynced = false;
            }
            k += kStep;
            continue;
          }
        }

        std::string newComp;
        long newCompLen = 0;
        const bool hasReqDv = !db_.reqDisjASpan(k).empty();
        if (!mayGrow) {
          ensureOrigComp();
          newComp = compressProof(db_, squishProof(db_, pa.pip.proof, io), proveStmt, false, io);
          newCompLen = static_cast<long>(newComp.size());
          if (newCompLen > oldCompLen) {
            if (verbose) {
              io.print("Reverting \"%s\": Uncompressed steps:  old = %ld, new = %ld\n",
                        kLbl.c_str(), m, n);
              io.print("    but compressed size:  old = %ld bytes, new = %ld bytes\n",
                        oldCompLen, newCompLen);
            }
            pa.pip = saveRevert;
            if (saveRevertPipIdx) {
              pa.restorePipIndexSnapshot(saveRevertPipIdx);
            } else {
              pa.invalidatePipIndex();
              workersSynced = false;
            }
            k += kStep;
            continue;
          }
        }

        if (hasReqDv) {
          const auto dc = ver.checkDisjointVars(proveStmt, pa.pip.proof);
          bool dvOk = (dc == Verifier::DisjointCheck::Ok);
          if (dc == Verifier::DisjointCheck::NeedsFallback) {
            if (opts.isOuterWorker) {
              out.needsSerialFallback = true;
              return;
            }
            if (newComp.empty()) {
              newComp = compressProof(db_, squishProof(db_, pa.pip.proof, io), proveStmt, false, io);
            }
            dvOk = verifyTrialDisjoint(newComp);
          }
          if (!dvOk) {
            pa.pip = saveRevert;
            if (saveRevertPipIdx) {
              pa.restorePipIndexSnapshot(saveRevertPipIdx);
            } else {
              pa.invalidatePipIndex();
              workersSynced = false;
            }
            k += kStep;
            continue;
          }
        }

        if (db_.getMarkupFlag(k, kMarkupUsageDiscouraged)) {
          if (!overrideFlag) io.bug(1126);
          io.print(">>> ?Warning: Overriding discouraged usage of \"%s\".\n", kLbl.c_str());
        }

        if (!mayGrow) {
          if (newCompLen < oldCompLen) {
            io.print("Proof of \"%s\" decreased from %ld to %ld bytes using \"%s\".\n",
                      stmtLabel(proveStmt).c_str(), oldCompLen, newCompLen, kLbl.c_str());
          } else {
            if (newCompLen > oldCompLen) io.bug(1123);
            io.print("Proof of \"%s\" stayed at %ld bytes using \"%s\".\n",
                      stmtLabel(proveStmt).c_str(), oldCompLen, kLbl.c_str());
            io.print("    (Uncompressed steps decreased from %ld to %ld).\n", m, n);
          }
          oldCompLen = newCompLen;
          curComp = std::move(newComp);
        }
        if (n < m && (mayGrow || verbose)) {
          io.print("%sProof of \"%s\" decreased from %ld to %ld steps using \"%s\".\n",
                    mayGrow ? "" : "    ", stmtLabel(proveStmt).c_str(), m, n, kLbl.c_str());
        }
        if (m < n) {
          io.print("Proof of \"%s\" increased from %ld to %ld steps using \"%s\".\n",
                    stmtLabel(proveStmt).c_str(), m, n, kLbl.c_str());
        }
        if (m == n) {
          io.print("Proof of \"%s\" remained at %ld steps using \"%s\".\n",
                    stmtLabel(proveStmt).c_str(), m, kLbl.c_str());
        }
        if (!opts.isOuterWorker) tex_.assignMathboxInfo();
        if (tex_.inDiffMathboxes(k, proveStmt)) {
          io.printLongLine("\"" + kLbl + "\" is in the mathbox for " +
                                tex_.getMathboxUser(k) + ".",
                            "  ", " ");
        }
        prntStatus = 2;
        pa.proofChangedFlag = true;
        saveRevertValid = false;
        saveRevertPipIdx.reset();
        workersSynced = false;
        if (useCandIndex) {
          pa.ensurePipIndex();
          if (pa.pipIdxSnapshot()->dummySteps.empty()) {
            bool expanded = false;
            scanTargetKeys(expanded);
            if (expanded) {
              std::vector<StmtId> refreshed;
              fillFromCandIndex(k, true, refreshed);
              eligible = std::move(refreshed);
              eligPos = 0;
            }
          } else {
            // Unexpected dummy step appeared; finish remainder linearly.
            useCandIndex = false;
            eligible.clear();
            for (StmtId sk = k + kStep; inRange(sk); sk += kStep) {
              char tmpT = 0;
              if (isEligible(sk, tmpT)) eligible.push_back(sk);
            }
            eligPos = 0;
          }
        }
        k += kStep;
      }

      if (pa.proofChangedFlag && pass == 2) {
        if (verbose) {
          io.print("Forward vs. backward: %ld vs. %ld bytes; %ld vs. %ld steps\n",
                    forwardCompLen, oldCompLen, forwardLen,
                    static_cast<long>(pa.pip.proof.size()));
        }
        if (oldCompLen < forwardCompLen ||
            (oldCompLen == forwardCompLen &&
             static_cast<long>(pa.pip.proof.size()) < forwardLen)) {
          io.print("The backward scan results were used.\n");
        } else {
          pa.pip = save1stPass;
          pa.invalidatePipIndex();
          curComp = std::move(forwardComp);
          oldCompLen = forwardCompLen;
          io.print("The forward scan results were used.\n");
        }
      }
    }

    if (opts.isOuterWorker && pa.takeWorkerNeedsFallback()) {
      out.needsSerialFallback = true;
      return;
    }
    if (opts.isOuterWorker && !out.rejAxCands.empty()) {
      std::sort(out.rejAxCands.begin(), out.rejAxCands.end());
      out.rejAxCands.erase(std::unique(out.rejAxCands.begin(), out.rejAxCands.end()),
                           out.rejAxCands.end());
      out.rejAxCands.shrink_to_fit();
    }

    out.changed = pa.proofChangedFlag;
    out.origCompReady = origCompReady;
    out.origCompLen = origCompLen;
    out.finalCompLen = oldCompLen;
    out.finalSteps = static_cast<long>(pa.pip.proof.size());
    out.finalComp = std::move(curComp);
    out.prntStatus = prntStatus;
  }


  void handleMinimizeWith() {
    const bool printTime = cli_.switchPos("TIME") != 0;
    double dt = 0.0;
    if (printTime) io_.getRunTime(dt);

    MinimizeOptions opts;
    opts.candPattern = cli_.fullArg[1];
    opts.verbose = cli_.switchPos("VERBOSE") != 0;
    opts.mayGrow = cli_.switchPos("MAY_GROW") != 0;
    if (const long exceptPos = cli_.switchPos("EXCEPT")) {
      opts.exceptList = cli_.fullArg[static_cast<std::size_t>(exceptPos + 1)];
    }
    if (const long allowPos = cli_.switchPos("ALLOW_NEW_AXIOMS")) {
      opts.allowList = cli_.fullArg[static_cast<std::size_t>(allowPos + 1)];
    }
    if (const long noNewPos = cli_.switchPos("NO_NEW_AXIOMS_FROM")) {
      opts.noNewList = cli_.fullArg[static_cast<std::size_t>(noNewPos + 1)];
    }
    if (const long forbidPos = cli_.switchPos("FORBID")) {
      opts.forbidList = cli_.fullArg[static_cast<std::size_t>(forbidPos + 1)];
    }
    opts.mathboxFlag = cli_.switchPos("INCLUDE_MATHBOXES") != 0;
    opts.overrideFlag = (cli_.switchPos("OVERRIDE") != 0) || !db_.globalDiscouragement;
    opts.hasWild = opts.candPattern.find_first_of("*?~%,") != std::string::npos;
    opts.matchAll = opts.candPattern == "*";
    opts.emitHeader = true;
    opts.allowInnerParallel = true;
    opts.isOuterWorker = false;

    const StmtId proveStmt = db_.proveStatement;
    const bool hasUnknown =
        std::find(pa_.pip.proof.begin(), pa_.pip.proof.end(), kProofUnknown) !=
        pa_.pip.proof.end();
    opts.useFastAxiomTrace =
        !db_.hasDuplicateLabels && !hasUnknown && cmds_.ensureAxiomTraceIndex();
    if (opts.useFastAxiomTrace) {
      db_.prepareAxiomMask(opts.allowList, opts.noNewList);
    }
    std::vector<uint8_t> usesForbid;
    opts.useFastForbid =
        !opts.forbidList.empty() && !db_.hasDuplicateLabels &&
        cmds_.buildForbidVector(opts.forbidList, usesForbid);
    opts.usesForbid = &usesForbid;

    MinimizeResult res;
    minimizeSingleTheorem(pa_, verifier_, unifier_, io_, proveStmt, opts, res);

    if (!opts.mayGrow && res.origCompReady && !res.finalComp.empty()) {
      cachedCompStmt_ = proveStmt;
      cachedCompSource_ = pa_.pip.proof;
      cachedCompStr_ = std::move(res.finalComp);
    } else {
      clearCachedComp();
    }

    if (res.prntStatus == 1 && !opts.mayGrow) io_.print("No shorter proof was found.\n");
    if (res.prntStatus == 1 && opts.mayGrow) io_.print("The proof was not changed.\n");
    if (res.prntStatus == 0) {
      io_.print("?No earlier %s$p or $a label matches \"%s\".\n",
                opts.overrideFlag ? "" : "(allowed) ", opts.candPattern.c_str());
    }
    if (!opts.mathboxFlag && proveStmt >= tex_.mathboxStmt) {
      io_.print("(Other mathboxes were not checked.  Use / INCLUDE_MATHBOXES to include them.)\n");
    }
    if (printTime) {
      io_.getRunTime(dt);
      io_.print("MINIMIZE_WITH run time = %7.2f sec for \"%s\"\n", dt,
                stmtLabel(proveStmt).c_str());
    }
    if (res.changed) {
      cli_.proofChanged = true;
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
    }
  }

  void handleMinimizeAll() {
    const bool printTime = cli_.switchPos("TIME") != 0;
    double cpuDt = 0.0;
    const auto wallStart = std::chrono::steady_clock::now();
    if (printTime) io_.getRunTime(cpuDt);

    const std::string targetPattern =
        (cli_.fullArg.size() > 1 && !cli_.fullArg[1].empty()) ? cli_.fullArg[1] : "*";
    const long withPos = cli_.switchPos("WITH");
    const std::string candPattern =
        withPos ? cli_.fullArg[static_cast<std::size_t>(withPos + 1)] : "*";
    const long startPos = cli_.switchPos("START");
    const long endPos = cli_.switchPos("END");
    const long exceptPos = cli_.switchPos("EXCEPT");
    const long allowPos = cli_.switchPos("ALLOW_NEW_AXIOMS");
    const long noNewPos = cli_.switchPos("NO_NEW_AXIOMS_FROM");
    const long forbidPos = cli_.switchPos("FORBID");
    const long jobsPos = cli_.switchPos("JOBS");

    const bool mathboxFlag = cli_.switchPos("INCLUDE_MATHBOXES") != 0;
    const bool overrideFlag = (cli_.switchPos("OVERRIDE") != 0) || !db_.globalDiscouragement;
    const bool dryRun = cli_.switchPos("DRY_RUN") != 0;
    const bool brief = cli_.switchPos("BRIEF") != 0;
    const bool verbose = cli_.switchPos("VERBOSE") != 0;

    StmtId startStmt = 1;
    StmtId endStmt = db_.numStatements;
    if (startPos) {
      const std::string& lbl = cli_.fullArg[static_cast<std::size_t>(startPos + 1)];
      startStmt = db_.lookupLabel(lbl);
      if (startStmt < 1) {
        io_.print("?There is no statement with label \"%s\".\n", lbl.c_str());
        return;
      }
    }
    if (endPos) {
      const std::string& lbl = cli_.fullArg[static_cast<std::size_t>(endPos + 1)];
      endStmt = db_.lookupLabel(lbl);
      if (endStmt < 1) {
        io_.print("?There is no statement with label \"%s\".\n", lbl.c_str());
        return;
      }
    }
    if (startStmt > endStmt) {
      io_.print("?The /START statement must not come after /END.\n");
      return;
    }

    const unsigned int hw = std::thread::hardware_concurrency();
    std::size_t numJobs = hw > 0 ? static_cast<std::size_t>(hw) : 1;
    if (jobsPos) {
      const std::string& jStr = cli_.fullArg[static_cast<std::size_t>(jobsPos + 1)];
      char* endPtr = nullptr;
      const long parsed = std::strtol(jStr.c_str(), &endPtr, 10);
      if (jStr.empty() || endPtr == jStr.c_str() || *endPtr != '\0' || parsed < 1) {
        io_.print("?The /JOBS value must be a positive integer.\n");
        return;
      }
      numJobs = static_cast<std::size_t>(parsed);
    }

    const bool targetAll = targetPattern == "*";
    db_.ensureMarkupCache();
    std::vector<StmtId> targets;
    for (StmtId s = startStmt; s <= endStmt; ++s) {
      if (db_.statements[static_cast<std::size_t>(s)].type != kStmtP) continue;
      if (!targetAll && !db_.matchesLabelList(stmtLabel(s), targetPattern)) continue;
      if (!overrideFlag && db_.getMarkupFlag(s, kMarkupProofDiscouraged)) continue;
      targets.push_back(s);
    }

    if (targets.empty()) {
      io_.print("MINIMIZE_ALL: checked 0 theorem(s), shortened 0, saved 0 byte(s) (0 step(s)).\n");
      if (printTime) {
        io_.getRunTime(cpuDt);
        const double wallSec =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - wallStart).count();
        io_.print("MINIMIZE_ALL run time = %7.2f sec wall, %7.2f sec CPU (%zu job(s))\n",
                  wallSec, cpuDt, numJobs);
      }
      return;
    }

    MinimizeOptions baseOpts;
    baseOpts.candPattern = candPattern;
    if (exceptPos) baseOpts.exceptList = cli_.fullArg[static_cast<std::size_t>(exceptPos + 1)];
    if (allowPos) baseOpts.allowList = cli_.fullArg[static_cast<std::size_t>(allowPos + 1)];
    if (noNewPos) baseOpts.noNewList = cli_.fullArg[static_cast<std::size_t>(noNewPos + 1)];
    if (forbidPos) baseOpts.forbidList = cli_.fullArg[static_cast<std::size_t>(forbidPos + 1)];
    baseOpts.verbose = verbose;
    baseOpts.mayGrow = false;
    baseOpts.mathboxFlag = mathboxFlag;
    baseOpts.overrideFlag = overrideFlag;
    baseOpts.matchAll = candPattern == "*";
    baseOpts.hasWild = candPattern.find_first_of("*?~%,") != std::string::npos;
    baseOpts.emitHeader = false;

    // Exact upfront read-only preparation order on main thread.
    tex_.assignMathboxInfo();
    db_.ensureMarkupCache();
    db_.ensureAssertionIndex();
    const long needDummies = db_.maxAssertionReqVars() * 4 + 512;
    if (needDummies > db_.dummyVars) {
      pa_.declareDummyVars(static_cast<TokenId>(needDummies - db_.dummyVars));
    }
    unifier_.ensureConstAndBracketCaches();
    unifier_.ensureBracketClass();
    db_.ensureMinimizeCandIndex(unifier_.bracketClassRef(), unifier_.bracketMatchOn());

    const bool useFastAxiomTrace = !db_.hasDuplicateLabels && cmds_.ensureAxiomTraceIndex();
    if (useFastAxiomTrace) {
      db_.prepareAxiomMask(baseOpts.allowList, baseOpts.noNewList);
    }
    std::vector<uint8_t> usesForbid;
    const bool useFastForbid =
        !baseOpts.forbidList.empty() && !db_.hasDuplicateLabels &&
        cmds_.buildForbidVector(baseOpts.forbidList, usesForbid);

    baseOpts.useFastAxiomTrace = useFastAxiomTrace;
    baseOpts.useFastForbid = useFastForbid;
    baseOpts.usesForbid = &usesForbid;

    struct TargetResult {
      MinimizeResult minRes;
      ProofString newProof;
      std::string log;
    };
    std::vector<TargetResult> results(targets.size());

    const StmtId savedProveStmt = db_.proveStatement;
    struct ProveStmtGuard {
      Database& db;
      StmtId saved;
      ~ProveStmtGuard() { db.proveStatement = saved; }
    } proveGuard{db_, savedProveStmt};

    auto runSerialTarget = [&](StmtId stmt, TargetResult& outRes) {
      outRes = TargetResult{};
      db_.proveStatement = stmt;
      ConsoleIO sIo;
      sIo.outputToString = true;
      sIo.screenWidth = io_.screenWidth;
      Verifier sVer(db_, parser_, sIo);
      Unifier sUnif(unifier_, sIo);
      ProofAssistant sPa(db_, parser_, sVer, sUnif, sIo);
      sPa.inDiffMathboxesFn = pa_.inDiffMathboxesFn;
      sPa.getMathboxUserFn = pa_.getMathboxUserFn;
      sPa.userMaxProveFloat = pa_.userMaxProveFloat;

      parser_.parseProof(stmt);
      sVer.verifyProof(stmt);
      ProofString startPf;
      if (db_.wrkProof.errorSeverity > 1) {
        sVer.cleanWrkProof();
        return;
      } else if (db_.wrkProof.errorSeverity == 0) {
        startPf = db_.wrkProof.proofString;
        sVer.cleanWrkProof();
        sPa.initProofStructFast(startPf, stmt);
      } else {
        startPf = db_.wrkProof.proofString;
        sVer.cleanWrkProof();
        sPa.initProofStruct(startPf, stmt);
      }
      const bool hasUnknown =
          std::find(sPa.pip.proof.begin(), sPa.pip.proof.end(), kProofUnknown) !=
          sPa.pip.proof.end();

      MinimizeOptions sOpts = baseOpts;
      sOpts.isOuterWorker = false;
      sOpts.allowInnerParallel = (numJobs > 1);
      sOpts.maxInnerWorkers = numJobs;
      sOpts.useFastAxiomTrace = useFastAxiomTrace && !hasUnknown;

      minimizeSingleTheorem(sPa, sVer, sUnif, sIo, stmt, sOpts, outRes.minRes);
      if (outRes.minRes.changed) {
        outRes.newProof = std::move(sPa.pip.proof);
        if (verbose) outRes.log = std::move(sIo.printString);
      }
    };

    const bool progress = std::getenv("METAMATH_PROGRESS") != nullptr;
    std::vector<double> durSec;
    if (progress) durSec.assign(targets.size(), 0.0);
    std::atomic<std::size_t> completed{0};
    const bool useOuterParallel = (numJobs > 1) && (targets.size() >= 2 * numJobs);
    if (useOuterParallel) {
      std::vector<std::size_t> order(targets.size());
      for (std::size_t i = 0; i < targets.size(); ++i) order[i] = i;
      std::sort(order.begin(), order.end(), [&](std::size_t a, std::size_t b) {
        const std::size_t la = db_.stmtMeta[static_cast<std::size_t>(targets[a])].proofSection.length;
        const std::size_t lb = db_.stmtMeta[static_cast<std::size_t>(targets[b])].proofSection.length;
        if (la != lb) return la > lb;
        return a < b;
      });

      MinimizeOptions workerOpts = baseOpts;
      workerOpts.isOuterWorker = true;
      workerOpts.allowInnerParallel = false;
      workerOpts.maxInnerWorkers = 1;

      std::atomic<std::size_t> nextOrder{0};
      std::vector<std::thread> threads;
      threads.reserve(numJobs);
      for (std::size_t wi = 0; wi < numJobs; ++wi) {
        threads.emplace_back([&]() {
          ConsoleIO wIo;
          wIo.outputToString = true;
          wIo.screenWidth = io_.screenWidth;
          Verifier wVer(db_, parser_, wIo);
          Unifier wUnif(unifier_, wIo);
          ProofAssistant wPa(db_, parser_, wVer, wUnif, wIo);
          wPa.setForbidDummyAlloc(true);
          wPa.inDiffMathboxesFn = pa_.inDiffMathboxesFn;
          wPa.getMathboxUserFn = pa_.getMathboxUserFn;
          wPa.userMaxProveFloat = pa_.userMaxProveFloat;
          WorkingProof wp;

          for (;;) {
            const std::size_t oi = nextOrder.fetch_add(1, std::memory_order_relaxed);
            if (oi >= order.size()) break;
            const std::size_t ti = order[oi];
            const StmtId stmt = targets[ti];
            TargetResult& res = results[ti];
            const auto tStart = progress ? std::chrono::steady_clock::now()
                                         : std::chrono::steady_clock::time_point{};

            if (!parser_.parseCompressedProofFast(stmt, wp)) {
              res.minRes.needsSerialFallback = true;
            } else {
              ProofString rawPf = unsquishProof(db_, wp.proofString, wIo);
              if (!wVer.verifyRawProofFast(stmt, rawPf, &wPa.pip)) {
                wVer.releaseLargeScratch();
                wPa.pip.proof.clear();
                wPa.releaseLargeScratch();
                res.minRes.needsSerialFallback = true;
              } else {
                wVer.releaseLargeScratch();
                wPa.pipDummyVars = 0;
                wPa.invalidatePipIndex();
                (void)wPa.takeWorkerNeedsFallback();
                wIo.printString.clear();

                minimizeSingleTheorem(wPa, wVer, wUnif, wIo, stmt, workerOpts, res.minRes);
                if (wPa.takeWorkerNeedsFallback()) {
                  res.minRes.needsSerialFallback = true;
                } else if (!res.minRes.needsSerialFallback && res.minRes.changed) {
                  res.newProof = wPa.pip.proof;
                  if (verbose) res.log = wIo.printString;
                }
                wPa.pip.proof.clear();
                wPa.releaseLargeScratch();
              }
            }
            if (progress) {
              const double thmSec =
                  std::chrono::duration<double>(std::chrono::steady_clock::now() - tStart).count();
              durSec[ti] = thmSec;
              if (thmSec > 15.0) {
                std::fprintf(stderr, "[MINIMIZE_ALL] slow theorem %s: %.2fs (orig %ld steps)\n",
                             stmtLabel(stmt).c_str(), thmSec, res.minRes.origSteps);
                std::fflush(stderr);
              }
              const std::size_t done = completed.fetch_add(1, std::memory_order_relaxed) + 1;
              if (done == 100 || done == 500 || done == 1000 || done % 2000 == 0 ||
                  done == targets.size()) {
                const double wSec =
                    std::chrono::duration<double>(std::chrono::steady_clock::now() - wallStart)
                        .count();
                std::fprintf(stderr, "[MINIMIZE_ALL] parallel done %zu/%zu (%.1fs wall)\n",
                             done, targets.size(), wSec);
                std::fflush(stderr);
              }
            }
          }
        });
      }
      for (std::thread& th : threads) th.join();
      if (progress) {
        const double wSec =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - wallStart).count();
        std::fprintf(stderr, "[MINIMIZE_ALL] parallel phase finished in %.2fs wall\n", wSec);
        std::fflush(stderr);
      }
    }

    // Ordered ascending-StmtId commit with exact sequential-parity re-run guard.
    const auto commitStart = std::chrono::steady_clock::now();
    std::size_t nFallback = 0;
    std::size_t nAxRerun = 0;
    std::size_t nForbidRerun = 0;
    std::size_t nAxShrunkDirect = 0;
    std::size_t nAxShrunkProp = 0;
    bool anyAxShrunk = false;
    StmtId firstShrunkStmt = 0;
    bool axPropagated = true;
    std::vector<uint8_t> stmtAxShrunk;
    uint64_t shrunkAxP0 = 0, shrunkAxP1 = 0;
    bool anyForbidShrunk = false;
    bool forbidRebuilt = true;
    std::size_t shortenedCount = 0;
    long totalSavedBytes = 0;
    long totalSavedSteps = 0;
    std::vector<long> savedOrigSteps;
    if (progress) savedOrigSteps.assign(targets.size(), 0);

    for (std::size_t ti = 0; ti < targets.size(); ++ti) {
      const StmtId stmt = targets[ti];
      TargetResult& res = results[ti];
      bool needRerun = !useOuterParallel || res.minRes.needsSerialFallback;
      bool whyFallback = useOuterParallel && res.minRes.needsSerialFallback;
      bool whyAx = false;
      bool whyForbid = false;
      if (!needRerun && anyAxShrunk) {
        if (!axPropagated) {
          db_.propagateAxiomTrace(firstShrunkStmt, &stmtAxShrunk, &shrunkAxP0, &shrunkAxP1,
                                  nullptr);
          axPropagated = true;
          firstShrunkStmt = 0;
        }
        if (res.minRes.changed &&
            static_cast<std::size_t>(stmt) < stmtAxShrunk.size() &&
            stmtAxShrunk[static_cast<std::size_t>(stmt)] != 0) {
          needRerun = true;
          whyAx = true;
        } else if (res.minRes.hadAxiomReject) {
          const bool useProj2 = db_.axiomTraceIndex().useProj2;
          const bool projOk =
              !useProj2 ||
              ((res.minRes.rejAxP0 & shrunkAxP0) | (res.minRes.rejAxP1 & shrunkAxP1)) != 0;
          if (projOk) {
            for (StmtId c : res.minRes.rejAxCands) {
              if (static_cast<std::size_t>(c) < stmtAxShrunk.size() &&
                  stmtAxShrunk[static_cast<std::size_t>(c)] != 0 &&
                  (!useProj2 ||
                   db_.candidateAxiomsOk(c, {}, res.minRes.targetAxP0, res.minRes.targetAxP1))) {
                needRerun = true;
                whyAx = true;
                break;
              }
            }
          }
        }
      }
      if (!needRerun && anyForbidShrunk && res.minRes.hadForbidReject) {
        needRerun = true;
        whyForbid = true;
      }

      if (needRerun) {
        if (whyFallback) ++nFallback;
        else if (whyAx) ++nAxRerun;
        else if (whyForbid) ++nForbidRerun;
        if (anyAxShrunk && !axPropagated) {
          db_.propagateAxiomTrace(firstShrunkStmt, &stmtAxShrunk, &shrunkAxP0, &shrunkAxP1,
                                  nullptr);
          axPropagated = true;
          firstShrunkStmt = 0;
        }
        if (anyForbidShrunk && !forbidRebuilt) {
          cmds_.buildForbidVector(baseOpts.forbidList, usesForbid);
          forbidRebuilt = true;
        }
        runSerialTarget(stmt, res);
      }

      if (progress && ((ti + 1) % 5000 == 0)) {
        const double cSec =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - commitStart).count();
        if (cSec > 5.0) {
          std::fprintf(stderr,
                       "[MINIMIZE_ALL] commit %zu/%zu (%.1fs commit): fallback=%zu axRerun=%zu "
                       "forbidRerun=%zu axShrunkDirect=%zu\n",
                       ti + 1, targets.size(), cSec, nFallback, nAxRerun, nForbidRerun,
                       nAxShrunkDirect);
          std::fflush(stderr);
        }
      }

      if (res.minRes.changed) {
        ++shortenedCount;
        const long savedBytes =
            res.minRes.origCompReady ? (res.minRes.origCompLen - res.minRes.finalCompLen) : 0;
        const long savedSteps = res.minRes.origSteps - res.minRes.finalSteps;
        totalSavedBytes += savedBytes;
        totalSavedSteps += savedSteps;
        if (verbose) {
          if (!res.log.empty()) io_.printRaw(res.log);
        } else if (!brief) {
          if (res.minRes.finalCompLen < res.minRes.origCompLen) {
            io_.print("Proof of \"%s\" decreased from %ld to %ld bytes (%ld to %ld steps).\n",
                      stmtLabel(stmt).c_str(), res.minRes.origCompLen, res.minRes.finalCompLen,
                      res.minRes.origSteps, res.minRes.finalSteps);
          } else {
            io_.print("Proof of \"%s\" stayed at %ld bytes (%ld to %ld steps).\n",
                      stmtLabel(stmt).c_str(), res.minRes.origCompLen,
                      res.minRes.origSteps, res.minRes.finalSteps);
          }
        }
        if (!dryRun) {
          uint64_t sp0 = 0, sp1 = 0;
          const bool shrunk =
              formatAndSaveCompressedProof(stmt, res.newProof, res.minRes.finalComp,
                                           useFastAxiomTrace, &sp0, &sp1);
          if (shrunk) {
            ++nAxShrunkDirect;
            anyAxShrunk = true;
            axPropagated = false;
            if (stmtAxShrunk.empty()) {
              stmtAxShrunk.assign(static_cast<std::size_t>(db_.numStatements) + 1, 0);
            }
            stmtAxShrunk[static_cast<std::size_t>(stmt)] = 1;
            shrunkAxP0 |= sp0;
            shrunkAxP1 |= sp1;
            if (firstShrunkStmt == 0 || stmt < firstShrunkStmt) firstShrunkStmt = stmt;
          }
          if (useFastForbid && usesForbid[static_cast<std::size_t>(stmt)] &&
              !db_.matchesLabelList(stmtLabel(stmt), baseOpts.forbidList)) {
            bool stillForbid = false;
            for (StmtId u : res.newProof) {
              if (u >= 1 && u <= db_.numStatements &&
                  usesForbid[static_cast<std::size_t>(u)]) {
                const char ut = db_.statements[static_cast<std::size_t>(u)].type;
                if (ut == kStmtA || ut == kStmtP) {
                  stillForbid = true;
                  break;
                }
              }
            }
            if (!stillForbid) {
              anyForbidShrunk = true;
              forbidRebuilt = false;
            }
          }
        }
      }
      if (progress) savedOrigSteps[ti] = res.minRes.origSteps;
      {
        TargetResult release;
        std::swap(res, release);
      }
    }

    if (anyAxShrunk && !axPropagated) {
      db_.propagateAxiomTrace(firstShrunkStmt, &stmtAxShrunk, &shrunkAxP0, &shrunkAxP1,
                              nullptr);
    }
    if (progress) {
      for (uint8_t b : stmtAxShrunk) {
        if (b != 0) ++nAxShrunkProp;
      }
      const double cSec =
          std::chrono::duration<double>(std::chrono::steady_clock::now() - commitStart).count();
      std::fprintf(stderr,
                   "[MINIMIZE_ALL] commit phase %.2fs wall: fallback=%zu axRerun=%zu "
                   "forbidRerun=%zu axShrunkDirect=%zu axShrunkProp=%zu\n",
                   cSec, nFallback, nAxRerun, nForbidRerun, nAxShrunkDirect, nAxShrunkProp);
      if (useOuterParallel && !durSec.empty()) {
        std::vector<std::size_t> slow(targets.size());
        for (std::size_t i = 0; i < targets.size(); ++i) slow[i] = i;
        const std::size_t topK = std::min<std::size_t>(10, slow.size());
        std::partial_sort(slow.begin(), slow.begin() + static_cast<std::ptrdiff_t>(topK),
                          slow.end(),
                          [&](std::size_t a, std::size_t b) { return durSec[a] > durSec[b]; });
        std::fprintf(stderr, "[MINIMIZE_ALL] top-%zu slowest theorems:\n", topK);
        for (std::size_t i = 0; i < topK; ++i) {
          const std::size_t ti = slow[i];
          std::fprintf(stderr, "  #%zu %s: %.2fs (orig %ld steps)\n", i + 1,
                       stmtLabel(targets[ti]).c_str(), durSec[ti], savedOrigSteps[ti]);
        }
      }
      std::fflush(stderr);
    }

    io_.print("MINIMIZE_ALL: checked %zu theorem(s), shortened %zu, saved %ld byte(s) (%ld step(s)).\n",
              targets.size(), shortenedCount, totalSavedBytes, totalSavedSteps);
    if (dryRun) {
      io_.print("Dry run: no proofs were modified.\n");
    } else if (shortenedCount > 0) {
      io_.print("Use WRITE SOURCE ... / REWRAP to write the updated proofs to disk.\n");
    }
    if (printTime) {
      io_.getRunTime(cpuDt);
      const double wallSec =
          std::chrono::duration<double>(std::chrono::steady_clock::now() - wallStart).count();
      io_.print("MINIMIZE_ALL run time = %7.2f sec wall, %7.2f sec CPU (%zu job(s))\n",
                wallSec, cpuDt, numJobs);
    }
  }
  void handleExpand() {
    pa_.proofChangedFlag = false;
    ProofString cur = pa_.pip.proof;
    long curSize = compressedProofSize(db_, cur, db_.proveStatement, io_);
    for (StmtId i = db_.proveStatement - 1; i >= 1; --i) {
      if (db_.statements[static_cast<std::size_t>(i)].type != kStmtP) continue;
      const std::string& lbl = stmtLabel(i);
      if (!db_.matchesLabelList(lbl, cli_.fullArg[1])) continue;
      ProofString next = pa_.expandProof(cur, i);
      if (next != cur) {
        pa_.proofChangedFlag = true;
        const long nextSize = compressedProofSize(db_, next, db_.proveStatement, io_);
        std::string delta;
        if (curSize == nextSize) {
          delta = "stayed at " + std::to_string(curSize);
        } else if (curSize < nextSize) {
          delta = "increased from " + std::to_string(curSize) + " to " + std::to_string(nextSize);
        } else {
          delta = " decreased from " + std::to_string(curSize) + " to " + std::to_string(nextSize);
        }
        io_.printLongLine("Proof of \"" + stmtLabel(db_.proveStatement) + "\" " + delta +
                              " bytes after expanding \"" + lbl + "\".",
                          " ", " ");
        curSize = nextSize;
        cur = std::move(next);
      }
    }
    if (pa_.proofChangedFlag) {
      cli_.proofChanged = true;
      pa_.initProofStruct(cur, db_.proveStatement);
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
    } else {
      io_.print("No expansion occurred.  The proof was not changed.\n");
    }
  }

  void handleDeleteStep() {
    const long m = static_cast<long>(pa_.pip.proof.size());
    const long s = cli_.cmdMatches("DELETE STEP") ? static_cast<long>(val(cli_.fullArg[2])) : m;
    if (s > m || s < 1) {
      io_.print("?The step must be in the range from 1 to %ld.\n", m);
      return;
    }
    if (pa_.pip.proof[static_cast<std::size_t>(s - 1)] == kProofUnknown) {
      io_.print("?Step %ld is unknown and cannot be deleted.\n", s);
      return;
    }
    pa_.deleteSubProof(s - 1);
    const long n = static_cast<long>(pa_.pip.proof.size());
    if (m == n) {
      io_.print("Step %ld was deleted.\n", s);
    } else if (n > 1) {
      io_.printLongLine("A " + std::to_string(m - n + 1) + "-step subproof at step " +
                            std::to_string(s) + " was deleted.  Steps " + std::to_string(s) +
                            ":" + std::to_string(m) + " are now " +
                            std::to_string(s - m + n) + ":" + std::to_string(n) + ".",
                        "", " ");
    } else {
      io_.print("The entire proof was deleted.\n");
    }
    showNewProofUnknown();
    cli_.proofChanged = true;
    pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
  }

  void handleDeleteFloatingHyps() {
    const std::vector<char> ess = db_.getEssential(pa_.pip.proof, io_);
    const long m = static_cast<long>(pa_.pip.proof.size());
    long earliest = 0;
    pa_.proofChangedFlag = false;
    for (long s = m; s > 0; --s) {
      const auto idx = static_cast<std::size_t>(s - 1);
      if (ess[idx] == 1 || pa_.pip.proof[idx] == kProofUnknown) continue;
      const long q = pa_.subproofLen(pa_.pip.proof, s - 1);
      pa_.deleteSubProof(s - 1);
      earliest = s - q + 1;
      pa_.proofChangedFlag = true;
      s = s - q + 1;
    }
    if (pa_.proofChangedFlag) {
      io_.print("All floating-hypothesis steps were deleted.\n");
      if (earliest) io_.print("Steps %ld and above have been renumbered.\n", earliest);
      showNewProofUnknown();
      cli_.proofChanged = true;
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
    } else {
      io_.print("?There are no floating-hypothesis steps to delete.\n");
    }
  }

  void handleInitialize() {
    if (cli_.cmdMatches("INITIALIZE ALL")) {
      pa_.pipDummyVars = 0;
      for (long j = 0; j < static_cast<long>(pa_.pip.proof.size()); ++j) pa_.initStep(j);
      pa_.assignKnownSubProofs();
      io_.print("All steps have been initialized.\n");
      cli_.proofChanged = true;
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
      return;
    }
    if (cli_.cmdMatches("INITIALIZE USER")) {
      for (auto& u : pa_.pip.user) u.clear();
      io_.print("All LET STEP user assignments have been initialized (i.e. deleted).\n");
      cli_.proofChanged = true;
      pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
      return;
    }
    const long s = static_cast<long>(val(cli_.fullArg[2]));
    const long m = static_cast<long>(pa_.pip.proof.size());
    if (s > m || s < 1) {
      io_.print("?The step must be in the range from 1 to %ld.\n", m);
      return;
    }
    pa_.initStep(s - 1);
    pa_.pip.user[static_cast<std::size_t>(s - 1)].clear();
    io_.print("Step %ld and its hypotheses have been initialized.\n", s);
    cli_.proofChanged = true;
    pa_.processUndoStack(UndoAction::Push, cli_.fullArgString);
  }

  bool handleSetCommand() {
    if (cli_.cmdMatches("SET ECHO")) {
      if (cli_.cmdMatches("SET ECHO ON")) {
        cli_.commandEcho = true;
        io_.print("!SET ECHO ON\n");
        io_.print("Command line echoing is now turned on.\n");
      } else {
        cli_.commandEcho = false;
        io_.print("Command line echoing is now turned off.\n");
      }
      return true;
    }
    if (cli_.cmdMatches("SET MEMORY_STATUS")) {
      if (cli_.cmdMatches("SET MEMORY_STATUS ON")) {
        io_.print("Memory status display has been turned on.\n");
        io_.print("This command is intended for debugging purposes only.\n");
        cli_.memoryStatus = true;
      } else {
        cli_.memoryStatus = false;
        io_.print("Memory status display has been turned off.\n");
      }
      return true;
    }
    if (cli_.cmdMatches("SET JEREMY_HENTY_FILTER")) {
      if (cli_.cmdMatches("SET JEREMY_HENTY_FILTER ON")) {
        io_.print("The unification equivalence filter has been turned on.\n");
        io_.print("This command is intended for debugging purposes only.\n");
        cli_.hentyFilter = true;
      } else {
        io_.print("This command is intended for debugging purposes only.\n");
        io_.print("The unification equivalence filter has been turned off.\n");
        cli_.hentyFilter = false;
      }
      unifier_.hentyFilter = cli_.hentyFilter;
      return true;
    }
    if (cli_.cmdMatches("SET EMPTY_SUBSTITUTION")) {
      if (cli_.cmdMatches("SET EMPTY_SUBSTITUTION ON")) {
        cli_.minSubstLen = 0;
        unifier_.minSubstLen = 0;
        io_.print("Substitutions with empty symbol sequences is now allowed.\n");
      } else {
        cli_.minSubstLen = 1;
        unifier_.minSubstLen = 1;
        io_.printLongLine("The ability to substitute empty expressions"
                          " for variables  has been turned off.  Note that this may"
                          " make the Proof Assistant too restrictive in some cases.",
                          "", " ");
      }
      return true;
    }
    if (cli_.cmdMatches("SET SEARCH_LIMIT")) {
      const long s = static_cast<long>(val(cli_.fullArg[2]));
      io_.print("IMPROVE search limit has been changed from %ld to %ld\n",
                cli_.userMaxProveFloat, s);
      cli_.userMaxProveFloat = s;
      pa_.userMaxProveFloat = s;
      return true;
    }
    if (cli_.cmdMatches("SET WIDTH")) {
      long s = static_cast<long>(val(cli_.fullArg[2]));
      if (s < 3) s = 3;
      const long old = io_.screenWidth;
      io_.screenWidth = s;
      io_.print("Screen width has been changed from %ld to %ld.\n", old, s);
      return true;
    }
    if (cli_.cmdMatches("SET HEIGHT")) {
      long s = static_cast<long>(val(cli_.fullArg[2]));
      if (s < 2) s = 2;
      const long old = io_.screenHeight;
      io_.screenHeight = s - 1;
      io_.print("Screen height has been changed from %ld to %ld.\n", old + 1, s);
      return true;
    }
    if (cli_.cmdMatches("SET DISCOURAGEMENT")) {
      if (cli_.fullArg[2] == "ON") {
        db_.globalDiscouragement = true;
        io_.print("\"(...is discouraged.)\" markup tags are now honored.\n");
      } else if (cli_.fullArg[2] == "OFF") {
        io_.print("\"(...is discouraged.)\" markup tags are no longer honored.\n");
        io_.print(">>> ?Warning: This setting is intended for advanced users only.  Please turn\n");
        io_.print(">>> it back ON if you are not intimately familiar with this database.\n");
        db_.globalDiscouragement = false;
      } else {
        io_.bug(1129);
      }
      return true;
    }
    if (cli_.cmdMatches("SET CONTRIBUTOR")) {
      io_.print("\"Contributed by...\" name was changed from \"%s\" to \"%s\"\n",
                db_.contributorName.c_str(), cli_.fullArg[2].c_str());
      db_.contributorName = cli_.fullArg[2];
      return true;
    }
    if (cli_.cmdMatches("SET ROOT_DIRECTORY")) {
      const std::string prev = cli_.rootDirectory;
      std::string next = edit(cli_.fullArg[2], EditFlags::kDiscardAllBlanks);
      if (!next.empty()) {
        if (next.find('\\') != std::string::npos ||
            io_.inputFn.find('\\') != std::string::npos ||
            io_.outputFn.find('\\') != std::string::npos) {
          if (next.back() != '\\') next.push_back('\\');
        } else if (next.back() != '/') {
          next.push_back('/');
        }
      }
      cli_.rootDirectory = std::move(next);
      if (prev != cli_.rootDirectory) {
        io_.print("Root directory was changed from \"%s\" to \"%s\"\n",
                  prev.c_str(), cli_.rootDirectory.c_str());
      }
      return true;
    }
    if (cli_.cmdMatches("SET UNDO")) {
      long s = static_cast<long>(val(cli_.fullArg[2]));
      if (s < 0) s = 0;
      const long cur = pa_.processUndoStack(UndoAction::GetSize);
      if (cur != s) {
        io_.print("The maximum number of UNDOs was changed from %ld to %ld\n", cur, s);
        pa_.processUndoStack(UndoAction::NewSize, "", s);
        cli_.undoStackSize = s;
        if (cli_.pfasMode) pa_.processUndoStack(UndoAction::Push);
      } else {
        io_.print("The maximum number of UNDOs was not changed.\n");
      }
      return true;
    }
    if (cli_.cmdMatches("SET UNIFICATION_TIMEOUT")) {
      const long s = static_cast<long>(val(cli_.fullArg[2]));
      io_.print("Unification timeout has been changed from %ld to %ld\n",
                cli_.userMaxUnifTrials, s);
      cli_.userMaxUnifTrials = s;
      unifier_.userMaxUnifTrials = s;
      return true;
    }
    return false;
  }

  void clearCachedComp() {
    cachedCompStmt_ = 0;
    cachedCompSource_.clear();
    cachedCompStr_.clear();
  }

  Database db_;
  ConsoleIO io_;
  CommandLine cli_;
  Parser parser_;
  Verifier verifier_;
  Unifier unifier_;
  ProofAssistant pa_;
  TexHtmlRenderer tex_;
  Commands cmds_;
  StmtId cachedCompStmt_ = 0;
  ProofString cachedCompSource_;
  std::string cachedCompStr_;
};

}  // namespace

}  // namespace mm

int main(int argc, char* argv[]) {
  mm::Session session;
  session.run(argc, argv);
  return 0;
}
