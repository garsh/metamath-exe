#include "cli.hpp"

#include <cstdio>

#include "str_util.hpp"

namespace mm {
namespace {

constexpr int kDefaultColumn = 16;

}  // namespace

void CommandLine::reset() {
  rawArgs.clear();
  rawArgCols.clear();
  fullArg.clear();
  fullArgString.clear();
}

void CommandLine::parseCommandLine(std::string_view line) {
  reset();
  commandLine = std::string(line);
  line = commandLine;
  const std::string_view ws = " \t\n";
  const std::string_view specials = toolsMode ? "" : "/=";

  enum Mode { START, END, SQUOTE, DQUOTE } mode = START;
  std::size_t tokenStart = 0;

  for (std::size_t p = 0; p < line.size(); ++p) {
    const char c = line[p];
    switch (mode) {
      case START:
        if (ws.find(c) != std::string_view::npos) continue;
        if (p == 0 && c == '!') goto finish;
        if (specials.find(c) != std::string_view::npos) {
          rawArgs.emplace_back(1, c);
          rawArgCols.push_back(static_cast<long>(p) + 1);
          continue;
        }
        if (c == '\'') { mode = SQUOTE; tokenStart = p + 1; continue; }
        if (c == '"')  { mode = DQUOTE; tokenStart = p + 1; continue; }
        mode = END;
        tokenStart = p;
        break;

      case END:
        if (ws.find(c) != std::string_view::npos) {
          rawArgs.emplace_back(line.substr(tokenStart, p - tokenStart));
          rawArgCols.push_back(static_cast<long>(tokenStart) + 1);
          mode = START;
          continue;
        }
        if (specials.find(c) != std::string_view::npos) {
          rawArgs.emplace_back(line.substr(tokenStart, p - tokenStart));
          rawArgCols.push_back(static_cast<long>(tokenStart) + 1);
          rawArgs.emplace_back(1, c);
          rawArgCols.push_back(static_cast<long>(p) + 1);
          mode = START;
          continue;
        }
        if (c == '\'') {
          rawArgs.emplace_back(line.substr(tokenStart, p - tokenStart));
          rawArgCols.push_back(static_cast<long>(tokenStart) + 1);
          mode = SQUOTE;
          tokenStart = p + 1;
          continue;
        }
        if (c == '"') {
          rawArgs.emplace_back(line.substr(tokenStart, p - tokenStart));
          rawArgCols.push_back(static_cast<long>(tokenStart) + 1);
          mode = DQUOTE;
          tokenStart = p + 1;
          continue;
        }
        break;

      case SQUOTE:
      case DQUOTE:
        if (c == (mode == SQUOTE ? '\'' : '"')) {
          rawArgs.emplace_back(line.substr(tokenStart, p - tokenStart));
          rawArgCols.push_back(static_cast<long>(tokenStart) + 1);
          mode = START;
        }
        break;
    }
  }

  if (mode != START) {
    rawArgs.emplace_back(line.substr(tokenStart));
    rawArgCols.push_back(static_cast<long>(tokenStart) + 1);
  }

finish:
  const long promptLen = static_cast<long>(io_.commandPrompt.size());
  for (long& col : rawArgCols) col += promptLen;
}

bool CommandLine::cmdMatches(std::string_view cmdString) const noexcept {
  std::size_t idx = 0;
  std::size_t start = 0;
  while (true) {
    const std::size_t sp = cmdString.find(' ', start);
    const std::string_view tok =
        (sp == std::string_view::npos) ? cmdString.substr(start) : cmdString.substr(start, sp - start);
    if (idx >= fullArg.size() || fullArg[idx] != tok) return false;
    ++idx;
    if (sp == std::string_view::npos) return true;
    start = sp + 1;
  }
}

bool CommandLine::lastArgMatches(std::string_view argString) const noexcept {
  return !fullArg.empty() && fullArg.back() == argString;
}

long CommandLine::switchPos(std::string_view swString) const noexcept {
  for (std::size_t i = 0; i + 1 < fullArg.size(); ++i) {
    if (fullArg[i] == "/" && fullArg[i + 1] == swString) {
      return static_cast<long>(i) + 1;
    }
  }
  return 0;
}

void CommandLine::printCommandError(std::string_view line, std::size_t arg, std::string_view errorMsg) {
  if (line.empty()) {
    io_.print("%.*s\n", static_cast<int>(errorMsg.size()), errorMsg.data());
    return;
  }
  const long col = (arg < rawArgCols.size()) ? rawArgCols[arg] : 1;
  const std::size_t tokLen = (arg < rawArgs.size()) ? rawArgs[arg].size() : 0;
  std::string ptr;
  for (long j = 0; j < col - 1 && static_cast<std::size_t>(j) < line.size(); ++j) {
    const char c = line[static_cast<std::size_t>(j)];
    if (c == '\t') ptr.push_back('\t');
    else if (c == '\n') ptr.clear();
    else ptr.push_back(' ');
  }
  ptr.append(tokLen, '^');
  io_.printRaw(ptr + "\n");
  io_.printLongLine(errorMsg, "", " ");
}

bool CommandLine::getFullArg(std::size_t arg, std::string_view cmdList) {
  std::string errorLine = io_.commandPrompt + commandLine;
  std::string defaultCmd;
  std::string keyword;
  bool ok = true;

  auto extractDefault = [&]() -> std::string {
    const long lt = instr(1, cmdList, "<");
    const long gt = instr(1, cmdList, ">");
    if (lt > 0 && gt > lt) return seg(cmdList, lt, gt);
    return {};
  };

  if (!cmdList.empty() && cmdList[0] == '#') {
    defaultCmd = extractDefault();
    if (rawArgs.size() <= arg) {
      queryMode = true;
      std::string prompt = std::string(cmdList.substr(2));
      std::string ans = io_.cmdInput1(prompt);
      errorLine = prompt;
      if (ans.empty() && defaultCmd.size() >= 2) {
        ans = defaultCmd.substr(1, defaultCmd.size() - 2);
      }
      rawArgs.push_back(ans);
      rawArgCols.push_back(static_cast<long>(prompt.size()));
    }
    std::string tmpArg = rawArgs[arg];
    if (tmpArg.empty() && defaultCmd.size() >= 2) {
      tmpArg = defaultCmd.substr(1, defaultCmd.size() - 2);
    }
    const std::string numStr = formatNum(val(tmpArg));
    std::string padded = (tmpArg.size() > numStr.size())
                             ? std::string(tmpArg.size() - numStr.size(), '0') + numStr
                             : numStr;
    if (padded != tmpArg) {
      printCommandError(errorLine, arg, "?A number was expected here.");
      return false;
    }
    keyword = numStr;
  } else if (!cmdList.empty() && (cmdList[0] == '*' || cmdList[0] == '&')) {
    defaultCmd = extractDefault();
    if (rawArgs.size() <= arg) {
      if (defaultCmd == "<$>") {
        fullArg.push_back(std::string(1, '\3'));
        return true;
      }
      queryMode = true;
      std::string prompt = std::string(cmdList.substr(2));
      std::string ans = io_.cmdInput1(prompt);
      errorLine = prompt;
      if (ans.empty() && defaultCmd.size() >= 2) {
        ans = defaultCmd.substr(1, defaultCmd.size() - 2);
      }
      rawArgs.push_back(ans);
      rawArgCols.push_back(static_cast<long>(prompt.size()));
    }
    keyword = rawArgs[arg];
    if (cmdList[0] == '*') {
      if (!keyword.empty() && (keyword[0] == 'f' || keyword[0] == 'F') &&
          cmdList.find(" FIRST") != std::string_view::npos) keyword = "FIRST";
      if (!keyword.empty() && (keyword[0] == 'l' || keyword[0] == 'L') &&
          cmdList.find(" LAST") != std::string_view::npos) keyword = "LAST";
      if (!keyword.empty() && (keyword[0] == 'a' || keyword[0] == 'A') &&
          cmdList.find(" ALL") != std::string_view::npos) keyword = "ALL";
    }
    if (keyword.empty() && defaultCmd.size() >= 2) {
      keyword = defaultCmd.substr(1, defaultCmd.size() - 2);
    }
    if (cmdList[0] == '&') {
      const std::string path = rootDirectory + keyword;
      std::FILE* fp = std::fopen(path.c_str(), "r");
      if (!fp) {
        printCommandError(errorLine, arg, "?Sorry, couldn't open the file \"" + path + "\".");
        return false;
      }
      std::fclose(fp);
    }
  } else {
    // Parse "|"-separated options
    std::vector<std::string> opts;
    std::size_t start = 0;
    while (true) {
      const std::size_t bar = cmdList.find('|', start);
      if (bar == std::string_view::npos) {
        opts.emplace_back(cmdList.substr(start));
        break;
      }
      opts.emplace_back(cmdList.substr(start, bar - start));
      start = bar + 1;
    }
    if (!opts.empty() && !opts.back().empty() && opts.back()[0] == '<') {
      defaultCmd = (opts.back() == "<$>") ? "<nothing>" : opts.back();
      opts.pop_back();
    }
    if (!opts.empty() && opts.back() == "$") {
      opts.back() = "nothing";
    }
    if (opts.empty()) return false;

    std::string infoStr;
    if (opts.size() == 1) infoStr = opts[0];
    else if (opts.size() == 2) infoStr = opts[0] + " or " + opts[1];
    else {
      for (std::size_t i = 0; i + 1 < opts.size(); ++i) infoStr += opts[i] + ", ";
      infoStr += "or " + opts.back();
    }

    if (rawArgs.size() <= arg && (opts.back() != "nothing" || queryMode)) {
      std::string prompt = infoStr;
      if (!defaultCmd.empty()) prompt += " " + defaultCmd;
      prompt += "? ";
      queryMode = true;
      std::string ans;
      if (opts.size() != 1) {
        ans = io_.cmdInput1(prompt);
      } else if (cmdList == "$|<$>") {
        ans = opts[0];
        io_.printRaw("The command so far is:  ");
        for (std::size_t i = 0; i < arg; ++i) io_.print("%s ", fullArg[i].c_str());
        io_.print("%s\n", ans.c_str());
      }
      errorLine = prompt;
      if (ans.empty() && defaultCmd.size() >= 2) {
        ans = defaultCmd.substr(1, defaultCmd.size() - 2);
      }
      if (ans != "nothing") {
        rawArgs.push_back(ans);
        rawArgCols.push_back(static_cast<long>(prompt.size()) + 1);
      }
    }

    if (rawArgs.size() <= arg) {
      fullArg.push_back(std::string(1, '\3'));
      return true;
    }

    const std::string upArg = toUpperAscii(rawArgs[arg]);
    std::size_t matchIdx = 0;
    std::vector<std::string_view> matches;
    for (std::size_t i = 0; i < opts.size(); ++i) {
      if (opts[i] == upArg) {
        matches.clear();
        matches.push_back(opts[i]);
        matchIdx = i;
        break;
      }
      if (startsWith(opts[i], upArg)) {
        matches.push_back(opts[i]);
        matchIdx = i;
      }
    }
    if (matches.size() != 1) {
      if (matches.empty()) {
        printCommandError(errorLine, arg, "?Expected " + infoStr + ".");
      } else {
        std::string list;
        if (matches.size() == 2) {
          list = std::string(matches[0]) + " or " + std::string(matches[1]);
        } else {
          for (std::size_t i = 0; i + 1 < matches.size(); ++i) {
            list += std::string(matches[i]) + ", ";
          }
          list += "or " + std::string(matches.back());
        }
        printCommandError(errorLine, arg, "?Ambiguous keyword - please specify " + list + ".");
      }
      return false;
    }
    keyword = opts[matchIdx];
  }

  if (ok) {
    if (keyword.empty() && rawArgs.size() > arg && defaultCmd != "<>") {
      printCommandError("", arg, "?No default answer is available - please be explicit.");
      return false;
    }
    fullArg.push_back(std::move(keyword));
  }
  return ok;
}

bool CommandLine::processCommandLine() {
  queryMode = false;
  fullArg.clear();

  auto parseSwitches = [&](std::size_t startIdx, std::string_view swList,
                           auto&& handleSwitch, bool singleOnly = false) -> bool {
    std::size_t i = startIdx;
    while (true) {
      ++i;
      if (!getFullArg(i, "/|$|<$>")) return false;
      if (lastArgMatches("/")) {
        ++i;
        if (!getFullArg(i, swList)) return false;
        if (!handleSwitch(i)) return false;
        if (singleOnly) break;
      } else {
        break;
      }
    }
    return true;
  };

  auto needSource = [&]() -> bool {
    if (!db_.sourceHasBeenRead) {
      io_.printRaw("?No source file has been read in.  Use READ first.\n");
      return false;
    }
    return true;
  };

  auto defaultStmtPrompt = [&](StmtId stmt) -> std::string {
    if (stmt > 0 && stmt <= db_.numStatements) {
      return " <" + db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName + ">";
    }
    return {};
  };

  bool ok = false;

  if (!toolsMode) {
    const std::string_view topList =
        !pfasMode
            ? "DBG|HELP|READ|WRITE|PROVE|MINIMIZE_ALL|SHOW|SEARCH|SAVE|SUBMIT|OPEN|CLOSE|"
              "SET|FILE|BEEP|EXIT|QUIT|ERASE|VERIFY|MARKUP|MORE|TOOLS|MIDI|<HELP>"
            : "DBG|HELP|WRITE|SHOW|SEARCH|SAVE|SUBMIT|OPEN|CLOSE|"
              "SET|FILE|BEEP|EXIT|_EXIT_PA|QUIT|VERIFY|INITIALIZE|ASSIGN|REPLACE|"
              "LET|UNIFY|IMPROVE|MINIMIZE_WITH|EXPAND|MATCH|DELETE|UNDO|REDO|"
              "MARKUP|MORE|TOOLS|MIDI|<HELP>";
    if (!getFullArg(0, topList)) return false;

    if (cmdMatches("HELP")) {
      if (!getFullArg(1,
          "LANGUAGE|PROOF_ASSISTANT|MM-PA|BEEP|EXIT|QUIT|READ|ERASE|"
          "OPEN|CLOSE|SHOW|SEARCH|SET|VERIFY|SUBMIT|SYSTEM|PROVE|FILE|WRITE|"
          "MARKUP|ASSIGN|REPLACE|MATCH|UNIFY|LET|INITIALIZE|DELETE|IMPROVE|"
          "MINIMIZE_WITH|MINIMIZE_ALL|EXPAND|UNDO|REDO|SAVE|DEMO|INVOKE|CLI|EXPLORE|TEX|"
          "LATEX|HTML|COMMENTS|BIBLIOGRAPHY|MORE|TOOLS|MIDI|$|<$>")) return false;
      if (cmdMatches("HELP OPEN") || cmdMatches("HELP CLOSE")) {
        ok = getFullArg(2, "LOG|TEX|<LOG>");
      } else if (cmdMatches("HELP SHOW")) {
        ok = getFullArg(2, "MEMORY|SETTINGS|LABELS|SOURCE|STATEMENT|PROOF|NEW_PROOF|USAGE|TRACE_BACK|ELAPSED_TIME|DISCOURAGED|<MEMORY>");
      } else if (cmdMatches("HELP SET")) {
        ok = getFullArg(2, "ECHO|SCROLL|WIDTH|HEIGHT|UNDO|UNIFICATION_TIMEOUT|DISCOURAGEMENT|CONTRIBUTOR|ROOT_DIRECTORY|EMPTY_SUBSTITUTION|SEARCH_LIMIT|JEREMY_HENTY_FILTER|<ECHO>");
      } else if (cmdMatches("HELP VERIFY")) {
        ok = getFullArg(2, "PROOF|MARKUP|<PROOF>");
      } else if (cmdMatches("HELP WRITE")) {
        ok = getFullArg(2, "SOURCE|THEOREM_LIST|BIBLIOGRAPHY|RECENT_ADDITIONS|<SOURCE>");
      } else if (cmdMatches("HELP FILE")) {
        ok = getFullArg(2, "SEARCH");
      } else if (cmdMatches("HELP SAVE")) {
        ok = getFullArg(2, "PROOF|NEW_PROOF|<PROOF>");
      } else {
        ok = true;
      }
    } else if (cmdMatches("READ")) {
      if (!getFullArg(1, "& What is the name of the source input file? ")) return false;
      ok = parseSwitches(1, "VERIFY|<VERIFY>", [](std::size_t) { return true; }, true);
    } else if (cmdMatches("WRITE")) {
      if (!getFullArg(1, "SOURCE|THEOREM_LIST|BIBLIOGRAPHY|RECENT_ADDITIONS|<SOURCE>")) return false;
      if (!needSource()) return false;
      if (cmdMatches("WRITE SOURCE")) {
        if (!getFullArg(2, "* What is the name of the source output file <" + io_.inputFn + ">? ")) return false;
        if (io_.inputFn == fullArg[2]) {
          io_.print("The input file will be renamed %s~1.\n", io_.inputFn.c_str());
        }
        ok = parseSwitches(2, "FORMAT|REWRAP|SPLIT|NO_VERSIONING|KEEP_INCLUDES|EXTRACT|<REWRAP>",
                           [&](std::size_t& idx) {
                             if (lastArgMatches("EXTRACT")) {
                               ++idx;
                               return getFullArg(idx, "* What statement label? ");
                             }
                             return true;
                           });
      } else if (cmdMatches("WRITE THEOREM_LIST")) {
        ok = parseSwitches(1, "THEOREMS_PER_PAGE|SHOW_LEMMAS|HTML|ALT_HTML|NO_VERSIONING|<THEOREMS_PER_PAGE>",
                           [&](std::size_t& idx) {
                             if (lastArgMatches("THEOREMS_PER_PAGE")) {
                               ++idx;
                               return getFullArg(idx, "# How many theorems per page <100>? ");
                             }
                             return true;
                           });
      } else if (cmdMatches("WRITE BIBLIOGRAPHY")) {
        if (!getFullArg(2, "* What is the bibliography HTML input/output file <mmbiblio.html>? ")) return false;
        io_.print("The old file will be renamed %s~1.\n", fullArg[2].c_str());
        ok = true;
      } else if (cmdMatches("WRITE RECENT_ADDITIONS")) {
        if (!getFullArg(2, "* What is the Recent Additions HTML input/output file <mmrecent.html>? ")) return false;
        io_.print("The old file will be renamed %s~1.\n", fullArg[2].c_str());
        ok = parseSwitches(2, "LIMIT|HTML|ALT_HTML|<LIMIT>",
                           [&](std::size_t& idx) {
                             if (lastArgMatches("LIMIT")) {
                               ++idx;
                               return getFullArg(idx, "# How many most recent theorems <100>? ");
                             }
                             return true;
                           });
      }
    } else if (cmdMatches("OPEN")) {
      if (!getFullArg(1, "LOG|TEX|<LOG>")) return false;
      if (cmdMatches("OPEN LOG")) {
        if (io_.logFileOpen) {
          io_.printLongLine("?Sorry, the log file \"" + logFileName +
                            "\" is currently open.  Type CLOSE LOG to close the current log if you want to open another one.",
                            "", " ");
          return false;
        }
        ok = getFullArg(2, "* What is the name of logging output file? ");
      } else if (cmdMatches("OPEN TEX")) {
        if (!needSource()) return false;
        if (texFileOpen) {
          io_.printLongLine("?Sorry, the LaTeX file \"" + texFileName +
                            "\" is currently open.  Type CLOSE TEX to close the current LaTeX file if you want to open another one.",
                            "", " ");
          return false;
        }
        if (!getFullArg(2, "* What is the name of LaTeX output file? ")) return false;
        ok = parseSwitches(2, "NO_HEADER|OLD_TEX|<NO_HEADER>", [](std::size_t) { return true; });
      }
    } else if (cmdMatches("CLOSE")) {
      ok = getFullArg(1, "LOG|TEX|<LOG>");
    } else if (cmdMatches("FILE")) {
      if (!getFullArg(1, "SEARCH")) return false;
      if (!getFullArg(2, "& What is the name of the file to search? ")) return false;
      if (!getFullArg(3, "* What is the string to search for? ")) return false;
      ok = parseSwitches(3, "FROM_LINE|TO_LINE|<FROM_LINE>",
                         [&](std::size_t& idx) {
                           if (lastArgMatches("FROM_LINE")) {
                             ++idx;
                             return getFullArg(idx, "# From what line number <1>? ");
                           }
                           if (lastArgMatches("TO_LINE")) {
                             ++idx;
                             return getFullArg(idx, "# To what line number <999999>? ");
                           }
                           return true;
                         });
    } else if (cmdMatches("SHOW")) {
      const std::string_view sl =
          !pfasMode ? "SETTINGS|LABELS|STATEMENT|SOURCE|PROOF|MEMORY|TRACE_BACK|USAGE|ELAPSED_TIME|DISCOURAGED|<SETTINGS>"
                    : "NEW_PROOF|SETTINGS|LABELS|STATEMENT|SOURCE|PROOF|MEMORY|TRACE_BACK|USAGE|ELAPSED_TIME|DISCOURAGED|<SETTINGS>";
      if (!getFullArg(1, sl)) return false;
      const std::string defArg = defaultStmtPrompt(showStatement);
      if (cmdMatches("SHOW TRACE_BACK")) {
        if (!needSource()) return false;
        if (!getFullArg(2, "* What is the statement label" + defArg + "? ")) return false;
        ok = parseSwitches(2, "ALL|ESSENTIAL|AXIOMS|TREE|DEPTH|COUNT_STEPS|MATCH|TO|<ALL>",
                           [&](std::size_t& idx) {
                             if (lastArgMatches("DEPTH")) { ++idx; return getFullArg(idx, "# How many indentation levels <999>? "); }
                             if (lastArgMatches("MATCH")) { ++idx; return getFullArg(idx, "* What statement label? "); }
                             if (lastArgMatches("TO"))    { ++idx; return getFullArg(idx, "* What statement label? "); }
                             return true;
                           });
      } else if (cmdMatches("SHOW USAGE")) {
        if (!needSource()) return false;
        if (!getFullArg(2, "* What is the statement label" + defArg + "? ")) return false;
        ok = parseSwitches(2, "DIRECT|RECURSIVE|ALL|<DIRECT>", [](std::size_t) { return true; });
      } else if (cmdMatches("SHOW LABELS")) {
        if (!needSource()) return false;
        if (!getFullArg(2, "* What are the labels to match (* = wildcard) <*>?")) return false;
        ok = parseSwitches(2, "ALL|LINEAR|<ALL>", [](std::size_t) { return true; });
      } else if (cmdMatches("SHOW STATEMENT")) {
        if (!needSource()) return false;
        if (!getFullArg(2, "* What is the statement label" + defArg + "? ")) return false;
        ok = parseSwitches(2, "FULL|COMMENT|TEX|OLD_TEX|HTML|ALT_HTML|TIME|BRIEF_HTML|BRIEF_ALT_HTML|MNEMONICS|NO_VERSIONING|<FULL>",
                           [](std::size_t) { return true; });
      } else if (cmdMatches("SHOW SOURCE")) {
        if (!needSource()) return false;
        ok = getFullArg(2, "* What is the statement label" + defArg + "? ");
      } else if (cmdMatches("SHOW PROOF")) {
        if (!needSource()) return false;
        if (!getFullArg(2, "* What is the statement label" + defArg + "? ")) return false;
        ok = parseSwitches(2,
            "ESSENTIAL|ALL|UNKNOWN|FROM_STEP|TO_STEP|DEPTH|REVERSE|VERBOSE|NORMAL|PACKED|"
            "COMPRESSED|EXPLICIT|FAST|OLD_COMPRESSION|STATEMENT_SUMMARY|DETAILED_STEP|TEX|"
            "OLD_TEX|HTML|LEMMON|START_COLUMN|NO_REPEATED_STEPS|RENUMBER|SIZE|<ESSENTIAL>",
            [&](std::size_t& idx) {
              if (lastArgMatches("FROM_STEP")) { ++idx; return getFullArg(idx, "# From what step <1>? "); }
              if (lastArgMatches("TO_STEP"))   { ++idx; return getFullArg(idx, "# To what step <9999>? "); }
              if (lastArgMatches("DEPTH"))     { ++idx; return getFullArg(idx, "# How many indentation levels <999>? "); }
              if (lastArgMatches("DETAILED_STEP")) { ++idx; return getFullArg(idx, "# Display details of what step <1>? "); }
              if (lastArgMatches("START_COLUMN"))  { ++idx; return getFullArg(idx, "# At what column should the formula start <" + std::to_string(kDefaultColumn) + ">? "); }
              return true;
            });
      } else if (cmdMatches("SHOW NEW_PROOF")) {
        if (!needSource()) return false;
        ok = parseSwitches(1,
            "ESSENTIAL|ALL|UNKNOWN|FROM_STEP|TO_STEP|DEPTH|REVERSE|VERBOSE|NORMAL|PACKED|"
            "COMPRESSED|EXPLICIT|OLD_COMPRESSION|NOT_UNIFIED|TEX|HTML|LEMMON|START_COLUMN|"
            "NO_REPEATED_STEPS|RENUMBER|<ESSENTIAL>",
            [&](std::size_t& idx) {
              if (lastArgMatches("FROM_STEP")) { ++idx; return getFullArg(idx, "# From what step <1>? "); }
              if (lastArgMatches("TO_STEP"))   { ++idx; return getFullArg(idx, "# To what step <9999>? "); }
              if (lastArgMatches("DEPTH"))     { ++idx; return getFullArg(idx, "# How many indentation levels <999>? "); }
              if (lastArgMatches("START_COLUMN")) { ++idx; return getFullArg(idx, "# At what column should the formula start <" + std::to_string(kDefaultColumn) + ">? "); }
              return true;
            });
      } else {
        ok = true;
      }
    } else if (cmdMatches("SEARCH")) {
      if (!needSource()) return false;
      if (!getFullArg(1, "* What are the labels to match (* = wildcard) <*>?")) return false;
      if (!getFullArg(2, "* Search for what math symbol string? ")) return false;
      ok = parseSwitches(2, "ALL|COMMENTS|JOIN|<ALL>", [](std::size_t) { return true; });
    } else if (cmdMatches("SAVE")) {
      if (!getFullArg(1, !pfasMode ? "PROOF|<PROOF>" : "NEW_PROOF|PROOF|<NEW_PROOF>")) return false;
      if (!needSource()) return false;
      if (cmdMatches("SAVE PROOF")) {
        if (!getFullArg(2, "* What is the statement label" + defaultStmtPrompt(showStatement) + "? ")) return false;
        ok = parseSwitches(2, "NORMAL|PACKED|COMPRESSED|EXPLICIT|FAST|OLD_COMPRESSION|TIME|<NORMAL>",
                           [](std::size_t) { return true; });
      } else {
        ok = parseSwitches(1, "NORMAL|PACKED|COMPRESSED|EXPLICIT|OLD_COMPRESSION|OVERRIDE|<NORMAL>",
                           [](std::size_t) { return true; });
      }
    } else if (cmdMatches("PROVE")) {
      if (!needSource()) return false;
      if (db_.proveStatement == 0) db_.proveStatement = showStatement;
      if (!getFullArg(1, "* What is the label of the statement you want to try proving" +
                             defaultStmtPrompt(db_.proveStatement) + "? ")) return false;
      ok = parseSwitches(1, "OVERRIDE|<OVERRIDE>", [](std::size_t) { return true; }, true);
    } else if (cmdMatches("MINIMIZE_ALL")) {
      if (!needSource()) return false;
      if (!getFullArg(1, "* What statement label match pattern <*>? ")) return false;
      ok = parseSwitches(1,
          "WITH|START|END|EXCEPT|ALLOW_NEW_AXIOMS|NO_NEW_AXIOMS_FROM|FORBID|"
          "INCLUDE_MATHBOXES|OVERRIDE|DRY_RUN|BRIEF|VERBOSE|TIME|JOBS|<WITH>",
          [&](std::size_t& idx) {
            if (lastArgMatches("WITH") || lastArgMatches("EXCEPT") ||
                lastArgMatches("ALLOW_NEW_AXIOMS") || lastArgMatches("NO_NEW_AXIOMS_FROM") ||
                lastArgMatches("FORBID")) {
              ++idx;
              return getFullArg(idx, "* What statement label match pattern? ");
            }
            if (lastArgMatches("START")) {
              ++idx;
              return getFullArg(idx, "* What starting statement label? ");
            }
            if (lastArgMatches("END")) {
              ++idx;
              return getFullArg(idx, "* What ending statement label? ");
            }
            if (lastArgMatches("JOBS")) {
              ++idx;
              return getFullArg(idx, "# How many worker threads? ");
            }
            return true;
          });
    } else if (cmdMatches("MATCH")) {
      if (!getFullArg(1, "STEP|ALL|<ALL>")) return false;
      if (cmdMatches("MATCH STEP")) {
        if (!getFullArg(2, "# What step number? ")) return false;
        ok = parseSwitches(2, "MAX_ESSENTIAL_HYP|<MAX_ESSENTIAL_HYP>",
                           [&](std::size_t& idx) {
                             ++idx;
                             return getFullArg(idx, "# Maximum number of essential hypotheses to allow for a match <0>? ");
                           }, true);
      } else {
        ok = parseSwitches(1, "ESSENTIAL|MAX_ESSENTIAL_HYP|<ESSENTIAL>",
                           [&](std::size_t& idx) {
                             if (lastArgMatches("MAX_ESSENTIAL_HYP")) {
                               ++idx;
                               return getFullArg(idx, "# Maximum number of essential hypotheses to allow for a match <0>? ");
                             }
                             return true;
                           });
      }
    } else if (cmdMatches("INITIALIZE")) {
      if (!getFullArg(1, "STEP|ALL|USER|<ALL>")) return false;
      ok = cmdMatches("INITIALIZE STEP") ? getFullArg(2, "# What step number? ") : true;
    } else if (cmdMatches("IMPROVE")) {
      if (!getFullArg(1, "* What step number, or FIRST, or LAST, or ALL <ALL>? ")) return false;
      ok = parseSwitches(1, "DEPTH|NO_DISTINCT|1|2|3|SUBPROOFS|OVERRIDE|INCLUDE_MATHBOXES|<DEPTH>",
                         [&](std::size_t& idx) {
                           if (lastArgMatches("DEPTH")) {
                             ++idx;
                             return getFullArg(idx, "# What is maximum depth for searching statements with $e hypotheses <0>? ");
                           }
                           return true;
                         });
    } else if (cmdMatches("MINIMIZE_WITH")) {
      if (!getFullArg(1, "* What statement label? ")) return false;
      ok = parseSwitches(1,
          "VERBOSE|MAY_GROW|EXCEPT|OVERRIDE|INCLUDE_MATHBOXES|ALLOW_NEW_AXIOMS|NO_NEW_AXIOMS_FROM|FORBID|TIME|<VERBOSE>",
          [&](std::size_t& idx) {
            if (lastArgMatches("EXCEPT") || lastArgMatches("ALLOW_NEW_AXIOMS") ||
                lastArgMatches("NO_NEW_AXIOMS_FROM") || lastArgMatches("FORBID")) {
              ++idx;
              return getFullArg(idx, "* What statement label match pattern? ");
            }
            return true;
          });
    } else if (cmdMatches("EXPAND")) {
      ok = getFullArg(1, "* What statement label? ");
    } else if (cmdMatches("UNIFY")) {
      if (!getFullArg(1, "STEP|ALL|<ALL>")) return false;
      if (cmdMatches("UNIFY STEP")) ok = getFullArg(2, "# What step number? ");
      else ok = parseSwitches(1, "INTERACTIVE|<INTERACTIVE>", [](std::size_t) { return true; }, true);
    } else if (cmdMatches("DELETE")) {
      if (!getFullArg(1, "STEP|ALL|FLOATING_HYPOTHESES|<STEP>")) return false;
      ok = lastArgMatches("STEP") ? getFullArg(2, "# What step number? ") : true;
    } else if (cmdMatches("REPLACE")) {
      if (!getFullArg(1, "* What step number, or FIRST, or LAST <LAST>? ")) return false;
      if (!getFullArg(2, "* With what statement label? ")) return false;
      ok = parseSwitches(2, "OVERRIDE|<OVERRIDE>", [](std::size_t) { return true; }, true);
    } else if (cmdMatches("LET")) {
      if (!getFullArg(1, "STEP|VARIABLE|<STEP>")) return false;
      if (cmdMatches("LET STEP")) {
        if (!getFullArg(2, "* What step number, or FIRST, or LAST <LAST>? ")) return false;
      } else {
        if (!getFullArg(2, "* Assign what variable (format $nn)? ")) return false;
      }
      if (!getFullArg(3, "=|<=>")) return false;
      ok = getFullArg(4, "* With what math symbol string? ");
    } else if (cmdMatches("ASSIGN")) {
      if (!getFullArg(1, "* What step number, or FIRST, or LAST <LAST>? ")) return false;
      if (!getFullArg(2, "* With what statement label? ")) return false;
      ok = parseSwitches(2, "NO_UNIFY|OVERRIDE|<NO_UNIFY>", [](std::size_t) { return true; });
    } else if (cmdMatches("UNDO") || cmdMatches("REDO") || cmdMatches("ERASE") || cmdMatches("TOOLS")) {
      ok = true;
    } else if (cmdMatches("SET")) {
      if (!getFullArg(1, "WIDTH|HEIGHT|UNDO|ECHO|SCROLL|DEBUG|MEMORY_STATUS|SEARCH_LIMIT|"
                         "UNIFICATION_TIMEOUT|DISCOURAGEMENT|CONTRIBUTOR|ROOT_DIRECTORY|"
                         "EMPTY_SUBSTITUTION|JEREMY_HENTY_FILTER|<WIDTH>")) return false;
      if (cmdMatches("SET DEBUG")) {
        if (!getFullArg(2, "FLAG|OFF|<OFF>")) return false;
        ok = lastArgMatches("FLAG") ? getFullArg(3, "4|5|6|7|8|9|<5>") : true;
      } else if (cmdMatches("SET ECHO")) {
        ok = getFullArg(2, commandEcho ? "ON|OFF|<OFF>" : "ON|OFF|<ON>");
      } else if (cmdMatches("SET SCROLL")) {
        ok = getFullArg(2, io_.scrollMode ? "CONTINUOUS|PROMPTED|<CONTINUOUS>" : "CONTINUOUS|PROMPTED|<PROMPTED>");
      } else if (cmdMatches("SET DISCOURAGEMENT")) {
        ok = getFullArg(2, db_.globalDiscouragement ? "ON|OFF|<OFF>" : "ON|OFF|<ON>");
      } else if (cmdMatches("SET MEMORY_STATUS")) {
        ok = getFullArg(2, memoryStatus ? "ON|OFF|<OFF>" : "ON|OFF|<ON>");
      } else if (cmdMatches("SET JEREMY_HENTY_FILTER")) {
        ok = getFullArg(2, hentyFilter ? "ON|OFF|<OFF>" : "ON|OFF|<ON>");
      } else if (cmdMatches("SET CONTRIBUTOR")) {
        ok = getFullArg(2, "* What is the contributor name for SAVE (NEW_)PROOF <" + db_.contributorName + ">? ");
      } else if (cmdMatches("SET ROOT_DIRECTORY")) {
        ok = getFullArg(2, "* What is the root directory path (use space if none) <" + rootDirectory + ">? ");
      } else if (cmdMatches("SET SEARCH_LIMIT")) {
        ok = getFullArg(2, "# What is search limit for IMPROVE command <" + std::to_string(userMaxProveFloat) + ">? ");
      } else if (cmdMatches("SET UNIFICATION_TIMEOUT")) {
        ok = getFullArg(2, "# What is maximum number of unification trials <" + std::to_string(userMaxUnifTrials) + ">? ");
      } else if (cmdMatches("SET WIDTH")) {
        ok = getFullArg(2, "# What is maximum line length on your screen <" + std::to_string(io_.screenWidth) + ">? ");
      } else if (cmdMatches("SET HEIGHT")) {
        ok = getFullArg(2, "# What is number of lines your screen displays <" + std::to_string(io_.screenHeight) + ">? ");
      } else if (cmdMatches("SET UNDO")) {
        ok = getFullArg(2, "# What is the maximum number of UNDOs <" + std::to_string(undoStackSize) + ">? ");
      } else if (cmdMatches("SET EMPTY_SUBSTITUTION")) {
        ok = getFullArg(2, minSubstLen == 0 ? "ON|OFF|<OFF>" : "ON|OFF|<ON>");
      }
    } else if (cmdMatches("MORE")) {
      ok = getFullArg(1, "* What is the name of the file to display? ");
    } else if (cmdMatches("VERIFY")) {
      if (!getFullArg(1, "PROOF|MARKUP|<PROOF>")) return false;
      if (!needSource()) return false;
      if (cmdMatches("VERIFY PROOF")) {
        if (!getFullArg(2, "* What are the labels to match (* = wildcard) <*>?")) return false;
        ok = parseSwitches(2, "SYNTAX_ONLY|<SYNTAX_ONLY>", [](std::size_t) { return true; }, true);
      } else if (cmdMatches("VERIFY MARKUP")) {
        if (!getFullArg(2, "* What are the labels to match (* = wildcard) <*>?")) return false;
        ok = parseSwitches(2,
            "DATE_SKIP|FILE_SKIP|TOP_DATE_SKIP|VERBOSE|FILE_CHECK|TOP_DATE_CHECK|UNDERSCORE_SKIP|MATHBOX_SKIP|<DATE_SKIP>",
            [](std::size_t) { return true; });
      }
    } else if (cmdMatches("DBG")) {
      ok = getFullArg(1, "* What is the debugging string? ");
    } else if (cmdMatches("MARKUP")) {
      if (!needSource()) return false;
      if (!getFullArg(1, "* What is the name of the input file with markup? ")) return false;
      if (!getFullArg(2, "* What is the name of the HTML output file? ")) return false;
      ok = parseSwitches(2, "HTML|ALT_HTML|SYMBOLS|LABELS|NUMBER_AFTER_LABEL|BIB_REFS|UNDERSCORES|CSS|<ALT_HTML>",
                         [](std::size_t) { return true; });
    } else if (cmdMatches("MIDI")) {
      if (!needSource()) return false;
      if (!getFullArg(1, "* Statement label to create MIDI for (* matches any substring) <*>?")) return false;
      ok = parseSwitches(1, "PARAMETER|<PARAMETER>",
                         [&](std::size_t& idx) {
                           ++idx;
                           return getFullArg(idx, "* What is the parameter string <FSH>?");
                         }, true);
    } else if (cmdMatches("EXIT") || cmdMatches("QUIT") || cmdMatches("_EXIT_PA")) {
      ok = parseSwitches(0, "FORCE|<FORCE>", [](std::size_t) { return true; }, true);
    } else if (cmdMatches("SUBMIT")) {
      if (!getFullArg(1, "& What is the name of command file to run <mm.cmd>? ")) return false;
      ok = parseSwitches(1, "SILENT|<SILENT>", [](std::size_t) { return true; }, true);
    } else if (cmdMatches("BEEP")) {
      ok = true;
    }
  } else {
    // TOOLS> mode
    if (!getFullArg(0,
        "HELP|SUBMIT|ADD|DELETE|SUBSTITUTE|S|SWAP|CLEAN|INSERT|BREAK|BUILD|MATCH|SORT|"
        "UNDUPLICATE|DUPLICATE|UNIQUE|REVERSE|RIGHT|PARALLEL|NUMBER|COUNT|COPY|C|TYPE|T|"
        "TAG|UPDATE|BEEP|B|EXIT|QUIT|<HELP>")) return false;
    if (cmdMatches("HELP")) {
      ok = getFullArg(1,
          "ADD|DELETE|SUBSTITUTE|S|SWAP|CLEAN|INSERT|BREAK|BUILD|MATCH|SORT|"
          "UNDUPLICATE|DUPLICATE|UNIQUE|REVERSE|RIGHT|PARALLEL|NUMBER|COUNT|"
          "TYPE|T|TAG|UPDATE|BEEP|B|EXIT|QUIT|COPY|C|SUBMIT|SYSTEM|CLI|$|<$>");
    } else if (cmdMatches("ADD") || cmdMatches("TAG")) {
      if (!getFullArg(1, "& Input/output file? ")) return false;
      if (!getFullArg(2, "* String to add to beginning of each line <>? ")) return false;
      if (!getFullArg(3, "* String to add to end of each line <>? ")) return false;
      if (cmdMatches("TAG")) {
        if (!getFullArg(4, "* String to match to start range (null = any line) <>? ")) return false;
        if (!getFullArg(5, "# Which occurrence of start match to start range <1>? ")) return false;
        if (!getFullArg(6, "* String to match to end range (null = any line) <>? ")) return false;
        if (!getFullArg(7, "# Which occurrence of end match to end range <1>? ")) return false;
      }
      ok = true;
    } else if (cmdMatches("DELETE")) {
      ok = getFullArg(1, "& Input/output file? ") &&
           getFullArg(2, "* String from which to start deleting (CR = beginning of line) <>? ") &&
           getFullArg(3, "* String at which to stop deleting (CR = end of line) <>? ");
    } else if (cmdMatches("CLEAN")) {
      ok = getFullArg(1, "& Input/output file? ") &&
           getFullArg(2, "* Subcommand(s) (D,B,E,R,Q,T,U,P,G,C,L,V) <B,E,R>? ");
    } else if (cmdMatches("SWAP")) {
      ok = getFullArg(1, "& Input/output file? ") &&
           getFullArg(2, "* Character string to match between the halves to be swapped? ");
    } else if (cmdMatches("SUBSTITUTE") || cmdMatches("S")) {
      ok = getFullArg(1, "& Input/output file? ") &&
           getFullArg(2, "* String to replace? ") &&
           getFullArg(3, "* Replace it with <>? ") &&
           getFullArg(4, "* Which occurrence in the line (1,2,... or ALL or EACH) <1>? ") &&
           getFullArg(5, "* Additional match required on line (null = match all) <>? ");
    } else if (cmdMatches("INSERT")) {
      ok = getFullArg(1, "& Input/output file? ") &&
           getFullArg(2, "* String to insert in each line <!>? ") &&
           getFullArg(3, "# Column at which to insert the string <1>? ");
    } else if (cmdMatches("BREAK")) {
      ok = getFullArg(1, "& Input/output file? ") &&
           getFullArg(2, "* Special characters to use as token delimiters <()[],=:;{}>? ");
    } else if (cmdMatches("MATCH")) {
      ok = getFullArg(1, "& Input/output file? ") &&
           getFullArg(2, "* String to match on each line (null = any non-blank line) <>? ") &&
           getFullArg(3, "* Output those lines containing the string (Y) or those not (N) <Y>? ");
    } else if (cmdMatches("SORT")) {
      ok = getFullArg(1, "& Input/output file? ") &&
           getFullArg(2, "* String to start key on each line (null string = column 1) <>? ");
    } else if (cmdMatches("UNDUPLICATE") || cmdMatches("DUPLICATE") || cmdMatches("UNIQUE") ||
               cmdMatches("REVERSE") || cmdMatches("BUILD") || cmdMatches("RIGHT")) {
      ok = getFullArg(1, "& Input/output file? ");
    } else if (cmdMatches("COUNT")) {
      ok = getFullArg(1, "& Input file? ") && getFullArg(2, "* String to count <;>? ");
    } else if (cmdMatches("COPY") || cmdMatches("C")) {
      ok = getFullArg(1, "* Comma-separated list of input files? ") &&
           getFullArg(2, "* Output file? ");
    } else if (cmdMatches("NUMBER")) {
      ok = getFullArg(1, "* Output file <n.tmp>? ") &&
           getFullArg(2, "# First number <1>? ") &&
           getFullArg(3, "# Last number <10>? ") &&
           getFullArg(4, "# Increment <1>? ");
    } else if (cmdMatches("TYPE") || cmdMatches("T")) {
      ok = getFullArg(1, "& File to display on the screen? ") &&
           getFullArg(2, "* Num. lines to type or ALL (nothing = 10) <$>? ");
    } else if (cmdMatches("UPDATE")) {
      io_.printRaw("Warning: Do not comment out code - delete it before running UPDATE!  If\n");
      io_.printRaw("rerunning UPDATE, do not tamper with \"start/end of deleted section\" comments!\n");
      io_.printRaw("Edit out tag on header comment line!  Review the output file!\n");
      if (!getFullArg(1, "& Original (reference) program input file? ")) return false;
      if (!getFullArg(2, "& Edited program input file? ")) return false;
      if (!getFullArg(3, "* Edited program output file with revisions tagged <" + fullArg[2] + ">? ")) return false;
      if (fullArg[2] == fullArg[3]) {
        io_.print("The input file will be renamed %s~1.\n", fullArg[2].c_str());
      }
      const long nextRev = highestRevisionFn ? (highestRevisionFn(fullArg[1], io_) + 1) : 1;
      ok = getFullArg(4, "* Revision tag for added lines </* #" + std::to_string(nextRev) + " */>? ") &&
           getFullArg(5, "# Successive lines required for match (more = better sync) <3>? ");
    } else if (cmdMatches("PARALLEL")) {
      if (!getFullArg(1, "& Left file? ")) return false;
      if (!getFullArg(2, "& Right file? ")) return false;
      ok = getFullArg(3, "* Output file <" + fullArg[1] + ">? ") &&
           getFullArg(4, "* String to insert between the 2 input lines <>? ");
    } else if (cmdMatches("SUBMIT")) {
      if (!getFullArg(1, "& What is the name of command file to run <tools.cmd>? ")) return false;
      ok = parseSwitches(1, "SILENT|<SILENT>", [](std::size_t) { return true; }, true);
    } else if (cmdMatches("BEEP") || cmdMatches("B") || cmdMatches("EXIT") || cmdMatches("QUIT")) {
      ok = true;
    }
  }

  if (!ok) return false;

  if (!fullArg.empty() && fullArg.back() == std::string(1, '\3')) {
    fullArg.pop_back();
  }
  if (fullArg.size() > rawArgs.size()) {
    io_.bug(1102);
    return false;
  }
  if (fullArg.size() < rawArgs.size()) {
    printCommandError(io_.commandPrompt + commandLine, fullArg.size(),
                      "?Too many arguments.  Use quotes around arguments with special characters and around Unix file names with \"/\"s.");
    return false;
  }
  fullArgString.clear();
  for (std::size_t i = 0; i < fullArg.size(); ++i) {
    if (i > 0) fullArgString.push_back(' ');
    fullArgString += fullArg[i];
  }
  return true;
}

}  // namespace mm
