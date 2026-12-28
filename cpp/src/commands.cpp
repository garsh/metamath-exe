#include "commands.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <thread>
#include <unordered_set>

#include "compress.hpp"
#include "str_util.hpp"

namespace mm {

namespace {

constexpr int kSubtypeSyntax = 1;
constexpr int kSubtypeDefinition = 2;
constexpr int kSubtypeAxiom = 3;
constexpr int kSubtypeTheorem = 4;

inline void appendHtmlPrefix(std::string& out, bool altHtml, std::string_view font) {
  if (altHtml) {
    out.append("<SPAN ");
    out.append(font);
    out.push_back('>');
  }
}

inline void appendHtmlSuffix(std::string& out, bool altHtml) {
  if (altHtml) out.append("</SPAN>");
}

inline std::string_view htmlHomePrefix(std::string_view htmlHome) {
  return (htmlHome.find("mmset.html") != std::string_view::npos)
             ? "mmset.html"
             : "../mpeuni/mmset.html";
}

inline bool hasLabelWildcard(std::string_view s) noexcept {
  return s.find_first_of("*?=~%#@,") != std::string_view::npos;
}

inline bool hasStarOrQuestion(std::string_view s) noexcept {
  return s.find_first_of("*?") != std::string_view::npos;
}

inline std::string doubleSpaces(std::string_view s) {
  std::string out;
  out.reserve(s.size() + s.size() / 2 + 4);
  for (char c : s) {
    out.push_back(c);
    if (c == ' ') out.push_back(' ');
  }
  return out;
}

inline void replaceAll(std::string& s, std::string_view from, std::string_view to) {
  if (from.empty()) return;
  std::size_t pos = 0;
  while ((pos = s.find(from, pos)) != std::string::npos) {
    s.replace(pos, from.size(), to);
    pos += to.size();
  }
}

inline std::string formatDoubleInt(long v) {
  return std::to_string(v);
}

inline std::string formatDoubleAsC(double v) {
  return formatNum(v);
}

inline std::string makeSpaces(long count) {
  return count > 0 ? std::string(static_cast<std::size_t>(count), ' ') : std::string();
}

// Helper for typeStatement() and writeExtractedSource() to build description+label safely.
inline void appendSectionView(std::string& dst, const SectionSlice& slice,
                              std::string_view sourceBuf) {
  const std::string_view v = slice.view(sourceBuf);
  dst.append(v.data(), v.size());
}

}  // namespace

std::string bigAdd(std::string_view bignum1, std::string_view bignum2) {
  const std::size_t len1 = bignum1.size();
  const std::size_t len2 = bignum2.size();
  const std::size_t maxlen = std::max(len1, len2);
  std::string out;
  out.reserve(maxlen + 1);
  int carry = 0;
  for (std::size_t p = 1; p <= maxlen; ++p) {
    const int d1 = (p <= len1) ? (bignum1[len1 - p] - '0') : 0;
    const int d2 = (p <= len2) ? (bignum2[len2 - p] - '0') : 0;
    int dsum = d1 + d2 + carry;
    if (dsum > 9) {
      dsum -= 10;
      carry = 1;
    } else {
      carry = 0;
    }
    out.push_back(static_cast<char>(dsum + '0'));
  }
  if (carry > 0) out.push_back(static_cast<char>(carry + '0'));
  while (!out.empty() && out.back() == '0') out.pop_back();
  std::reverse(out.begin(), out.end());
  return out;
}

std::string bigSub(std::string_view bignum1, std::string_view bignum2) {
  const std::size_t len1 = bignum1.size();
  std::string cmpl;
  cmpl.resize(len1);
  for (std::size_t p = 0; p < len1; ++p) {
    cmpl[p] = static_cast<char>(9 - (bignum1[p] - '0') + '0');
  }
  std::string res = bigAdd(cmpl, bignum2);
  if (res.size() < len1) {
    res.insert(0, len1 - res.size(), '0');
  }
  for (char& c : res) {
    c = static_cast<char>(9 - (c - '0') + '0');
  }
  std::size_t firstNonZero = 0;
  while (firstNonZero < res.size() && res[firstNonZero] == '0') ++firstNonZero;
  if (firstNonZero > 0) res.erase(0, firstNonZero);
  return res;
}

void Commands::typeStatement(StmtId showStmt, bool briefFlag, bool commentOnlyFlag,
                             bool texFlag, bool htmlFlag) {
  if (showStmt <= 0) io_.bug(225);

  const bool oldTexFlag = hooks.getOldTexFlag ? hooks.getOldTexFlag() : false;
  const bool altHtmlFlag = hooks.getAltHtmlFlag ? hooks.getAltHtmlFlag() : false;
  const std::string_view htmlHome = hooks.getHtmlHome ? hooks.getHtmlHome() : std::string_view{};
  const std::string_view htmlVarColor =
      hooks.getHtmlVarColor ? hooks.getHtmlVarColor() : std::string_view{};
  const std::string_view htmlFont = hooks.getHtmlFont ? hooks.getHtmlFont() : std::string_view{};

  const Statement& st = db_.statements[static_cast<std::size_t>(showStmt)];
  const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(showStmt)];
  const auto math = db_.mathSpan(showStmt);
  int subType = 0;

  if (!commentOnlyFlag && !briefFlag) {
    parser_.assignStmtFileAndLineNum(showStmt);
    std::string str1 = "Statement " + std::to_string(showStmt) +
                       " is located on line " + std::to_string(meta.lineNum) +
                       " of the file ";
    if (!texFlag) {
      if (hooks.assignMathboxInfo) hooks.assignMathboxInfo();
      str1 += "\"" + meta.fileName + "\".";
      if (meta.pinkNumber != 0) {
        str1 += "  Its statement number for HTML pages is " +
                std::to_string(meta.pinkNumber) + ".";
      }
      if (hooks.getMathboxUser) {
        const std::string mbUser = hooks.getMathboxUser(showStmt);
        if (!mbUser.empty()) {
          str1 += "  It is in the mathbox for " + mbUser + ".";
        }
      }
      io_.printLongLine(str1, "", " ");
    } else {
      if (!htmlFlag) io_.printString.clear();
      io_.outputToString = true;
      if (htmlFlag && texFlag) {
        if (st.type == kStmtP) {
          subType = kSubtypeTheorem;
        } else {
          if (st.type != kStmtA) io_.bug(228);
          if (math.empty() ||
              db_.mathTokens[static_cast<std::size_t>(math[0])].tokenName != "|-") {
            subType = kSubtypeSyntax;
          } else if (startsWith(meta.labelName, "ax-")) {
            subType = kSubtypeAxiom;
          } else {
            subType = kSubtypeDefinition;
          }
        }
        std::string_view subName;
        switch (subType) {
          case kSubtypeSyntax: subName = "Syntax Definition"; break;
          case kSubtypeDefinition: subName = "Definition"; break;
          case kSubtypeAxiom: subName = "Axiom"; break;
          case kSubtypeTheorem: subName = "Theorem"; break;
          default: io_.bug(229); break;
        }
        const std::string pink = hooks.pinkHtml ? hooks.pinkHtml(showStmt) : std::string();
        std::string line = "<CENTER><B><FONT SIZE=\"+1\">";
        line.append(subName);
        line.append(" <FONT COLOR=");
        line.append(html_const::kGreenTitleColor);
        line.push_back('>');
        line.append(meta.labelName);
        line.append("</FONT></FONT></B>");
        line.append(pink);
        line.append("</CENTER>");
        io_.printLongLine(line, "", "\"");
      }
      io_.outputToString = false;
    }
  }

  if (!briefFlag || commentOnlyFlag) {
    std::string descr = db_.getDescription(showStmt);
    if (descr.empty()) {
      io_.print("?Warning: Statement \"%s\" has no comment\n", meta.labelName.c_str());
      if (texFlag && !htmlFlag && !oldTexFlag) {
        descr = "TO DO: PUT DESCRIPTION HERE";
      }
    }
    if (!descr.empty()) {
      if (!texFlag) {
        io_.printLongLine("\"" + descr + "\"", "", " ");
      } else {
        if (!htmlFlag) {
          if (!oldTexFlag) {
            std::string_view env = "theorem";
            if (st.type == kStmtA) {
              env = startsWith(meta.labelName, "ax-") ? "axiom" : "definition";
            }
            std::string envStr = "\\begin{";
            envStr.append(env);
            envStr.append("}\\label{");
            envStr.append(env.substr(0, 3));
            envStr.push_back(':');
            envStr.append(meta.labelName);
            envStr.append("} ");
            envStr.append(descr);
            descr = std::move(envStr);
          } else {
            descr = "\n\\vspace{1ex} %2\n\n" + descr;
          }
        }
        if (hooks.printTexComment) {
          hooks.printTexComment(descr, true, html_const::kProcessEverything, true);
        }
      }
    }
  }
  if (commentOnlyFlag && !briefFlag) return;

  std::string htmlDistinctVars;
  bool htmlDistinctVarsCommaFlag = false;
  long distVarGrps = 0;

  if ((briefFlag && !texFlag) || (htmlFlag && texFlag)) {
    const auto disjA = db_.reqDisjASpan(showStmt);
    const auto disjB = db_.reqDisjBSpan(showStmt);
    const std::size_t numD = disjA.size();
    if (numD > 0) {
      std::string str1;
      std::vector<TokenId> ddList;
      for (std::size_t k = 0; k < numD; ++k) {
        const TokenId a = disjA[k];
        const TokenId b = disjB[k];
        const bool aIn = std::find(ddList.begin(), ddList.end(), a) != ddList.end();
        const bool bIn = std::find(ddList.begin(), ddList.end(), b) != ddList.end();
        if (!aIn && !bIn) {
          if (!(htmlFlag && texFlag)) {
            if (k == 0) str1 = "$d";
            else str1 += " $.  $d";
          } else {
            htmlDistinctVars += " &nbsp; ";
            htmlDistinctVarsCommaFlag = false;
            ++distVarGrps;
          }
          ddList.clear();
        }
        for (std::size_t n = 0; n < ddList.size(); ++n) {
          const TokenId cur = ddList[n];
          if (cur != a && cur != b) {
            bool q1 = false;
            bool q2 = false;
            for (std::size_t m = 0; m < numD; ++m) {
              if ((disjA[m] == cur && disjB[m] == a) ||
                  (disjB[m] == cur && disjA[m] == a)) {
                q1 = true;
              }
              if ((disjA[m] == cur && disjB[m] == b) ||
                  (disjB[m] == cur && disjA[m] == b)) {
                q2 = true;
              }
              if (q1 && q2) break;
            }
            if (!q1 || !q2) {
              if (!(htmlFlag && texFlag)) {
                if (k == 0) str1 = "$d";
                else str1 += " $.  $d";
              } else {
                htmlDistinctVars += " &nbsp; ";
                htmlDistinctVarsCommaFlag = false;
                ++distVarGrps;
              }
              ddList.clear();
              break;
            }
          }
        }
        if (std::find(ddList.begin(), ddList.end(), a) == ddList.end()) {
          const std::string& nameA = db_.mathTokens[static_cast<std::size_t>(a)].tokenName;
          if (!(htmlFlag && texFlag)) {
            str1.push_back(' ');
            str1 += nameA;
          } else {
            if (htmlDistinctVarsCommaFlag) htmlDistinctVars.push_back(',');
            htmlDistinctVarsCommaFlag = true;
            htmlDistinctVars += hooks.tokenToTex ? hooks.tokenToTex(nameA, showStmt) : nameA;
          }
          ddList.push_back(a);
        }
        if (std::find(ddList.begin(), ddList.end(), b) == ddList.end()) {
          const std::string& nameB = db_.mathTokens[static_cast<std::size_t>(b)].tokenName;
          if (!(htmlFlag && texFlag)) {
            str1.push_back(' ');
            str1 += nameB;
          } else {
            if (htmlDistinctVarsCommaFlag) htmlDistinctVars.push_back(',');
            htmlDistinctVarsCommaFlag = true;
            htmlDistinctVars += hooks.tokenToTex ? hooks.tokenToTex(nameB, showStmt) : nameB;
          }
          ddList.push_back(b);
        }
      }
      if (!(htmlFlag && texFlag)) {
        str1 += " $.";
        io_.printLongLine(str1, "  ", " ");
      }
    }
  }

  const auto reqHyps = db_.reqHypSpan(showStmt);
  if (briefFlag || texFlag) {
    std::size_t eCount = 0;
    for (StmtId h : reqHyps) {
      const char ht = db_.statements[static_cast<std::size_t>(h)].type;
      if (ht == kStmtE) ++eCount;
      if (subType == kSubtypeSyntax && texFlag && htmlFlag && ht == kStmtF) ++eCount;
    }
    if (eCount > 0) {
      if (texFlag) io_.outputToString = true;
      if (texFlag && htmlFlag) {
        io_.print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%.*s\n",
                  static_cast<int>(html_const::kMintBackgroundColor.size()),
                  html_const::kMintBackgroundColor.data());
        io_.print("SUMMARY=\"%s\">\n", eCount == 1 ? "Hypothesis" : "Hypotheses");
        io_.print("<CAPTION><B>%s</B></CAPTION>\n",
                  eCount == 1 ? "Hypothesis" : "Hypotheses");
        io_.print("<TR><TH>Ref\n");
        io_.print("</TH><TH>Expression</TH></TR>\n");
      }
      for (StmtId h : reqHyps) {
        const char ht = db_.statements[static_cast<std::size_t>(h)].type;
        if (ht != kStmtE && !(subType == kSubtypeSyntax && texFlag && htmlFlag && ht == kStmtF)) {
          continue;
        }
        const std::string& hLabel = db_.stmtMeta[static_cast<std::size_t>(h)].labelName;
        const auto hMath = db_.mathSpan(h);
        std::string prefix = !texFlag ? (std::to_string(h) + " ") : std::string("  ");
        prefix += hLabel;
        prefix += " $";
        prefix.push_back(ht);
        prefix.push_back(' ');
        if (!texFlag) {
          io_.printLongLine(prefix + db_.cvtMToString(hMath) + " $.", "      ", " ");
        } else {
          if (!(htmlFlag && texFlag)) {
            if (oldTexFlag && hooks.printTexLongMath) {
              const std::string cont = makeSpaces(static_cast<long>(prefix.size()));
              hooks.printTexLongMath(hMath, prefix, cont, 0, 0);
            }
          } else {
            io_.outputToString = true;
            io_.print("<TR ALIGN=LEFT><TD>%s</TD><TD>\n", hLabel.c_str());
            if (hooks.printTexLongMath) hooks.printTexLongMath(hMath, "", "", 0, 0);
          }
        }
      }
      if (texFlag && htmlFlag) {
        io_.outputToString = true;
        io_.print("</TABLE></CENTER>\n");
      }
    }
  }

  const char type = st.type;
  std::string str2 = !texFlag ? (std::to_string(showStmt) + " ") : std::string("  ");
  str2 += meta.labelName;
  str2 += " $";
  str2.push_back(type);
  str2.push_back(' ');
  if (!texFlag) {
    std::string line = str2 + db_.cvtMToString(math);
    if (type == kStmtP) line += " $= ...";
    line += " $.";
    io_.printLongLine(line, "      ", " ");
  } else if (!(htmlFlag && texFlag)) {
    if (!oldTexFlag) {
      io_.outputToString = true;
      io_.print("\\begin{align}\n");
      const std::string hypAndAss =
          hooks.getTexOrHtmlHypAndAssertion ? hooks.getTexOrHtmlHypAndAssertion(showStmt)
                                           : std::string();
      io_.printLongLine(hypAndAss + "\\label{eq:" + meta.labelName + "}\\tag{" +
                            meta.labelName + "}",
                        "    ", " ");
      io_.print("\\end{align}\n");
      std::string_view env = "theorem";
      if (type == kStmtA) {
        env = startsWith(meta.labelName, "ax-") ? "axiom" : "definition";
      }
      io_.print("\\end{%.*s}\n", static_cast<int>(env.size()), env.data());
      std::FILE* texFp = hooks.getTexFilePtr ? hooks.getTexFilePtr() : nullptr;
      if (texFp) std::fwrite(io_.printString.data(), 1, io_.printString.size(), texFp);
      io_.printString.clear();
      io_.outputToString = false;
    } else if (hooks.printTexLongMath) {
      const std::string cont = makeSpaces(static_cast<long>(str2.size()));
      hooks.printTexLongMath(math, str2, cont, 0, 0);
    }
  } else {
    io_.outputToString = true;
    io_.print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%.*s\n",
              static_cast<int>(html_const::kMintBackgroundColor.size()),
              html_const::kMintBackgroundColor.data());
    io_.print("SUMMARY=\"Assertion\">\n");
    io_.print("<CAPTION><B>Assertion</B></CAPTION>\n");
    io_.print("<TR><TH>Ref\n");
    io_.print("</TH><TH>Expression</TH></TR>\n");
    std::string row = "<TR ALIGN=LEFT><TD><FONT COLOR=";
    row.append(html_const::kGreenTitleColor);
    row.append("><B>");
    row.append(meta.labelName);
    row.append("</B></FONT></TD><TD>");
    io_.printLongLine(row, "      ", " ");
    if (hooks.printTexLongMath) hooks.printTexLongMath(math, "", "", 0, 0);
    io_.outputToString = true;
    io_.print("</TABLE></CENTER>\n");
  }

  if (briefFlag) return;

  if (type == kStmtA || type == kStmtP) {
    if (texFlag && htmlFlag) {
      io_.outputToString = true;
      io_.print("\n");
      io_.outputToString = false;
    }
    if (!texFlag) {
      io_.print("Its mandatory hypotheses in RPN order are:\n");
      for (StmtId h : reqHyps) {
        const char ht = db_.statements[static_cast<std::size_t>(h)].type;
        const std::string& hLabel = db_.stmtMeta[static_cast<std::size_t>(h)].labelName;
        std::string line = "  " + hLabel + " $";
        line.push_back(ht);
        line.push_back(' ');
        line += db_.cvtMToString(db_.mathSpan(h)) + " $.";
        io_.printLongLine(line, "      ", " ");
      }
      if (reqHyps.empty()) io_.print("  (None)\n");
    } else if (texFlag && htmlFlag) {
      io_.outputToString = true;
      io_.print("\n");
      io_.outputToString = false;
    }

    const auto disjA = db_.reqDisjASpan(showStmt);
    const auto disjB = db_.reqDisjBSpan(showStmt);
    if (!disjA.empty() && !texFlag) {
      std::string dStr;
      for (std::size_t k = 0; k < disjA.size(); ++k) {
        if (k > 0) dStr += ", ";
        dStr.push_back('<');
        dStr += db_.mathTokens[static_cast<std::size_t>(disjA[k])].tokenName;
        dStr.push_back(',');
        dStr += db_.mathTokens[static_cast<std::size_t>(disjB[k])].tokenName;
        dStr.push_back('>');
      }
      io_.printLongLine("Its mandatory disjoint variable pairs are:  " + dStr, "  ", " ");
    }

    if (type == kStmtP && !texFlag) {
      const auto optHyps = db_.getOptHypList(showStmt);
      if (!optHyps.empty()) {
        io_.printLongLine(
            "Its optional hypotheses are:  " +
                db_.cvtRToString(optHyps, false, 0, io_),
            "      ", " ");
      }
    }

    if (type == kStmtP && !meta.optDisjVarsA.empty() && !texFlag) {
      std::string dStr;
      for (std::size_t k = 0; k < meta.optDisjVarsA.size(); ++k) {
        if (k > 0) dStr += ", ";
        dStr.push_back('<');
        dStr += db_.mathTokens[static_cast<std::size_t>(meta.optDisjVarsA[k])].tokenName;
        dStr.push_back(',');
        dStr += db_.mathTokens[static_cast<std::size_t>(meta.optDisjVarsB[k])].tokenName;
        dStr.push_back('>');
      }
      io_.printLongLine("Its optional disjoint variable pairs are:  " + dStr, "  ", " ");
    }

    if (texFlag && htmlFlag) {
      if (!htmlDistinctVars.empty()) {
        io_.outputToString = true;
        std::string line = "<CENTER><A HREF=\"";
        line.append(htmlHomePrefix(htmlHome));
        line.append("#distinct\">Distinct variable</A> group");
        if (distVarGrps > 1) line.push_back('s');
        line.append(": ");
        appendHtmlPrefix(line, altHtmlFlag, htmlFont);
        line += htmlDistinctVars;
        appendHtmlSuffix(line, altHtmlFlag);
        line.append("</CENTER>");
        io_.printLongLine(line, "", "\"");
        io_.outputToString = false;
      }
      const std::string allowed = htmlAllowedSubst(showStmt);
      if (!allowed.empty()) {
        io_.outputToString = true;
        io_.printLongLine(allowed, "", "\"");
        io_.outputToString = false;
      }
      io_.outputToString = true;
      io_.print("<HR NOSHADE SIZE=1>\n");
      io_.outputToString = false;
    } else if (!texFlag) {
      const auto reqVars = db_.reqVarSpan(showStmt);
      std::string rv = db_.cvtMToString(reqVars);
      if (rv.empty()) rv = "(None)";
      io_.printLongLine("The statement and its hypotheses require the variables:  " + rv,
                        "      ", " ");
      if (type == kStmtP) {
        const auto optVars = db_.getOptVarList(showStmt);
        if (!optVars.empty()) {
          io_.printLongLine("These additional variables are allowed in its proof:  " +
                                db_.cvtMToString(optVars),
                            "      ", " ");
        }
      }
      io_.printLongLine("The variables it contains are:  " + rv, "      ", " ");
    }
  }

  if (texFlag) io_.outputToString = false;

  // HTML syntax / definition breakdown
  if (htmlFlag && texFlag) {
    if (subType == kSubtypeSyntax) {
      for (StmtId i = showStmt + 1; i <= db_.numStatements; ++i) {
        if (db_.statements[static_cast<std::size_t>(i)].type != kStmtA) continue;
        const auto iMath = db_.mathSpan(i);
        if (iMath.empty() ||
            db_.mathTokens[static_cast<std::size_t>(iMath[0])].tokenName != "|-") {
          continue;
        }
        bool ok = true;
        for (std::size_t k = 1; k < math.size(); ++k) {
          if (db_.mathTokens[static_cast<std::size_t>(math[k])].tokenType == kTokCon) {
            if (std::find(iMath.begin(), iMath.end(), math[k]) == iMath.end()) {
              ok = false;
              break;
            }
          }
        }
        if (ok) {
          io_.outputToString = true;
          const std::string& iLabel = db_.stmtMeta[static_cast<std::size_t>(i)].labelName;
          const std::string pink = hooks.pinkHtml ? hooks.pinkHtml(i) : std::string();
          std::string msg;
          if (startsWith(iLabel, "ax-")) {
            msg = "<CENTER>This syntax is primitive.  The first axiom using it is <A HREF=\"" +
                  iLabel + ".html\">" + iLabel + "</A>" + pink +
                  ".</CENTER><HR NOSHADE SIZE=1>";
          } else {
            msg = "<CENTER>See definition <A HREF=\"" + iLabel + ".html\">" + iLabel + "</A>" +
                  pink + " for more information.</CENTER><HR NOSHADE SIZE=1>";
          }
          io_.printLongLine(msg, "", "\"");
          std::string colors =
              "<CENTER><TABLE CELLSPACING=7><TR><TD ALIGN=LEFT><FONT SIZE=-1>"
              "<B>Colors of variables:</B> &nbsp;";
          colors.append(htmlVarColor);
          colors.append("</FONT></TD></TR>");
          io_.printLongLine(colors, "", "\"");
          io_.outputToString = false;
          break;
        }
      }
    }

    if ((subType == kSubtypeDefinition || subType == kSubtypeAxiom) && hooks.proveFloating) {
      if (wffTokenCache_ == -1) {
        wffTokenCache_ = -2;
        for (TokenId i = 0; i < db_.numMathTokens; ++i) {
          if (db_.mathTokens[static_cast<std::size_t>(i)].tokenName == "wff") {
            wffTokenCache_ = i;
            break;
          }
        }
      }
      if (wffTokenCache_ >= 0) {
        Statement& mutSt = db_.statements[static_cast<std::size_t>(showStmt)];
        StatementMeta& mutMeta = db_.stmtMeta[static_cast<std::size_t>(showStmt)];
        if (mutSt.type != kStmtA) io_.bug(231);
        const TokenId savedFirstTok = db_.mathPool[mutSt.mathOffset];
        if (db_.mathTokens[static_cast<std::size_t>(savedFirstTok)].tokenName != "|-") {
          io_.bug(230);
        }
        mutSt.type = kStmtP;
        db_.mathPool[mutSt.mathOffset] = wffTokenCache_;

        MathString wffMath(db_.mathPool.begin() + mutSt.mathOffset,
                           db_.mathPool.begin() + mutSt.mathOffset + mutSt.mathLen);
        ProofString pf = hooks.proveFloating(wffMath, showStmt, 0, 0, false, 2, true);
        if (!pf.empty()) {
          pf = squishProof(db_, pf, io_);
          if (!mutMeta.proofSection.view(db_.sourceBuf).empty()) io_.bug(236);
          if (mutMeta.proofSection.length != 0) io_.bug(232);
          std::string pfStr = db_.cvtRToString(pf, false, 0, io_);
          SectionSlice savedProofSec = mutMeta.proofSection;
          mutMeta.proofSection.setOwned(std::move(pfStr));

          typeProof(showStmt, false, 0, 0, 0, false, true, false, false, false,
                    true, 0, false, true, true);

          mutMeta.proofSection = std::move(savedProofSec);
        } else {
          if (io_.outputToString) io_.bug(246);
          io_.printLongLine("?Warning: Unable to generate syntax breakdown for \"" +
                                mutMeta.labelName + "\".",
                            "    ", " ");
        }

        mutSt.type = kStmtA;
        db_.mathPool[mutSt.mathOffset] = savedFirstTok;
      }
    }

    // Used-by list for HTML page
    std::FILE* texFp = hooks.getTexFilePtr ? hooks.getTexFilePtr() : nullptr;
    if (texFp && !io_.printString.empty()) {
      std::fwrite(io_.printString.data(), 1, io_.printString.size(), texFp);
    }
    io_.printString.clear();
    if (io_.outputToString) io_.bug(242);
    io_.outputToString = true;

    if (subType != kSubtypeSyntax) {
      io_.outputToString = false;
      ensureUsageIndex();
      io_.outputToString = true;
      std::string_view kind = "theorem";
      if (subType == kSubtypeAxiom) kind = "axiom";
      else if (subType == kSubtypeDefinition) kind = "definition";

      std::string out;
      out.reserve(256);
      out.append("<TR><TD ALIGN=LEFT><FONT SIZE=-1><B>This ");
      out.append(kind);
      out.append(" is used by:</B>");
      const auto& allUsers = db_.usageDirect();
      const auto& directUsers =
          (showStmt >= 1 && static_cast<std::size_t>(showStmt) < allUsers.size())
              ? allUsers[static_cast<std::size_t>(showStmt)]
              : allUsers[0];
      if (!directUsers.empty()) {
        for (StmtId m : directUsers) {
          if (db_.statements[static_cast<std::size_t>(m)].type != kStmtP) io_.bug(241);
          const std::string& mLabel = db_.stmtMeta[static_cast<std::size_t>(m)].labelName;
          const std::string pink = hooks.pinkHtml ? hooks.pinkHtml(m) : std::string();
          out.append(" &nbsp;<A HREF=\"");
          out.append(mLabel);
          out.append(".html\">");
          out.append(mLabel);
          out.append("</A>\n");
          out.append(pink);
        }
      } else {
        out.append(" (None)");
      }
      out.append("</FONT></TD></TR>");
      if (!io_.printString.empty()) io_.bug(256);
      io_.printString = std::move(out);
    }

    if (subType == kSubtypeTheorem) {
      printStringForUsedBy = std::move(io_.printString);
      io_.printString.clear();
    }
    io_.outputToString = false;

    if (st.type == kStmtP) {
      typeProof(showStmt, false, 0, 0, 0, true, true, false, false, false,
                true, 0, false, true, true);
    }
    if (!printStringForUsedBy.empty()) io_.bug(243);
  }
}

std::string Commands::htmlDummyVars(StmtId showStmt) {
  const bool htmlFlag = hooks.getHtmlFlag ? hooks.getHtmlFlag() : false;
  const bool altHtmlFlag = hooks.getAltHtmlFlag ? hooks.getAltHtmlFlag() : false;
  const std::string_view htmlHome = hooks.getHtmlHome ? hooks.getHtmlHome() : std::string_view{};
  const std::string_view htmlFont = hooks.getHtmlFont ? hooks.getHtmlFont() : std::string_view{};

  if (!htmlFlag) io_.bug(261);
  if (db_.statements[static_cast<std::size_t>(showStmt)].type != kStmtP) io_.bug(262);
  const auto math = db_.mathSpan(showStmt);
  if (math.empty() ||
      db_.mathTokens[static_cast<std::size_t>(math[0])].tokenName != "|-") {
    return {};
  }

  const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(showStmt)];
  const auto& optDVA = meta.optDisjVarsA;
  const auto& optDVB = meta.optDisjVarsB;
  if (optDVA.empty()) return {};
  const auto optHyps = db_.getOptHypList(showStmt);

  parser_.parseProof(showStmt);
  const auto& pf = db_.wrkProof.proofString;

  std::vector<uint8_t> used(static_cast<std::size_t>(db_.numMathTokens), 0);
  long dummyVarCount = 0;
  std::string dummyVarList;

  for (std::size_t k = 0; k < optDVA.size(); ++k) {
    for (int side = 0; side < 2; ++side) {
      const TokenId dv = (side == 0) ? optDVA[k] : optDVB[k];
      if (dv < 0 || static_cast<std::size_t>(dv) >= used.size()) continue;
      if (used[static_cast<std::size_t>(dv)]) continue;
      for (StmtId hypStmt : optHyps) {
        const auto hMath = db_.mathSpan(hypStmt);
        if (hMath.size() >= 2 && hMath[1] == dv) {
          if (std::find(pf.begin(), pf.end(), hypStmt) == pf.end()) break;
          used[static_cast<std::size_t>(dv)] = 1;
          ++dummyVarCount;
          const std::string& tokName = db_.mathTokens[static_cast<std::size_t>(dv)].tokenName;
          dummyVarList.push_back(' ');
          dummyVarList += hooks.tokenToTex ? hooks.tokenToTex(tokName, showStmt) : tokName;
          break;
        }
      }
    }
  }

  if (dummyVarCount == 0) return {};

  std::string out = "<CENTER><A HREF=\"";
  out.append(htmlHomePrefix(htmlHome));
  out.append("#dvnote1\">Dummy variable");
  if (dummyVarCount > 1) out.push_back('s');
  out.append("</A> ");
  appendHtmlPrefix(out, altHtmlFlag, htmlFont);
  out += dummyVarList;
  appendHtmlSuffix(out, altHtmlFlag);
  out.append(dummyVarCount > 1 ? " are mutually distinct and" : " is");
  out.append(" distinct from all other variables.</CENTER>");
  return out;
}

std::string Commands::htmlAllowedSubst(StmtId showStmt) {
  const bool htmlFlag = hooks.getHtmlFlag ? hooks.getHtmlFlag() : false;
  const bool altHtmlFlag = hooks.getAltHtmlFlag ? hooks.getAltHtmlFlag() : false;
  const std::string_view htmlHome = hooks.getHtmlHome ? hooks.getHtmlHome() : std::string_view{};
  const std::string_view htmlFont = hooks.getHtmlFont ? hooks.getHtmlFont() : std::string_view{};

  if (!htmlFlag) io_.bug(250);
  const auto math = db_.mathSpan(showStmt);
  if (math.empty()) io_.bug(254);
  if (db_.mathTokens[static_cast<std::size_t>(math[0])].tokenName != "|-") return {};

  const auto disjA = db_.reqDisjASpan(showStmt);
  const auto disjB = db_.reqDisjBSpan(showStmt);
  if (disjA.empty()) return {};

  const auto reqHyps = db_.reqHypSpan(showStmt);
  std::vector<TokenId> setVars;
  for (StmtId h : reqHyps) {
    const char ht = db_.statements[static_cast<std::size_t>(h)].type;
    if (ht == kStmtE) continue;
    if (ht != kStmtF) io_.bug(251);
    const auto hm = db_.mathSpan(h);
    if (hm.size() != 2) io_.bug(252);
    if (db_.mathTokens[static_cast<std::size_t>(hm[0])].tokenName == "setvar") {
      setVars.push_back(hm[1]);
    }
  }

  std::string allowed;
  long countInfo = 0;
  std::vector<uint8_t> hasDv(setVars.size(), 0);

  for (StmtId h : reqHyps) {
    const char ht = db_.statements[static_cast<std::size_t>(h)].type;
    if (ht == kStmtE) continue;
    const auto hm = db_.mathSpan(h);
    const std::string& tc = db_.mathTokens[static_cast<std::size_t>(hm[0])].tokenName;
    if (tc != "wff" && tc != "class") continue;
    const TokenId wcVar = hm[1];
    std::fill(hasDv.begin(), hasDv.end(), 0);
    for (std::size_t j = 0; j < disjA.size(); ++j) {
      TokenId other = -1;
      if (disjA[j] == wcVar) other = disjB[j];
      else if (disjB[j] == wcVar) other = disjA[j];
      if (other != -1) {
        for (std::size_t k = 0; k < setVars.size(); ++k) {
          if (setVars[k] == other) {
            hasDv[k] = 1;
            break;
          }
        }
      }
    }
    bool anyFree = false;
    for (uint8_t f : hasDv) {
      if (!f) {
        anyFree = true;
        break;
      }
    }
    if (!anyFree) continue;

    const std::string& wcName = db_.mathTokens[static_cast<std::size_t>(wcVar)].tokenName;
    ++countInfo;
    allowed += " &nbsp; ";
    allowed += hooks.tokenToTex ? hooks.tokenToTex(wcName, showStmt) : wcName;
    allowed.push_back('(');
    bool first = true;
    for (std::size_t k = 0; k < setVars.size(); ++k) {
      if (!hasDv[k]) {
        if (!first) {
          allowed += ", ";
          ++countInfo;
        }
        first = false;
        const std::string& sName = db_.mathTokens[static_cast<std::size_t>(setVars[k])].tokenName;
        allowed += hooks.tokenToTex ? hooks.tokenToTex(sName, showStmt) : sName;
      }
    }
    allowed.push_back(')');
  }

  if (allowed.empty()) return {};

  std::string out = "<CENTER><A HREF=\"";
  out.append(htmlHomePrefix(htmlHome));
  out.append("#allowedsubst\">Allowed substitution</A> hint");
  if (countInfo != 1) out.push_back('s');
  out.append(": ");
  appendHtmlPrefix(out, altHtmlFlag, htmlFont);
  out += allowed;
  appendHtmlSuffix(out, altHtmlFlag);
  out.append("</CENTER>");
  return out;
}

void Commands::typeProof(StmtId statemNum, bool pipFlag, long startStep, long endStep,
                         long endIndent, bool essentialFlag, bool renumberFlag,
                         bool unknownFlag, bool notUnifiedFlag, bool reverseFlag,
                         bool noIndentFlag, long splitColumn, bool skipRepeatedSteps,
                         bool texFlag, bool htmlFlag) {
  if (htmlFlag && texFlag) skipRepeatedSteps = true;

  const bool altHtmlFlag = hooks.getAltHtmlFlag ? hooks.getAltHtmlFlag() : false;
  const std::string_view htmlVarColor =
      hooks.getHtmlVarColor ? hooks.getHtmlVarColor() : std::string_view{};
  const std::string_view htmlFont = hooks.getHtmlFont ? hooks.getHtmlFont() : std::string_view{};
  const std::string& stmtLabel = db_.stmtMeta[static_cast<std::size_t>(statemNum)].labelName;

  if (htmlFlag && texFlag) {
    io_.outputToString = true;
    if (essentialFlag) {
      const std::string dvHtml = htmlDummyVars(statemNum);
      if (!dvHtml.empty()) {
        io_.print("<CENTER><B>Proof of Theorem <FONT\n");
        io_.printLongLine("   COLOR=" + std::string(html_const::kGreenTitleColor) + ">" +
                              stmtLabel + "</FONT></B></CENTER>",
                          "", "\"");
        io_.printLongLine(dvHtml, "", "\"");
        io_.print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%.*s\n",
                  static_cast<int>(html_const::kMintBackgroundColor.size()),
                  html_const::kMintBackgroundColor.data());
        io_.print("SUMMARY=\"Proof of theorem\">\n");
      } else {
        io_.print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%.*s\n",
                  static_cast<int>(html_const::kMintBackgroundColor.size()),
                  html_const::kMintBackgroundColor.data());
        io_.print("SUMMARY=\"Proof of theorem\">\n");
        io_.print("<CAPTION><B>Proof of Theorem <FONT\n");
        io_.printLongLine("   COLOR=" + std::string(html_const::kGreenTitleColor) + ">" +
                              stmtLabel + "</FONT></B></CAPTION>",
                          "", "\"");
      }
    } else {
      io_.print("<CENTER><TABLE BORDER CELLSPACING=0 BGCOLOR=%.*s\n",
                static_cast<int>(html_const::kMintBackgroundColor.size()),
                html_const::kMintBackgroundColor.data());
      const std::string& showLabel =
          db_.stmtMeta[static_cast<std::size_t>(cli_.showStatement)].labelName;
      if (startsWith(showLabel, "ax-")) {
        io_.print("SUMMARY=\"Detailed syntax breakdown of axiom\">\n");
        io_.print("<CAPTION><B>Detailed syntax breakdown of Axiom <FONT\n");
      } else {
        io_.print("SUMMARY=\"Detailed syntax breakdown of definition\">\n");
        io_.print("<CAPTION><B>Detailed syntax breakdown of Definition <FONT\n");
      }
      io_.printLongLine("   COLOR=" + std::string(html_const::kGreenTitleColor) + ">" +
                            stmtLabel + "</FONT></B></CAPTION>",
                        "", "\"");
    }
    io_.print("<TR><TH>Step</TH><TH>Hyp</TH><TH>Ref\n");
    io_.print("</TH><TH>Expression</TH></TR>\n");
    io_.outputToString = false;
  }

  PipView pip;
  if (pipFlag && hooks.getPipView) {
    pip = hooks.getPipView();
  }

  if (!pipFlag) {
    parser_.parseProof(cli_.showStatement);
    if (db_.wrkProof.errorSeverity > 1) {
      if (htmlFlag && texFlag) {
        io_.outputToString = true;
        io_.print("<TD COLSPAN=4><B><FONT COLOR=RED>WARNING: Proof has a severe error.\n");
        io_.print("</FONT></B></TD></TR>\n");
        io_.outputToString = false;
        printStringForUsedBy.clear();
      }
      return;
    }
    verifier_.verifyProof(cli_.showStatement, /*populateStepMathStrings=*/true);
  }

  ProofString proof;
  if (!pipFlag) {
    proof = db_.wrkProof.proofString;
    if (midiFlag) proof = unsquishProof(db_, proof, io_);
  } else {
    proof.assign(pip.proof.begin(), pip.proof.end());
  }
  const long plen = static_cast<long>(proof.size());

  if (htmlFlag && texFlag && !noIndentFlag) io_.bug(218);

  if (skipRepeatedSteps) {
    for (long step = 0; step < plen; ++step) {
      const StmtId s = proof[static_cast<std::size_t>(step)];
      if (s < 0) continue;
      const Statement& stObj = db_.statements[static_cast<std::size_t>(s)];
      if (stObj.type == kStmtF || stObj.type == kStmtE || stObj.reqHypLen == 0) {
        for (long i = 0; i < step; ++i) {
          if (s == proof[static_cast<std::size_t>(i)]) {
            proof[static_cast<std::size_t>(step)] = -1000 - i;
            break;
          }
        }
      }
    }
  }

  std::vector<uint8_t> isLocalTarget(static_cast<std::size_t>(plen), 0);
  for (long step = 0; step < plen; ++step) {
    const StmtId s = proof[static_cast<std::size_t>(step)];
    if (s <= -1000) {
      const long ref = -1000 - s;
      if (ref >= 0 && ref < plen) isLocalTarget[static_cast<std::size_t>(ref)] = 1;
    }
  }
  std::vector<long> localLabelNames(static_cast<std::size_t>(plen), 0);

  const std::vector<long> indentationLevel = db_.getIndentation(proof, 0, io_);
  const std::vector<StmtId> targetHyps = db_.getTargetHyp(proof, statemNum, io_);
  const std::vector<char> essentialFlags =
      (essentialFlag || midiFlag) ? db_.getEssential(proof, io_) : std::vector<char>();

  if (midiFlag) {
    outputMidi(plen, indentationLevel, essentialFlags, midiParam, stmtLabel);
    if (!pipFlag) verifier_.cleanWrkProof();
    return;
  }

  std::vector<long> stepRenumber(static_cast<std::size_t>(plen), 0);
  long nextNum = 0;
  long maxStepNum = 0;
  for (long step = 0; step < plen; ++step) {
    bool printIt = true;
    if (renumberFlag && essentialFlag && !essentialFlags[static_cast<std::size_t>(step)]) {
      printIt = false;
    }
    if (skipRepeatedSteps && proof[static_cast<std::size_t>(step)] < 0) printIt = false;
    if (printIt) {
      ++nextNum;
      stepRenumber[static_cast<std::size_t>(step)] = nextNum;
      maxStepNum = nextNum;
    }
  }

  std::vector<long> relativeStepNums;
  if (unknownFlag) {
    relativeStepNums = getRelStepNums(pipFlag ? pip.proof : db_.wrkProof.proofString);
  }

  std::vector<uint8_t> notUnifiedFlags;
  if (notUnifiedFlag) {
    if (!pipFlag) io_.bug(205);
    notUnifiedFlags.assign(static_cast<std::size_t>(plen), 0);
    for (long step = 0; step < plen; ++step) {
      const auto idx = static_cast<std::size_t>(step);
      if (!pip.source[idx].empty() && pip.target[idx] != pip.source[idx]) {
        notUnifiedFlags[idx] = 1;
      }
      if (!pip.user[idx].empty() && pip.target[idx] != pip.user[idx]) {
        notUnifiedFlags[idx] = 1;
      }
    }
  }

  long maxStepNumLen = 1;
  for (long i = maxStepNum; i >= 10; i /= 10) ++maxStepNumLen;

  long maxStepNumOffsetLen = 0;
  if (unknownFlag) {
    maxStepNumOffsetLen = 3;
    long j = 0;
    for (long i = 0; i < plen; ++i) {
      j = relativeStepNums[static_cast<std::size_t>(i)];
      if (j <= 0) break;
    }
    while (j <= -10) {
      j /= 10;
      ++maxStepNumOffsetLen;
    }
  }

  long maxLabelLen = 0;
  for (long step = 0; step < plen; ++step) {
    const auto idx = static_cast<std::size_t>(step);
    const long lent = static_cast<long>(
        db_.stmtMeta[static_cast<std::size_t>(targetHyps[idx])].labelName.size());
    const StmtId s = proof[idx];
    long lens = 0;
    if (s < 0) {
      if (s <= -1000) {
        const long ref = -1000 - s;
        lens = static_cast<long>(std::to_string(localLabelNames[static_cast<std::size_t>(ref)]).size());
      } else {
        if (s != kProofUnknown) io_.bug(219);
        lens = 1;
      }
    } else {
      if (isLocalTarget[idx]) {
        localLabelNames[idx] = stepRenumber[idx];
      }
      lens = static_cast<long>(db_.stmtMeta[static_cast<std::size_t>(s)].labelName.size());
    }
    if (maxLabelLen < lent + 1 + lens) maxLabelLen = lent + 1 + lens;
  }

  constexpr int kIndentInc = 2;
  const long fromStep = reverseFlag ? (plen - 1) : 0;
  const long toStep = reverseFlag ? -1 : plen;
  const long byStep = reverseFlag ? -1 : 1;

  for (long step = fromStep; step != toStep; step += byStep) {
    const auto idx = static_cast<std::size_t>(step);
    bool printIt = true;
    if (startStep > 0 && step + 1 < startStep) printIt = false;
    if (endStep > 0 && step + 1 > endStep) printIt = false;
    if (endIndent > 0 && indentationLevel[idx] + 1 > endIndent) printIt = false;
    if (essentialFlag && !essentialFlags[idx]) printIt = false;
    if (notUnifiedFlag && !notUnifiedFlags[idx]) printIt = false;
    if (unknownFlag && proof[idx] != kProofUnknown) printIt = false;
    if (skipRepeatedSteps && stepRenumber[idx] == 0) printIt = false;
    if (!printIt) continue;

    std::string srcLabel;
    std::string tgtLabel;
    if (!noIndentFlag) {
      tgtLabel = db_.stmtMeta[static_cast<std::size_t>(targetHyps[idx])].labelName;
    }
    std::string locLabDecl;
    StmtId s = proof[idx];
    char type = '?';
    if (s < 0) {
      if (s <= -1000) {
        const long ref = -1000 - s;
        if (skipRepeatedSteps) io_.bug(220);
        srcLabel = (noIndentFlag ? "@" : "=") +
                   std::to_string(localLabelNames[static_cast<std::size_t>(ref)]);
        type = db_.statements[static_cast<std::size_t>(proof[static_cast<std::size_t>(ref)])].type;
      } else {
        if (s != kProofUnknown) io_.bug(206);
        srcLabel = noIndentFlag ? "?" : "=?";
        type = '?';
      }
    } else {
      if (isLocalTarget[idx] && (!noIndentFlag || !skipRepeatedSteps)) {
        locLabDecl = (noIndentFlag ? "@" : "") + std::to_string(localLabelNames[idx]) + ":";
      }
      if (noIndentFlag) {
        srcLabel = db_.stmtMeta[static_cast<std::size_t>(s)].labelName;
        std::string hypStr;
        long hypStep = step - 1;
        const auto hypSpan = db_.reqHypSpan(s);
        for (long hyp = static_cast<long>(hypSpan.size()) - 1; hyp >= 0; --hyp) {
          const StmtId hStmt = hypSpan[static_cast<std::size_t>(hyp)];
          if (!essentialFlag || db_.statements[static_cast<std::size_t>(hStmt)].type == kStmtE) {
            long num = stepRenumber[static_cast<std::size_t>(hypStep)];
            if (num == 0) {
              if (!skipRepeatedSteps) io_.bug(221);
              const StmtId hs = proof[static_cast<std::size_t>(hypStep)];
              if (hs != kProofUnknown) {
                if (hs > -1000) io_.bug(222);
                const long ref = -1000 - hs;
                if (localLabelNames[static_cast<std::size_t>(ref)] == 0) io_.bug(223);
                if (localLabelNames[static_cast<std::size_t>(ref)] !=
                    stepRenumber[static_cast<std::size_t>(ref)]) {
                  io_.bug(224);
                }
                num = stepRenumber[static_cast<std::size_t>(ref)];
              } else {
                num = kProofUnknown;
              }
            }
            const std::string tok = (num == kProofUnknown) ? "?" : std::to_string(num);
            if (hypStr.empty()) hypStr = tok;
            else hypStr = tok + "," + hypStr;
          }
          hypStep -= db_.getSubproofLen(proof, hypStep, io_);
        }
        if (!hypStr.empty()) srcLabel = hypStr + " " + srcLabel;
      } else {
        srcLabel = "=" + db_.stmtMeta[static_cast<std::size_t>(s)].labelName;
      }
      type = db_.statements[static_cast<std::size_t>(s)].type;
    }

    const std::string stepNumStr = std::to_string(stepRenumber[idx]);
    std::string startPrefix, srcPrefix, tgtPrefix, userPrefix, contPrefix;
    if (noIndentFlag) {
      startPrefix = makeSpaces(maxStepNumLen - static_cast<long>(stepNumStr.size())) +
                    stepNumStr + " " + srcLabel +
                    makeSpaces(splitColumn - static_cast<long>(srcLabel.size()) -
                               static_cast<long>(locLabDecl.size()) - 1 - maxStepNumLen - 1) +
                    " " + locLabDecl;
      if (pipFlag) {
        tgtPrefix = startPrefix;
        srcPrefix = makeSpaces(maxStepNumLen + 1) +
                    makeSpaces(splitColumn - 1 - maxStepNumLen);
        userPrefix = makeSpaces(maxStepNumLen + 1) + "(User)" +
                     makeSpaces(splitColumn - 6 - 1 - maxStepNumLen);
      }
      contPrefix = makeSpaces(static_cast<long>(startPrefix.size()) + 4);
    } else {
      std::string offStr;
      if (unknownFlag) {
        if (relativeStepNums[idx] < 0) {
          offStr = " " + std::to_string(relativeStepNums[idx]);
        }
        offStr += makeSpaces(maxStepNumOffsetLen - static_cast<long>(offStr.size()));
      }
      const std::string startWithNum =
          makeSpaces(maxStepNumLen - static_cast<long>(stepNumStr.size())) +
          stepNumStr + offStr + " ";
      const std::string startNoNum = makeSpaces(maxStepNumLen + 1);
      const long indentCols = indentationLevel[idx] * kIndentInc -
                              static_cast<long>(locLabDecl.size());
      const long padCols = maxLabelLen - static_cast<long>(tgtLabel.size()) -
                           static_cast<long>(srcLabel.size());
      startPrefix = startWithNum + makeSpaces(indentCols) + locLabDecl +
                    tgtLabel + srcLabel + makeSpaces(padCols);
      if (pipFlag) {
        tgtPrefix = startWithNum + makeSpaces(indentCols) + locLabDecl +
                    tgtLabel + makeSpaces(static_cast<long>(srcLabel.size())) +
                    makeSpaces(padCols);
        srcPrefix = startNoNum + makeSpaces(indentCols) +
                    makeSpaces(static_cast<long>(locLabDecl.size())) +
                    makeSpaces(static_cast<long>(tgtLabel.size())) +
                    srcLabel + makeSpaces(padCols);
        userPrefix = startNoNum + makeSpaces(indentCols) +
                     makeSpaces(static_cast<long>(locLabDecl.size())) +
                     makeSpaces(static_cast<long>(tgtLabel.size())) +
                     "=(User)" +
                     makeSpaces(maxLabelLen - static_cast<long>(tgtLabel.size()) - 7);
      }
    }

    const std::string rightJustify(1, '\1');
    if (!pipFlag) {
      const auto& sm = db_.wrkProof.stepMathStrings[idx];
      std::string typeTag = " $";
      typeTag.push_back(type);
      typeTag.push_back(' ');
      if (!texFlag) {
        io_.printLongLine(startPrefix + typeTag + db_.cvtMToString(sm),
                          contPrefix, rightJustify);
      } else if (hooks.printTexLongMath) {
        hooks.printTexLongMath(sm, startPrefix + typeTag, contPrefix,
                               s, indentationLevel[idx]);
      }
    } else {
      if (texFlag) {
        io_.print("?Unsupported:  HTML or LaTeX proof for NEW_PROOF.\n");
        io_.bug(244);
      }
      std::string typeTag = " $";
      typeTag.push_back(type);
      typeTag.push_back(' ');
      if (!pip.source[idx].empty() && pip.target[idx] != pip.source[idx]) {
        io_.printLongLine(tgtPrefix + typeTag + db_.cvtMToString(pip.target[idx]),
                          contPrefix, rightJustify);
        io_.printLongLine(srcPrefix + "  = " + db_.cvtMToString(pip.source[idx]),
                          contPrefix, rightJustify);
      } else {
        io_.printLongLine(startPrefix + typeTag + db_.cvtMToString(pip.target[idx]),
                          contPrefix, rightJustify);
      }
      if (!pip.user[idx].empty()) {
        io_.printLongLine(userPrefix + "  = " + db_.cvtMToString(pip.user[idx]),
                          contPrefix, rightJustify);
      }
    }
  }

  if (!pipFlag) verifier_.cleanWrkProof();

  if (htmlFlag && texFlag) {
    io_.outputToString = true;
    io_.print("</TABLE></CENTER>\n");
    std::string colors =
        "<CENTER><TABLE CELLSPACING=5><TR><TD ALIGN=LEFT><FONT SIZE=-1>"
        "<B>Colors of variables:</B> &nbsp;";
    colors.append(htmlVarColor);
    colors.append("</FONT></TD></TR>");
    io_.printLongLine(colors, "", "\"");

    if (essentialFlag) {
      std::vector<uint8_t> stmtUsed(static_cast<std::size_t>(db_.numStatements) + 1, 0);
      for (StmtId s : proof) {
        if (s > 0 && db_.statements[static_cast<std::size_t>(s)].type == kStmtA) {
          const auto sm = db_.mathSpan(s);
          if (!sm.empty() &&
              db_.mathTokens[static_cast<std::size_t>(sm[0])].tokenName != "|-") {
            stmtUsed[static_cast<std::size_t>(s)] = 1;
          }
        }
      }

      if (wffTokenCache_ == -1) {
        wffTokenCache_ = -2;
        for (TokenId i = 0; i < db_.numMathTokens; ++i) {
          if (db_.mathTokens[static_cast<std::size_t>(i)].tokenName == "wff") {
            wffTokenCache_ = i;
            break;
          }
        }
      }
      if (wffTokenCache_ >= 0 && hooks.proveFloating) {
        const auto reqHyps = db_.reqHypSpan(statemNum);
        for (long i = -1; i < static_cast<long>(reqHyps.size()); ++i) {
          MathString target;
          if (i == -1) {
            if (db_.statements[static_cast<std::size_t>(statemNum)].type != kStmtP) io_.bug(245);
            const auto sm = db_.mathSpan(statemNum);
            target.assign(sm.begin(), sm.end());
          } else {
            const StmtId h = reqHyps[static_cast<std::size_t>(i)];
            const char ht = db_.statements[static_cast<std::size_t>(h)].type;
            if (ht == kStmtF) continue;
            if (ht != kStmtE) io_.bug(234);
            const auto hm = db_.mathSpan(h);
            target.assign(hm.begin(), hm.end());
          }
          if (target.empty() ||
              db_.mathTokens[static_cast<std::size_t>(target[0])].tokenName != "|-") {
            break;
          }
          target[0] = wffTokenCache_;
          const ProofString pf = hooks.proveFloating(target, statemNum, 0, 0, false, 2, true);
          if (pf.empty()) break;
          for (StmtId s : pf) {
            if (s <= 0) io_.bug(238);
            if (!stmtUsed[static_cast<std::size_t>(s)] &&
                db_.statements[static_cast<std::size_t>(s)].type == kStmtA) {
              const auto sm = db_.mathSpan(s);
              if (sm.empty() ||
                  db_.mathTokens[static_cast<std::size_t>(sm[0])].tokenName != "|-") {
                stmtUsed[static_cast<std::size_t>(s)] = 1;
              } else {
                io_.bug(237);
              }
            }
          }
        }
      }

      std::string row;
      for (StmtId s = 1; s <= db_.numStatements; ++s) {
        if (!stmtUsed[static_cast<std::size_t>(s)]) continue;
        const std::string& sLabel = db_.stmtMeta[static_cast<std::size_t>(s)].labelName;
        if (sLabel == "cv") continue;
        std::string sym;
        const auto sm = db_.mathSpan(s);
        for (std::size_t i = 1; i < sm.size(); ++i) {
          const TokenId tid = sm[i];
          if (db_.mathTokens[static_cast<std::size_t>(tid)].tokenType == kTokCon) {
            const std::string& tName = db_.mathTokens[static_cast<std::size_t>(tid)].tokenName;
            if (tName != "(" && tName != "," && tName != ")" && tName != ":" &&
                !(tName == "e." && (sLabel == "cmpt" || sLabel == "cmpt2"))) {
              appendHtmlPrefix(sym, altHtmlFlag, htmlFont);
              sym += hooks.tokenToTex ? hooks.tokenToTex(tName, s) : tName;
              appendHtmlSuffix(sym, altHtmlFlag);
              break;
            }
          }
        }
        if (sLabel == "wbr") sym = "<i> class class class </i>";
        if (sLabel == "co") sym = "(<i>class class class</i>)";
        if (row.empty()) {
          row = "<TR><TD ALIGN=LEFT><FONT SIZE=-1>"
                "<B>This proof depends on syntax axioms:</B> ";
        }
        const std::string pink = hooks.pinkHtml ? hooks.pinkHtml(s) : std::string();
        row += " &nbsp;" + sym + "<A HREF=\"" + sLabel + ".html\">" + sLabel + "</A>" + pink;
      }
      if (!row.empty()) {
        io_.printLongLine(row + "</FONT></TD></TR>", "", "\"");
        row.clear();
      }

      std::vector<uint8_t> traceFlags;
      std::vector<StmtId> unprovedList;
      traceProofWork(statemNum, true, "", traceFlags, unprovedList);
      if (static_cast<long>(traceFlags.size()) != db_.numStatements + 1) io_.bug(227);

      for (StmtId s = 1; s <= db_.numStatements; ++s) {
        if (!traceFlags[static_cast<std::size_t>(s)]) continue;
        if (db_.statements[static_cast<std::size_t>(s)].type != kStmtA) continue;
        const std::string& sLabel = db_.stmtMeta[static_cast<std::size_t>(s)].labelName;
        if (!startsWith(sLabel, "ax-")) continue;
        if (row.empty()) {
          row = "<TR><TD ALIGN=LEFT><FONT SIZE=-1>"
                "<B>This proof depends on axioms:</B>";
        }
        const std::string pink = hooks.pinkHtml ? hooks.pinkHtml(s) : std::string();
        row += " &nbsp;<A HREF=\"" + sLabel + ".html\">" + sLabel + "</A>" + pink;
      }
      if (!row.empty()) {
        io_.printLongLine(row + "</FONT></TD></TR>", "", "\"");
        row.clear();
      }

      for (StmtId s = 1; s <= db_.numStatements; ++s) {
        if (!traceFlags[static_cast<std::size_t>(s)]) continue;
        if (db_.statements[static_cast<std::size_t>(s)].type != kStmtA) continue;
        const std::string& sLabel = db_.stmtMeta[static_cast<std::size_t>(s)].labelName;
        if (!startsWith(sLabel, "df-")) continue;
        if (row.empty()) {
          row = "<TR><TD ALIGN=LEFT><FONT SIZE=-1>"
                "<B>This proof depends on definitions:</B>";
        }
        const std::string pink = hooks.pinkHtml ? hooks.pinkHtml(s) : std::string();
        row += " &nbsp;<A HREF=\"" + sLabel + ".html\">" + sLabel + "</A>" + pink;
      }
      if (!row.empty()) {
        io_.printLongLine(row + "</FONT></TD></TR>", "", "\"");
        row.clear();
      }

      if (!unprovedList.empty()) {
        if (unprovedList.size() == 1 && unprovedList[0] == statemNum) {
          io_.printLongLine(
              "<TR><TD ALIGN=left >&nbsp;<B><FONT COLOR=\"#FF6600\">"
              "WARNING: This theorem has an incomplete proof.</FONT></B><BR></TD></TR>",
              "", "\"");
        } else {
          io_.printLongLine(
              "<TR><TD ALIGN=left >&nbsp;</TD><TD><B><FONT COLOR=\"#FF6600\">"
              "WARNING: This proof depends on the following unproved theorem(s): ",
              "", "\"");
          std::string uRow;
          for (StmtId u : unprovedList) {
            const std::string& uLabel = db_.stmtMeta[static_cast<std::size_t>(u)].labelName;
            uRow += " <A HREF=\"" + uLabel + ".html\">" + uLabel + "</A>";
          }
          io_.printLongLine(uRow + "</B></FONT></TD></TR>", "", "\"");
        }
      }

      if (!printStringForUsedBy.empty()) {
        if (!io_.outputToString) io_.bug(257);
        io_.printLongLine(printStringForUsedBy, "", "\"");
        printStringForUsedBy.clear();
      } else {
        io_.bug(263);
      }
    }
    io_.outputToString = false;
  }
}

void Commands::showDetailStep(StmtId statemNum, long detailStep) {
  if (parser_.parseProof(statemNum) != 0) {
    io_.printLongLine("?The proof is incomplete or has an error", "", " ");
    return;
  }
  const long plen = static_cast<long>(db_.wrkProof.proofString.size());
  if (detailStep > plen || detailStep < 1) {
    io_.printLongLine("?The step number should be from 1 to " + std::to_string(plen), "", " ");
    return;
  }

  verifier_.getStep.clear();
  verifier_.getStep.stepNum = detailStep;
  parser_.parseProof(statemNum);
  verifier_.verifyProof(statemNum, /*populateStepMathStrings=*/true);

  const ProofString proof = db_.wrkProof.proofString;
  std::vector<uint8_t> isLocalTarget(static_cast<std::size_t>(plen), 0);
  for (long step = 0; step < plen; ++step) {
    const StmtId s = proof[static_cast<std::size_t>(step)];
    if (s <= -1000) {
      const long ref = -1000 - s;
      if (ref >= 0 && ref < plen) isLocalTarget[static_cast<std::size_t>(ref)] = 1;
    }
  }

  std::vector<long> localLabelNames(static_cast<std::size_t>(plen), 0);
  const std::vector<StmtId> targetHyps = db_.getTargetHyp(proof, statemNum, io_);
  long nextLocLabNum = 1;
  for (long step = 0; step < plen; ++step) {
    const auto idx = static_cast<std::size_t>(step);
    if (proof[idx] >= 0 && isLocalTarget[idx]) {
      while (db_.hasAnyLabel(std::to_string(nextLocLabNum))) ++nextLocLabNum;
      localLabelNames[idx] = nextLocLabNum++;
    }
  }

  const auto dIdx = static_cast<std::size_t>(detailStep - 1);
  const StmtId targetStmt = targetHyps[dIdx];
  std::string tmpStr = db_.stmtMeta[static_cast<std::size_t>(targetStmt)].labelName;
  std::string tmpStr1;
  StmtId stmt = proof[dIdx];
  char type = '?';
  if (stmt < 0) {
    if (stmt <= -1000) {
      const long ref = -1000 - stmt;
      tmpStr += "=" + std::to_string(localLabelNames[static_cast<std::size_t>(ref)]);
      type = db_.statements[static_cast<std::size_t>(proof[static_cast<std::size_t>(ref)])].type;
    } else {
      if (stmt != kProofUnknown) io_.bug(207);
      tmpStr += "=?";
    }
  } else {
    if (isLocalTarget[dIdx]) {
      tmpStr1 = std::to_string(localLabelNames[dIdx]) + ":";
    }
    tmpStr += "=" + db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName;
    type = db_.statements[static_cast<std::size_t>(stmt)].type;
  }

  std::string headerLine = "Proof step " + std::to_string(detailStep) + ":  " + tmpStr1 + tmpStr +
                           " $";
  headerLine.push_back(type);
  headerLine.push_back(' ');
  headerLine += db_.cvtMToString(db_.wrkProof.stepMathStrings[dIdx]);
  io_.printLongLine(headerLine, "  ", " ");

  std::string desc = "This step assigns ";
  std::string locMsg;
  const StmtId sourceStmt = proof[dIdx];
  if (sourceStmt < 0) {
    if (sourceStmt <= -1000) {
      const long ref = -1000 - sourceStmt;
      desc += "step " + std::to_string(ref) + " (via local label reference \"" +
              std::to_string(localLabelNames[static_cast<std::size_t>(ref)]) + "\") to ";
    } else {
      if (sourceStmt != kProofUnknown) io_.bug(208);
      desc += "an unknown statement to ";
    }
  } else {
    desc += "source \"" + db_.stmtMeta[static_cast<std::size_t>(sourceStmt)].labelName +
            "\" ($";
    desc.push_back(db_.statements[static_cast<std::size_t>(sourceStmt)].type);
    desc += ") to ";
    if (isLocalTarget[dIdx]) {
      locMsg = "  This step also declares the local label " +
               std::to_string(localLabelNames[dIdx]) + ", which is used later on.";
    }
  }

  if (detailStep == plen) {
    desc += "the final assertion being proved.";
  } else {
    desc += "target \"" + db_.stmtMeta[static_cast<std::size_t>(targetStmt)].labelName + "\" ($";
    desc.push_back(db_.statements[static_cast<std::size_t>(targetStmt)].type);
    desc += ").";
  }
  desc += locMsg;

  if (sourceStmt >= 0) {
    const Statement& srcObj = db_.statements[static_cast<std::size_t>(sourceStmt)];
    if (srcObj.type == kStmtA || srcObj.type == kStmtP) {
      const auto reqHyps = db_.reqHypSpan(sourceStmt);
      if (reqHyps.size() != verifier_.getStep.sourceHyps.size()) io_.bug(209);
      if (reqHyps.empty()) {
        desc += "  The source assertion requires no hypotheses.";
      } else if (reqHyps.size() == 1) {
        desc += "  The source assertion requires the hypothesis ";
      } else {
        desc += "  The source assertion requires the hypotheses ";
      }
      for (std::size_t i = 0; i < reqHyps.size(); ++i) {
        const StmtId h = reqHyps[i];
        desc += "\"" + db_.stmtMeta[static_cast<std::size_t>(h)].labelName + "\" ($";
        desc.push_back(db_.statements[static_cast<std::size_t>(h)].type);
        desc += ", step " + std::to_string(verifier_.getStep.sourceHyps[i] + 1) + ")";
        if (i == 0 && reqHyps.size() == 2) desc += " and ";
        else if (i + 2 < reqHyps.size() && reqHyps.size() > 2) desc += ", ";
        else if (i + 2 == reqHyps.size() && reqHyps.size() > 2) desc += ", and ";
      }
      if (!reqHyps.empty()) desc.push_back('.');
    }
  }

  if (detailStep < plen) {
    const StmtId parentStmt = verifier_.getStep.targetParentStmt;
    desc += "  The parent assertion of the target hypothesis is \"" +
            db_.stmtMeta[static_cast<std::size_t>(parentStmt)].labelName + "\" ($";
    desc.push_back(db_.statements[static_cast<std::size_t>(parentStmt)].type);
    desc += ", step " + std::to_string(verifier_.getStep.targetParentStep) + ").";
  } else {
    desc += "  The target has no parent because it is the assertion being proved.";
  }
  io_.printLongLine(desc, "", " ");

  if (sourceStmt >= 0) {
    const Statement& srcObj = db_.statements[static_cast<std::size_t>(sourceStmt)];
    if (srcObj.type == kStmtA || srcObj.type == kStmtP) {
      io_.print("The source assertion before substitution was:\n");
      std::string line = "    " + db_.stmtMeta[static_cast<std::size_t>(sourceStmt)].labelName + " $";
      line.push_back(srcObj.type);
      line.push_back(' ');
      line += db_.cvtMToString(db_.mathSpan(sourceStmt));
      io_.printLongLine(line, "        ", " ");
      const auto& vars = verifier_.getStep.sourceSubstVars;
      const auto& vals = verifier_.getStep.sourceSubstVals;
      io_.printLongLine(vars.size() == 1
                            ? "The following substitution was made to the source assertion:"
                            : "The following substitutions were made to the source assertion:",
                        "", " ");
      if (vars.empty()) {
        io_.print("    (None)\n");
      } else {
        io_.print("    Variable  Substituted with\n");
        for (std::size_t i = 0; i < vars.size(); ++i) {
          const std::string& vName =
              db_.mathTokens[static_cast<std::size_t>(vars[i])].tokenName;
          io_.printLongLine("     " + vName + " " +
                                makeSpaces(9 - static_cast<long>(vName.size())) +
                                db_.cvtMToString(vals[i]),
                            "                ", " ");
        }
      }
    }
  }

  if (detailStep < plen) {
    io_.print("The target hypothesis before substitution was:\n");
    std::string line = "    " + db_.stmtMeta[static_cast<std::size_t>(targetStmt)].labelName + " $";
    line.push_back(db_.statements[static_cast<std::size_t>(targetStmt)].type);
    line.push_back(' ');
    line += db_.cvtMToString(db_.mathSpan(targetStmt));
    io_.printLongLine(line, "        ", " ");
    const auto& vars = verifier_.getStep.targetSubstVars;
    const auto& vals = verifier_.getStep.targetSubstVals;
    io_.printLongLine(vars.size() == 1
                          ? "The following substitution was made to the target hypothesis:"
                          : "The following substitutions were made to the target hypothesis:",
                      "", " ");
    if (vars.empty()) {
      io_.print("    (None)\n");
    } else {
      io_.print("    Variable  Substituted with\n");
      for (std::size_t i = 0; i < vars.size(); ++i) {
        const std::string& vName =
            db_.mathTokens[static_cast<std::size_t>(vars[i])].tokenName;
        io_.printLongLine("     " + vName + " " +
                              makeSpaces(9 - static_cast<long>(vName.size())) +
                              db_.cvtMToString(vals[i]),
                          "                ", " ");
      }
    }
  }

  verifier_.cleanWrkProof();
  verifier_.getStep.clear();
}

void Commands::proofStmtSumm(StmtId statemNum, bool essentialFlag, bool texFlag) {
  const bool htmlFlag = hooks.getHtmlFlag ? hooks.getHtmlFlag() : false;
  if (texFlag && htmlFlag) io_.bug(239);
  const std::string& label = db_.stmtMeta[static_cast<std::size_t>(statemNum)].labelName;

  if (!texFlag) {
    io_.print("Summary of statements used in the proof of \"%s\":\n", label.c_str());
  } else {
    io_.outputToString = true;
    if (!htmlFlag) {
      io_.print("\n");
      io_.print("\\vspace{1ex} %%3\n");
      io_.printLongLine("Summary of statements used in the proof of {\\tt " + label + "}:",
                        "", " ");
    } else {
      io_.printLongLine("Summary of statements used in the proof of <B>" + label + "</B>:",
                        "", "\"");
    }
    io_.outputToString = false;
    std::FILE* texFp = hooks.getTexFilePtr ? hooks.getTexFilePtr() : nullptr;
    if (texFp) std::fwrite(io_.printString.data(), 1, io_.printString.size(), texFp);
    io_.printString.clear();
  }

  if (db_.statements[static_cast<std::size_t>(statemNum)].type != kStmtP) {
    io_.print("  This is not a provable ($p) statement.\n");
    return;
  }

  ProofString proof;
  if (parser_.parseProof(statemNum) > 1) {
    proof.push_back(kProofUnknown);
  } else {
    proof = db_.wrkProof.proofString;
  }

  const std::vector<char> essentialFlags =
      essentialFlag ? db_.getEssential(proof, io_) : std::vector<char>();
  std::vector<uint8_t> used(static_cast<std::size_t>(db_.numStatements) + 1, 0);
  for (std::size_t step = 0; step < proof.size(); ++step) {
    if (essentialFlag && !essentialFlags[step]) continue;
    const StmtId s = proof[step];
    if (s < 0) continue;
    const char t = db_.statements[static_cast<std::size_t>(s)].type;
    if (t != kStmtA && t != kStmtP) continue;
    if (s > statemNum || s < 1) io_.bug(210);
    used[static_cast<std::size_t>(s)] = 1;
  }

  for (StmtId stmt = 1; stmt < statemNum; ++stmt) {
    if (!used[static_cast<std::size_t>(stmt)]) continue;
    parser_.assignStmtFileAndLineNum(stmt);
    const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(stmt)];
    const std::string locStr =
        " is located on line " + std::to_string(meta.lineNum) + " of the file ";
    if (!texFlag) {
      io_.print("\n");
      io_.printLongLine("Statement " + meta.labelName + locStr + "\"" + meta.fileName + "\".",
                        "", " ");
    } else {
      io_.outputToString = true;
      if (!htmlFlag) {
        io_.print("\n\n\\vspace{1ex} %%4\n");
        io_.printLongLine("Statement {\\tt " + meta.labelName + "} " + locStr + "{\\tt " +
                              meta.fileName + "}.",
                          "", " ");
        io_.print("\n");
      } else {
        io_.printLongLine("Statement <B>" + meta.labelName + "</B> " + locStr + " <B>" +
                              meta.fileName + "</B> ",
                          "", "\"");
      }
      io_.outputToString = false;
      std::FILE* texFp = hooks.getTexFilePtr ? hooks.getTexFilePtr() : nullptr;
      if (texFp) std::fwrite(io_.printString.data(), 1, io_.printString.size(), texFp);
      io_.printString.clear();
    }

    const std::string descr = db_.getDescription(stmt);
    if (!descr.empty()) {
      if (!texFlag) {
        io_.printLongLine("\"" + descr + "\"", "", " ");
      } else if (hooks.printTexComment) {
        hooks.printTexComment(descr, true, html_const::kProcessEverything, true);
      }
    }

    for (StmtId h : db_.reqHypSpan(stmt)) {
      const char ht = db_.statements[static_cast<std::size_t>(h)].type;
      if (essentialFlag && ht == kStmtF) continue;
      const auto hm = db_.mathSpan(h);
      std::string prefix = "  " + db_.stmtMeta[static_cast<std::size_t>(h)].labelName + " $";
      prefix.push_back(ht);
      prefix.push_back(' ');
      if (!texFlag) {
        io_.printLongLine(prefix + db_.cvtMToString(hm) + " $.", "      ", " ");
      } else if (hooks.printTexLongMath) {
        hooks.printTexLongMath(hm, prefix, makeSpaces(static_cast<long>(prefix.size())), 0, 0);
      }
    }

    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    std::string prefix = "  " + meta.labelName + " $";
    prefix.push_back(t);
    prefix.push_back(' ');
    const auto sm = db_.mathSpan(stmt);
    if (!texFlag) {
      io_.printLongLine(prefix + db_.cvtMToString(sm) + (t == kStmtP ? " $= ..." : "") + " $.",
                        "      ", " ");
    } else if (hooks.printTexLongMath) {
      hooks.printTexLongMath(sm, prefix, makeSpaces(static_cast<long>(prefix.size())), 0, 0);
    }
  }
}

char Commands::traceProof(StmtId statemNum, bool essentialFlag, bool axiomFlag,
                          std::string_view matchList, std::string_view traceToList,
                          bool testOnlyFlag, bool abortOnQuit) {
  if (db_.statements[static_cast<std::size_t>(statemNum)].type != kStmtP) io_.bug(249);
  const std::string& label = db_.stmtMeta[static_cast<std::size_t>(statemNum)].labelName;

  if (!testOnlyFlag) {
    bool notQuit = true;
    if (axiomFlag) {
      notQuit = io_.print("Statement \"%s\" assumes the following axioms ($a statements):\n",
                          label.c_str());
    } else if (traceToList.empty()) {
      notQuit = io_.print("The proof of statement \"%s\" uses the following earlier statements:\n",
                          label.c_str());
    } else {
      notQuit = io_.print("The proof of statement \"%s\" traces back to \"%.*s\" via:\n",
                          label.c_str(), static_cast<int>(traceToList.size()),
                          traceToList.data());
    }
    if (abortOnQuit && !notQuit) return -1;
  }

  std::vector<uint8_t> statementUsedFlags;
  std::vector<StmtId> unprovedList;
  traceProofWork(statemNum, essentialFlag, traceToList, statementUsedFlags, unprovedList);
  if (static_cast<long>(statementUsedFlags.size()) != db_.numStatements + 1) io_.bug(226);

  char foundFlag = 0;
  std::string output;
  for (StmtId stmt = 1; stmt < statemNum; ++stmt) {
    if (!statementUsedFlags[static_cast<std::size_t>(stmt)]) continue;
    const std::string& sLabel = db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName;
    if (!matchList.empty() && !db_.matchesLabelList(sLabel, matchList)) continue;
    foundFlag = 1;
    if (testOnlyFlag) return foundFlag;
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (axiomFlag) {
      if (t == kStmtA) {
        output.push_back(' ');
        output += sLabel;
      }
    } else {
      output.push_back(' ');
      output += sLabel;
      if (t == kStmtA) output += "($a)";
      else if (t == kStmtE) output += "($e)";
      else if (t == kStmtF) output += "($f)";
    }
  }

  if (testOnlyFlag) return foundFlag;

  if (!output.empty()) {
    io_.printLongLine(" " + output, "  ", " ");
  } else {
    io_.printLongLine("  (None)", "  ", " ");
  }

  if (!unprovedList.empty()) {
    io_.print("Warning: The following traced statement(s) were not proved:\n");
    std::string uStr = "  ";
    for (StmtId u : unprovedList) {
      uStr.push_back(' ');
      uStr += db_.stmtMeta[static_cast<std::size_t>(u)].labelName;
    }
    io_.printLongLine(uStr, "  ", " ");
  }
  return foundFlag;
}

void Commands::traceProofWork(StmtId statemNum, bool essentialFlag,
                              std::string_view traceToList,
                              std::vector<uint8_t>& statementUsedFlags,
                              std::vector<StmtId>& unprovedList,
                              std::span<const StmtId> rootProofOverride) {
  std::vector<uint8_t> traceToFilter;
  if (!traceToList.empty()) {
    traceToFilter.assign(static_cast<std::size_t>(db_.numStatements) + 1, 0);
    for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
      const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
      if (t != kStmtA && t != kStmtP) continue;
      if (!db_.matchesLabelList(db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName,
                                traceToList)) {
        continue;
      }
      const std::vector<uint8_t> usage = traceUsage(stmt, true, statemNum);
      traceToFilter[static_cast<std::size_t>(stmt)] = 1;
      if (usage[0]) {
        for (StmtId j = stmt + 1; j <= db_.numStatements; ++j) {
          if (usage[static_cast<std::size_t>(j)]) {
            traceToFilter[static_cast<std::size_t>(j)] = 1;
          }
        }
      }
    }
  }

  unprovedList.clear();
  std::vector<uint8_t> unprovedSeen(static_cast<std::size_t>(db_.numStatements) + 1, 0);
  statementUsedFlags.assign(static_cast<std::size_t>(db_.numStatements) + 1, 0);
  statementUsedFlags[static_cast<std::size_t>(statemNum)] = 1;

  std::vector<StmtId> work;
  work.reserve(256);
  work.push_back(statemNum);

  for (std::size_t pos = 0; pos < work.size(); ++pos) {
    const StmtId cur = work[pos];
    if (db_.statements[static_cast<std::size_t>(cur)].type != kStmtP) continue;
    ProofString proof;
    std::span<const StmtId> proofSpan;
    if (cur == statemNum && !rootProofOverride.empty()) {
      proofSpan = rootProofOverride;
    } else {
      if (parser_.parseProof(cur) > 1) {
        proof.push_back(kProofUnknown);
      } else {
        proof = db_.wrkProof.proofString;
      }
      proofSpan = proof;
    }
    const std::vector<char> essentialFlags =
        essentialFlag ? db_.getEssential(proofSpan, io_) : std::vector<char>();
    for (std::size_t step = 0; step < proofSpan.size(); ++step) {
      if (essentialFlag && !essentialFlags[step]) continue;
      const StmtId s = proofSpan[step];
      if (s < 0) {
        if (s > -1000 && !unprovedSeen[static_cast<std::size_t>(cur)]) {
          unprovedSeen[static_cast<std::size_t>(cur)] = 1;
          unprovedList.push_back(cur);
        }
        continue;
      }
      const char t = db_.statements[static_cast<std::size_t>(s)].type;
      if (t != kStmtA && t != kStmtP) continue;
      if (!statementUsedFlags[static_cast<std::size_t>(s)]) {
        if (traceToList.empty() || traceToFilter[static_cast<std::size_t>(s)]) {
          statementUsedFlags[static_cast<std::size_t>(s)] = 1;
          work.push_back(s);
        }
      }
    }
  }
}

bool Commands::ensureAxiomTraceIndex() {
  if (db_.hasDuplicateLabels) return false;
  auto& ax = db_.axiomTraceIndex();
  if (ax.ready) {
    if (ax.needsPropagate) db_.propagateAxiomTrace(1);
    return true;
  }

  const StmtId total = db_.numStatements;
  ax.clear();
  ax.stmtToAxBit.assign(static_cast<std::size_t>(total) + 1, -1);
  ax.stmtToAssertIdx.assign(static_cast<std::size_t>(total) + 1, -1);

  std::vector<StmtId> pStmts;
  pStmts.reserve(static_cast<std::size_t>(total));
  std::size_t numAssert = 0;
  for (StmtId s = 1; s <= total; ++s) {
    const char t = db_.statements[static_cast<std::size_t>(s)].type;
    if (t == kStmtA) {
      const StmtId bit = ax.numA++;
      ax.stmtToAxBit[static_cast<std::size_t>(s)] = static_cast<int32_t>(bit);
      ax.aStmtIds.push_back(s);
      ax.stmtToAssertIdx[static_cast<std::size_t>(s)] = static_cast<int32_t>(numAssert++);
    } else if (t == kStmtP) {
      ax.stmtToAssertIdx[static_cast<std::size_t>(s)] = static_cast<int32_t>(numAssert++);
      pStmts.push_back(s);
    }
  }

  ax.axWords = static_cast<std::size_t>((ax.numA + 63) / 64);
  ax.essRefs.resize(numAssert);
  ax.essAxBits.assign(numAssert * ax.axWords, 0);

  // Extract deduplicated essential $a/$p references for a raw proof in O(N).
  // Handles compressed local label refs (<= -1000) via backward propagation.
  auto extractEssRefs = [&](const ProofString& pf, std::vector<StmtId>& outRefs,
                            std::vector<uint8_t>& essStack,
                            std::vector<uint8_t>& stepEss) -> bool {
    const std::size_t n = pf.size();
    outRefs.clear();
    if (n == 0) return true;
    stepEss.assign(n, 0);
    essStack.clear();
    essStack.push_back(1);
    const Statement* stmts = db_.statements.data();
    for (std::size_t ri = n; ri > 0; --ri) {
      const std::size_t i = ri - 1;
      uint8_t e = 0;
      if (!essStack.empty()) {
        e = essStack.back();
        essStack.pop_back();
      }
      e |= stepEss[i];
      stepEss[i] = e;
      const StmtId s = pf[i];
      if (s <= -1000) {
        const long ref = -1000 - s;
        if (ref < 0 || static_cast<std::size_t>(ref) >= i) return false;
        stepEss[static_cast<std::size_t>(ref)] |= e;
        continue;
      }
      if (s < 1 || s > total) continue;
      const Statement& st = stmts[static_cast<std::size_t>(s)];
      if (st.type == kStmtA || st.type == kStmtP) {
        if (e) outRefs.push_back(s);
        const auto reqHyps = db_.reqHypSpan(s);
        for (StmtId h : reqHyps) {
          const uint8_t he =
              (e && stmts[static_cast<std::size_t>(h)].type == kStmtE) ? 1 : 0;
          essStack.push_back(he);
        }
      }
    }
    if (outRefs.size() > 1) {
      std::sort(outRefs.begin(), outRefs.end());
      outRefs.erase(std::unique(outRefs.begin(), outRefs.end()), outRefs.end());
    }
    return true;
  };

  std::vector<uint8_t> needSerial(pStmts.size(), 1);
  const unsigned hw = std::thread::hardware_concurrency();
  const std::size_t numWorkers = std::min<std::size_t>(hw > 0 ? hw : 1, 8);
  if (numWorkers > 1 && pStmts.size() >= 64) {
    std::atomic<std::size_t> nextIdx{0};
    const std::size_t chunk = 64;
    const std::size_t nW =
        std::min<std::size_t>(numWorkers, (pStmts.size() + chunk - 1) / chunk);
    std::vector<std::thread> threads;
    threads.reserve(nW);
    for (std::size_t w = 0; w < nW; ++w) {
      threads.emplace_back([&]() {
        WorkingProof wp;
        std::vector<uint8_t> essStack;
        std::vector<uint8_t> stepEss;
        for (;;) {
          const std::size_t start = nextIdx.fetch_add(chunk, std::memory_order_relaxed);
          if (start >= pStmts.size()) break;
          const std::size_t end = std::min(start + chunk, pStmts.size());
          for (std::size_t idx = start; idx < end; ++idx) {
            const StmtId s = pStmts[idx];
            if (!parser_.parseCompressedProofFast(s, wp)) continue;
            const int32_t ai = ax.stmtToAssertIdx[static_cast<std::size_t>(s)];
            if (extractEssRefs(wp.proofString, ax.essRefs[static_cast<std::size_t>(ai)],
                               essStack, stepEss)) {
              needSerial[idx] = 0;
            }
          }
        }
      });
    }
    for (std::thread& th : threads) th.join();
  }

  std::vector<uint8_t> essStack;
  std::vector<uint8_t> stepEss;
  for (std::size_t idx = 0; idx < pStmts.size(); ++idx) {
    if (needSerial[idx] == 0) continue;
    const StmtId s = pStmts[idx];
    const int32_t ai = ax.stmtToAssertIdx[static_cast<std::size_t>(s)];
    auto& refs = ax.essRefs[static_cast<std::size_t>(ai)];
    refs.clear();
    if (parser_.parseProof(s) > 1) continue;
    const ProofString& pf = db_.wrkProof.proofString;
    if (!extractEssRefs(pf, refs, essStack, stepEss)) {
      const std::vector<char> ess = db_.getEssential(pf, io_);
      for (std::size_t i = 0; i < pf.size(); ++i) {
        if (!ess[i]) continue;
        const StmtId u = pf[i];
        if (u < 1 || u > total) continue;
        const char ut = db_.statements[static_cast<std::size_t>(u)].type;
        if (ut == kStmtA || ut == kStmtP) refs.push_back(u);
      }
      std::sort(refs.begin(), refs.end());
      refs.erase(std::unique(refs.begin(), refs.end()), refs.end());
    }
  }

  // Single topological pass propagating essential-axiom bitsets.
  const std::size_t aw = ax.axWords;
  for (StmtId s = 1; s <= total; ++s) {
    const char t = db_.statements[static_cast<std::size_t>(s)].type;
    if (t == kStmtA) {
      const int32_t ai = ax.stmtToAssertIdx[static_cast<std::size_t>(s)];
      const int32_t bit = ax.stmtToAxBit[static_cast<std::size_t>(s)];
      if (ai >= 0 && bit >= 0 && aw > 0) {
        ax.essAxBits[static_cast<std::size_t>(ai) * aw + static_cast<std::size_t>(bit >> 6)] |=
            (uint64_t{1} << static_cast<unsigned>(bit & 63));
      }
    } else if (t == kStmtP) {
      const int32_t ai = ax.stmtToAssertIdx[static_cast<std::size_t>(s)];
      if (ai < 0 || aw == 0) continue;
      uint64_t* dst = ax.essAxBits.data() + static_cast<std::size_t>(ai) * aw;
      for (StmtId u : ax.essRefs[static_cast<std::size_t>(ai)]) {
        if (u < 1 || u >= s) continue;
        const int32_t uai = ax.stmtToAssertIdx[static_cast<std::size_t>(u)];
        if (uai < 0) continue;
        const uint64_t* src = ax.essAxBits.data() + static_cast<std::size_t>(uai) * aw;
        for (std::size_t w = 0; w < aw; ++w) dst[w] |= src[w];
      }
    }
  }

  ax.ready = true;
  ax.needsPropagate = false;
  return true;
}

bool Commands::buildForbidVector(std::string_view forbidList, std::vector<uint8_t>& outUsesForbid) {
  const StmtId total = db_.numStatements;
  outUsesForbid.assign(static_cast<std::size_t>(total) + 1, 0);
  if (forbidList.empty() || db_.hasDuplicateLabels) return false;

  std::vector<StmtId> pStmts;
  for (StmtId s = 1; s <= total; ++s) {
    const char t = db_.statements[static_cast<std::size_t>(s)].type;
    if (t != kStmtA && t != kStmtP) continue;
    if (db_.matchesLabelList(db_.stmtMeta[static_cast<std::size_t>(s)].labelName, forbidList)) {
      outUsesForbid[static_cast<std::size_t>(s)] = 1;
    }
    if (t == kStmtP) pStmts.push_back(s);
  }

  // Parallel read-only extraction of all $a/$p refs per $p statement.
  std::vector<std::vector<StmtId>> allRefs(pStmts.size());
  std::vector<uint8_t> needSerial(pStmts.size(), 1);
  const unsigned hw = std::thread::hardware_concurrency();
  const std::size_t numWorkers = std::min<std::size_t>(hw > 0 ? hw : 1, 8);
  if (numWorkers > 1 && pStmts.size() >= 64) {
    std::atomic<std::size_t> nextIdx{0};
    const std::size_t chunk = 64;
    const std::size_t nW =
        std::min<std::size_t>(numWorkers, (pStmts.size() + chunk - 1) / chunk);
    std::vector<std::thread> threads;
    threads.reserve(nW);
    for (std::size_t w = 0; w < nW; ++w) {
      threads.emplace_back([&]() {
        WorkingProof wp;
        for (;;) {
          const std::size_t start = nextIdx.fetch_add(chunk, std::memory_order_relaxed);
          if (start >= pStmts.size()) break;
          const std::size_t end = std::min(start + chunk, pStmts.size());
          for (std::size_t idx = start; idx < end; ++idx) {
            const StmtId s = pStmts[idx];
            if (!parser_.parseCompressedProofFast(s, wp)) continue;
            auto& refs = allRefs[idx];
            refs.clear();
            for (StmtId u : wp.proofString) {
              if (u < 1 || u > total) continue;
              const char ut = db_.statements[static_cast<std::size_t>(u)].type;
              if (ut == kStmtA || ut == kStmtP) refs.push_back(u);
            }
            if (refs.size() > 1) {
              std::sort(refs.begin(), refs.end());
              refs.erase(std::unique(refs.begin(), refs.end()), refs.end());
            }
            needSerial[idx] = 0;
          }
        }
      });
    }
    for (std::thread& th : threads) th.join();
  }

  for (std::size_t idx = 0; idx < pStmts.size(); ++idx) {
    if (needSerial[idx] != 0) {
      const StmtId s = pStmts[idx];
      if (parser_.parseProof(s) > 1) continue;
      auto& refs = allRefs[idx];
      refs.clear();
      for (StmtId u : db_.wrkProof.proofString) {
        if (u < 1 || u > total) continue;
        const char ut = db_.statements[static_cast<std::size_t>(u)].type;
        if (ut == kStmtA || ut == kStmtP) refs.push_back(u);
      }
      if (refs.size() > 1) {
        std::sort(refs.begin(), refs.end());
        refs.erase(std::unique(refs.begin(), refs.end()), refs.end());
      }
    }
    const StmtId s = pStmts[idx];
    if (outUsesForbid[static_cast<std::size_t>(s)]) continue;
    for (StmtId u : allRefs[idx]) {
      if (u < s && outUsesForbid[static_cast<std::size_t>(u)]) {
        outUsesForbid[static_cast<std::size_t>(s)] = 1;
        break;
      }
    }
  }
  return true;
}

void Commands::traceProofTree(StmtId statemNum, bool essentialFlag, long endIndent) {
  const std::string& label = db_.stmtMeta[static_cast<std::size_t>(statemNum)].labelName;
  if (db_.statements[static_cast<std::size_t>(statemNum)].type != kStmtP) {
    io_.print("Statement %s is not a $p statement.\n", label.c_str());
    return;
  }
  io_.printLongLine("The proof tree traceback for statement \"" + label +
                        "\" follows.  The statements used by each proof are indented one level in, "
                        "below the statement being proved.  Hypotheses are not included.",
                    "", " ");
  io_.print("\n");

  std::vector<StmtId> foundList;
  long indentShift = 0;
  traceProofTreeRec(statemNum, essentialFlag, endIndent, 0, foundList, indentShift);
}

void Commands::traceProofTreeRec(StmtId statemNum, bool essentialFlag, long endIndent,
                                 long recursDepth, std::vector<StmtId>& stmtFoundList,
                                 long& indentShift) {
  std::string descr = edit(db_.getDescription(statemNum),
                           EditFlags::kDiscardLeadingBlanks | EditFlags::kReduceBlanks |
                               EditFlags::kDiscardTrailingBlanks);
  for (char& c : descr) {
    if (c == '\n') c = ' ';
  }

  constexpr long kIndentIncr = 3;
  constexpr long kMaxLineLen = 79;

  if ((recursDepth * kIndentIncr - indentShift) > (io_.screenWidth - kMaxLineLen) + 50) {
    indentShift += 40 + (io_.screenWidth - kMaxLineLen);
    io_.print("****** Shifting indentation.  Total shift is now %ld.\n", indentShift);
  }
  if ((recursDepth * kIndentIncr - indentShift) < 1 && indentShift != 0) {
    indentShift -= 40 + (io_.screenWidth - kMaxLineLen);
    io_.print("****** Shifting indentation.  Total shift is now %ld.\n", indentShift);
  }

  const char t = db_.statements[static_cast<std::size_t>(statemNum)].type;
  const std::string& label = db_.stmtMeta[static_cast<std::size_t>(statemNum)].labelName;
  std::string out = makeSpaces(recursDepth * kIndentIncr - indentShift) + label + " $";
  out.push_back(t);
  out += "  \"" + edit(descr, EditFlags::kDiscardLeadingBlanks | EditFlags::kDiscardTrailingBlanks) + "\"";
  const long maxLen = kMaxLineLen + (io_.screenWidth - kMaxLineLen);
  if (static_cast<long>(out.size()) > maxLen) {
    out.resize(static_cast<std::size_t>(maxLen > 3 ? maxLen - 3 : 0));
    out += "...";
  }

  if (t == kStmtP || t == kStmtA) {
    io_.print("%s\n", out.c_str());
  }
  if (t != kStmtP) return;
  if (endIndent && endIndent < recursDepth + 2) return;

  ProofString proof;
  if (parser_.parseProof(statemNum) > 1) {
    proof.push_back(kProofUnknown);
  } else {
    proof = db_.wrkProof.proofString;
  }
  const std::vector<char> essentialFlags =
      essentialFlag ? db_.getEssential(proof, io_) : std::vector<char>();

  std::vector<StmtId> localFound;
  std::vector<StmtId> localPrinted;
  bool unprovedFlag = false;
  for (std::size_t step = 0; step < proof.size(); ++step) {
    if (essentialFlag && !essentialFlags[step]) continue;
    const StmtId s = proof[step];
    if (s < 0) {
      if (s > -1000) unprovedFlag = true;
      continue;
    }
    if (std::find(localFound.begin(), localFound.end(), s) == localFound.end()) {
      localFound.push_back(s);
    }
    if (std::find(stmtFoundList.begin(), stmtFoundList.end(), s) == stmtFoundList.end()) {
      traceProofTreeRec(s, essentialFlag, endIndent, recursDepth + 1,
                        stmtFoundList, indentShift);
      localPrinted.push_back(s);
      stmtFoundList.push_back(s);
    }
  }

  std::string aboveStr;
  for (StmtId s : localFound) {
    if (std::find(localPrinted.begin(), localPrinted.end(), s) == localPrinted.end()) {
      const char st = db_.statements[static_cast<std::size_t>(s)].type;
      if (st == kStmtP || st == kStmtA) {
        aboveStr.push_back(' ');
        aboveStr += db_.stmtMeta[static_cast<std::size_t>(s)].labelName;
      }
    }
  }
  if (!aboveStr.empty()) {
    io_.printLongLine(makeSpaces(kIndentIncr * (recursDepth + 1) - 1 - indentShift) +
                          aboveStr + " (shown above)",
                      makeSpaces(kIndentIncr * (recursDepth + 2) - indentShift), " ");
  }
  if (unprovedFlag) {
    io_.printLongLine(makeSpaces(kIndentIncr * (recursDepth + 1) - indentShift) +
                          "*** Statement " + label + " has not been proved.",
                      makeSpaces(kIndentIncr * (recursDepth + 2)), " ");
  }
}

double Commands::countSteps(StmtId statemNum, bool essentialFlag) {
  CountStepsCache cache;
  return countStepsCached(statemNum, essentialFlag, cache);
}

double Commands::countStepsCached(StmtId statemNum, bool essentialFlag,
                                  CountStepsCache& cache) {
  constexpr uint32_t kBase = 1000000000u;
  auto addLimbs = [&](std::vector<uint32_t>& dst, const std::vector<uint32_t>& src) {
    if (src.empty()) return;
    if (dst.size() < src.size()) dst.resize(src.size(), 0);
    uint64_t carry = 0;
    for (std::size_t i = 0; i < src.size() || carry != 0; ++i) {
      if (i == dst.size()) dst.push_back(0);
      uint64_t sum = carry + dst[i] + (i < src.size() ? src[i] : 0u);
      if (sum >= kBase) {
        dst[i] = static_cast<uint32_t>(sum - kBase);
        carry = 1;
      } else {
        dst[i] = static_cast<uint32_t>(sum);
        carry = 0;
      }
    }
  };
  auto addOne = [&](std::vector<uint32_t>& dst) {
    uint64_t carry = 1;
    for (std::size_t i = 0; carry != 0; ++i) {
      if (i == dst.size()) dst.push_back(0);
      uint64_t sum = dst[i] + carry;
      if (sum >= kBase) {
        dst[i] = static_cast<uint32_t>(sum - kBase);
        carry = 1;
      } else {
        dst[i] = static_cast<uint32_t>(sum);
        carry = 0;
      }
    }
  };
  auto subU64 = [&](std::vector<uint32_t>& dst, uint64_t v) {
    uint64_t borrow = v;
    for (std::size_t i = 0; i < dst.size() && borrow != 0; ++i) {
      const uint64_t sub = borrow % kBase;
      borrow /= kBase;
      if (dst[i] >= sub) {
        dst[i] -= static_cast<uint32_t>(sub);
      } else {
        dst[i] = static_cast<uint32_t>(dst[i] + kBase - sub);
        ++borrow;
      }
    }
    while (!dst.empty() && dst.back() == 0) dst.pop_back();
  };
  auto limbsToDec = [&](const std::vector<uint32_t>& limbs) -> std::string {
    if (limbs.empty()) return "";
    std::string out;
    out.reserve(limbs.size() * 9);
    out += std::to_string(limbs.back());
    char buf[16];
    for (std::size_t i = limbs.size() - 1; i-- > 0;) {
      std::snprintf(buf, sizeof(buf), "%09u", limbs[i]);
      out.append(buf, 9);
    }
    return out;
  };

  if (!cache.initialized || cache.essentialFlag != essentialFlag) {
    const std::size_t n = static_cast<std::size_t>(db_.numStatements) + 1;
    cache.initialized = true;
    cache.essentialFlag = essentialFlag;
    cache.computed.assign(n, 0);
    cache.proofLen.assign(n, 0);
    cache.dist.assign(n, 0);
    cache.maxPath.assign(n, 0);
    cache.hasUnknown.assign(n, 0);
    cache.reqHypSub.assign(n, 0);
    cache.count.assign(n, 0.0);
    cache.bigCount.assign(n, {});
    cache.directP.assign(n, {});
    cache.seenGen.assign(n, 0);
    cache.subUsage.assign(n, 0);
    cache.gen = 0;
  }

  std::function<void(StmtId)> ensureNode = [&](StmtId u) {
    const std::size_t idx = static_cast<std::size_t>(u);
    if (cache.computed[idx]) return;
    cache.computed[idx] = 1;
    if (db_.statements[idx].type != kStmtP) {
      cache.count[idx] = 1.0;
      cache.bigCount[idx] = {1u};
      cache.dist[idx] = 0;
      cache.maxPath[idx] = 0;
      cache.proofLen[idx] = 0;
      return;
    }

    uint32_t rhs = 0;
    for (StmtId h : db_.reqHypSpan(u)) {
      if (!essentialFlag || db_.statements[static_cast<std::size_t>(h)].type == kStmtE) ++rhs;
    }
    cache.reqHypSub[idx] = rhs;

    ProofString proof;
    if (parser_.parseProof(u) > 1) {
      proof.push_back(kProofUnknown);
    } else {
      proof = db_.wrkProof.proofString;
    }
    const std::vector<char> essentialFlags =
        essentialFlag ? db_.getEssential(proof, io_) : std::vector<char>();

    double stepCount = 0.0;
    std::vector<uint32_t> bigC;
    long maxD = -2;
    StmtId maxP = 0;
    long essentialPlen = 0;
    bool unk = false;
    std::vector<StmtId> pKids;
    pKids.reserve(proof.size());

    for (std::size_t step = 0; step < proof.size(); ++step) {
      if (essentialFlag && !essentialFlags[step]) continue;
      ++essentialPlen;
      const StmtId s = proof[step];
      if (s < 0) {
        if (s <= -1000) continue;
        unk = true;
        stepCount += 1.0;
        addOne(bigC);
      } else {
        const std::size_t sIdx = static_cast<std::size_t>(s);
        ensureNode(s);
        stepCount += cache.count[sIdx];
        addLimbs(bigC, cache.bigCount[sIdx]);
        if (db_.statements[sIdx].type == kStmtP) {
          stepCount -= static_cast<double>(cache.reqHypSub[sIdx]);
          subU64(bigC, cache.reqHypSub[sIdx]);
          pKids.push_back(s);
        }
        if (maxD < cache.dist[sIdx] + 1) {
          maxD = cache.dist[sIdx] + 1;
          maxP = s;
        }
      }
    }

    // Aggregate direct $p child counts in ascending StmtId order.
    if (!pKids.empty()) {
      std::sort(pKids.begin(), pKids.end());
      auto& out = cache.directP[idx];
      out.reserve(pKids.size());
      for (std::size_t i = 0; i < pKids.size();) {
        const StmtId kid = pKids[i];
        uint32_t cnt = 1;
        while (i + cnt < pKids.size() && pKids[i + cnt] == kid) ++cnt;
        out.emplace_back(kid, cnt);
        i += cnt;
      }
    }

    cache.count[idx] = stepCount;
    cache.bigCount[idx] = std::move(bigC);
    cache.dist[idx] = maxD;
    cache.maxPath[idx] = maxP;
    cache.proofLen[idx] = essentialPlen;
    cache.hasUnknown[idx] = unk ? 1 : 0;
  };

  ensureNode(statemNum);
  const std::size_t rIdx = static_cast<std::size_t>(statemNum);

  if (++cache.gen == 0) {
    std::fill(cache.seenGen.begin(), cache.seenGen.end(), 0);
    cache.gen = 1;
  }
  const uint32_t gen = cache.gen;
  cache.visitedSubs.clear();
  cache.bfsQueue.clear();
  cache.seenGen[rIdx] = gen;
  cache.bfsQueue.push_back(statemNum);
  bool unproved = (cache.hasUnknown[rIdx] != 0);
  for (std::size_t qi = 0; qi < cache.bfsQueue.size(); ++qi) {
    const StmtId u = cache.bfsQueue[qi];
    for (const auto& [childP, cnt] : cache.directP[static_cast<std::size_t>(u)]) {
      const std::size_t cIdx = static_cast<std::size_t>(childP);
      if (cache.seenGen[cIdx] != gen) {
        cache.seenGen[cIdx] = gen;
        cache.subUsage[cIdx] = cnt;
        cache.visitedSubs.push_back(childP);
        cache.bfsQueue.push_back(childP);
        if (cache.hasUnknown[cIdx]) unproved = true;
      } else {
        cache.subUsage[cIdx] += cnt;
      }
    }
  }

  double stepCount = unproved ? 0.0 : cache.count[rIdx];
  long actualSteps = cache.proofLen[rIdx];
  long actualSubTheorems = 0;
  long actualSteps2 = actualSteps;
  long actualSubTheorems2 = 0;
  for (StmtId i : cache.visitedSubs) {
    if (i >= statemNum) continue;
    const std::size_t iIdx = static_cast<std::size_t>(i);
    if (cache.count[iIdx] == 0.0) continue;
    actualSteps += cache.proofLen[iIdx];
    ++actualSubTheorems;
    if (cache.subUsage[iIdx] > 1) {
      ++actualSubTheorems2;
      actualSteps2 += cache.proofLen[iIdx];
    } else {
      actualSteps2 += cache.proofLen[iIdx] - 1 - static_cast<long>(cache.reqHypSub[iIdx]);
    }
  }

  std::string pathStr;
  StmtId cur = statemNum;
  for (long i = cache.dist[rIdx]; i >= 0; --i) {
    if (cache.dist[static_cast<std::size_t>(cur)] != i) io_.bug(214);
    pathStr += " <- " + db_.stmtMeta[static_cast<std::size_t>(cur)].labelName;
    cur = cache.maxPath[static_cast<std::size_t>(cur)];
  }

  const std::string stepBigCount = limbsToDec(cache.bigCount[rIdx]);
  std::string approx;
  if (stepBigCount.size() >= 6) {
    const double lead = (5.0 + val(std::string_view(stepBigCount).substr(0, 3))) / 100.0;
    approx = " =~ " + left(formatDoubleAsC(lead), 3) + " x 10^" +
             std::to_string(stepBigCount.size() - 1);
  }

  io_.printLongLine(
      "The statement's actual proof has " + std::to_string(cache.proofLen[rIdx]) +
          " steps.  Backtracking, a total of " + std::to_string(actualSubTheorems) +
          " different subtheorems are used.  The statement and subtheorems have a total of " +
          std::to_string(actualSteps) +
          " actual steps.  If subtheorems used only once were eliminated, "
          "there would be a total of " + std::to_string(actualSubTheorems2) +
          " subtheorems, and the statement and subtheorems would have a total of " +
          std::to_string(actualSteps2) + " steps.  The proof would have " +
          stepBigCount + approx +
          " steps if fully expanded back to axiom references.  "
          "The maximum path length is " + std::to_string(cache.dist[rIdx]) +
          ".  A longest path is:  " + (pathStr.size() > 4 ? pathStr.substr(4) : std::string()) +
          " .",
      "", " ");

  return stepCount;
}

void Commands::ensureUsageIndex() {
  if (db_.hasUsageIndex()) return;
  const int n = db_.numStatements;
  std::vector<std::vector<StmtId>> users(static_cast<std::size_t>(n) + 1);
  std::vector<StmtId> pStmts;
  pStmts.reserve(static_cast<std::size_t>(n) / 4);
  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    if (db_.statements[static_cast<std::size_t>(stmt)].type == kStmtP) {
      pStmts.push_back(stmt);
    }
  }

  const unsigned hc = std::thread::hardware_concurrency();
  const std::size_t numWorkers = std::max<std::size_t>(1, std::min<std::size_t>(hc ? hc : 1, 8));

  if (numWorkers > 1 && pStmts.size() >= 128) {
    std::vector<std::vector<StmtId>> refs(pStmts.size());
    std::vector<uint8_t> needSerial(pStmts.size(), 0);
    std::atomic<std::size_t> nextIdx{0};
    const std::size_t chunk = 128;
    const std::size_t nW = std::min<std::size_t>(numWorkers, (pStmts.size() + chunk - 1) / chunk);
    std::vector<std::thread> threads;
    threads.reserve(nW);
    for (std::size_t w = 0; w < nW; ++w) {
      threads.emplace_back([&]() {
        WorkingProof wp;
        std::vector<uint32_t> mark(static_cast<std::size_t>(n) + 1, 0);
        uint32_t gen = 1;
        for (;;) {
          const std::size_t start = nextIdx.fetch_add(chunk, std::memory_order_relaxed);
          if (start >= pStmts.size()) break;
          const std::size_t end = std::min(start + chunk, pStmts.size());
          for (std::size_t idx = start; idx < end; ++idx) {
            const StmtId stmt = pStmts[idx];
            if (!parser_.parseCompressedProofFast(stmt, wp)) {
              needSerial[idx] = 1;
              continue;
            }
            if (++gen == 0) {
              std::fill(mark.begin(), mark.end(), 0);
              gen = 1;
            }
            auto& out = refs[idx];
            out.reserve(wp.proofString.size());
            for (StmtId s : wp.proofString) {
              if (s < 1 || s > n || s >= stmt) continue;
              if (mark[static_cast<std::size_t>(s)] == gen) continue;
              mark[static_cast<std::size_t>(s)] = gen;
              out.push_back(s);
            }
          }
        }
      });
    }
    for (std::thread& th : threads) th.join();

    std::vector<uint32_t> mark(static_cast<std::size_t>(n) + 1, 0);
    uint32_t gen = 1;
    for (std::size_t idx = 0; idx < pStmts.size(); ++idx) {
      const StmtId stmt = pStmts[idx];
      if (needSerial[idx]) {
        std::span<const StmtId> proof;
        if (parser_.parseProof(stmt) <= 1) {
          proof = db_.wrkProof.proofString;
        }
        if (++gen == 0) {
          std::fill(mark.begin(), mark.end(), 0);
          gen = 1;
        }
        for (StmtId s : proof) {
          if (s < 1 || s > n || s >= stmt) continue;
          if (mark[static_cast<std::size_t>(s)] == gen) continue;
          mark[static_cast<std::size_t>(s)] = gen;
          users[static_cast<std::size_t>(s)].push_back(stmt);
        }
      } else {
        for (StmtId s : refs[idx]) {
          users[static_cast<std::size_t>(s)].push_back(stmt);
        }
      }
    }
  } else {
    std::vector<uint32_t> mark(static_cast<std::size_t>(n) + 1, 0);
    uint32_t gen = 1;
    for (StmtId stmt : pStmts) {
      std::span<const StmtId> proof;
      if (parser_.parseProof(stmt) > 1) {
        // Same as the unindexed scan: a severe error contributes no references.
        proof = {};
      } else {
        proof = db_.wrkProof.proofString;
      }
      if (++gen == 0) {
        std::fill(mark.begin(), mark.end(), 0);
        gen = 1;
      }
      for (StmtId s : proof) {
        if (s < 1 || s > n || s >= stmt) continue;
        if (mark[static_cast<std::size_t>(s)] == gen) continue;
        mark[static_cast<std::size_t>(s)] = gen;
        users[static_cast<std::size_t>(s)].push_back(stmt);
      }
    }
  }
  db_.adoptUsageIndex(std::move(users));
}

std::vector<uint8_t> Commands::traceUsageIndexed(StmtId statemNum, bool recursiveFlag,
                                                 StmtId cutoffStmt) const {
  const StmtId n = db_.numStatements;
  if (cutoffStmt == 0 || cutoffStmt > n) cutoffStmt = n;
  std::vector<uint8_t> used(static_cast<std::size_t>(n) + 1, 0);
  const auto& users = db_.usageDirect();
  if (statemNum < 1 || static_cast<std::size_t>(statemNum) >= users.size()) return used;
  if (!recursiveFlag) {
    bool anyUsed = false;
    for (StmtId s : users[static_cast<std::size_t>(statemNum)]) {
      if (s > cutoffStmt) break;
      used[static_cast<std::size_t>(s)] = 1;
      anyUsed = true;
    }
    if (anyUsed) used[0] = 1;
    return used;
  }
  // Edges point from a referenced statement to a later proof, which is the
  // same reachability as the forward scan that marks a proof when any step
  // is already used.
  std::vector<uint8_t> seen(static_cast<std::size_t>(n) + 1, 0);
  std::vector<StmtId> queue;
  queue.reserve(16);
  seen[static_cast<std::size_t>(statemNum)] = 1;
  queue.push_back(statemNum);
  bool anyUsed = false;
  for (std::size_t qi = 0; qi < queue.size(); ++qi) {
    const StmtId u = queue[qi];
    if (static_cast<std::size_t>(u) >= users.size()) continue;
    for (StmtId s : users[static_cast<std::size_t>(u)]) {
      if (s > cutoffStmt) break;
      if (seen[static_cast<std::size_t>(s)] != 0) continue;
      seen[static_cast<std::size_t>(s)] = 1;
      used[static_cast<std::size_t>(s)] = 1;
      anyUsed = true;
      queue.push_back(s);
    }
  }
  if (anyUsed) used[0] = 1;
  return used;
}

std::vector<uint8_t> Commands::traceUsage(StmtId statemNum, bool recursiveFlag,
                                          StmtId cutoffStmt) {
  if (db_.hasUsageIndex()) return traceUsageIndexed(statemNum, recursiveFlag, cutoffStmt);
  const char stType = db_.statements[static_cast<std::size_t>(statemNum)].type;
  const bool notEFRec = (stType != kStmtE && stType != kStmtF && !recursiveFlag);
  const std::string& targetLabel = db_.stmtMeta[static_cast<std::size_t>(statemNum)].labelName;

  if (cutoffStmt == 0) cutoffStmt = db_.numStatements;
  std::vector<uint8_t> used(static_cast<std::size_t>(db_.numStatements) + 1, 0);
  used[static_cast<std::size_t>(statemNum)] = 1;
  bool anyUsed = false;

  for (StmtId stmt = statemNum + 1; stmt <= cutoffStmt; ++stmt) {
    if (db_.statements[static_cast<std::size_t>(stmt)].type != kStmtP) continue;
    if (notEFRec) {
      std::string_view pf =
          db_.stmtMeta[static_cast<std::size_t>(stmt)].proofSection.view(db_.sourceBuf);
      if (pf.empty()) continue;
      const std::size_t ws = whiteSpaceLen(pf);
      pf.remove_prefix(ws);
      if (!pf.empty() && pf[0] == '(') {
        const std::size_t closePos = pf.find(')');
        if (closePos == std::string_view::npos) io_.bug(217);
        pf = pf.substr(0, closePos);
      }
      if (pf.find(targetLabel) == std::string_view::npos) continue;
    }

    ProofString tmpUnknown;
    std::span<const StmtId> proof;
    if (parser_.parseProof(stmt) > 1) {
      tmpUnknown.push_back(kProofUnknown);
      proof = tmpUnknown;
    } else {
      proof = db_.wrkProof.proofString;
    }

    bool hit = false;
    if (!recursiveFlag) {
      for (StmtId s : proof) {
        if (s == statemNum) {
          hit = true;
          break;
        }
      }
    } else {
      for (StmtId s : proof) {
        if (s > 0 && static_cast<std::size_t>(s) < used.size() &&
            used[static_cast<std::size_t>(s)]) {
          hit = true;
          break;
        }
      }
    }
    if (!hit) continue;
    used[static_cast<std::size_t>(stmt)] = 1;
    anyUsed = true;
  }

  used[static_cast<std::size_t>(statemNum)] = 0;
  used[0] = anyUsed ? 1 : 0;
  return used;
}

void Commands::writeSource(char reformatFlag, bool splitFlag, bool noVersioningFlag,
                           bool keepSplitsFlag, std::string_view extractLabelList) {
  const std::string fullOutputFn = cli_.rootDirectory + io_.outputFn;
  if (!splitFlag && extractLabelList.empty()) {
    io_.print("Writing \"%s\"...\n", fullOutputFn.c_str());
  }
  if (!extractLabelList.empty()) {
    writeExtractedSource(extractLabelList, fullOutputFn, noVersioningFlag);
    return;
  }
  if (reformatFlag > 0) {
    parser_.reformatAll(reformatFlag);
  }
  if (splitFlag) {
    std::string buffer = parser_.writeSourceToBuffer();
    for (std::size_t i = 1; i < db_.includeCalls.size(); ++i) {
      if (!db_.includeCalls[i].pushOrPop && io_.outputFn == db_.includeCalls[i].includedFn) {
        io_.print("?The output was not written because the main output file name is\n");
        io_.print("  the same as an included file.  Use a different name.\n");
        return;
      }
    }
    parser_.writeSplitSource(buffer, io_.outputFn, cli_.rootDirectory, io_.outputFn,
                             noVersioningFlag, keepSplitsFlag);
  } else {
    std::FILE* fp = io_.fSafeOpen(fullOutputFn, "w", noVersioningFlag);
    if (!fp) {
      io_.print("?Error trying to write \"%s\".\n", fullOutputFn.c_str());
    } else {
      std::vector<char> ioBuf(256 * 1024);
      std::setvbuf(fp, ioBuf.data(), _IOFBF, ioBuf.size());
      const bool sawInclude = parser_.writeSourceToFile(fp);
      std::fclose(fp);
      if (!keepSplitsFlag && sawInclude) {
        std::string buffer = parser_.writeSourceToBuffer();
        parser_.deleteSplits(buffer, cli_.rootDirectory, noVersioningFlag);
      }
    }
  }
  io_.print("%ld source statement(s) were written.\n", static_cast<long>(db_.numStatements));
}

void Commands::writeExtractedSource(std::string_view extractLabelList,
                                    const std::string& fullOutputFn,
                                    bool noVersioningFlag) {
  std::vector<uint8_t> extractNeeded(static_cast<std::size_t>(db_.numStatements) + 2, 0);
  std::vector<uint8_t> stmtUsed;
  std::vector<StmtId> unproved;

  io_.print("Tracing back through proofs for $a and $p statements needed...\n");
  if (extractLabelList == "*") {
    io_.print("   This may take up to 10 minutes.  (For audio alert when done,\n");
    io_.print("   type ahead \"b\" then \"<enter>\".)\n");
  }

  for (StmtId stmt = db_.numStatements; stmt >= 1; --stmt) {
    if (extractNeeded[static_cast<std::size_t>(stmt)]) continue;
    if (!db_.matchesLabelList(db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName,
                              extractLabelList)) {
      continue;
    }
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (t == kStmtA) {
      extractNeeded[static_cast<std::size_t>(stmt)] = 1;
      continue;
    }
    if (t != kStmtP) continue;
    traceProofWork(stmt, false, "", stmtUsed, unproved);
    if (static_cast<long>(stmtUsed.size()) != db_.numStatements + 1) io_.bug(268);
    for (StmtId j = 1; j <= stmt; ++j) {
      if (stmtUsed[static_cast<std::size_t>(j)]) {
        extractNeeded[static_cast<std::size_t>(j)] = 1;
      }
    }
  }

  io_.print("Determining which ${ and $} scoping statements are needed...\n");
  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (!extractNeeded[static_cast<std::size_t>(stmt)] || (t != kStmtA && t != kStmtP)) continue;
    StmtId scp = stmt;
    while (db_.statements[static_cast<std::size_t>(scp)].beginScopeStmt != 0) {
      const StmtId startScp = db_.statements[static_cast<std::size_t>(scp)].beginScopeStmt;
      if (db_.statements[static_cast<std::size_t>(startScp)].type != kStmtLb) io_.bug(269);
      if (extractNeeded[static_cast<std::size_t>(startScp)]) break;
      const StmtId endScp = db_.statements[static_cast<std::size_t>(startScp)].endScopeStmt;
      if (db_.statements[static_cast<std::size_t>(endScp)].type != kStmtRb) io_.bug(270);
      extractNeeded[static_cast<std::size_t>(startScp)] = 1;
      extractNeeded[static_cast<std::size_t>(endScp)] = 1;
      scp = startScp;
    }
  }

  io_.print("Adding in $e and $f hypotheses and $d provisos...\n");
  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (!extractNeeded[static_cast<std::size_t>(stmt)] || (t != kStmtA && t != kStmtP)) continue;
    const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(stmt)];
    for (StmtId h : db_.reqHypSpan(stmt)) extractNeeded[static_cast<std::size_t>(h)] = 1;
    for (StmtId h : db_.getOptHypList(stmt)) extractNeeded[static_cast<std::size_t>(h)] = 1;
    for (TokenId v : db_.reqVarSpan(stmt)) {
      extractNeeded[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(v)].statement)] = 1;
    }
    for (TokenId v : db_.getOptVarList(stmt)) {
      extractNeeded[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(v)].statement)] = 1;
    }
    for (StmtId d : meta.reqDisjVarsStmt) extractNeeded[static_cast<std::size_t>(d)] = 1;
    for (StmtId d : meta.optDisjVarsStmt) extractNeeded[static_cast<std::size_t>(d)] = 1;
  }

  io_.print("Determining which $c and $v statements are needed...\n");
  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    if (!extractNeeded[static_cast<std::size_t>(stmt)]) continue;
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (t != kStmtA && t != kStmtP && t != kStmtE && t != kStmtF) continue;
    for (TokenId tid : db_.mathSpan(stmt)) {
      extractNeeded[static_cast<std::size_t>(db_.mathTokens[static_cast<std::size_t>(tid)].statement)] = 1;
    }
  }

  StmtId maxStmt = 0;
  for (StmtId stmt = db_.numStatements; stmt >= 1; --stmt) {
    if (extractNeeded[static_cast<std::size_t>(stmt)]) {
      maxStmt = stmt;
      break;
    }
  }

  io_.print("Locating the $t statement if any...\n");
  StmtId dollarTStmt = 0;
  std::string dollarTCmt;
  for (StmtId stmt = 1; stmt <= db_.numStatements + 1; ++stmt) {
    const std::string_view ls =
        db_.stmtMeta[static_cast<std::size_t>(stmt)].labelSection.view(db_.sourceBuf);
    const std::size_t p1 = ls.find("$t");
    if (p1 != std::string_view::npos) {
      dollarTStmt = stmt;
      const std::size_t p2 = ls.find("$)", p1);
      const std::size_t endPos = (p2 == std::string_view::npos) ? ls.size() : (p2 + 2);
      const std::string_view prefix = ls.substr(0, endPos);
      std::size_t openPos = prefix.rfind("$(");
      if (openPos == std::string_view::npos) {
        openPos = 0;
      } else {
        while (openPos > 0 && prefix[openPos - 1] == ' ') --openPos;
      }
      dollarTCmt = "\n";
      dollarTCmt.append(prefix.substr(openPos));
      break;
    }
  }

  io_.print("Analyzing scopes of section headings...\n");
  const std::size_t hdrArrSize = static_cast<std::size_t>(db_.numStatements) + 2;
  std::vector<char> hugeNeeded(hdrArrSize, 'N');
  std::vector<char> bigNeeded(hdrArrSize, 'N');
  std::vector<char> smallNeeded(hdrArrSize, 'N');
  std::vector<char> tinyNeeded(hdrArrSize, 'N');

  std::string hugeHdr, bigHdr, smallHdr, tinyHdr;
  std::string hugeCmt, bigCmt, smallCmt, tinyCmt;
  if (hooks.getSectionHeadings) {
    for (StmtId stmt = 1; stmt <= maxStmt; ++stmt) {
      hooks.getSectionHeadings(stmt, hugeHdr, bigHdr, smallHdr, tinyHdr,
                               hugeCmt, bigCmt, smallCmt, tinyCmt, true, true);
      if (!hugeHdr.empty()) hugeNeeded[static_cast<std::size_t>(stmt)] = '?';
      if (!bigHdr.empty()) bigNeeded[static_cast<std::size_t>(stmt)] = '?';
      if (!smallHdr.empty()) smallNeeded[static_cast<std::size_t>(stmt)] = '?';
      if (!tinyHdr.empty()) tinyNeeded[static_cast<std::size_t>(stmt)] = '?';
    }
  }

  auto resolveHeader = [&](std::vector<char>& arr, int level) {
    for (StmtId stmt = 1; stmt <= maxStmt; ++stmt) {
      if (arr[static_cast<std::size_t>(stmt)] != '?') continue;
      bool needed = false;
      for (StmtId j = stmt; j <= maxStmt; ++j) {
        const auto jIdx = static_cast<std::size_t>(j);
        if (j > stmt) {
          bool boundary = hugeNeeded[jIdx] != 'N';
          if (level >= 1) boundary = boundary || bigNeeded[jIdx] != 'N';
          if (level >= 2) boundary = boundary || smallNeeded[jIdx] != 'N';
          if (level >= 3) boundary = boundary || tinyNeeded[jIdx] != 'N';
          if (boundary) break;
        }
        if (extractNeeded[jIdx]) {
          needed = true;
          break;
        }
      }
      arr[static_cast<std::size_t>(stmt)] = needed ? 'Y' : 'N';
    }
  };
  resolveHeader(tinyNeeded, 3);
  resolveHeader(smallNeeded, 2);
  resolveHeader(bigNeeded, 1);
  resolveHeader(hugeNeeded, 0);

  io_.print("Building $c and $v statements for unused math tokens...\n");
  std::vector<uint8_t> tokDecl(static_cast<std::size_t>(db_.numMathTokens), 0);
  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    if (!extractNeeded[static_cast<std::size_t>(stmt)]) continue;
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (t != kStmtC && t != kStmtV) continue;
    for (TokenId tid : db_.mathSpan(stmt)) {
      tokDecl[static_cast<std::size_t>(tid)] = 1;
    }
  }
  std::string undeclaredC;
  std::string undeclaredV;
  for (TokenId t = 0; t < db_.numMathTokens; ++t) {
    if (tokDecl[static_cast<std::size_t>(t)]) continue;
    const MathToken& mt = db_.mathTokens[static_cast<std::size_t>(t)];
    if (mt.tokenType == kTokCon) {
      undeclaredC.push_back(' ');
      undeclaredC += mt.tokenName;
    } else {
      if (mt.tokenType != kTokVar) io_.bug(271);
      bool dupDecl = false;
      for (TokenId j = 0; j < db_.numMathTokens; ++j) {
        if (j == t) continue;
        if (mt.tokenName == db_.mathTokens[static_cast<std::size_t>(j)].tokenName &&
            tokDecl[static_cast<std::size_t>(j)]) {
          dupDecl = true;
          break;
        }
      }
      if (!dupDecl) {
        undeclaredV.push_back(' ');
        undeclaredV += mt.tokenName;
      }
      tokDecl[static_cast<std::size_t>(t)] = 1;
    }
  }

  io_.print("Creating the final output file \"%s\"...\n", fullOutputFn.c_str());
  std::FILE* fp = io_.fSafeOpen(fullOutputFn, "w", noVersioningFlag);
  if (!fp) {
    io_.print("?Error trying to write \"%s\".\n", fullOutputFn.c_str());
    return;
  }

  std::string firstLine;
  if (db_.numStatements >= 1) {
    const std::string_view ls =
        db_.stmtMeta[1].labelSection.view(db_.sourceBuf);
    const std::size_t nl = ls.find('\n');
    firstLine = std::string(nl == std::string_view::npos ? ls : ls.substr(0, nl));
    firstLine = edit(firstLine, EditFlags::kDiscardLeadingBlanks);
    if (firstLine.size() >= 2) firstLine.erase(0, 2);
    if (startsWith(firstLine, " Extracted from: ")) {
      firstLine.erase(0, 17);
    }
  }
  std::fprintf(fp, "$( Extracted from: %s", firstLine.c_str());
  if (firstLine.find("$)") == std::string::npos) std::fprintf(fp, " $)");
  std::fprintf(fp, "\n$( Created %s %s using \"READ '%s'\" then\n",
               currentDate().c_str(), currentTime().c_str(), io_.inputFn.c_str());
  std::fprintf(fp, "   \"WRITE SOURCE '%s' /EXTRACT %.*s\" $)",
               fullOutputFn.c_str(), static_cast<int>(extractLabelList.size()),
               extractLabelList.data());

  for (StmtId stmt = 1; stmt <= db_.numStatements + 1; ++stmt) {
    const auto idx = static_cast<std::size_t>(stmt);
    const std::string_view hdrSuffix = extractNeeded[idx] ? "" : "\n";
    if (hooks.getSectionHeadings &&
        (hugeNeeded[idx] == 'Y' || bigNeeded[idx] == 'Y' ||
         smallNeeded[idx] == 'Y' || tinyNeeded[idx] == 'Y')) {
      hooks.getSectionHeadings(stmt, hugeHdr, bigHdr, smallHdr, tinyHdr,
                               hugeCmt, bigCmt, smallCmt, tinyCmt, true, true);
      auto emitHdr = [&](char flag, const std::string& h, std::string& c) {
        if (flag != 'Y') return;
        fixUndefinedLabels(extractNeeded, c);
        std::fwrite(h.data(), 1, h.size(), fp);
        std::fwrite(c.data(), 1, c.size(), fp);
        std::fwrite(hdrSuffix.data(), 1, hdrSuffix.size(), fp);
      };
      emitHdr(hugeNeeded[idx], hugeHdr, hugeCmt);
      emitHdr(bigNeeded[idx], bigHdr, bigCmt);
      emitHdr(smallNeeded[idx], smallHdr, smallCmt);
      emitHdr(tinyNeeded[idx], tinyHdr, tinyCmt);
    }

    if (dollarTStmt == stmt) {
      std::fprintf(fp, "\n%s", dollarTCmt.c_str());
    }

    if (extractNeeded[idx]) {
      std::string buf = db_.getDescriptionAndLabel(stmt);
      fixUndefinedLabels(extractNeeded, buf);
      std::fwrite(buf.data(), 1, buf.size(), fp);
      if (stmt == db_.numStatements + 1) io_.bug(272);
      if (stmt != db_.numStatements + 1) {
        const Statement& stObj = db_.statements[idx];
        const StatementMeta& meta = db_.stmtMeta[idx];
        std::fprintf(fp, "$%c", stObj.type);
        if (stObj.type != kStmtLb && stObj.type != kStmtRb) {
          const std::string_view ms = meta.mathSection.view(db_.sourceBuf);
          if (!ms.empty()) std::fwrite(ms.data(), 1, ms.size(), fp);
          if (stObj.type != kStmtP) {
            std::fprintf(fp, "$.");
          } else {
            const std::string_view ps = meta.proofSection.view(db_.sourceBuf);
            std::fprintf(fp, "$=");
            if (!ps.empty()) std::fwrite(ps.data(), 1, ps.size(), fp);
            std::fprintf(fp, "$.");
          }
        }
        if (!extractNeeded[idx + 1]) {
          std::fprintf(fp, "\n");
        }
      }
    }
  }

  if (io_.outputToString) io_.bug(273);
  if (!io_.printString.empty()) io_.bug(274);
  io_.outputToString = true;
  if (!undeclaredC.empty()) {
    io_.print("\n");
    io_.print("  $( Unused constants to satisfy the htmldef's in the $ t comment. $)\n");
    io_.printLongLine("  $c" + undeclaredC + " $.", "    ", " ");
  }
  if (!undeclaredV.empty()) {
    io_.print("\n");
    io_.print("  $( Unused variables to satisfy the htmldef's in the $ t comment. $)\n");
    io_.printLongLine("  $v" + undeclaredV + " $.", "    ", " ");
  }
  io_.outputToString = false;
  if (!io_.printString.empty()) {
    std::fwrite(io_.printString.data(), 1, io_.printString.size(), fp);
    io_.printString.clear();
  }
  std::fclose(fp);

  long tot = 0, aCnt = 0, pCnt = 0, axCnt = 0, dfCnt = 0;
  for (StmtId stmt = 1; stmt <= db_.numStatements; ++stmt) {
    if (!extractNeeded[static_cast<std::size_t>(stmt)]) continue;
    ++tot;
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (t == kStmtA) {
      ++aCnt;
      const std::string& lbl = db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName;
      if (startsWith(lbl, "ax-")) ++axCnt;
      if (startsWith(lbl, "df-")) ++dfCnt;
    } else if (t == kStmtP) {
      ++pCnt;
    }
  }
  io_.print("Extracted %ld statements incl. %ld $a (%ld \"ax-\", %ld \"df-\"), %ld $p.\n",
            tot, aCnt, axCnt, dfCnt, pCnt);
}

void Commands::fixUndefinedLabels(const std::vector<uint8_t>& extractNeeded,
                                  std::string& buf) {
  constexpr char kAscii4 = 4;
  bool mathMode = false;
  for (char& c : buf) {
    if (c == '`') {
      mathMode = !mathMode;
      continue;
    }
    if (c == '~' && mathMode) c = kAscii4;
  }

  buf += " \n";
  std::size_t pos = 0;
  while (pos < buf.size()) {
    const std::size_t tilde = buf.find('~', pos);
    if (tilde == std::string::npos) break;
    pos = tilde + 1;
    if (tilde > 0 && buf[tilde - 1] == '~') continue;
    std::size_t ws = tilde + 1;
    while (ws < buf.size() && (buf[ws] == ' ' || buf[ws] == '\n')) ++ws;
    if (ws >= buf.size()) break;
    std::size_t endSp = buf.find(' ', ws);
    std::size_t endNl = buf.find('\n', ws);
    std::size_t endPos = std::min(endSp, endNl);
    if (endPos == std::string::npos) break;
    const std::string_view label(buf.data() + ws, endPos - ws);
    const StmtId stmtId = db_.lookupLabel(label);
    if (stmtId == -1 || extractNeeded[static_cast<std::size_t>(stmtId)]) {
      pos = ws;
      continue;
    }
    std::string replacement;
    replacement.reserve(label.size() * 2 + 40);
    replacement.append(label);
    replacement.append("\n ~ http://us.metamath.org/mpeuni/");
    replacement.append(label);
    replacement.append(".html");
    if (buf[endPos] != '\n') replacement.push_back('\n');
    buf.replace(tilde, endPos - tilde, replacement);
    pos = tilde + replacement.size();
  }

  if (buf.size() >= 2) buf.resize(buf.size() - 2);
  for (char& c : buf) {
    if (c == kAscii4) c = '~';
  }
}

void Commands::eraseSource() {
  db_.clear();
  db_.resetMarkupCache();
  verifier_.getStep.clear();
  if (hooks.eraseTexDefs) hooks.eraseTexDefs();
  if (hooks.resetMathboxInfo) hooks.resetMathboxInfo();
  if (hooks.onEraseSource) hooks.onEraseSource();
  io_.errorCount = 0;
  cli_.minSubstLen = 1;
}

void Commands::verifyProofs(std::string_view labelMatch, bool verifyFlag) {
  const auto wallStart = std::chrono::steady_clock::now();
  const bool isAll = (labelMatch == "*");
  if (isAll && verifyFlag) {
    io_.print("0 10%%  20%%  30%%  40%%  50%%  60%%  70%%  80%%  90%% 100%%\n");
  }
  long lineLen = 0;
  bool errorFound = false;
  std::string emptyProofList;
  const StmtId total = db_.numStatements;

  // Parallel read-only fast path for bulk verification.
  std::vector<uint8_t> needsReplay;
  bool usedParallel = false;
  const unsigned hw = std::thread::hardware_concurrency();
  const std::size_t numWorkers = std::min<std::size_t>(hw > 0 ? hw : 1, 8);
  if (verifyFlag && !db_.hasDuplicateLabels && numWorkers > 1 && total >= 64) {
    std::vector<StmtId> pStmts;
    pStmts.reserve(static_cast<std::size_t>(total) / 4);
    for (StmtId i = 1; i <= total; ++i) {
      if (db_.statements[static_cast<std::size_t>(i)].type != kStmtP) continue;
      if (!isAll && !db_.matchesLabelList(db_.stmtMeta[static_cast<std::size_t>(i)].labelName, labelMatch)) {
        continue;
      }
      pStmts.push_back(i);
    }
    if (pStmts.size() >= 64) {
      usedParallel = true;
      needsReplay.assign(static_cast<std::size_t>(total) + 1, 1);
      std::atomic<std::size_t> nextIdx{0};
      const std::size_t chunk = 64;
      const std::size_t nW = std::min<std::size_t>(numWorkers, (pStmts.size() + chunk - 1) / chunk);
      std::vector<std::thread> threads;
      threads.reserve(nW);
      for (std::size_t w = 0; w < nW; ++w) {
        threads.emplace_back([&]() {
          ConsoleIO dummyIo;
          dummyIo.outputToString = true;
          WorkingProof wp;
          Verifier ver(db_, parser_, dummyIo);
          for (;;) {
            const std::size_t start = nextIdx.fetch_add(chunk, std::memory_order_relaxed);
            if (start >= pStmts.size()) break;
            const std::size_t end = std::min(start + chunk, pStmts.size());
            for (std::size_t idx = start; idx < end; ++idx) {
              const StmtId s = pStmts[idx];
              if (parser_.parseCompressedProofFast(s, wp) && ver.verifyProofFast(s, wp)) {
                needsReplay[static_cast<std::size_t>(s)] = 0;
              }
            }
          }
        });
      }
      for (std::thread& th : threads) th.join();
    }
  }

  for (StmtId i = 1; i <= total; ++i) {
    if (isAll && verifyFlag && total > 0) {
      while (lineLen < (50 * i) / total) {
        io_.printRaw(".");
        ++lineLen;
      }
    }
    if (db_.statements[static_cast<std::size_t>(i)].type != kStmtP) continue;
    const std::string& lbl = db_.stmtMeta[static_cast<std::size_t>(i)].labelName;
    if (!isAll && !db_.matchesLabelList(lbl, labelMatch)) continue;
    if (!isAll && verifyFlag) {
      lineLen += static_cast<long>(lbl.size()) + 1;
      if (lineLen > 72) {
        lineLen = static_cast<long>(lbl.size()) + 1;
        io_.printRaw("\n");
      }
      io_.printRaw(lbl);
      io_.printRaw(" ");
    }
    if (usedParallel && needsReplay[static_cast<std::size_t>(i)] == 0) continue;
    const char k = parser_.parseProof(i);
    if (k >= 2) errorFound = true;
    if (k < 2 && verifyFlag) {
      if (verifier_.verifyProof(i) >= 2) errorFound = true;
      verifier_.cleanWrkProof();
    }
    if (k == 1) {
      if (!emptyProofList.empty()) emptyProofList += ", ";
      emptyProofList += lbl;
    }
  }
  if (verifyFlag) io_.printRaw("\n");

  if (!emptyProofList.empty()) {
    io_.printLongLine("Warning: The following $p statement(s) were not proved:  " +
                          emptyProofList,
                      " ", "  ");
  }
  if (emptyProofList.empty() && !errorFound && isAll) {
    if (verifyFlag) {
      const double elapsed =
          std::chrono::duration<double>(std::chrono::steady_clock::now() - wallStart).count();
      io_.print("All proofs in the database were verified in %1.2f s.\n", elapsed);
    } else {
      io_.print("All proofs in the database passed the syntax-only check.\n");
    }
  }
}

void Commands::verifyMarkup(std::string_view labelMatch, bool dateCheck,
                            bool topDateCheck, bool fileCheck,
                            bool underscoreCheck, bool mathboxCheck,
                            bool verboseMode) {
  const bool saveHtml = hooks.getHtmlFlag ? hooks.getHtmlFlag() : false;
  const bool saveAltHtml = hooks.getAltHtmlFlag ? hooks.getAltHtmlFlag() : false;
  bool errFound = false;

  io_.print("Checking statement label conventions...\n");
  constexpr std::string_view kReservedNames =
      ",CON,PRN,AUX,NUL,COM1,COM2,COM3,COM4,COM5,COM6,COM7,"
      "COM8,COM9,LPT1,LPT2,LPT3,LPT4,LPT5,LPT6,LPT7,LPT8,LPT9,";

  for (StmtId stmtNum = 1; stmtNum <= db_.numStatements; ++stmtNum) {
    const StatementMeta& meta = db_.stmtMeta[static_cast<std::size_t>(stmtNum)];
    if (!db_.matchesLabelList(meta.labelName, labelMatch)) continue;

    if (underscoreCheck && meta.labelName.find('_') != std::string::npos) {
      parser_.assignStmtFileAndLineNum(stmtNum);
      io_.printLongLine(
          "?Warning: In statement \"" + meta.labelName + "\" at line " +
              std::to_string(meta.lineNum) + " in file \"" + meta.fileName +
              "\".  Underscores in labels are not recommended per our conventions.  "
              "Use the / UNDERSCORE_SKIP qualifier to skip this check.",
          "    ", " ");
      errFound = true;
    }

    const char t = db_.statements[static_cast<std::size_t>(stmtNum)].type;
    if (t != kStmtA && t != kStmtP) continue;

    const std::size_t llen = meta.labelName.size();
    bool isReserved = false;
    if (llen >= 2 &&
        (meta.labelName[0] == 'm' || meta.labelName[0] == 'M') &&
        (meta.labelName[1] == 'm' || meta.labelName[1] == 'M')) {
      isReserved = true;
    } else if (llen == 3 || llen == 4) {
      std::string up = ",";
      up += edit(meta.labelName, EditFlags::kUpperCase);
      up.push_back(',');
      isReserved = (kReservedNames.find(up) != std::string_view::npos);
    }
    if (isReserved) {
      parser_.assignStmtFileAndLineNum(stmtNum);
      io_.printLongLine(
          "?Warning: In statement \"" + meta.labelName + "\" at line " +
              std::to_string(meta.lineNum) + " in file \"" + meta.fileName +
              "\".  To workaround a Microsoft operating system limitation, the"
              " the following reserved words cannot be used for label names:"
              " CON, PRN, AUX, CLOCK$, NUL, COM1, COM2, COM3, COM4, COM5,"
              " COM6, COM7, COM8, COM9, LPT1, LPT2, LPT3, LPT4, LPT5, LPT6,"
              " LPT7, LPT8, and LPT9.  Also, \"mm*.html\" is reserved for"
              " Metamath file names.  Use another name for this label.",
          "    ", " ");
      errFound = true;
    }

    if (t == kStmtA) {
      const auto sm = db_.mathSpan(stmtNum);
      if (!sm.empty() && db_.mathTokens[static_cast<std::size_t>(sm[0])].tokenName == "|-") {
        if (!startsWith(meta.labelName, "ax-") && !startsWith(meta.labelName, "df-")) {
          parser_.assignStmtFileAndLineNum(stmtNum);
          io_.printLongLine(
              "?Warning: In the $a statement \"" + meta.labelName + "\" at line " +
                  std::to_string(meta.lineNum) + " in file \"" + meta.fileName +
                  "\", the label does not start with \"ax-\" or \"df-\""
                  " per our convention for axiomatic assertions (\"$a |- ...\").",
              "    ", " ");
          errFound = true;
        }
      }
    }
  }

  for (TokenId p1 = 0; p1 < db_.numMathTokens; ++p1) {
    const MathToken& mt = db_.mathTokens[static_cast<std::size_t>(p1)];
    if (mt.tokenName.find('@') != std::string::npos) {
      const StmtId sn = mt.statement;
      parser_.assignStmtFileAndLineNum(sn);
      const StatementMeta& m = db_.stmtMeta[static_cast<std::size_t>(sn)];
      io_.printLongLine(
          "?Warning: The token \"" + mt.tokenName + "\" declared at line " +
              std::to_string(m.lineNum) + " in file \"" + m.fileName +
              "\" has an \"@\" character, which is discouraged because "
              "\"@\" is traditionally used to replace \"$\" in commented-out "
              "database source code.",
          "    ", " ");
      errFound = true;
    }
    if (mt.tokenName.find('?') != std::string::npos) {
      const StmtId sn = mt.statement;
      parser_.assignStmtFileAndLineNum(sn);
      const StatementMeta& m = db_.stmtMeta[static_cast<std::size_t>(sn)];
      io_.printLongLine(
          "?Warning: The token \"" + mt.tokenName + "\" declared at line " +
              std::to_string(m.lineNum) + " in file \"" + m.fileName +
              "\" has a \"?\" character, which is discouraged because "
              "\"?\" is sometimes used as a math token search wildcard.",
          "    ", " ");
      errFound = true;
    }
  }

  // Check $a ax-* vs $p ax*
  for (StmtId stmtNum = 1; stmtNum <= db_.numStatements; ++stmtNum) {
    if (db_.statements[static_cast<std::size_t>(stmtNum)].type != kStmtA) continue;
    const std::string& lbl = db_.stmtMeta[static_cast<std::size_t>(stmtNum)].labelName;
    if (!db_.matchesLabelList(lbl, labelMatch)) continue;
    if (!startsWith(lbl, "ax-")) continue;
    std::string alt = "ax" + lbl.substr(3);
    const StmtId p1 = db_.lookupLabel(alt);
    if (p1 == -1) continue;
    if (verboseMode) io_.print("Comparing \"%s\" to \"%s\"...\n", alt.c_str(), lbl.c_str());

    const auto mA = db_.mathSpan(stmtNum);
    const auto mP = db_.mathSpan(p1);
    const auto spanEq = [](auto a, auto b) {
      return a.size() == b.size() && std::equal(a.begin(), a.end(), b.begin());
    };
    const std::string& pLbl = db_.stmtMeta[static_cast<std::size_t>(p1)].labelName;
    if (!spanEq(mA, mP)) {
      io_.printLongLine("?Warning: The assertions for statements \"" + lbl + "\" and \"" +
                            pLbl + "\" are different.",
                        "  ", " ");
      errFound = true;
      continue;
    }
    const auto hA = db_.reqHypSpan(stmtNum);
    const auto hP = db_.reqHypSpan(p1);
    if (hA.size() != hP.size()) {
      io_.printLongLine("?Warning: Statement \"" + lbl + "\" has " +
                            std::to_string(hA.size()) + " mandatory hypotheses but \"" +
                            pLbl + "\" has " + std::to_string(hP.size()) + ".",
                        "  ", " ");
      errFound = true;
      continue;
    }
    if (!spanEq(db_.reqDisjASpan(stmtNum), db_.reqDisjASpan(p1)) ||
        !spanEq(db_.reqDisjBSpan(stmtNum), db_.reqDisjBSpan(p1))) {
      io_.printLongLine("?Warning: The mandatory distinct variable pairs for statements \"" +
                            lbl + "\" and \"" + pLbl +
                            "\" are different or have a different order.",
                        "  ", " ");
      errFound = true;
      continue;
    }
    for (std::size_t p2 = 0; p2 < hA.size(); ++p2) {
      if (!spanEq(db_.mathSpan(hA[p2]), db_.mathSpan(hP[p2]))) {
        io_.printLongLine("?Warning: The mandatory hypotheses of statements \"" + lbl +
                              "\" and \"" + pLbl + "\" are different.",
                          "  ", " ");
        errFound = true;
        break;
      }
    }
  }

  // Check line lengths, trailing spaces, and tabs directly in sourceBuf
  if (!db_.sourceBuf.empty()) {
    const std::string_view src = db_.sourceBuf;
    long lnum = 0;
    std::size_t lstart = 0;
    for (std::size_t p1 = 0; p1 < src.size(); ++p1) {
      if (src[p1] == '\0') io_.bug(260);
      if (src[p1] == '\n') {
        ++lnum;
        if (p1 > 0 && src[p1 - 1] == ' ') {
          io_.printLongLine("?Warning: Line number " + std::to_string(lnum) +
                                " ends with a space character, which is discouraged.",
                            "    ", " ");
          errFound = true;
        }
        const long lineLen = static_cast<long>(p1 - lstart);
        if (lineLen > io_.screenWidth) {
          io_.printLongLine("?Warning: Line number " + std::to_string(lnum) + " has " +
                                std::to_string(lineLen) + " characters (should have " +
                                std::to_string(io_.screenWidth) + " or less):",
                            "    ", " ");
          const std::size_t showLen =
              io_.screenWidth > 7 ? static_cast<std::size_t>(io_.screenWidth - 7) : 0;
          io_.print("    %.*s...\n", static_cast<int>(showLen), src.data() + lstart);
          errFound = true;
        }
        lstart = p1 + 1;
      } else if (src[p1] == '\t') {
        io_.printLongLine("?Warning: Line number " + std::to_string(lnum + 1) +
                              " contains a tab, which is discouraged.",
                          "    ", " ");
        errFound = true;
      }
    }
  }

  // Check $t comment content
  if (hooks.eraseTexDefs) hooks.eraseTexDefs();
  io_.print("Checking latexdef, htmldef, althtmldef...\n");
  if (hooks.readTexDefs) {
    if (hooks.setHtmlFlag) hooks.setHtmlFlag(false);
    if (hooks.setAltHtmlFlag) hooks.setAltHtmlFlag(false);
    char f = hooks.readTexDefs(true, fileCheck);
    if (f != 0) errFound = true;
    if (f != 2) {
      if (hooks.setHtmlFlag) hooks.setHtmlFlag(true);
      if (hooks.setAltHtmlFlag) hooks.setAltHtmlFlag(false);
      f = hooks.readTexDefs(true, fileCheck);
      if (f != 0) errFound = true;
    }
    if (f != 2) {
      if (hooks.setHtmlFlag) hooks.setHtmlFlag(true);
      if (hooks.setAltHtmlFlag) hooks.setAltHtmlFlag(true);
      f = hooks.readTexDefs(true, fileCheck);
      if (f != 0) errFound = true;
    }
  }

  io_.print("Checking statement comments...\n");
  std::string mostRecentDate;
  StmtId mostRecentStmt = 0;
  auto runSerialStmtComment = [&](StmtId stmtNum) {
    const char t = db_.statements[static_cast<std::size_t>(stmtNum)].type;
    const std::string& lbl = db_.stmtMeta[static_cast<std::size_t>(stmtNum)].labelName;
    if (db_.getContrib(stmtNum, kGcContributor, io_) == kDefaultContributor) {
      io_.printLongLine("?Warning: Contributor \"" + std::string(kDefaultContributor) +
                            "\" should be updated in statement \"" + lbl + "\".",
                        "    ", " ");
      errFound = true;
    }
    if (db_.getContrib(stmtNum, kGcReviser, io_) == kDefaultContributor) {
      io_.printLongLine("?Warning: Reviser \"" + std::string(kDefaultContributor) +
                            "\" should be updated in statement \"" + lbl + "\".",
                        "    ", " ");
      errFound = true;
    }
    if (dateCheck) {
      const std::string ok = db_.getContrib(stmtNum, kGcErrorCheckPrint, io_);
      if (!ok.empty() && ok[0] == 'F') errFound = true;
      const std::string mr = db_.getContrib(stmtNum, kGcMostRecentDate, io_);
      if (compareDates(mostRecentDate, mr) == -1) {
        mostRecentDate = mr;
        mostRecentStmt = stmtNum;
      }
    }

    const std::string descr = db_.getDescription(stmtNum);
    cli_.showStatement = stmtNum;
    if (hooks.setTexFilePtr) hooks.setTexFilePtr(nullptr);
    if (hooks.printTexComment) {
      if (hooks.printTexComment(descr, false,
                                html_const::kProcessEverything + html_const::kErrorsOnly,
                                fileCheck) != 0) {
        errFound = true;
      }
    }

    if (t == kStmtA && db_.getMarkupFlag(stmtNum, kMarkupProofDiscouraged)) {
      io_.printLongLine("?Warning: Statement \"" + lbl +
                            "\" is a $a but has a \"(Proof modification is discouraged.)\" tag.",
                        "    ", " ");
      errFound = true;
    }
    if (lbl.size() >= 3) {
      const std::string_view suf(lbl.data() + lbl.size() - 3, 3);
      if (suf == "OLD" || suf == "ALT") {
        if (t == kStmtP && !db_.getMarkupFlag(stmtNum, kMarkupProofDiscouraged)) {
          io_.printLongLine("?Warning: Statement \"" + lbl + "\" has suffix \"" +
                                std::string(suf) +
                                "\" but has no \"(Proof modification is discouraged.)\" tag.",
                            "    ", " ");
          errFound = true;
        }
        if (!db_.getMarkupFlag(stmtNum, kMarkupUsageDiscouraged)) {
          io_.printLongLine("?Warning: Statement \"" + lbl + "\" has suffix \"" +
                                std::string(suf) +
                                "\" but has no \"(New usage is discouraged.)\" tag.",
                            "    ", " ");
          errFound = true;
        }
      }
    }
  };

  if (!fileCheck && hooks.fastCheckTexComment) {
    db_.ensureContribCache();
    db_.ensureMarkupCache();
    std::vector<StmtId> commentStmts;
    commentStmts.reserve(static_cast<std::size_t>(db_.numStatements) / 4);
    for (StmtId stmtNum = 1; stmtNum <= db_.numStatements; ++stmtNum) {
      const char t = db_.statements[static_cast<std::size_t>(stmtNum)].type;
      if (t != kStmtA && t != kStmtP) continue;
      if (!db_.matchesLabelList(db_.stmtMeta[static_cast<std::size_t>(stmtNum)].labelName,
                                labelMatch)) {
        continue;
      }
      commentStmts.push_back(stmtNum);
    }

    const unsigned hc = std::thread::hardware_concurrency();
    const std::size_t numWorkers =
        std::max<std::size_t>(1, std::min<std::size_t>(hc ? hc : 1, 8));
    if (numWorkers > 1 && commentStmts.size() >= 128) {
      std::vector<uint8_t> needsReplay(commentStmts.size(), 0);
      std::vector<std::string> stmtMR(commentStmts.size());
      std::atomic<std::size_t> nextIdx{0};
      const std::size_t chunk = 128;
      const std::size_t nW =
          std::min<std::size_t>(numWorkers, (commentStmts.size() + chunk - 1) / chunk);
      std::vector<std::thread> threads;
      threads.reserve(nW);
      for (std::size_t w = 0; w < nW; ++w) {
        threads.emplace_back([&]() {
          std::string mr;
          for (;;) {
            const std::size_t start = nextIdx.fetch_add(chunk, std::memory_order_relaxed);
            if (start >= commentStmts.size()) break;
            const std::size_t end = std::min(start + chunk, commentStmts.size());
            for (std::size_t idx = start; idx < end; ++idx) {
              const StmtId stmtNum = commentStmts[idx];
              const char t = db_.statements[static_cast<std::size_t>(stmtNum)].type;
              const std::string& lbl = db_.stmtMeta[static_cast<std::size_t>(stmtNum)].labelName;
              const std::string descr = db_.getDescription(stmtNum);
              bool defC = false, defR = false;
              const bool contribOk =
                  db_.checkContribFast(stmtNum, descr, dateCheck, mr, defC, defR);
              bool ok = contribOk && !defC && !defR;
              if (ok) ok = hooks.fastCheckTexComment(descr);
              if (ok && t == kStmtA && db_.getMarkupFlag(stmtNum, kMarkupProofDiscouraged)) {
                ok = false;
              }
              if (ok && lbl.size() >= 3) {
                const std::string_view suf(lbl.data() + lbl.size() - 3, 3);
                if (suf == "OLD" || suf == "ALT") {
                  if (t == kStmtP && !db_.getMarkupFlag(stmtNum, kMarkupProofDiscouraged)) {
                    ok = false;
                  }
                  if (!db_.getMarkupFlag(stmtNum, kMarkupUsageDiscouraged)) {
                    ok = false;
                  }
                }
              }
              if (dateCheck) stmtMR[idx] = mr;
              if (!ok) needsReplay[idx] = 1;
            }
          }
        });
      }
      for (std::thread& th : threads) th.join();

      for (std::size_t idx = 0; idx < commentStmts.size(); ++idx) {
        const StmtId stmtNum = commentStmts[idx];
        if (needsReplay[idx]) {
          runSerialStmtComment(stmtNum);
        } else if (dateCheck && compareDates(mostRecentDate, stmtMR[idx]) == -1) {
          mostRecentDate = stmtMR[idx];
          mostRecentStmt = stmtNum;
        }
      }
    } else {
      for (StmtId stmtNum : commentStmts) runSerialStmtComment(stmtNum);
    }
  } else {
    for (StmtId stmtNum = 1; stmtNum <= db_.numStatements; ++stmtNum) {
      const char t = db_.statements[static_cast<std::size_t>(stmtNum)].type;
      if (t != kStmtA && t != kStmtP) continue;
      if (!db_.matchesLabelList(db_.stmtMeta[static_cast<std::size_t>(stmtNum)].labelName,
                                labelMatch)) {
        continue;
      }
      runSerialStmtComment(stmtNum);
    }
  }

  if (topDateCheck && db_.numStatements >= 1) {
    const std::string_view top = db_.stmtMeta[1].labelSection.view(db_.sourceBuf);
    const std::size_t p1 = top.find("Version of ");
    if (p1 == std::string_view::npos) {
      io_.printLongLine("?Warning: There is no \"Version of \" comment at the top of the file \"" +
                            io_.inputFn + "\".",
                        "    ", " ");
      errFound = true;
    } else {
      const std::size_t dStart = p1 + 11;
      const std::size_t dEnd = top.find(' ', dStart);
      const std::string dateStr(top.substr(dStart, dEnd == std::string_view::npos ? std::string_view::npos : dEnd - dStart));
      long dd = 0, mm = 0, yy = 0;
      if (parseDate(dateStr, dd, mm, yy)) {
        io_.printLongLine("?Warning: The Version date \"" + dateStr +
                              "\" at the top of file \"" + io_.inputFn +
                              "\" is not a valid date.",
                          "    ", " ");
        errFound = true;
      } else if (dateCheck && compareDates(mostRecentDate, dateStr) == 1) {
        io_.printLongLine("?Warning: The \"Version of\" date " + dateStr +
                              " at the top of file \"" + io_.inputFn +
                              "\" is less recent than the date " + mostRecentDate +
                              " in the description of statement \"" +
                              db_.stmtMeta[static_cast<std::size_t>(mostRecentStmt)].labelName +
                              "\".",
                          "    ", " ");
        errFound = true;
      }
    }
  }

  io_.print("Checking section header comments...\n");
  if (hooks.getSectionHeadings) {
    std::string hugeHdr, bigHdr, smallHdr, tinyHdr;
    std::string hugeCmt, bigCmt, smallCmt, tinyCmt;
    for (StmtId stmtNum = 1; stmtNum <= db_.numStatements; ++stmtNum) {
      const char t = db_.statements[static_cast<std::size_t>(stmtNum)].type;
      if (t != kStmtA && t != kStmtP) continue;
      if (!db_.matchesLabelList(db_.stmtMeta[static_cast<std::size_t>(stmtNum)].labelName,
                                labelMatch)) {
        continue;
      }
      if (hooks.getSectionHeadings(stmtNum, hugeHdr, bigHdr, smallHdr, tinyHdr,
                                   hugeCmt, bigCmt, smallCmt, tinyCmt, false, false) != 0) {
        errFound = true;
      }
      cli_.showStatement = stmtNum;
      if (hooks.setTexFilePtr) hooks.setTexFilePtr(nullptr);
      char f = 0;
      if (hooks.printTexComment) {
        constexpr long bits = html_const::kProcessEverything + html_const::kErrorsOnly;
        if (!hugeCmt.empty()) f += hooks.printTexComment(hugeCmt, false, bits, fileCheck);
        if (!bigCmt.empty()) f += hooks.printTexComment(bigCmt, false, bits, fileCheck);
        if (!smallCmt.empty()) f += hooks.printTexComment(smallCmt, false, bits, fileCheck);
        if (!tinyCmt.empty()) f += hooks.printTexComment(tinyCmt, false, bits, fileCheck);
      }
      if (f != 0) {
        io_.print("    (The warning above refers to a header above the referenced statement.)\n");
        errFound = true;
      }
    }
  }

  io_.print("Checking bibliographic references...\n");
  if (hooks.writeBibliography &&
      hooks.writeBibliography("mmbiblio.html", labelMatch, true, fileCheck) != 0) {
    errFound = true;
  }

  if (mathboxCheck && hooks.assignMathboxInfo && hooks.getMathboxCount) {
    io_.print("Checking mathbox independence...\n");
    hooks.assignMathboxInfo();
    const long mboxes = hooks.getMathboxCount();
    const StmtId mbStmt = hooks.getMathboxStmt ? hooks.getMathboxStmt() : 0;

    struct MbItem {
      long pmbox;
      StmtId start;
      StmtId pstmt;
    };
    struct MbResult {
      bool needSerial = false;
      std::vector<StmtId> badRefs;
    };
    std::vector<MbItem> items;
    for (long pmbox = 2; pmbox <= mboxes; ++pmbox) {
      const StmtId start = hooks.getMathboxStart(pmbox - 1);
      const StmtId end = hooks.getMathboxEnd(pmbox - 1);
      for (StmtId pstmt = start; pstmt <= end; ++pstmt) {
        if (db_.statements[static_cast<std::size_t>(pstmt)].type == kStmtP) {
          items.push_back(MbItem{pmbox, start, pstmt});
        }
      }
    }

    const unsigned hc = std::thread::hardware_concurrency();
    const std::size_t numWorkers =
        std::max<std::size_t>(1, std::min<std::size_t>(hc ? hc : 1, 8));
    std::vector<MbResult> results(items.size());
    if (numWorkers > 1 && items.size() >= 64) {
      std::atomic<std::size_t> nextIdx{0};
      const std::size_t chunk = 64;
      const std::size_t nW =
          std::min<std::size_t>(numWorkers, (items.size() + chunk - 1) / chunk);
      std::vector<std::thread> threads;
      threads.reserve(nW);
      for (std::size_t w = 0; w < nW; ++w) {
        threads.emplace_back([&]() {
          WorkingProof wp;
          for (;;) {
            const std::size_t beg = nextIdx.fetch_add(chunk, std::memory_order_relaxed);
            if (beg >= items.size()) break;
            const std::size_t fin = std::min(beg + chunk, items.size());
            for (std::size_t idx = beg; idx < fin; ++idx) {
              const MbItem& it = items[idx];
              if (!parser_.parseCompressedProofFast(it.pstmt, wp)) {
                results[idx].needSerial = true;
                continue;
              }
              for (StmtId s : wp.proofString) {
                if (s < 0) continue;
                if (s == 0) {
                  results[idx].needSerial = true;
                  results[idx].badRefs.clear();
                  break;
                }
                if (s > mbStmt && s < it.start) {
                  results[idx].badRefs.push_back(s);
                }
              }
            }
          }
        });
      }
      for (std::thread& th : threads) th.join();
    } else {
      for (std::size_t idx = 0; idx < items.size(); ++idx) {
        results[idx].needSerial = true;
      }
    }

    long curBox = -1;
    std::unordered_set<uint64_t> seenPairs;
    auto emitMbWarning = [&](StmtId pstmt, StmtId s) {
      const uint64_t key = (static_cast<uint64_t>(pstmt) << 32) | static_cast<uint32_t>(s);
      if (!seenPairs.insert(key).second) return;
      const long mbox = hooks.getMathboxNum ? hooks.getMathboxNum(s) : 0;
      if (mbox == 0) io_.bug(267);
      const std::string pUser = hooks.getMathboxUser ? hooks.getMathboxUser(pstmt) : "";
      const std::string sUser = hooks.getMathboxUser ? hooks.getMathboxUser(s) : "";
      if (!verboseMode) {
        io_.printLongLine(
            "?Warning: The proof of \"" +
                db_.stmtMeta[static_cast<std::size_t>(pstmt)].labelName +
                "\" in the mathbox for " + pUser + " references \"" +
                db_.stmtMeta[static_cast<std::size_t>(s)].labelName +
                "\" in the mathbox for " + sUser + ".",
            "    ", " ");
      } else {
        parser_.assignStmtFileAndLineNum(s);
        parser_.assignStmtFileAndLineNum(pstmt);
        const StatementMeta& pm = db_.stmtMeta[static_cast<std::size_t>(pstmt)];
        const StatementMeta& sm = db_.stmtMeta[static_cast<std::size_t>(s)];
        io_.printLongLine(
            "?Warning: The proof of statement \"" + pm.labelName +
                "\" in the mathbox for \"" + pUser + "\" at line " +
                std::to_string(pm.lineNum) + " in file \"" + pm.fileName +
                "\" references statement \"" + sm.labelName +
                "\" in the mathbox for \"" + sUser + "\" at line " +
                std::to_string(sm.lineNum) + " in file \"" + sm.fileName +
                "\".  (Use the / MATHBOX_SKIP qualifier to skip this check.)",
            "    ", " ");
      }
      errFound = true;
    };

    for (std::size_t idx = 0; idx < items.size(); ++idx) {
      const MbItem& it = items[idx];
      if (it.pmbox != curBox) {
        curBox = it.pmbox;
        seenPairs.clear();
      }
      if (results[idx].needSerial) {
        ProofString proofErr;
        const bool parseFailed = (parser_.parseProof(it.pstmt) > 1);
        if (parseFailed) proofErr.push_back(kProofUnknown);
        const ProofString& proof = parseFailed ? proofErr : db_.wrkProof.proofString;
        for (StmtId s : proof) {
          if (s < 0) continue;
          if (s == 0) io_.bug(266);
          if (s > mbStmt && s < it.start) emitMbWarning(it.pstmt, s);
        }
      } else {
        for (StmtId s : results[idx].badRefs) {
          emitMbWarning(it.pstmt, s);
        }
      }
    }
  }

  if (!errFound) io_.print("No errors were found.\n");
  if (hooks.setHtmlFlag) hooks.setHtmlFlag(saveHtml);
  if (hooks.setAltHtmlFlag) hooks.setAltHtmlFlag(saveAltHtml);
  if (hooks.eraseTexDefs) hooks.eraseTexDefs();
}

void Commands::processMarkup(const std::string& inputFileName,
                             const std::string& outputFileName,
                             bool processCss, long actionBits) {
  if (io_.outputToString || !io_.printString.empty()) io_.bug(265);
  if (hooks.readTexDefs && hooks.readTexDefs(false, false) == 2) return;

  io_.print("Reading \"%s\"...\n", inputFileName.c_str());
  auto contentOpt = io_.readFileToString(inputFileName, true);
  if (!contentOpt) return;
  std::string content = std::move(*contentOpt);

  io_.print("Creating \"%s\"...\n", outputFileName.c_str());
  const std::string_view css = hooks.getHtmlCss ? hooks.getHtmlCss() : std::string_view{};
  if (processCss && !css.empty() && content.find(css) == std::string::npos) {
    const std::string upper = edit(content, EditFlags::kUpperCase);
    const std::size_t p = upper.find("</HEAD>");
    if (p != std::string::npos) {
      content.insert(p, std::string(css) + "\n");
    }
  }

  std::FILE* outFp = io_.fSafeOpen(outputFileName, "w", false);
  if (!outFp) return;

  io_.outputToString = false;
  io_.printString.clear();
  cli_.showStatement = 0;
  if (hooks.setTexFilePtr) hooks.setTexFilePtr(outFp);
  if (hooks.printTexComment) hooks.printTexComment(content, false, actionBits, true);
  std::fclose(outFp);
  if (hooks.setTexFilePtr) hooks.setTexFilePtr(nullptr);
}

void Commands::showDiscouraged() {
  bool notQuit = true;
  for (StmtId stmt = 1; stmt <= db_.numStatements && notQuit; ++stmt) {
    const char t = db_.statements[static_cast<std::size_t>(stmt)].type;
    if (t != kStmtP && t != kStmtA) continue;
    const std::string& lbl = db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName;
    if (t == kStmtP && db_.getMarkupFlag(stmt, kMarkupProofDiscouraged)) {
      parser_.parseProof(stmt);
      notQuit = io_.print(
          "SHOW DISCOURAGED:  Proof modification of \"%s\" is discouraged (%ld steps).\n",
          lbl.c_str(), static_cast<long>(db_.wrkProof.proofString.size()));
    }
    if (db_.getMarkupFlag(stmt, kMarkupUsageDiscouraged)) {
      const std::vector<uint8_t> used = traceUsage(stmt, false, 0);
      long usageCount = 0;
      StmtId lowStmt = db_.numStatements;
      StmtId highStmt = 0;
      if (used[0]) {
        for (StmtId s = stmt + 1; s <= db_.numStatements; ++s) {
          if (!used[static_cast<std::size_t>(s)]) continue;
          ++usageCount;
          if (lowStmt > s) lowStmt = s;
          if (highStmt < s) highStmt = s;
        }
      }
      notQuit = io_.print(
          "SHOW DISCOURAGED:  New usage of \"%s\" is discouraged (%ld uses).\n",
          lbl.c_str(), usageCount);
      if (used[0]) {
        for (StmtId s = lowStmt; s <= highStmt; ++s) {
          if (!used[static_cast<std::size_t>(s)]) continue;
          notQuit = io_.print("SHOW DISCOURAGED:  \"%s\" is used by \"%s\".\n",
                              lbl.c_str(),
                              db_.stmtMeta[static_cast<std::size_t>(s)].labelName.c_str());
        }
      }
    }
  }
}

long Commands::getStepNum(std::string_view relStep, std::span<const StmtId> pfInProgress,
                          bool allFlag) {
  const std::string caps = edit(relStep, EditFlags::kUpperCase);
  const long pfLen = static_cast<long>(pfInProgress.size());
  long relVal = static_cast<long>(val(caps));
  bool negFlag = false;

  if (relVal >= 0 && caps == std::to_string(relVal)) {
    if (relVal > pfLen || relVal < 1) {
      io_.print("?The step must be in the range from 1 to %ld.\n", pfLen);
      return -1;
    }
    return relVal;
  } else if (!caps.empty() && startsWith("FIRST", caps)) {
    negFlag = false;
    relVal = 0;
  } else if (!caps.empty() && startsWith("LAST", caps)) {
    negFlag = true;
    relVal = 0;
  } else if (!caps.empty() && caps[0] == '+') {
    negFlag = false;
    if (caps.substr(1) != std::to_string(relVal)) {
      io_.print("?The characters after '+' are not a number.\n");
      return -1;
    }
  } else if (!caps.empty() && caps[0] == '-') {
    negFlag = true;
    if (caps.substr(1) != std::to_string(-relVal)) {
      io_.print("?The characters after '-' are not a number.\n");
      return -1;
    }
    relVal = -relVal;
  } else if (!caps.empty() && startsWith("ALL", caps)) {
    if (!allFlag) {
      io_.print("?You must specify FIRST, LAST, nn, +nn, or -nn.\n");
      return -1;
    }
    return 0;
  } else {
    io_.print(allFlag ? "?You must specify FIRST, LAST, nn, +nn, -nn, or ALL.\n"
                      : "?You must specify FIRST, LAST, nn, +nn, or -nn.\n");
    return -1;
  }

  const std::vector<char> essentialFlags = db_.getEssential(pfInProgress, io_);
  long actual = 0;
  long remaining = relVal + 1;
  if (negFlag) {
    for (long i = pfLen; i >= 1; --i) {
      const auto idx = static_cast<std::size_t>(i - 1);
      if (essentialFlags[idx] && pfInProgress[idx] == kProofUnknown) {
        if (--remaining == 0) {
          actual = i;
          break;
        }
      }
    }
  } else {
    for (long i = 1; i <= pfLen; ++i) {
      const auto idx = static_cast<std::size_t>(i - 1);
      if (essentialFlags[idx] && pfInProgress[idx] == kProofUnknown) {
        if (--remaining == 0) {
          actual = i;
          break;
        }
      }
    }
  }

  if (actual == 0) {
    if (relVal == 0) {
      io_.print("?There are no unknown essential steps.\n");
    } else {
      io_.print("?There are not at least %ld unknown essential steps.\n", relVal + 1);
    }
    return -1;
  }
  return actual;
}

std::vector<long> Commands::getRelStepNums(std::span<const StmtId> pfInProgress) {
  const long pfLen = static_cast<long>(pfInProgress.size());
  std::vector<long> relSteps(static_cast<std::size_t>(pfLen), 0);
  const std::vector<char> essentialFlags = db_.getEssential(pfInProgress, io_);
  long negOff = 0;
  for (long i = pfLen; i >= 1; --i) {
    const auto idx = static_cast<std::size_t>(i - 1);
    if (essentialFlags[idx] && pfInProgress[idx] == kProofUnknown) {
      relSteps[idx] = negOff--;
    } else {
      relSteps[idx] = i;
    }
  }
  return relSteps;
}

StmtId Commands::getStatementNum(std::string_view stmtName, StmtId startStmt,
                                 StmtId maxStmt, bool aAllowed, bool pAllowed,
                                 bool eAllowed, bool fAllowed, bool efOnlyForMaxStmt,
                                 bool uniqueFlag) {
  const bool hasWild = hasLabelWildcard(stmtName);
  long matchesFound = 0;
  StmtId matchStmt = 1;
  StmtId matchStmt2 = 1;
  bool laterMatchFound = false;

  auto checkCandidate = [&](StmtId stmt) -> bool {
    const std::string& lbl = db_.stmtMeta[static_cast<std::size_t>(stmt)].labelName;
    if (lbl.empty()) return true;
    const char typ = db_.statements[static_cast<std::size_t>(stmt)].type;
    if ((!aAllowed && typ == kStmtA) || (!pAllowed && typ == kStmtP) ||
        (!eAllowed && typ == kStmtE) || (!fAllowed && typ == kStmtF)) {
      return true;
    }
    if (hasWild) {
      if (!db_.matchesLabelList(lbl, stmtName)) return true;
    } else if (lbl != stmtName) {
      return true;
    }
    if (efOnlyForMaxStmt) {
      if (maxStmt > db_.numStatements) io_.bug(247);
      if (typ == kStmtE || typ == kStmtF) {
        if (!db_.isReqHyp(maxStmt, stmt) && !db_.isOptHyp(maxStmt, stmt)) {
          return true;
        }
      }
    }
    if (stmt >= maxStmt) {
      laterMatchFound = true;
      return false;
    }
    if (matchesFound == 0) matchStmt = stmt;
    if (matchesFound == 1) matchStmt2 = stmt;
    ++matchesFound;
    if (!uniqueFlag || !hasWild) return false;
    return true;
  };

  if (!hasWild) {
    const StmtId s = db_.lookupAnyLabel(stmtName);
    if (s >= startStmt && s <= db_.numStatements) {
      (void)checkCandidate(s);
    }
  } else {
    for (StmtId stmt = startStmt; stmt <= db_.numStatements; ++stmt) {
      if (stmt >= maxStmt) {
        if (matchesFound > 0) break;
        if (!uniqueFlag) break;
      }
      if (!checkCandidate(stmt)) break;
    }
  }

  if (matchesFound == 0) {
    if (!uniqueFlag) {
      if (startStmt == 1) {
        io_.print("?No statement label matches \"%.*s\".\n",
                  static_cast<int>(stmtName.size()), stmtName.data());
      }
    } else if (aAllowed && pAllowed && eAllowed && fAllowed && !efOnlyForMaxStmt) {
      io_.print("?No statement label matches \"%.*s\".\n",
                static_cast<int>(stmtName.size()), stmtName.data());
    } else if (!aAllowed && pAllowed && !eAllowed && !fAllowed) {
      io_.print("?No $p statement label matches \"%.*s\".\n",
                static_cast<int>(stmtName.size()), stmtName.data());
    } else if (!eAllowed && !fAllowed) {
      if (!laterMatchFound) {
        io_.print("?No $a or $p statement label matches \"%.*s\".\n",
                  static_cast<int>(stmtName.size()), stmtName.data());
      } else {
        io_.print("?You must specify a statement that occurs earlier than the one being proved.\n");
      }
    } else {
      if (!laterMatchFound) {
        io_.printLongLine("?A statement label matching \"" + std::string(stmtName) +
                              "\" was not found or is not a hypothesis of the statement being proved.",
                          "", " ");
      } else {
        io_.print("?You must specify a statement that occurs earlier than the one being proved.\n");
      }
    }
  } else if (matchesFound == 2) {
    io_.printLongLine("?This command requires a unique label, but there are  2 matches for \"" +
                          std::string(stmtName) + "\":  \"" +
                          db_.stmtMeta[static_cast<std::size_t>(matchStmt)].labelName +
                          "\" and \"" +
                          db_.stmtMeta[static_cast<std::size_t>(matchStmt2)].labelName + "\".",
                      "", " ");
  } else if (matchesFound > 2) {
    io_.printLongLine("?This command requires a unique label, but there are " +
                          std::to_string(matchesFound) + " (allowed) matches for \"" +
                          std::string(stmtName) + "\".  The first 2 are \"" +
                          db_.stmtMeta[static_cast<std::size_t>(matchStmt)].labelName +
                          "\" and \"" +
                          db_.stmtMeta[static_cast<std::size_t>(matchStmt2)].labelName +
                          "\".  Use SHOW LABELS \"" + std::string(stmtName) +
                          "\" to see all non-$e matches.",
                      "", " ");
  }

  if (!uniqueFlag && matchesFound > 1) io_.bug(248);
  return matchesFound == 1 ? matchStmt : -1;
}

void Commands::outputMidi(long plen, std::span<const long> indentationLevels,
                          std::span<const char> logicalFlags,
                          std::string_view midiParameter,
                          std::string_view statementLabel) {
  constexpr long kTempo = 48;
  constexpr long kMinNote = 28;
  constexpr long kMaxNote = 103;
  constexpr int kAllKeysFlag = 1;
  constexpr int kWhiteKeysFlag = 2;
  constexpr int kBlackKeysFlag = 3;
  static constexpr long kWhiteKeys[75] = {
      0, 2, 4, 5, 7, 9, 11, 12, 14, 16, 17, 19, 21, 23, 24, 26, 28, 29, 31, 33, 35,
      36, 38, 40, 41, 43, 45, 47, 48, 50, 52, 53, 55, 57, 59, 60, 62, 64, 65, 67, 69, 71,
      72, 74, 76, 77, 79, 81, 83, 84, 86, 88, 89, 91, 93, 95, 96, 98, 100, 101, 103, 105, 107,
      108, 110, 112, 113, 115, 117, 119, 120, 122, 124, 125, 127};
  static constexpr long kBlackKeys[53] = {
      1, 3, 6, 8, 10, 13, 15, 18, 20, 22, 25, 27, 30, 32, 34, 37, 39, 42, 44, 46,
      49, 51, 54, 56, 58, 61, 63, 66, 68, 70, 73, 75, 78, 80, 82, 85, 87, 90, 92, 94,
      97, 99, 102, 104, 106, 109, 111, 114, 116, 118, 121, 123, 126};

  const std::string param = edit(midiParameter, EditFlags::kUpperCase);
  const bool midiSyncopate = param.find('S') != std::string::npos;
  const bool midiHesitate = param.find('H') != std::string::npos;
  const long midiTempo = (param.find('F') != std::string::npos)
                             ? (2 * kTempo)
                             : ((param.find('M') != std::string::npos) ? (3 * kTempo / 2) : kTempo);
  const int kbType = (param.find('W') != std::string::npos)
                         ? kWhiteKeysFlag
                         : ((param.find('B') != std::string::npos) ? kBlackKeysFlag : kAllKeysFlag);
  long midiKeyInc = (param.find('I') != std::string::npos) ? 2 : 5;

  long absMinKey = kMinNote;
  long absMaxKey = kMaxNote;
  long kbOctave = 12;
  long key2Midi[128]{};
  if (kbType == kAllKeysFlag) {
    for (int i = 0; i < 128; ++i) key2Midi[i] = i;
  } else if (kbType == kWhiteKeysFlag) {
    for (int i = 0; i < 75; ++i) key2Midi[i] = kWhiteKeys[i];
    kbOctave = 7;
    for (int i = 0; i < 75; ++i) {
      if (key2Midi[i] >= absMinKey) {
        absMinKey = i;
        break;
      }
    }
    for (int i = 74; i >= 0; --i) {
      if (key2Midi[i] <= absMinKey) {
        absMinKey = i;
        break;
      }
    }
    if (absMaxKey >= 75) absMaxKey = 74;
    if (absMinKey >= 75) absMinKey = 74;
  } else {
    for (int i = 0; i < 53; ++i) key2Midi[i] = kBlackKeys[i];
    kbOctave = 5;
    for (int i = 0; i < 53; ++i) {
      if (key2Midi[i] >= absMinKey) {
        absMinKey = i;
        break;
      }
    }
    for (int i = 52; i >= 0; --i) {
      if (key2Midi[i] <= absMinKey) {
        absMinKey = i;
        break;
      }
    }
    if (absMaxKey >= 53) absMaxKey = 52;
    if (absMinKey >= 53) absMinKey = 52;
  }

  long maxIndent = 0;
  for (long step = 0; step < plen; ++step) {
    if (indentationLevels[static_cast<std::size_t>(step)] > maxIndent) {
      maxIndent = indentationLevels[static_cast<std::size_t>(step)];
    }
  }
  long midiBaseline = 0;
  long midiMinKey = 0;
  long midiMaxKey = 0;
  do {
    --midiKeyInc;
    midiBaseline = ((absMaxKey + absMinKey) / 2) - (((maxIndent * midiKeyInc) - kbOctave) / 2);
    midiMinKey = midiBaseline - kbOctave;
    midiMaxKey = midiBaseline + (maxIndent * midiKeyInc);
  } while ((midiMinKey < absMinKey || midiMaxKey > absMaxKey) && midiKeyInc > 0);

  const std::string midiFileName =
      db_.stmtMeta[static_cast<std::size_t>(cli_.showStatement)].labelName + ".txt";
  io_.print("Creating MIDI source file \"%s\"...", midiFileName.c_str());
  std::FILE* fp = io_.fSafeOpen(midiFileName, "w", false);
  if (!fp) {
    io_.print("?Couldn't open %s\n", midiFileName.c_str());
    return;
  }

  std::fprintf(fp, "MFile 0 1 %ld\n", midiTempo);
  std::fprintf(fp, "MTrk\n");
  std::string metaText = "Theorem " + std::string(statementLabel) + " " +
                         std::string(midiParameter) + makeSpaces(30);
  metaText.resize(38);
  std::fprintf(fp, "0 Meta Text \"%s\"\n", metaText.c_str());
  std::fprintf(fp, "0 Meta Copyright \"Released to Public Domain by N. Megill\"\n");

  long midiTime = 0;
  long prevFormula = 0;
  long prevLogical = 0;
  for (long step = 0; step < plen; ++step) {
    const auto idx = static_cast<std::size_t>(step);
    long midiKey = (midiKeyInc * indentationLevels[idx]) + midiBaseline;
    if (midiKey < 0) midiKey = 0;
    if (midiKey > absMaxKey) midiKey = absMaxKey;
    long note = key2Midi[midiKey];
    if (!logicalFlags[idx]) {
      if (prevFormula != note || !midiSyncopate) {
        std::fprintf(fp, "%ld On ch=2 n=%ld v=75\n", midiTime, note);
        std::fprintf(fp, "%ld On ch=2 n=%ld v=0\n", midiTime + 18, note);
        prevFormula = note;
      } else if (!midiHesitate) {
        prevFormula = 0;
      }
      midiTime += 24;
    } else {
      note -= 12;
      if (note < 0) note = 0;
      if (prevLogical) {
        std::fprintf(fp, "%ld On ch=1 n=%ld v=0\n", midiTime, prevLogical);
      }
      std::fprintf(fp, "%ld On ch=1 n=%ld v=100\n", midiTime, note);
      midiTime += 24;
      prevLogical = note;
    }
  }
  midiTime += 72;
  std::fprintf(fp, "%ld On ch=1 n=%ld v=0\n", midiTime, prevLogical);
  std::fprintf(fp, "%ld Meta TrkEnd\n", midiTime);
  std::fprintf(fp, "TrkEnd\n");
  std::fclose(fp);
  io_.print(" length = %ld sec\n", midiTime / (2 * midiTempo));
}

void Commands::showLabels(std::string_view labelMatch, bool includeAll, bool linearFlag) {
  io_.print(includeAll
                ? "The labels that match are shown with statement number, label, and type.\n"
                : "The assertions that match are shown with statement number, label, and type.\n");
  constexpr long kCol = 20;
  constexpr long kMinSpace = 2;
  long j = 0;
  std::string line;
  for (StmtId i = 1; i <= db_.numStatements; ++i) {
    const std::string& lbl = db_.stmtMeta[static_cast<std::size_t>(i)].labelName;
    if (lbl.empty()) continue;
    const char t = db_.statements[static_cast<std::size_t>(i)].type;
    if (!includeAll && t != kStmtP && t != kStmtA) continue;
    if (!db_.matchesLabelList(lbl, labelMatch)) continue;

    std::string field = std::to_string(i) + " " + lbl + " $";
    field.push_back(t);
    if (line.empty()) j = 0;
    const long curLen = static_cast<long>(line.size());
    const long k = (curLen + kMinSpace > j * kCol) ? (curLen + kMinSpace) : (j * kCol);
    if (k + static_cast<long>(field.size()) > io_.screenWidth || linearFlag) {
      if (j == 0) {
        io_.printLongLine(field, "", " ");
      } else {
        io_.print("%s\n", line.c_str());
        line = std::move(field);
        j = 1;
      }
    } else {
      if (j == 0) {
        line = std::move(field);
      } else {
        line.append(static_cast<std::size_t>(k - curLen), ' ');
        line += field;
      }
      ++j;
    }
  }
  if (!line.empty()) io_.print("%s\n", line.c_str());
}

void Commands::showSource(std::string_view labelMatch) {
  const StmtId s = getStatementNum(labelMatch, 1, db_.numStatements + 1,
                                   true, true, true, true, false, true);
  if (s == -1) return;
  cli_.showStatement = s;
  std::string out = edit(parser_.outputStatement(s, 0), EditFlags::kDiscardTrailingBlanks);
  if (!out.empty() && out.back() == '\n') out.pop_back();
  io_.printLongLine(out, "", "");
}

void Commands::searchStatements(std::string_view labelMatch, std::string_view matchStr,
                                bool includeAll, bool joinFlag, bool commentsFlag) {
  std::string pattern;
  bool useTokFast = false;
  bool tokHasWild = false;
  // Special sentinels: -1 = any sequence ($ / $*), >= 0 = token equivalence class id
  std::vector<int16_t> tokPat;
  std::vector<int16_t> tokToClass;
  if (commentsFlag) {
    pattern = edit(matchStr, EditFlags::kDiscardLeadingBlanks | EditFlags::kReduceBlanks |
                                 EditFlags::kDiscardTrailingBlanks | EditFlags::kUpperCase);
  } else {
    const std::string trimmed = edit(matchStr, EditFlags::kDiscardLeadingBlanks |
                                                   EditFlags::kReduceBlanks |
                                                   EditFlags::kDiscardTrailingBlanks);
    if (!joinFlag && !trimmed.empty()) {
      useTokFast = true;
      FlatHashMap<std::string_view, int16_t> nameToClass;
      std::size_t p = 0;
      while (p < trimmed.size()) {
        const std::size_t sp = trimmed.find(' ', p);
        const std::string_view tok =
            (sp == std::string::npos) ? std::string_view(trimmed).substr(p)
                                      : std::string_view(trimmed).substr(p, sp - p);
        if (tok == "$" || tok == "$*") {
          tokPat.push_back(-1);
          tokHasWild = true;
        } else if (tok.find_first_of("$?") != std::string_view::npos) {
          useTokFast = false;
          break;
        } else {
          auto it = nameToClass.find(tok);
          int16_t cid = 0;
          if (it == nameToClass.end()) {
            cid = static_cast<int16_t>(nameToClass.size());
            if (cid >= 30000) {
              useTokFast = false;
              break;
            }
            nameToClass.emplace(tok, cid);
          } else {
            cid = it->second;
          }
          tokPat.push_back(cid);
        }
        if (sp == std::string::npos) break;
        p = sp + 1;
      }
      if (useTokFast && !tokPat.empty() && !nameToClass.empty()) {
        tokToClass.assign(static_cast<std::size_t>(db_.numMathTokens), -2);
        std::vector<uint8_t> foundClass(nameToClass.size(), 0);
        for (TokenId tid = 0; tid < db_.numMathTokens; ++tid) {
          const auto it =
              nameToClass.find(db_.mathTokens[static_cast<std::size_t>(tid)].tokenName);
          if (it != nameToClass.end()) {
            tokToClass[static_cast<std::size_t>(tid)] = it->second;
            foundClass[static_cast<std::size_t>(it->second)] = 1;
          }
        }
        for (uint8_t f : foundClass) {
          if (!f) {
            // Token never declared in database; impossible to match any math string.
            return;
          }
        }
      } else {
        useTokFast = false;
      }
    }
    if (!useTokFast) {
      pattern = doubleSpaces(trimmed);
      replaceAll(pattern, "$?", "\3");
      replaceAll(pattern, "?", "\3");
      replaceAll(pattern, " $* ", "\2");
      replaceAll(pattern, "$*", "\2");
      replaceAll(pattern, " $ ", "\2");
      replaceAll(pattern, "$", "\2");
      pattern = "\2 " + pattern + " \2";
    }
  }

  auto matchTokSpan = [&](std::span<const TokenId> span) -> bool {
    const std::size_t plen = tokPat.size();
    const std::size_t slen = span.size();
    if (!tokHasWild) {
      if (slen < plen) return false;
      const std::size_t limit = slen - plen;
      const int16_t p0 = tokPat[0];
      for (std::size_t i = 0; i <= limit; ++i) {
        if (tokToClass[static_cast<std::size_t>(span[i])] == p0) {
          bool ok = true;
          for (std::size_t j = 1; j < plen; ++j) {
            if (tokToClass[static_cast<std::size_t>(span[i + j])] != tokPat[j]) {
              ok = false;
              break;
            }
          }
          if (ok) return true;
        }
      }
      return false;
    }
    std::size_t si = 0, pi = 0;
    std::size_t starPi = 0, starSi = 0;
    while (si < slen) {
      if (pi == plen) return true;
      if (tokPat[pi] == -1) {
        starPi = ++pi;
        starSi = si;
      } else if (tokToClass[static_cast<std::size_t>(span[si])] == tokPat[pi]) {
        ++pi;
        ++si;
      } else if (starPi <= plen) {
        pi = starPi;
        si = ++starSi;
      } else {
        return false;
      }
    }
    while (pi < plen && tokPat[pi] == -1) ++pi;
    return pi == plen;
  };

  std::string work;
  std::string doubled;
  std::string snippet;
  for (StmtId i = 1; i <= db_.numStatements; ++i) {
    const std::string& lbl = db_.stmtMeta[static_cast<std::size_t>(i)].labelName;
    if (lbl.empty()) continue;
    const char t = db_.statements[static_cast<std::size_t>(i)].type;
    if (!includeAll && t != kStmtP && t != kStmtA) continue;
    if (!db_.matchesLabelList(lbl, labelMatch)) continue;

    if (commentsFlag) {
      const std::string raw = db_.getDescription(i);
      const std::string upper = edit(
          raw, EditFlags::kDiscardCtrl | EditFlags::kDiscardLeadingBlanks |
                   EditFlags::kReduceBlanks | EditFlags::kDiscardTrailingBlanks |
                   EditFlags::kUpperCase);
      const std::size_t hit = upper.find(pattern);
      if (hit == std::string::npos) continue;
      const std::string clean = edit(
          raw, EditFlags::kDiscardCtrl | EditFlags::kDiscardLeadingBlanks |
                   EditFlags::kReduceBlanks | EditFlags::kDiscardTrailingBlanks);
      const long center = static_cast<long>(hit + pattern.size() / 2) + 1;
      const long maxFit = io_.screenWidth - 7 - static_cast<long>(std::to_string(i).size()) -
                          static_cast<long>(lbl.size());
      const long q = static_cast<long>(clean.size());
      if (q <= maxFit) {
        snippet = clean;
      } else if (q - center <= maxFit / 2) {
        const long start = std::max<long>(0, q - maxFit + 3);
        snippet = "..." + clean.substr(static_cast<std::size_t>(start));
      } else if (center <= maxFit / 2) {
        const long len = std::max<long>(0, maxFit - 3);
        snippet = clean.substr(0, static_cast<std::size_t>(len)) + "...";
      } else {
        const long start = std::max<long>(0, center - maxFit / 2 - 1);
        const long len = std::max<long>(0, maxFit - 6);
        snippet = "..." + clean.substr(static_cast<std::size_t>(start),
                                       static_cast<std::size_t>(len)) + "...";
      }
      io_.print("%ld %s $%c \"%s\"\n", static_cast<long>(i), lbl.c_str(), t, snippet.c_str());
    } else if (useTokFast) {
      const auto span = db_.mathSpan(i);
      if (!matchTokSpan(span)) continue;
      std::string out = std::to_string(i) + " " + lbl + " $";
      out.push_back(t);
      out.push_back(' ');
      out += db_.cvtMToString(span);
      io_.printLongLine(out, "    ", " ");
    } else {
      work = db_.cvtMToString(db_.mathSpan(i));
      bool joined = false;
      if (joinFlag && (t == kStmtP || t == kStmtA)) {
        const auto req = db_.reqHypSpan(i);
        for (long j = static_cast<long>(req.size()) - 1; j >= 0; --j) {
          const StmtId h = req[static_cast<std::size_t>(j)];
          if (db_.statements[static_cast<std::size_t>(h)].type == kStmtE) {
            std::string prefix = "$e " + db_.cvtMToString(db_.mathSpan(h));
            if (!joined) {
              prefix += " $";
              prefix.push_back(t);
            }
            prefix.push_back(' ');
            work = prefix + work;
            joined = true;
          }
        }
      }
      doubled.clear();
      doubled.reserve(work.size() + work.size() / 2 + 4);
      doubled.push_back(' ');
      for (char c : work) {
        doubled.push_back(c);
        if (c == ' ') doubled.push_back(' ');
      }
      doubled.push_back(' ');
      if (!wildcardMatch(doubled, pattern, '\2', '\3')) continue;
      std::string out = std::to_string(i) + " " + lbl;
      if (!joined) {
        out += " $";
        out.push_back(t);
      }
      out.push_back(' ');
      out += work;
      io_.printLongLine(out, "    ", " ");
    }
  }
}

void Commands::fileSearch(const std::string& fileName, std::string_view searchStr,
                          long fromLine, long toLine, long searchWindow) {
  std::FILE* fp = io_.fSafeOpen(fileName, "r", false);
  if (!fp) return;
  if (searchWindow > 0) io_.print("Sorry, WINDOW has not been implemented yet.\n");
  const std::string patUpper = edit(searchStr, EditFlags::kUpperCase);
  bool foundAny = false;
  long lineNum = 0;
  long matches = 0;
  while (auto lineOpt = io_.cmdInput(fp, nullptr)) {
    ++lineNum;
    if (toLine != 0 && lineNum > toLine) break;
    if (fromLine == 0 || lineNum >= fromLine) {
      const std::string up = edit(*lineOpt, EditFlags::kUpperCase);
      if (up.find(patUpper) != std::string::npos) {
        if (!foundAny) {
          foundAny = true;
          io_.print("The line number in the file is shown before each line.\n");
        }
        ++matches;
        const std::size_t maxChars =
            static_cast<std::size_t>(std::max<long>(0, 79 - static_cast<long>(std::to_string(lineNum).size()) - 3));
        const std::string_view show =
            lineOpt->size() > maxChars ? std::string_view(lineOpt->data(), maxChars)
                                       : std::string_view(*lineOpt);
        if (!io_.print("%ld:  %.*s\n", lineNum, static_cast<int>(show.size()), show.data())) {
          break;
        }
      }
    }
  }
  if (!foundAny) {
    io_.print("There were no matches.\n");
  } else if (matches == 1) {
    io_.print("There was %ld matching line in the file %s.\n", matches, fileName.c_str());
  } else {
    io_.print("There were %ld matching lines in the file %s.\n", matches, fileName.c_str());
  }
  std::fclose(fp);
}

void Commands::moreFile(const std::string& fileName) {
  std::FILE* fp = io_.fSafeOpen(fileName, "r", false);
  if (!fp) return;
  while (auto lineOpt = io_.cmdInput(fp, nullptr)) {
    if (!io_.print("%s\n", lineOpt->c_str())) break;
  }
  std::fclose(fp);
}

void Commands::showElapsedTime() {
  double timeIncr = 0.0;
  const double timeTotal = io_.getRunTime(timeIncr);
  io_.print("Time since last SHOW ELAPSED_TIME command = %6.2f s; total = %6.2f s\n",
            timeIncr, timeTotal);
}

}  // namespace mm
