#pragma once

#include <string>
#include <string_view>

#include "cli.hpp"
#include "io.hpp"

namespace mm {

// Dispatches HELP topics (matches help0/help1/help2/help3 in src/mmhlpa.c + src/mmhlpb.c).
void printHelp(ConsoleIO& io, CommandLine& cli, const std::string& topic);

void help0(ConsoleIO& io, std::string_view helpCmd);
void help1(ConsoleIO& io, std::string_view helpCmd);
void help2(ConsoleIO& io, std::string_view helpCmd);
void help3(ConsoleIO& io, std::string_view helpCmd);

}  // namespace mm
