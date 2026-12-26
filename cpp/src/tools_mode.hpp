#pragma once

#include <cstdio>
#include <string>
#include <string_view>

#include "cli.hpp"
#include "io.hpp"

namespace mm {

// Get the largest revision number tag in a file (0 if none or unreadable).
// Tags are assumed to be of format /*nn*/ or /*#nn*/ at end of line.
long highestRevision(const std::string& fileName, ConsoleIO& io);

// Get numeric revision from the tag on a line (returns 0 if none).
long getRevision(std::string_view line);

// Tag file changes with revision number tags (modernized from src/mmword.c).
// Takes ownership of closing f1, f2, and f3 (matching C revise()).
void revise(std::FILE* f1, std::FILE* f2, std::FILE* f3,
            std::string_view addTag, long m, ConsoleIO& io);

// Executes a parsed command while in TOOLS> utility mode
// (modernized from the g_toolsMode block in src/metamath.c).
void executeToolsCommand(ConsoleIO& io, CommandLine& cli);

}  // namespace mm
