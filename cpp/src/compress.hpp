#pragma once

#include <span>
#include <string>

#include "database.hpp"
#include "io.hpp"

namespace mm {

// Proof squishing, unsquishing, and compressed-proof encoding (from src/mmdata.c).
ProofString squishProof(const Database& db, std::span<const StmtId> proof, ConsoleIO& io);
ProofString unsquishProof(const Database& db, std::span<const StmtId> proof, ConsoleIO& io);
std::string compressProof(const Database& db, std::span<const StmtId> proof,
                          StmtId statemNum, bool oldCompressionAlgorithm, ConsoleIO& io);
long compressedProofSize(const Database& db, std::span<const StmtId> proof,
                         StmtId statemNum, ConsoleIO& io);

}  // namespace mm
