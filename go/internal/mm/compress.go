package mm

import (
	"slices"
	"strings"
)

// SquishProof compresses repeated subproofs using local label references.
func SquishProof(db *Database, proof []StmtId, ioCtx *ConsoleIO) ProofString {
	newProof := slices.Clone(proof)
	dummyProof := slices.Clone(proof)
	dummyStep := 0
	subLenStack := make([]int, 0, len(proof))

	for step := 0; step < len(newProof); step++ {
		curTok := dummyProof[dummyStep]
		subLen := 1
		if curTok > 0 {
			t := db.Statements[curTok].Type
			if t == StmtA || t == StmtP {
				nHyps := len(db.ReqHypSpan(curTok))
				if len(subLenStack) >= nHyps {
					for h := 0; h < nHyps; h++ {
						subLen += subLenStack[len(subLenStack)-1]
						subLenStack = subLenStack[:len(subLenStack)-1]
					}
				} else {
					subLen = db.GetSubproofLen(dummyProof, dummyStep, ioCtx)
				}
			}
		}
		subLenStack = append(subLenStack, subLen)
		if subLen <= 1 {
			dummyStep++
			continue
		}
		subStart := dummyStep + 1 - subLen
		pat := dummyProof[subStart : subStart+subLen]
		pat0 := pat[0]
		patLast := pat[subLen-1]

		found := false
		searchPos := step + 1
		for searchPos+subLen <= len(newProof) {
			matched := false
			hit := searchPos
			limit := len(newProof) - subLen
			for ; hit <= limit; hit++ {
				if newProof[hit+subLen-1] == patLast && newProof[hit] == pat0 && slices.Equal(newProof[hit:hit+subLen], pat) {
					matched = true
					break
				}
			}
			if !matched {
				break
			}
			found = true
			newProof[hit] = -1000 - StmtId(step)
			newProof = append(newProof[:hit+1], newProof[hit+subLen:]...)
			searchPos = hit + 1
		}

		if found {
			subLenStack[len(subLenStack)-1] = 1
			dummyStep = subStart
			dummyProof = dummyProof[:dummyStep]
			dummyProof = append(dummyProof, -1000-StmtId(step))
			if step+1 < len(newProof) {
				dummyProof = append(dummyProof, newProof[step+1:]...)
			}
		}
		dummyStep++
	}
	return newProof
}

// UnsquishProof expands local label references back to full RPN form.
func UnsquishProof(db *Database, proof []StmtId, ioCtx *ConsoleIO) ProofString {
	// Fast O(output_len) single forward pass when all local refs point backward (ref < step).
	n := len(proof)
	outStart := make([]int, n)
	outEnd := make([]int, n)
	spanStack := make([]int, 0, n)
	out := make(ProofString, 0, n*2)
	fastOk := true
	for step := 0; step < n; step++ {
		val := proof[step]
		if val <= -1000 {
			ref := int(-1000 - val)
			if ref < 0 || ref >= step {
				fastOk = false
				break
			}
			rs := outStart[ref]
			re := outEnd[ref]
			copyStart := len(out)
			out = append(out, out[rs:re]...)
			spanStack = append(spanStack, copyStart)
			outStart[step] = copyStart
			outEnd[step] = len(out)
		} else if val > 0 {
			curPos := len(out)
			subStart := curPos
			t := db.Statements[val].Type
			if t == StmtA || t == StmtP {
				nHyps := len(db.ReqHypSpan(val))
				if len(spanStack) < nHyps {
					fastOk = false
					break
				}
				if nHyps > 0 {
					subStart = spanStack[len(spanStack)-nHyps]
					spanStack = spanStack[:len(spanStack)-nHyps]
				}
			}
			out = append(out, val)
			spanStack = append(spanStack, subStart)
			outStart[step] = subStart
			outEnd[step] = curPos + 1
		} else {
			curPos := len(out)
			out = append(out, val)
			spanStack = append(spanStack, curPos)
			outStart[step] = curPos
			outEnd[step] = curPos + 1
		}
	}
	if fastOk {
		return out
	}

	out = slices.Clone(proof)
	for step := len(out) - 1; step >= 0; step-- {
		val := out[step]
		if val > -1000 {
			continue
		}
		ref := int(-1000 - val)
		subLen := db.GetSubproofLen(out, ref, ioCtx)
		subStart := ref + 1 - subLen
		oldLen := len(out)
		newLen := oldLen + subLen - 1
		if ref < step {
			if cap(out) < newLen {
				newCap := cap(out) * 2
				if newCap < newLen {
					newCap = newLen
				}
				grown := make(ProofString, newLen, newCap)
				copy(grown, out[:step])
				copy(grown[step:], out[subStart:ref+1])
				copy(grown[step+subLen:], out[step+1:oldLen])
				out = grown
			} else {
				out = out[:newLen]
				copy(out[step+subLen:], out[step+1:oldLen])
				copy(out[step:], out[subStart:ref+1])
			}
		} else {
			sub := slices.Clone(out[subStart : ref+1])
			if cap(out) < newLen {
				newCap := cap(out) * 2
				if newCap < newLen {
					newCap = newLen
				}
				grown := make(ProofString, newLen, newCap)
				copy(grown, out[:step])
				copy(grown[step:], sub)
				copy(grown[step+subLen:], out[step+1:oldLen])
				out = grown
			} else {
				out = out[:newLen]
				copy(out[step+subLen:], out[step+1:oldLen])
				copy(out[step:], sub)
			}
		}
		step += subLen - 1
	}
	return out
}

// CompressProof encodes a proof in Metamath compressed "( labels ) code" format.
func CompressProof(db *Database, proof []StmtId, statemNum StmtId, oldCompressionAlgorithm bool, ioCtx *ConsoleIO) string {
	const (
		letters    = "ABCDEFGHIJKLMNOPQRST"
		digits     = "UVWXY"
		labelChar  = byte('Z')
		lettersLen = 20
		digitsLen  = 5
	)

	if db.Statements[statemNum].Type != StmtP {
		ioCtx.Bug(1344)
		return ""
	}

	plen := len(proof)
	reqHyps := db.ReqHypSpan(statemNum)
	numReqHyp := len(reqHyps)

	seenCap := plen
	if seenCap > 128 {
		seenCap = 128
	}
	labelList := make([]StmtId, 0, numReqHyp+seenCap)
	seen := make(map[StmtId]struct{}, numReqHyp+seenCap)
	for _, h := range reqHyps {
		labelList = append(labelList, h)
		seen[h] = struct{}{}
	}
	for _, s := range proof {
		if _, ok := seen[s]; !ok {
			seen[s] = struct{}{}
			labelList = append(labelList, s)
		}
	}

	var hypList, assertionList []StmtId
	localLabelFlags := make([]byte, plen)
	localLabels := 0

	for _, stmt := range labelList {
		if stmt < 0 {
			if stmt <= -1000 {
				ref := int(-1000 - stmt)
				if ref >= plen {
					ioCtx.Bug(345)
				} else {
					localLabelFlags[ref] = 1
					localLabels++
				}
			} else if stmt != ProofUnknown {
				ioCtx.Bug(1346)
			}
		} else {
			t := db.Statements[stmt].Type
			if t != StmtA && t != StmtP {
				hypList = append(hypList, stmt)
			} else {
				assertionList = append(assertionList, stmt)
			}
		}
	}

	localList := make([]StmtId, 0, localLabels)
	for step := 0; step < plen; step++ {
		if localLabelFlags[step] != 0 {
			localList = append(localList, -1000-StmtId(step))
		}
	}

	if !oldCompressionAlgorithm {
		explList := make([]StmtId, 0, len(hypList)+len(assertionList))
		if len(hypList) > numReqHyp {
			explList = append(explList, hypList[numReqHyp:]...)
		}
		explList = append(explList, assertionList...)

		explLabels := len(explList)
		labelRefCount := make(map[StmtId]int, explLabels+numReqHyp+4)
		for _, s := range proof {
			if s > 0 && s < statemNum {
				labelRefCount[s]++
			} else if s >= statemNum {
				ioCtx.Bug(1380)
			}
		}

		explRefCount := make([]int, explLabels)
		maxRef := 0
		for i, st := range explList {
			cnt := labelRefCount[st]
			explRefCount[i] = cnt
			if cnt > maxRef {
				maxRef = cnt
			}
		}

		explComprLen := make([]int, explLabels)
		sortPos := 0
		maxComprLen := 0
		for c := maxRef; c >= 1; c-- {
			for j := 0; j < explLabels; j++ {
				if explRefCount[j] == c {
					lab := numReqHyp + sortPos
					numchrs := 1
					k := lab / lettersLen
					for k != 0 {
						numchrs++
						k = (k - 1) / digitsLen
					}
					explComprLen[j] = numchrs
					if numchrs > maxComprLen {
						maxComprLen = numchrs
					}
					sortPos++
				}
			}
		}

		explLabelLen := make([]int, explLabels)
		for i, st := range explList {
			explLabelLen[i] = len(db.StmtMeta[st].LabelName) + 1
		}

		used := make([]byte, explLabels)
		newExplList := make([]StmtId, 0, explLabels)
		worth := make([]int, explLabels)

		indent := 2 + db.GetSourceIndentation(statemNum)
		explOffset := 2 // "( "
		var dpBuf []int
		var keepBuf []byte
		var included []bool

		for cl := 1; cl <= maxComprLen; cl++ {
			unassigned := 0
			for j := 0; j < explLabels; j++ {
				if explComprLen[j] == cl {
					worth[j] = explLabelLen[j]
					unassigned++
				} else {
					worth[j] = -1
				}
			}
			for unassigned > 0 {
				explWidth := ioCtx.ScreenWidth - indent - explOffset + 1
				_, dpBuf, keepBuf, included = knapsack01Into(explLabels, explLabelLen, worth, explWidth, dpBuf, keepBuf, included)
				unassigned = 0
				for j := 0; j < explLabels; j++ {
					if included[j] {
						newExplList = append(newExplList, explList[j])
						used[j] = 1
						worth[j] = -1
						explOffset += explLabelLen[j]
					} else if explComprLen[j] == cl && used[j] == 0 {
						unassigned++
					}
				}
				if unassigned > 0 {
					explOffset = 0
				}
			}
		}

		if len(hypList) > numReqHyp {
			hypList = hypList[:numReqHyp]
		}
		assertionList = newExplList
	}

	finalMap := make([]StmtId, 0, len(hypList)+len(assertionList)+len(localList))
	finalMap = append(finalMap, hypList...)
	finalMap = append(finalMap, assertionList...)
	finalMap = append(finalMap, localList...)

	labelToIdx := make(map[StmtId]int, len(finalMap))
	for i, s := range finalMap {
		if _, exists := labelToIdx[s]; !exists {
			labelToIdx[s] = i
		}
	}

	code := make([]byte, 0, plen*2+16)
	var encBuf [32]byte
	for step := 0; step < plen; step++ {
		stmt := proof[step]
		if stmt == ProofUnknown {
			code = append(code, '?')
			continue
		}
		idx, ok := labelToIdx[stmt]
		if !ok {
			ioCtx.Bug(1349)
			continue
		}
		j := idx + 1
		n := 0
		encBuf[n] = letters[(j-1)%lettersLen]
		n++
		j = (j - 1) / lettersLen
		for j != 0 {
			encBuf[n] = digits[(j-1)%digitsLen]
			n++
			j = (j - 1) / digitsLen
		}
		for i := n - 1; i >= 0; i-- {
			code = append(code, encBuf[i])
		}
		if localLabelFlags[step] != 0 {
			code = append(code, labelChar)
		}
	}

	var out strings.Builder
	out.Grow(len(code) + len(assertionList)*12 + 16)
	out.WriteString("( ")
	first := true
	for i := numReqHyp; i < len(hypList); i++ {
		if !first {
			out.WriteByte(' ')
		}
		first = false
		out.WriteString(db.StmtMeta[hypList[i]].LabelName)
	}
	for _, st := range assertionList {
		if !first {
			out.WriteByte(' ')
		}
		first = false
		out.WriteString(db.StmtMeta[st].LabelName)
	}
	if !first {
		out.WriteByte(' ')
	}
	out.WriteString(") ")
	out.Write(code)
	return out.String()
}

// CompressedProofSize returns the compressed proof byte length for proof.
func CompressedProofSize(db *Database, proof []StmtId, statemNum StmtId, ioCtx *ConsoleIO) int {
	sq := SquishProof(db, proof, ioCtx)
	return len(CompressProof(db, sq, statemNum, false, ioCtx))
}
