package mm

import (
	"strconv"
	"strings"
	"time"
)

// Bitflags matching VMS-BASIC edit() in src/mmvstr.c / cpp/src/str_util.hpp.
const (
	EditClearParity              int = 1
	EditDiscardAllBlanks         int = 2
	EditDiscardCtrl              int = 4
	EditDiscardLeadingBlanks     int = 8
	EditReduceBlanks             int = 16
	EditUpperCase                int = 32
	EditBracketsToParens         int = 64
	EditDiscardTrailingBlanks    int = 128
	EditPreserveQuotes           int = 256
	EditLowerCase                int = 512
	EditTab                      int = 1024
	EditUntab                    int = 2048
	EditScreenGraphics           int = 4096
	EditDiscardCR                int = 8192
	EditDiscardTrailingBlanksLF  int = 16384
)

const monthsStr = "JanFebMarAprMayJunJulAugSepOctNovDec"

var monthNames = [12]string{
	"Jan", "Feb", "Mar", "Apr", "May", "Jun",
	"Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
}

func isBlankByte(c byte) bool     { return c == ' ' || c == '\t' }
func isBlankOrLFByte(c byte) bool { return c == ' ' || c == '\t' || c == '\n' }

// Mid returns the 1-based slice of s starting at start with up to length bytes.
func Mid(s string, start, length int) string {
	if start < 1 {
		start = 1
	}
	if length <= 0 || start > len(s) {
		return ""
	}
	off := start - 1
	avail := len(s) - off
	if length < avail {
		avail = length
	}
	return s[off : off+avail]
}

// Seg returns the 1-based inclusive slice s[start..stop].
func Seg(s string, start, stop int) string {
	if start < 1 {
		start = 1
	}
	if stop < start {
		return ""
	}
	return Mid(s, start, stop-start+1)
}

// Left returns the first n bytes of s.
func Left(s string, n int) string {
	return Mid(s, 1, n)
}

// Right returns s starting from 1-based position n through the end.
func Right(s string, n int) string {
	if n < 1 {
		n = 1
	}
	if n > len(s) {
		return ""
	}
	return s[n-1:]
}

// editReturnsInput reports whether Edit(sin, control) would return sin unchanged.
// Only the flag combinations that dominate verify markup are handled; every
// other combination falls through to the allocating path.
func editReturnsInput(sin string, control int) (string, bool) {
	const trim = EditDiscardLeadingBlanks | EditDiscardTrailingBlanks
	const trimReduce = trim | EditReduceBlanks
	switch control {
	case EditUpperCase, trim, trimReduce:
	default:
		return "", false
	}
	n := len(sin)
	for i := 0; i < n; i++ {
		if sin[i] == 0 {
			return "", false
		}
	}
	if control == EditUpperCase {
		for i := 0; i < n; i++ {
			if sin[i] >= 'a' && sin[i] <= 'z' {
				return "", false
			}
		}
		return sin, true
	}
	i := 0
	for i < n && (sin[i] == ' ' || sin[i] == '\t') {
		i++
	}
	j := n
	for j > i && (sin[j-1] == ' ' || sin[j-1] == '\t') {
		j--
	}
	if control == trimReduce {
		prevBlank := false
		for k := i; k < j; k++ {
			c := sin[k]
			if c == ' ' || c == '\t' {
				if prevBlank || c == '\t' {
					return "", false
				}
				prevBlank = true
			} else {
				prevBlank = false
			}
		}
	}
	if i == 0 && j == n {
		return sin, true
	}
	return "", false
}

// Edit applies VMS-BASIC edit() transformations matching mmvstr.c / str_util.cpp.
// Operates strictly on raw bytes.
func Edit(sin string, control int) string {
	clearParity := (control & EditClearParity) != 0
	allDiscard := (control & EditDiscardAllBlanks) != 0
	discardCtrl := (control & EditDiscardCtrl) != 0
	leadDiscard := (control & EditDiscardLeadingBlanks) != 0
	reduceBlanks := (control & EditReduceBlanks) != 0
	upperCase := (control & EditUpperCase) != 0
	bracketFlag := (control & EditBracketsToParens) != 0
	trailDiscard := (control & EditDiscardTrailingBlanks) != 0
	trailDiscardLF := (control & EditDiscardTrailingBlanksLF) != 0
	quoteFlag := (control & EditPreserveQuotes) != 0
	lowerCase := (control & EditLowerCase) != 0
	tabFlag := (control & EditTab) != 0
	untabFlag := (control & EditUntab) != 0
	screenFlag := (control & EditScreenGraphics) != 0
	discardCR := (control & EditDiscardCR) != 0

	// Fast zero-alloc check for common DiscardCR on CR-free lines.
	if control == EditDiscardCR && strings.IndexByte(sin, '\r') < 0 && strings.IndexByte(sin, 0) < 0 {
		return sin
	}
	if unchanged, ok := editReturnsInput(sin, control); ok {
		return unchanged
	}

	out := make([]byte, 0, len(sin))
	i := 0
	n := len(sin)
	if leadDiscard {
		for i < n && isBlankByte(sin[i]) {
			i++
		}
	}

	inQuote := false
	for ; i < n; i++ {
		c := sin[i]
		if c == 0 {
			break // match C-string termination semantics in mmvstr.c
		}
		if quoteFlag && (c == '"' || c == '\'') {
			inQuote = !inQuote
		}
		if inQuote {
			out = append(out, c)
			continue
		}
		if allDiscard && isBlankByte(c) {
			continue
		}
		if clearParity {
			c &= 0x7F
		}
		if c == 0 {
			continue // parity-cleared NUL dropped by compaction
		}
		if discardCtrl && (c == '\r' || c == '\n' || c == '\f' || c == '\033' || c == '\b') {
			continue
		}
		if discardCR && c == '\r' {
			continue
		}
		if upperCase && c >= 'a' && c <= 'z' {
			c -= 'a' - 'A'
		}
		if bracketFlag {
			if c == '[' {
				c = '('
			} else if c == ']' {
				c = ')'
			}
		}
		if lowerCase && c >= 'A' && c <= 'Z' {
			c += 'a' - 'A'
		}
		if screenFlag {
			if c >= 234 && c <= 237 {
				c = '+'
			} else if c == 241 {
				c = '-'
			} else if c == 248 || c == 166 {
				c = '|'
			} else if c == 218 || c == 217 || c == 191 || c == 192 {
				c = '+'
			} else if c == 196 {
				c = '-'
			} else if c == 179 {
				c = '|'
			}
		}
		out = append(out, c)
	}

	if trailDiscard {
		for len(out) > 0 && isBlankByte(out[len(out)-1]) {
			out = out[:len(out)-1]
		}
	}
	if trailDiscardLF {
		for len(out) > 0 && isBlankOrLFByte(out[len(out)-1]) {
			out = out[:len(out)-1]
		}
	}

	if reduceBlanks {
		reduced := make([]byte, 0, len(out))
		prevBlank := false
		for _, c := range out {
			if !isBlankByte(c) {
				reduced = append(reduced, c)
				prevBlank = false
			} else if !prevBlank {
				reduced = append(reduced, ' ')
				prevBlank = true
			}
		}
		out = reduced
	}

	if untabFlag || tabFlag {
		hasTab := false
		for _, c := range out {
			if c == '\t' {
				hasTab = true
				break
			}
		}
		if hasTab {
			expanded := make([]byte, 0, len(out)+32)
			col := 0
			for _, c := range out {
				if c == '\n' {
					expanded = append(expanded, c)
					col = 0
				} else if c == '\t' {
					spaces := 8 - (col & 7)
					for s := 0; s < spaces; s++ {
						expanded = append(expanded, ' ')
					}
					col += spaces
				} else {
					expanded = append(expanded, c)
					col++
				}
			}
			out = expanded
		}
	}

	if tabFlag {
		k := len(out)
		for pos := 8; pos < k; pos += 8 {
			j := pos
			lim := pos - 2
			for j > pos-8 && out[j-1] == ' ' {
				j--
			}
			if j <= lim {
				out[j] = '\t'
				j = pos
				for j-1 > pos-8 && out[j-1] == ' ' {
					out[j-1] = 0
					j--
				}
			}
		}
		compacted := make([]byte, 0, len(out))
		for _, c := range out {
			if c != 0 {
				compacted = append(compacted, c)
			}
		}
		out = compacted
	}

	return string(out)
}

// StrRepeat repeats byte c n times.
func StrRepeat(n int, c byte) string {
	if n <= 0 {
		return ""
	}
	b := make([]byte, n)
	for i := range b {
		b[i] = c
	}
	return string(b)
}

// Space returns n ASCII space bytes.
func Space(n int) string {
	return StrRepeat(n, ' ')
}

// Chr returns a 1-byte string containing byte(n & 0xFF).
func Chr(n int) string {
	return string([]byte{byte(n & 0xFF)})
}

// Instr returns the 1-based position of the first occurrence of match in s at/after start, or 0.
func Instr(start int, s, match string) int {
	if start < 1 {
		start = 1
	}
	off := start - 1
	if off > len(s) {
		return 0
	}
	if len(match) == 0 {
		return start
	}
	pos := strings.Index(s[off:], match)
	if pos < 0 {
		return 0
	}
	return off + pos + 1
}

// Rinstr returns the 1-based position of the last occurrence of match in s, or 0.
func Rinstr(s, match string) int {
	if len(match) == 0 {
		return len(s) + 1
	}
	pos := strings.LastIndex(s, match)
	if pos < 0 {
		return 0
	}
	return pos + 1
}

// Xlate translates each byte of s using table, dropping out-of-range or NUL-mapped bytes.
func Xlate(s, table string) string {
	out := make([]byte, 0, len(s))
	for i := 0; i < len(s); i++ {
		idx := int(s[i])
		if idx < len(table) && table[idx] != 0 {
			out = append(out, table[idx])
		}
	}
	return string(out)
}

// AsciiCode returns the numeric value of the first byte of s, or 0 if empty.
func AsciiCode(s string) int {
	if len(s) == 0 {
		return 0
	}
	return int(s[0])
}

// Val parses a decimal number matching mmvstr.c val().
func Val(s string) float64 {
	v := 0.0
	signFound := false
	power := 1.0
	for i := len(s); i > 0; i-- {
		c := s[i-1]
		if c == '.' {
			v /= power
			power = 1.0
		} else if c == '-' {
			signFound = true
		} else if c >= '0' && c <= '9' {
			v += float64(c-'0') * power
			power *= 10.0
		}
	}
	if signFound {
		return -v
	}
	return v
}

// FormatNum formats f like C snprintf("%f", f) with trailing zeros and trailing '.' stripped.
func FormatNum(f float64) string {
	s := strconv.FormatFloat(f, 'f', 6, 64)
	if strings.IndexByte(s, '.') >= 0 {
		end := len(s)
		for end > 0 && s[end-1] == '0' {
			end--
		}
		if end > 0 && s[end-1] == '.' {
			end--
		}
		s = s[:end]
	}
	return s
}

// FormatInt formats an int64 in base 10.
func FormatInt(n int64) string {
	return strconv.FormatInt(n, 10)
}

// CurrentDate returns local date formatted as "d-Mmm-yyyy".
func CurrentDate() string {
	t := time.Now()
	var buf [32]byte
	b := buf[:0]
	b = strconv.AppendInt(b, int64(t.Day()), 10)
	b = append(b, '-')
	b = append(b, monthNames[t.Month()-1]...)
	b = append(b, '-')
	y := t.Year()
	if y < 1000 {
		if y < 10 {
			b = append(b, "000"...)
		} else if y < 100 {
			b = append(b, "00"...)
		} else {
			b = append(b, '0')
		}
	}
	b = strconv.AppendInt(b, int64(y), 10)
	return string(b)
}

// CurrentTime returns local time formatted as "h:mm AM/PM".
func CurrentTime() string {
	t := time.Now()
	ampm := "AM"
	hr := t.Hour()
	if hr >= 12 {
		ampm = "PM"
	}
	if hr > 12 {
		hr -= 12
	}
	if hr == 0 {
		hr = 12
	}
	min := t.Minute()
	var buf [16]byte
	b := buf[:0]
	b = strconv.AppendInt(b, int64(hr), 10)
	b = append(b, ':')
	if min < 10 {
		b = append(b, '0')
	}
	b = strconv.AppendInt(b, int64(min), 10)
	b = append(b, ' ')
	b = append(b, ampm...)
	return string(b)
}

// ToLowerAscii lowercases ASCII bytes only.
func ToLowerAscii(s string) string {
	need := false
	for i := 0; i < len(s); i++ {
		if s[i] >= 'A' && s[i] <= 'Z' {
			need = true
			break
		}
	}
	if !need {
		return s
	}
	b := []byte(s)
	for i := range b {
		if b[i] >= 'A' && b[i] <= 'Z' {
			b[i] += 'a' - 'A'
		}
	}
	return string(b)
}

// ToUpperAscii uppercases ASCII bytes only.
func ToUpperAscii(s string) string {
	need := false
	for i := 0; i < len(s); i++ {
		if s[i] >= 'a' && s[i] <= 'z' {
			need = true
			break
		}
	}
	if !need {
		return s
	}
	b := []byte(s)
	for i := range b {
		if b[i] >= 'a' && b[i] <= 'z' {
			b[i] -= 'a' - 'A'
		}
	}
	return string(b)
}

// Entry returns the 1-based comma-separated element of list.
func Entry(element int, list string) string {
	if element < 1 {
		return ""
	}
	commaCount := 0
	start := 0
	for i := 0; i < len(list); i++ {
		if list[i] == ',' {
			commaCount++
			if commaCount == element {
				return list[start:i]
			}
			start = i + 1
		}
	}
	commaCount++
	if element > commaCount {
		return ""
	}
	return list[start:]
}

// LookupEntry returns the 1-based index of expr in comma-separated list, or 0.
func LookupEntry(expr, list string) int {
	idx := 0
	start := 0
	for {
		idx++
		comma := strings.IndexByte(list[start:], ',')
		if comma < 0 {
			if list[start:] == expr {
				return idx
			}
			return 0
		}
		if list[start:start+comma] == expr {
			return idx
		}
		start += comma + 1
	}
}

// NumEntries returns the number of elements in a comma-separated list (0 if empty).
func NumEntries(list string) int {
	if len(list) == 0 {
		return 0
	}
	count := 1
	for i := 0; i < len(list); i++ {
		if list[i] == ',' {
			count++
		}
	}
	return count
}

// EntryPosition returns the 1-based byte position of the element-th entry in list, or 0.
func EntryPosition(element int, list string) int {
	if element < 1 || len(list) == 0 {
		return 0
	}
	commaCount := 0
	start := 0
	for i := 0; i < len(list); i++ {
		if list[i] == ',' {
			commaCount++
			if commaCount == element {
				if start < len(list) && list[start] != ',' {
					return start + 1
				}
				return 0
			}
			start = i + 1
		}
	}
	commaCount++
	if element > commaCount {
		return 0
	}
	if start >= len(list) || list[start] == ',' {
		return 0
	}
	return start + 1
}

// WildcardMatch matches text against pattern with wildCard (0+ chars) and oneCharWildCard (1 char).
func WildcardMatch(text, pattern string, wildCard, oneCharWildCard byte) bool {
	ppos := 0
	plen := len(pattern)
	tlen := len(text)
	for ppos < plen && ppos < tlen && (pattern[ppos] == text[ppos] || pattern[ppos] == oneCharWildCard) {
		ppos++
	}
	if ppos == plen {
		return ppos == tlen
	}
	if pattern[ppos] != wildCard {
		return false
	}
	tpos := ppos
	pctr := 0
	i := 0
	for {
		pi := ppos + 1 + i
		if pi == plen {
			return true
		}
		if pattern[pi] == wildCard {
			tpos += pctr + i
			ppos = pi
			i = 0
			pctr = 0
			continue
		}
		ti := tpos + pctr + i
		if ti >= tlen {
			return false
		}
		if pattern[pi] != text[ti] && pattern[pi] != oneCharWildCard {
			pctr++
			i = 0
			continue
		}
		i++
	}
}

// ParseDate parses "dd-mmm-yyyy" and returns (dd, mmm, yyyy, invalid).
func ParseDate(dateStr string) (dd, mmm, yyyy int, invalid bool) {
	j1 := Instr(1, dateStr, "-")
	dd = int(Val(Left(dateStr, j1-1)))
	mon := Mid(dateStr, j1+1, 3)
	mpos := Instr(1, monthsStr, mon)
	if mpos > 0 {
		mmm = ((mpos - 1) / 3) + 1
	}
	j2 := Instr(j1+1, dateStr, "-")
	yyyy = int(Val(Right(dateStr, j2+1)))
	if yyyy < 100 {
		const startYear = 93
		if yyyy < startYear {
			yyyy += 2000
		} else {
			yyyy += 1900
		}
	}
	invalid = dd < 1 || dd > 31 || mmm < 1 || mmm > 12
	return dd, mmm, yyyy, invalid
}

// BuildDate formats (dd, mmm, yyyy) as "d-Mmm-yyyy".
func BuildDate(dd, mmm, yyyy int) string {
	var buf [32]byte
	b := buf[:0]
	b = strconv.AppendInt(b, int64(dd), 10)
	b = append(b, '-')
	b = append(b, Mid(monthsStr, mmm*3-2, 3)...)
	b = append(b, '-')
	b = strconv.AppendInt(b, int64(yyyy), 10)
	return string(b)
}

// CompareDates compares two "dd-mmm-yyyy" strings, returning -1, 0, or 1.
func CompareDates(date1, date2 string) int {
	if len(date1) == 0 || len(date2) == 0 {
		if len(date1) == 0 && len(date2) == 0 {
			return 0
		}
		if len(date1) == 0 {
			return -1
		}
		return 1
	}
	d1, m1, y1, _ := ParseDate(date1)
	d2, m2, y2, _ := ParseDate(date2)
	dd1 := d1 + m1*32 + y1*500
	dd2 := d2 + m2*32 + y2*500
	if dd1 < dd2 {
		return -1
	}
	if dd1 == dd2 {
		return 0
	}
	return 1
}

// IsAsciiSpace reports whether b is ASCII whitespace matching C isspace for ASCII.
func isAsciiSpace(b byte) bool {
	return b == ' ' || b == '\t' || b == '\n' || b == '\r' || b == '\v' || b == '\f'
}

// isAsciiDigit reports whether b is '0'..'9'.
func isAsciiDigit(b byte) bool {
	return b >= '0' && b <= '9'
}

// isAsciiAlpha reports whether b is 'a'..'z' or 'A'..'Z'.
func isAsciiAlpha(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z')
}

// isAsciiAlnum reports whether b is ASCII letter or digit.
func isAsciiAlnum(b byte) bool {
	return isAsciiAlpha(b) || isAsciiDigit(b)
}

// strToLong matches C strtol/atol prefix parsing semantics for base 10.
func parseLongPrefix(s string) int {
	i := 0
	for i < len(s) && isAsciiSpace(s[i]) {
		i++
	}
	neg := false
	if i < len(s) && (s[i] == '+' || s[i] == '-') {
		neg = s[i] == '-'
		i++
	}
	var v int64
	for i < len(s) && isAsciiDigit(s[i]) {
		v = v*10 + int64(s[i]-'0')
		i++
	}
	if neg {
		return int(-v)
	}
	return int(v)
}

// indexFirstByteOf returns the index of the first byte in s that appears in chars, or -1.
func indexFirstByteOf(s, chars string) int {
	for i := 0; i < len(s); i++ {
		if strings.IndexByte(chars, s[i]) >= 0 {
			return i
		}
	}
	return -1
}

// indexFirstByteNotOf returns the index of the first byte in s not in chars, or -1.
func indexFirstByteNotOf(s, chars string) int {
	for i := 0; i < len(s); i++ {
		if strings.IndexByte(chars, s[i]) < 0 {
			return i
		}
	}
	return -1
}
