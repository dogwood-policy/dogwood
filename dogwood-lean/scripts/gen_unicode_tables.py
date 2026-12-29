#!/usr/bin/env python3
"""Generate the Unicode tables of Dogwood's escaping: `Dogwood/Frontend/UnicodeTables.lean` for
the Lean frontend, and `../dogwood-language/src/escape/unicode_tables.rs` for the crate.

Dogwood prints strings, entity ids, attribute names, pattern characters and provider arguments
with the escapes of Rust 1.100.1's `escape_debug` (and of its `{:?}` of a string), whatever
compiler builds the crate. The crate's `escape` module and the Lean frontend's `Escape` module
implement these escapes with the same two tables. A character other than printable ASCII is
written as `\\u{…}` when it is in one of them: the code points `char::escape_debug_ext` writes
as `\\u{…}` whatever its arguments (not printable), and the grapheme extenders, which Rust
1.100.1 escapes wherever they are. A rule's revision hashes text printed with these escapes, so
the tables do not follow the compiler: tables from another release would change the revision of
every rule whose text that release escapes differently.

This script decodes the tables from the sources of Rust `RUST_VERSION`, as the code in those
files reads them, into sorted lists of half-open code point ranges, and writes them as a Lean
module and a Rust module. It reads the sources of the active `rustc` (`rustc --print sysroot`,
the `rust-src` component) and refuses another release; `RUSTUP_TOOLCHAIN` selects one. The
tables are the predicates `escape_debug_ext` tests (`library/core/src/char/methods.rs`:
`is_control`, `is_private_use`, `is_whitespace`, `is_default_ignorable`, `is_format_control` and
`is_assigned`, and `is_grapheme_extender`) over the tables of `unicode_data.rs` (`white_space`,
`default_ignorable_code_point`, `cf`, `cn_planes_0_3`, `grapheme_extend`).

Usage (from `dogwood-lean/`):

    scripts/gen_unicode_tables.py            write both modules
    scripts/gen_unicode_tables.py --check    fail if either module is not what the sources give
    scripts/gen_unicode_tables.py --verify   also compile and run a Rust program that
                                             escapes every scalar value with the toolchain,
                                             and compare it with the decoded tables

`--self-test` evaluates the sources' lookup functions (ported literally) on every code point
and compares them with the decoded ranges.

The fast path of `escape_debug_ext` prints `U+FF9E` and `U+FF9F` (grapheme extenders) as
themselves; the script reads the fast path's code points from the sources and leaves them out of
both tables.

The script also checks that `str::escape_debug` writes every character as `char::escape_debug`
does (`library/core/src/str/mod.rs`), which is the rule both modules implement.
"""

import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile

RUST_VERSION = "1.100.1"
OUTPUT = os.path.join("Dogwood", "Frontend", "UnicodeTables.lean")
RUST_OUTPUT = os.path.join("..", "dogwood-language", "src", "escape", "unicode_tables.rs")
MAX_CHAR = 0x110000


def rust_sources():
    """The active toolchain's version and its `library/core/src/unicode` directory; the
    toolchain must be `RUST_VERSION`."""
    try:
        version = subprocess.run(["rustc", "--version"], check=True, capture_output=True,
                                 text=True).stdout.strip()
        sysroot = subprocess.run(["rustc", "--print", "sysroot"], check=True,
                                 capture_output=True, text=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError) as e:
        sys.exit(f"error: cannot run rustc: {e}")
    m = re.match(r"rustc (\S+)", version)
    if not m:
        sys.exit(f"error: cannot read the release of `{version}`")
    if m.group(1) != RUST_VERSION:
        sys.exit(f"error: the tables are Rust {RUST_VERSION}'s, and the active rustc is "
                 f"`{version}`; select a {RUST_VERSION} toolchain (RUSTUP_TOOLCHAIN)")
    src = os.path.join(sysroot, "lib", "rustlib", "src", "rust", "library", "core", "src",
                       "unicode")
    needed = ["unicode_data.rs", os.path.join("..", "str", "mod.rs"),
              os.path.join("..", "char", "methods.rs")]
    for f in needed:
        if not os.path.isfile(os.path.join(src, f)):
            sys.exit(f"error: no {f} in {src}; install the toolchain's sources "
                     f"(`rustup component add rust-src`)")
    return version, src


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def ints(text):
    """Every integer literal (decimal or hexadecimal) in `text`, in order."""
    return [int(t, 0) for t in re.findall(r"\b(0x[0-9a-fA-F]+|[0-9]+)\b", text)]


def array_body(src, name):
    """The text between the brackets of the array constant or static `name`."""
    m = re.search(r"(?:const|static)\s+" + re.escape(name) + r"\s*:[^=]*=\s*&?\[", src)
    if not m:
        sys.exit(f"error: no array `{name}` in the sources")
    depth, i = 1, m.end()
    while depth:
        c = src[i]
        depth += c == "["
        depth -= c == "]"
        i += 1
    return src[m.end():i - 1]


def normalize(ranges):
    """Sort and merge half-open ranges."""
    out = []
    for lo, hi in sorted(r for r in ranges if r[0] < r[1]):
        if out and lo <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], hi))
        else:
            out.append((lo, hi))
    return out


# ── unicode_data.rs: grapheme_extend ─────────────────────────────────────────


def skiplist_module(src, name, guard):
    """The skip list of the `unicode_data.rs` module `name`, whose `lookup` is
    `(c as u32) >= guard && lookup_slow(c)`."""
    m = re.search(r"pub mod " + name + r" \{(.*?)\n\}", src, re.S)
    if not m:
        sys.exit(f"error: no `{name}` module in unicode_data.rs")
    body = m.group(1)
    if "skip_search(c, &SHORT_OFFSET_RUNS, &OFFSETS)" not in body or \
            f"(c as u32) >= {guard:#x} && lookup_slow(c)" not in body:
        sys.exit(f"error: `{name}` is not a skip list of the expected form")
    headers = [(int(a), int(b)) for a, b in
               re.findall(r"ShortOffsetRunHeader::new\((\d+),\s*(\d+)\)",
                          array_body(body, "SHORT_OFFSET_RUNS"))]
    offsets = ints(array_body(body, "OFFSETS"))
    return headers, offsets


def skiplist(src, name, guard):
    """The ranges of the `lookup` of the `unicode_data.rs` module `name`, decoded from its skip
    list: the offsets are the differences between consecutive range boundaries, a difference
    too large for a byte being a 0 that closes a run, whose header holds the boundary as a
    prefix sum. The last boundary is beyond `char::MAX`. `lookup` is false below `guard`."""
    headers, offsets = skiplist_module(src, name, guard)
    points, base = [], 0
    for k, (start, prefix_sum) in enumerate(headers):
        end = headers[k + 1][0] if k + 1 < len(headers) else len(offsets)
        run = offsets[start:end]
        for e in run[:-1]:
            base += e
            points.append(base)
        base = prefix_sum
        points.append(base)
    if points[-1] < MAX_CHAR or len(points) % 2 != 1:
        sys.exit(f"error: the {name} skip list does not decode")
    points.pop()
    ranges = list(zip(points[0::2], points[1::2]))
    return normalize([(max(lo, guard), hi) for lo, hi in ranges if hi > guard])


def grapheme_extend(src):
    """The ranges of `grapheme_extend::lookup` (false below `0x300`)."""
    return skiplist(src, "grapheme_extend", 0x300)


# ── char/methods.rs over unicode_data.rs ─────────────────────────────────────


def fn_body(src, signature):
    """The body of the function whose declaration contains `signature` (up to its first line
    that closes it at its indentation)."""
    m = re.search(r"\n( *)[^\n]*" + re.escape(signature) + r"[^\n]*\{\n(.*?)\n\1\}", src, re.S)
    if not m:
        sys.exit(f"error: no `{signature}` in the sources")
    return m.group(2)


def expect(body, what, tokens):
    pos = 0
    for token in tokens:
        pos = body.find(token, pos)
        if pos < 0:
            sys.exit(f"error: `{what}` is not of the expected form (no `{token}`)")
        pos += len(token)


def char_ranges(text):
    """The `'…'` and `'…'..='…'` patterns of `text`, as half-open ranges."""
    def code(lit):
        if lit.startswith("\\u{"):
            return int(lit[3:-1], 16)
        if lit.startswith("\\x"):
            return int(lit[2:], 16)
        if lit == "\\0":
            return 0
        return ord(lit)
    lit = r"'(\\u\{[0-9A-Fa-f]+\}|\\x[0-9A-Fa-f]{2}|\\0|[^'\\])'"
    out = []
    for lo, hi in re.findall(lit + r"(?:\.\.=" + lit + r")?", text):
        out.append((code(lo), code(hi or lo) + 1))
    return out


def subtract(ranges, holes):
    """The half-open `ranges` without the code points of `holes`."""
    out = []
    for lo, hi in ranges:
        for a, b in normalize(holes):
            if b <= lo or hi <= a:
                continue
            if lo < a:
                out.append((lo, a))
            lo = max(lo, b)
        if lo < hi:
            out.append((lo, hi))
    return normalize(out)


def escape_debug_ext(methods):
    """Check that `escape_debug_ext` escapes, after its special escapes and its fast path,
    exactly the characters the predicates below decode, and return the code points its fast
    path prints beyond ASCII (`U+FF9E` and `U+FF9F`, grapheme extenders it does not
    escape)."""
    body = fn_body(methods, "fn escape_debug_ext(self, args: EscapeDebugExtArgs)")
    lit = r"'(?:\\u\{[0-9A-Fa-f]+\}|\\x[0-9A-Fa-f]{2}|[^'\\])'"
    fast = re.search(r"'\\x20'\.\.='\\x7E'((?:\s*\|\s*" + lit + r"(?:\.\.=" + lit + r")?)*)"
                     r"\s*=> EscapeDebug::printable\(self\)", body)
    if not fast:
        sys.exit("error: `escape_debug_ext` is not of the expected form (no ASCII fast path)")
    expect(body[fast.end():], "escape_debug_ext", [
        "_ if self.is_control()", "|| self.is_private_use()", "|| self.is_whitespace()",
        "|| self.is_grapheme_extender()",
        "|| self.is_default_ignorable()", "|| self.is_format_control()",
        "|| !self.is_assigned() =>", "EscapeDebug::unicode(self)",
        "_ => EscapeDebug::printable(self)"])
    return normalize(char_ranges(fast.group(1)))


def white_space(methods, data):
    """`is_whitespace`: its ASCII cases, then `white_space::lookup`'s map and code points."""
    body = fn_body(methods, "pub const fn is_whitespace(self) -> bool")
    expect(body, "is_whitespace", ["' ' | '\\x09'..='\\x0d' => true", "'\\0'..='\\u{84}' => false",
                                   "_ => unicode::White_Space(self)"])
    m = re.search(r"pub mod white_space \{(.*?)\n\}", data, re.S)
    if not m:
        sys.exit("error: no `white_space` module in unicode_data.rs")
    module = m.group(1)
    expect(module, "white_space::lookup", [
        "match c as u32 >> 8 {", "0 => WHITESPACE_MAP[c as usize & 0xff] & 1 != 0",
        "22 => c as u32 == 0x1680", "32 => WHITESPACE_MAP[c as usize & 0xff] & 2 != 0",
        "48 => c as u32 == 0x3000", "_ => false"])
    wmap = ints(array_body(module, "WHITESPACE_MAP"))
    if len(wmap) != 256:
        sys.exit("error: WHITESPACE_MAP is not 256 entries")
    points = [x for x in range(0x85, 0x100) if wmap[x] & 1] + [0x1680] + \
        [0x2000 + x for x in range(256) if wmap[x] & 2] + [0x3000]
    return [(0x09, 0x0E), (0x20, 0x21)] + [(x, x + 1) for x in points]


def guarded(methods, data, predicate, table, module):
    """A predicate `self > '\\u{AC}' && unicode::<table>(self)` over a skip list."""
    body = fn_body(methods, f"fn {predicate}(self) -> bool")
    expect(body, predicate, [f"self > '\\u{{AC}}' && unicode::{table}(self)"])
    return skiplist(data, module, 0xAD)


def unassigned(methods, data):
    """The code points `is_assigned` rejects: those of `cn_planes_0_3::lookup` in its range, and
    beyond it the ones outside its list of assigned ranges."""
    body = fn_body(methods, "pub fn is_assigned(self) -> bool")
    expect(body, "is_assigned", ["'\\0'..='\\u{377}' => true",
                                 "'\\u{378}'..='\\u{3FFFD}' => !unicode::Cn_planes_0_3(self)",
                                 "=> true", "_ => false"])
    head, tail = body.split("!unicode::Cn_planes_0_3(self),", 1)
    assigned = normalize(char_ranges(tail.split("=> true")[0]))
    cn = [(lo, hi) for lo, hi in skiplist(data, "cn_planes_0_3", 0x378) if lo < 0x3FFFE]
    out = [(lo, min(hi, 0x3FFFE)) for lo, hi in cn]
    x = 0x3FFFE
    for lo, hi in assigned:
        if lo < x:
            sys.exit("error: `is_assigned`'s ranges are not beyond plane 3")
        out.append((x, lo))
        x = hi
    out.append((x, MAX_CHAR))
    return out


def non_printable(methods, data):
    """The code points `escape_debug_ext` escapes whatever its arguments (not printable): the
    controls, private-use characters, whitespace, default-ignorable code points, format
    controls and unassigned code points, but none of its fast path (`0x20` to `0x7e`, which
    takes the space before `is_whitespace`, and `U+FF9E` and `U+FF9F`)."""
    fast = escape_debug_ext(methods)
    control = fn_body(methods, "pub const fn is_control(self) -> bool")
    expect(control, "is_control", ["matches!(self, '\\0'..='\\x1f' | '\\x7f'..='\\u{9f}')"])
    private = fn_body(methods, "pub const fn is_private_use(self) -> bool")
    expect(private, "is_private_use", ["matches!(self,"])
    escaped = normalize([(0, 0x20), (0x7F, 0xA0)]
                     + char_ranges(private[private.index("matches!(self,"):])
                     + white_space(methods, data)
                     + guarded(methods, data, "is_default_ignorable",
                               "Default_Ignorable_Code_Point", "default_ignorable_code_point")
                     + guarded(methods, data, "is_format_control", "Cf", "cf")
                     + unassigned(methods, data))
    # The fast path prints `0x20` to `0x7e`, and its other code points, as themselves.
    out = []
    for lo, hi in escaped:
        out += [(a, b) for a, b in [(lo, min(hi, 0x20)), (max(lo, 0x7F), hi)] if a < b]
    return subtract(out, fast)


def skip_search_literal(c, headers, offsets):
    """`unicode_data.rs`'s `skip_search`, ported literally (for --self-test)."""
    keys = [(s << 21 | p) << 11 & 0xFFFFFFFF for s, p in headers]
    needle = (c << 11) & 0xFFFFFFFF
    lo, hi = 0, len(keys)
    found = None
    while lo < hi:
        mid = (lo + hi) // 2
        if keys[mid] < needle:
            lo = mid + 1
        elif keys[mid] > needle:
            hi = mid
        else:
            found = mid
            break
    last_idx = found + 1 if found is not None else lo
    offset_idx = headers[last_idx][0]
    length = (headers[last_idx + 1][0] if last_idx + 1 < len(headers) else len(offsets)) - offset_idx
    prev = headers[last_idx - 1][1] if last_idx > 0 else 0
    total = c - prev
    prefix_sum = 0
    for _ in range(length - 1):
        prefix_sum += offsets[offset_idx]
        if prefix_sum > total:
            break
        offset_idx += 1
    return offset_idx % 2 == 1


# ── str/mod.rs: the escapes of `str::escape_debug` ───────────────────────────


def check_str_escape_debug(src):
    """Check that `str::escape_debug` writes every character as `char::escape_debug` does
    (`escape_debug_ext` with every escape), which is the rule Dogwood's escaping implements."""
    body = fn_body(src, "pub fn escape_debug(&self) -> EscapeDebug<'_>")
    if re.sub(r"\s+", "", body) != "EscapeDebug{inner:self.chars().flat_map(CharEscapeDebug)}":
        sys.exit("error: `str::escape_debug` is not of the expected form")
    if not re.search(r"struct CharEscapeDebug impl Fn = \|c: char\| -> char::EscapeDebug \{"
                     r"\s*c\.escape_debug_ext\(EscapeDebugExtArgs::ESCAPE_ALL\)\s*\};", src):
        sys.exit("error: `CharEscapeDebug` is not `escape_debug_ext` with every escape")


# ── Output ───────────────────────────────────────────────────────────────────


def inside(ranges, x):
    lo, hi = 0, len(ranges)
    while lo < hi:
        mid = (lo + hi) // 2
        if ranges[mid][1] <= x:
            lo = mid + 1
        else:
            hi = mid
    return lo < len(ranges) and ranges[lo][0] <= x


def lean_array(name, doc, ranges):
    bounds = [b for r in ranges for b in r]
    lines = []
    for i in range(0, len(bounds), 8):
        lines.append("  " + ", ".join(f"0x{b:x}" for b in bounds[i:i + 8]))
    return (f"/-- {doc} -/\n"
            f"def {name} : Array Nat := #[\n" + ",\n".join(lines) + "]\n")


def rust_doc(doc, indent=""):
    """`doc` as `///` lines of at most 100 columns."""
    out, line = [], indent + "///"
    for word in doc.split():
        if len(line) + 1 + len(word) > 100:
            out.append(line)
            line = indent + "///"
        line += " " + word
    return "\n".join(out + [line]) + "\n"


def rust_array(name, doc, ranges):
    bounds = [b for r in ranges for b in r]
    lines = []
    for i in range(0, len(bounds), 8):
        lines.append("    " + ", ".join(f"0x{b:x}" for b in bounds[i:i + 8]) + ",")
    return (rust_doc(doc) + "#[rustfmt::skip]\n"
            f"pub(crate) const {name}: &[u32] = &[\n" + "\n".join(lines) + "\n];\n")


def sources(src):
    """The source files the tables are decoded from, by their names in the header."""
    out = {"char/methods.rs": read(os.path.join(src, "..", "char", "methods.rs"))}
    out["unicode_data.rs"] = read(os.path.join(src, "unicode_data.rs"))
    out["str/mod.rs"] = read(os.path.join(src, "..", "str", "mod.rs"))
    return out


def generate(version, src):
    files = sources(src)
    data_src = files["unicode_data.rs"]
    unicode = re.search(r"UNICODE_VERSION: \(u8, u8, u8\) = \((\d+), (\d+), (\d+)\)", data_src)
    if not unicode:
        sys.exit("error: no UNICODE_VERSION in unicode_data.rs")
    methods = files["char/methods.rs"]
    np = non_printable(methods, data_src)
    np_doc = ("The code points `char::escape_debug_ext` writes as `\\u{…}` whatever its "
              "arguments: the controls, private-use characters, whitespace, "
              "default-ignorable code points, format controls and unassigned code points; "
              "the ASCII ones included (below `0x20`, and `0x7f`).")
    # The fast path comes before the test of a grapheme extender.
    fast = escape_debug_ext(methods)
    ge = subtract(grapheme_extend(data_src), fast)
    ge_doc = ("The grapheme extenders `char::escape_debug_ext` escapes: the code points with "
              "Unicode's `Grapheme_Extend` property, as "
              "`core::unicode::unicode_data::grapheme_extend::lookup` decides it (none below "
              "`0x300`), but not those of its fast path ("
              + ", ".join(f"`U+{x:04X}`" for lo, hi in fast for x in range(lo, hi))
              + ").")
    check_str_escape_debug(files["str/mod.rs"])
    digest = lambda s: hashlib.sha256(s.encode("utf-8")).hexdigest()
    listed = ",\n".join(f"`{name}` {digest(text)}" for name, text in files.items())
    unicode_version = ".".join(unicode.groups())
    text = f"""/-!
# The Unicode tables of Dogwood's escaping

Generated by `scripts/gen_unicode_tables.py` from the sources of `{version}`
(`library/core/src/`, Unicode {unicode_version}); do not edit. SHA-256 of the sources:
{listed}.

The crate's `escape` module reads the same tables
(`dogwood-language/src/escape/unicode_tables.rs`).

Each table is the sorted boundaries `b₀ < b₁ < …` of half-open code point ranges
`[b₀, b₁), [b₂, b₃), …`: a code point is in the table when an odd number of boundaries are at
most it (`Dogwood.Frontend.Escape.inTable`).
-/

namespace Dogwood.Frontend.UnicodeTables

/-- The Rust release the tables come from. -/
def rustVersion : String := "{RUST_VERSION}"

/-- The Unicode version of the tables (`core::char::UNICODE_VERSION`). -/
def unicodeVersion : String := "{unicode_version}"

{lean_array("notPrintable", np_doc, np)}
{lean_array("graphemeExtend", ge_doc, ge)}
end Dogwood.Frontend.UnicodeTables
"""
    rust_listed = "\n".join(f"//! `{name}` {digest(text)}" for name, text in files.items())
    rust_text = f"""//! The Unicode tables of Dogwood's escaping ([`super`]).
//!
//! Generated by `dogwood-lean/scripts/gen_unicode_tables.py` from the sources of
//! `{version}` (`library/core/src/`, Unicode {unicode_version}); do not
//! edit. The Lean frontend reads the same tables
//! (`dogwood-lean/Dogwood/Frontend/UnicodeTables.lean`).
//! SHA-256 of the sources:
{rust_listed}
//!
//! Each table is the sorted boundaries `b₀ < b₁ < …` of half-open code point ranges
//! `[b₀, b₁), [b₂, b₃), …`: a code point is in the table when an odd number of the boundaries
//! are at most it.

/// The Rust release the tables come from (read by tests).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) const RUST_VERSION: &str = "{RUST_VERSION}";

/// The Unicode version of the tables (`char::UNICODE_VERSION` of that release, read by
/// tests).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) const UNICODE_VERSION: &str = "{unicode_version}";

{rust_array("NOT_PRINTABLE", np_doc, np)}
{rust_array("GRAPHEME_EXTEND", ge_doc, ge)}"""
    return text, rust_text, np, ge, files




def self_test(np, ge, files):
    """Every skip list's `skip_search` and `white_space::lookup`, ported
    literally, against the decoded tables, on every scalar value."""
    data = files["unicode_data.rs"]
    lists = {name: skiplist_module(data, name, guard) for name, guard in
             [("default_ignorable_code_point", 0xAD), ("cf", 0xAD), ("cn_planes_0_3", 0x378),
              ("grapheme_extend", 0x300)]}
    module = re.search(r"pub mod white_space \{(.*?)\n\}", data, re.S).group(1)
    wmap = ints(array_body(module, "WHITESPACE_MAP"))
    assigned = normalize(char_ranges(fn_body(files["char/methods.rs"],
                                             "pub fn is_assigned(self) -> bool")
                                     .split("!unicode::Cn_planes_0_3(self),", 1)[1]
                                     .split("=> true")[0]))
    private = char_ranges(fn_body(files["char/methods.rs"],
                                  "pub const fn is_private_use(self) -> bool"))
    fast = escape_debug_ext(files["char/methods.rs"])

    def lookup(name, x):
        headers, offsets = lists[name]
        return skip_search_literal(x, headers, offsets)

    def whitespace(x):
        if x in (0x20,) or 0x09 <= x <= 0x0D:
            return True
        if x <= 0x84:
            return False
        hi = x >> 8
        return (hi == 0 and wmap[x & 0xFF] & 1 != 0) or (hi == 22 and x == 0x1680) or \
            (hi == 32 and wmap[x & 0xFF] & 2 != 0) or (hi == 48 and x == 0x3000)

    bad = 0
    for x in range(MAX_CHAR):
        if 0xD800 <= x < 0xE000:
            continue
        if x <= 0x377:
            is_assigned = True
        elif x <= 0x3FFFD:
            is_assigned = not lookup("cn_planes_0_3", x)
        else:
            is_assigned = any(lo <= x < hi for lo, hi in assigned)
        in_fast = any(lo <= x < hi for lo, hi in fast)
        escaped = not 0x20 <= x <= 0x7E and not in_fast and (
                   x < 0x20 or 0x7F <= x <= 0x9F or any(lo <= x < hi for lo, hi in private)
                   or whitespace(x) or (x > 0xAC and lookup("default_ignorable_code_point", x))
                   or (x > 0xAC and lookup("cf", x)) or not is_assigned)
        extend = not in_fast and x > 0x2FF and lookup("grapheme_extend", x)
        if escaped != inside(np, x) or extend != inside(ge, x):
            bad += 1
            if bad <= 10:
                print(f"self-test: U+{x:04X}: escaped {escaped}, extend {extend}",
                      file=sys.stderr)
    if bad:
        sys.exit(f"error: the decoded tables differ from the sources' lookups on {bad} code points")
    print("self-test: the decoded tables agree with the sources' lookups on every scalar value")


RUST_PROBE = r"""
fn main() {
    // For every scalar value: whether `char::escape_debug`, a string's `escape_debug` after
    // its first character, and `{:?}` of a string escape it as `\u{…}` (it is not printable
    // or extends a grapheme).
    let mut out = String::new();
    for x in 0..0x110000u32 {
        let Some(c) = char::from_u32(x) else { continue };
        let all = c.escape_debug().to_string().starts_with("\\u{");
        let rest = format!("a{c}").escape_debug().to_string()[1..].starts_with("\\u{");
        let quoted = format!("{:?}", c.to_string());
        let debug = quoted[1..quoted.len() - 1].starts_with("\\u{");
        out.push_str(&format!("{x:x} {} {} {}\n", all as u8, rest as u8, debug as u8));
    }
    print!("{out}");
}
"""


def verify_with_rust(np, ge):
    with tempfile.TemporaryDirectory() as tmp:
        probe = os.path.join(tmp, "probe.rs")
        exe = os.path.join(tmp, "probe")
        with open(probe, "w") as f:
            f.write(RUST_PROBE)
        subprocess.run(["rustc", "-O", "-o", exe, probe], check=True)
        out = subprocess.run([exe], check=True, capture_output=True, text=True).stdout
    bad = 0
    count = 0
    for line in out.splitlines():
        x, all_, rest, debug = line.split()
        x = int(x, 16)
        count += 1
        # Characters with their own escapes are never `\u{…}`.
        special = x in (0, 9, 10, 13, 0x22, 0x27, 0x5C)
        exp_all = not special and (inside(np, x) or inside(ge, x))
        if (all_ == "1") != exp_all or (rest == "1") != exp_all or (debug == "1") != exp_all:
            bad += 1
            if bad <= 10:
                print(f"verify: U+{x:04X}: Rust {all_} {rest} {debug}", file=sys.stderr)
    if count != MAX_CHAR - 0x800:
        sys.exit(f"error: the Rust probe printed {count} scalar values")
    if bad:
        sys.exit(f"error: the tables differ from the toolchain's escape_debug on {bad} scalar values")
    print(f"verify: the tables agree with the toolchain's escape_debug on all {count} scalar values")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true", help="fail if the output is not current")
    ap.add_argument("--self-test", action="store_true",
                    help="compare the decoded tables with the sources' lookups, ported")
    ap.add_argument("--verify", action="store_true",
                    help="compare the decoded tables with the toolchain's escape_debug")
    args = ap.parse_args()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    version, src = rust_sources()
    text, rust_text, np, ge, files = generate(version, src)
    if args.self_test:
        self_test(np, ge, files)
    if args.verify:
        verify_with_rust(np, ge)
    outputs = [(OUTPUT, text), (RUST_OUTPUT, rust_text)]
    if args.check:
        for name, want in outputs:
            path = os.path.normpath(os.path.join(root, name))
            current = read(path) if os.path.exists(path) else ""
            if current != want:
                sys.exit(f"error: {name} is not what the sources of {version} give; regenerate it")
        print(f"{OUTPUT} and {RUST_OUTPUT} are current ({len(np)} and {len(ge)} ranges)")
        return
    for name, want in outputs:
        path = os.path.normpath(os.path.join(root, name))
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(want)
    print(f"wrote {OUTPUT} and {RUST_OUTPUT}: {len(np)} ranges not printable, "
          f"{len(ge)} grapheme-extending")


if __name__ == "__main__":
    main()
