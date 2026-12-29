//! Dogwood's escaping of characters and strings.
//!
//! The crate prints strings, entity ids, attribute names, annotation values,
//! pattern characters and provider arguments with the escapes of Rust 1.100.1's
//! `escape_debug` (and of its `{:?}` of a string), whatever compiler builds the
//! crate. A rule's revision hashes text printed with these escapes, and the Lean
//! frontend prints with the same escapes and the same tables
//! (`dogwood-lean/Dogwood/Frontend/Escape.lean`). So a rule has one text and one
//! revision under every Rust release, in both frontends.
//!
//! Each character is written as Rust 1.100.1's `char::escape_debug_ext` writes
//! it: `\0`, `\t`, `\r`, `\n` and `\\`, then `\"` and `\'` when asked, then
//! `\u{…}` in lowercase hexadecimal for a grapheme extender or a character that
//! is not printable (the tables of [`unicode_tables`]), and any other character
//! as itself.
//!
//! Cedar prints policies and schemas with the compiler's `escape_debug`, so
//! [`cedar_text`] writes the string literals of Cedar's printing again with these
//! escapes. A uid string that Cedar must accept as normalized
//! (`EntityUid::from_str`) keeps the compiler's escapes, because Cedar compares
//! it with its own printing: `interpreter::value::entity_uid_string` and
//! `api::qualified_action_uid` do not use this module.

use std::fmt::Write as _;

pub(crate) mod unicode_tables;

/// The Rust release whose `escape_debug` these escapes are.
#[cfg(test)]
pub(crate) const RUST_RELEASE: &str = unicode_tables::RUST_VERSION;

/// Whether `x` is in a table of range boundaries `[b₀, b₁), [b₂, b₃), …`: an odd
/// number of the boundaries are at most `x`.
fn in_table(bounds: &[u32], x: u32) -> bool {
    bounds.partition_point(|&b| b <= x) % 2 == 1
}

/// Whether `c` is written as `\u{…}` wherever it is (unless it has an escape of
/// its own): it is not printable, or it extends a grapheme.
fn is_unicode_escaped(c: char) -> bool {
    let x = u32::from(c);
    match x {
        0..0x20 => true,
        0x20..0x7f => false,
        _ => {
            in_table(unicode_tables::NOT_PRINTABLE, x)
                || (x > 0x2ff && in_table(unicode_tables::GRAPHEME_EXTEND, x))
        }
    }
}

/// Append `c` to `out`, escaped, with the escape of `'` when `single_quote` and
/// of `"` when `double_quote`.
fn push_escaped(out: &mut String, c: char, single_quote: bool, double_quote: bool) {
    match c {
        '\0' => out.push_str("\\0"),
        '\t' => out.push_str("\\t"),
        '\r' => out.push_str("\\r"),
        '\n' => out.push_str("\\n"),
        '\\' => out.push_str("\\\\"),
        '"' if double_quote => out.push_str("\\\""),
        '\'' if single_quote => out.push_str("\\'"),
        c if is_unicode_escaped(c) => {
            let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
        }
        c => out.push(c),
    }
}

/// `s` as Rust 1.100.1's `str::escape_debug` writes it: each character with
/// every escape. Cedar prints a string, an entity id, an attribute name and an
/// annotation value in this form, between quotes.
pub(crate) fn escape_debug(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        push_escaped(&mut out, c, true, true);
    }
    out
}

/// `s` as Rust 1.100.1's `{:?}` writes it: quoted, and each character with every
/// escape but that of `'`.
pub(crate) fn debug_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        push_escaped(&mut out, c, false, true);
    }
    out.push('"');
    out
}

/// Cedar's printing of policies or of a schema, `text`, with the string literals
/// written again with this module's escapes: each literal's escapes decoded, and
/// each of its characters written as [`escape_debug`] writes it. A pattern's `\*`
/// stays as it is.
///
/// Cedar writes `"` only to open or close a literal, and writes every character
/// of a literal with the compiler's `escape_debug` (or `char::escape_debug`, in a
/// pattern), so the literals are found and decoded exactly, and the result
/// parses to what `text` parses to. A text that holds only ASCII and no `\u{…}`
/// is returned as it is: every compiler escapes ASCII alike.
pub(crate) fn cedar_text(text: String) -> String {
    if text.is_ascii() && !text.contains("\\u{") {
        return text;
    }
    let mut out = String::with_capacity(text.len() + 16);
    let mut chars = text.chars();
    let mut in_literal = false;
    while let Some(c) = chars.next() {
        if !in_literal {
            out.push(c);
            in_literal = c == '"';
            continue;
        }
        let decoded = match c {
            '"' => {
                out.push('"');
                in_literal = false;
                continue;
            }
            '\\' => match chars.next() {
                Some('0') => '\0',
                Some('t') => '\t',
                Some('r') => '\r',
                Some('n') => '\n',
                Some('\\') => '\\',
                Some('"') => '"',
                Some('\'') => '\'',
                Some('u') => {
                    let rest = chars.as_str();
                    let parsed = rest
                        .strip_prefix('{')
                        .and_then(|r| r.split_once('}'))
                        .filter(|(hex, _)| {
                            (1..=6).contains(&hex.len())
                                && hex.bytes().all(|b| b.is_ascii_hexdigit())
                        })
                        .and_then(|(hex, _)| {
                            let c = char::from_u32(u32::from_str_radix(hex, 16).ok()?)?;
                            Some((c, hex.len() + 2))
                        });
                    match parsed {
                        Some((c, len)) => {
                            chars = rest[len..].chars();
                            c
                        }
                        None => {
                            out.push_str("\\u");
                            continue;
                        }
                    }
                }
                // A pattern's literal `*`, and any escape Rust's `escape_debug`
                // does not write, stay as they are.
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                    continue;
                }
                None => {
                    out.push('\\');
                    break;
                }
            },
            c => c,
        };
        push_escaped(&mut out, decoded, true, true);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    /// Every Unicode scalar value.
    fn scalars() -> impl Iterator<Item = char> {
        (0..=0x10ffffu32).filter_map(char::from_u32)
    }

    /// The tables are Rust 1.100.1's: compiled with that release, the escapes are
    /// the compiler's, on every scalar value, first in a string and after another
    /// character. With another release the test checks nothing, since that
    /// release's escapes may differ. It fails when the build script could not
    /// read the release.
    #[test]
    fn the_escapes_are_rust_1_100_1s() {
        let rustc = env!("DOGWOOD_RUSTC_RELEASE");
        assert_ne!(
            rustc, "unknown",
            "the build script could not read `$RUSTC --version`"
        );
        if rustc != RUST_RELEASE {
            eprintln!(
                "the crate is compiled with Rust {rustc}: its escapes are Rust {RUST_RELEASE}'s, \
                 and are not compared with the compiler's"
            );
            return;
        }
        let (major, minor, update) = char::UNICODE_VERSION;
        assert_eq!(
            format!("{major}.{minor}.{update}"),
            unicode_tables::UNICODE_VERSION
        );
        for c in scalars() {
            for s in [c.to_string(), format!("a{c}")] {
                assert_eq!(escape_debug(&s), s.escape_debug().to_string(), "{s:?}");
                assert_eq!(debug_str(&s), format!("{s:?}"), "{s:?}");
            }
        }
    }

    /// Whatever the compiler, Cedar's parser reads every scalar value back from a
    /// literal this module writes.
    #[test]
    fn cedar_reads_every_escaped_scalar_value_back() {
        let all: Vec<char> = scalars().collect();
        for chunk in all.chunks(1 << 12) {
            let s: String = chunk.iter().collect();
            let expr = cedar_policy::Expression::from_str(&format!("\"{}\"", escape_debug(&s)))
                .expect("a string literal parses");
            assert_eq!(
                expr.to_string(),
                cedar_policy::Expression::new_string(s.clone()).to_string(),
                "U+{:04X} to U+{:04X}",
                u32::from(chunk[0]),
                u32::from(chunk[chunk.len() - 1]),
            );
        }
    }

    /// A policy with `s` in a string, a pattern, an entity id, an attribute name,
    /// a record key and an annotation, written with this module's escapes.
    fn policy_with(s: &str) -> String {
        let e = escape_debug(s);
        let p = e.replace('*', "\\*");
        format!(
            "@note(\"{e}\")\n\
             permit (principal == A::User::\"{e}\", action, resource)\n\
             when {{ context.user == \"{e}\" && context.user like \"{p}*\" && context has \"{e}\" \
             && context[\"{e}\"] == {{\"{e}\": 1}} }};"
        )
    }

    /// Cedar's two printings of a policy: of its AST (`StaticPolicy`, which a
    /// rule's canonical text is) and of its JSON form (a `Policy` built from it,
    /// which the exported text is). Neither keeps the source text.
    fn cedars_printings(text: &str) -> [String; 2] {
        let ast = cedar_policy_core::parser::parse_policy(None, text).expect("the policy parses");
        let json = cedar_policy::Policy::from_str(text)
            .expect("the policy parses")
            .to_json()
            .expect("the policy has a JSON form");
        let est = cedar_policy::Policy::from_json(None, json).expect("the JSON form parses");
        [ast.to_string(), est.to_string()]
    }

    /// `cedar_text` of Cedar's printing of a policy writes each literal as this
    /// module does, and parses to the same policy, whatever the compiler; with
    /// Rust 1.100.1 it leaves Cedar's printing as it is.
    #[test]
    fn cedar_text_writes_cedars_literals_with_these_escapes() {
        let cases = [
            "alice",
            "café",                       // é as one code point
            "cafe\u{301}",                // e and a combining acute accent
            "\u{939}\u{93f}\u{902}",      // Hindi, with a combining sign after a letter
            "\u{301}a",                   // a combining accent first
            "\u{558}",                    // assigned in Unicode 18
            "it's \"quoted\" \\ *star*",  // quotes, a backslash and stars
            "tab\there\u{0}\u{7f}\u{ad}", // controls and a soft hyphen
            "\u{200b}\u{feff}\u{e0001}",  // format characters
            "\u{ff9e}\u{ff9f}",           // printed as themselves
            "😀\u{1f3fb}",                // an emoji with a skin tone modifier
        ];
        let same_release = env!("DOGWOOD_RUSTC_RELEASE") == RUST_RELEASE;
        for s in cases {
            let ours = policy_with(s);
            let json = cedar_policy::Policy::from_str(&ours)
                .unwrap()
                .to_json()
                .unwrap();
            let e = escape_debug(s);
            for printed in cedars_printings(&ours) {
                let rewritten = cedar_text(printed.clone());
                if same_release {
                    assert_eq!(rewritten, printed, "{s:?}");
                }
                let again = cedar_policy::Policy::from_str(&rewritten).expect("cedar_text parses");
                assert_eq!(again.to_json().unwrap(), json, "{s:?}: {rewritten}");
                assert_eq!(
                    cedar_text(rewritten.clone()),
                    rewritten,
                    "idempotent on {s:?}"
                );
                for literal in [
                    format!("\"{e}\""),
                    format!("A::User::\"{e}\""),
                    format!("like \"{}*\"", e.replace('*', "\\*")),
                ] {
                    assert!(
                        rewritten.contains(&literal),
                        "{literal} in {rewritten} ({s:?})"
                    );
                }
            }
        }
    }

    /// The crate's tables are the Lean frontend's, when the Lean sources are
    /// here (a checkout of the repository).
    #[test]
    fn the_crate_and_the_lean_frontend_escape_with_the_same_tables() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../dogwood-lean/Dogwood/Frontend/UnicodeTables.lean");
        let Ok(text) = std::fs::read_to_string(&path) else {
            eprintln!("no {}: the tables are not compared", path.display());
            return;
        };
        let lean_table = |name: &str| -> Vec<u32> {
            let head = format!("def {name} : Array Nat := #[");
            let start = text.find(&head).unwrap_or_else(|| panic!("no `{name}`")) + head.len();
            let end = start + text[start..].find(']').expect("the table closes");
            text[start..end]
                .split(',')
                .map(|t| u32::from_str_radix(t.trim().trim_start_matches("0x"), 16).unwrap())
                .collect()
        };
        let version = |name: &str, value: &str| format!("def {name} : String := \"{value}\"");
        assert!(text.contains(&version("rustVersion", unicode_tables::RUST_VERSION)));
        assert!(text.contains(&version("unicodeVersion", unicode_tables::UNICODE_VERSION)));
        assert_eq!(lean_table("notPrintable"), unicode_tables::NOT_PRINTABLE);
        assert_eq!(
            lean_table("graphemeExtend"),
            unicode_tables::GRAPHEME_EXTEND
        );
    }

    #[test]
    fn known_escapes() {
        assert_eq!(escape_debug("cafe\u{301}"), "cafe\\u{301}");
        assert_eq!(escape_debug("café"), "café");
        assert_eq!(escape_debug("\u{558}"), "\u{558}");
        assert_eq!(escape_debug("\u{557}"), "\\u{557}");
        assert_eq!(escape_debug("it's"), "it\\'s");
        assert_eq!(debug_str("it's \"x\""), "\"it's \\\"x\\\"\"");
        assert_eq!(escape_debug("\u{ff9e}"), "\u{ff9e}");
        assert_eq!(escape_debug("\u{1}\u{7f}"), "\\u{1}\\u{7f}");
        // Malformed escapes, which Cedar does not print, stay as they are.
        for text in [
            "\"\\u{zz}\" \\",
            "\"\\u{+41}\"",
            "\"\\u{}\"",
            "\"\\u{1234567}\"",
            "\"\\q\"",
        ] {
            assert_eq!(cedar_text(text.to_string()), text);
        }
    }
}
