//! Keeps the policy examples in the agent skills (`.claude/skills/*/SKILL.md`)
//! in lockstep with the example bundles under `examples/`.
//!
//! A skill is copy-pasted guidance, so a stale example there teaches agents a
//! wrong policy while the bundle it was taken from keeps passing
//! `examples.rs`. This test closes that gap:
//!
//!   - every fenced code block (```` ``` ```` or `~~~`) in a skill that
//!     contains a policy rule (`permit` or `forbid` followed by `(`, after any
//!     annotations) must be directly preceded by a source marker naming the
//!     bundle it comes from:
//!
//!     ```text
//!     <!-- example-source: examples/<bundle>/policy.dw -->
//!     ```
//!
//!   - the named bundle must exist, and the block must hold exactly the
//!     bundle's statements (each through its `;`), modulo `//` comments and
//!     layout. A block may leave out a statement's leading annotations
//!     entirely, but may not drop a statement or cut one short (scope,
//!     clauses, predicates). Comments may differ so a skill can phrase its
//!     lead comment for its own context.
//!
//! The bundle is the source of truth: `examples.rs` proves it validates (and
//! replays), so a skill block that matches it is a policy the CLI accepts.
//! To change an example, edit the bundle first, then copy it into the skill.

use std::path::{Path, PathBuf};

const MARKER_PREFIX: &str = "<!-- example-source:";

fn package_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("dogwood-docs has a parent dir")
        .to_path_buf()
}

fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Characters that can combine into one multi-character token: identifier
/// characters (`principal`, `in`) and operator characters (`==`, `::`, `&&`).
/// Whitespace between two characters of the same class is significant.
fn glue_class(c: char) -> Option<u8> {
    if is_ident_char(c) {
        Some(0)
    } else if "=<>!&|:+-*".contains(c) {
        Some(1)
    } else {
        None
    }
}

/// Drop `//` line comments and layout outside string literals. Whitespace
/// (including a line break) is kept as one space only where it separates two
/// characters that could otherwise fuse into one token, so `principal in X`
/// and `principalin X` differ, as do `a == b` and `a = = b`.
fn normalize(src: &str) -> String {
    let mut out = String::new();
    let mut pending_space = false;
    for line in src.lines() {
        let mut in_str = false;
        let mut escaped = false;
        let mut prev_slash = false;
        for c in line.chars() {
            if in_str {
                out.push(c);
                if escaped {
                    escaped = false;
                } else if c == '\\' {
                    escaped = true;
                } else if c == '"' {
                    in_str = false;
                }
                continue;
            }
            if c == '/' && prev_slash {
                out.pop();
                break;
            }
            prev_slash = c == '/';
            if c.is_whitespace() {
                pending_space = true;
                continue;
            }
            let fuses =
                glue_class(c).is_some_and(|k| out.chars().last().and_then(glue_class) == Some(k));
            if pending_space && fuses {
                out.push(' ');
            }
            pending_space = false;
            if c == '"' {
                in_str = true;
            }
            out.push(c);
        }
        pending_space = true;
    }
    out
}

/// Split normalized source into `;`-terminated statements (outside string
/// literals). The second value is any trailing text with no `;`.
fn statements(norm: &str) -> (Vec<&str>, &str) {
    let mut out = Vec::new();
    let mut start = 0;
    let mut in_str = false;
    let mut escaped = false;
    for (i, c) in norm.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_str = false;
            }
        } else if c == '"' {
            in_str = true;
        } else if c == ';' {
            out.push(norm[start..=i].trim_start());
            start = i + 1;
        }
    }
    (out, norm[start..].trim())
}

/// Strip leading `@key` / `@key("value")` annotations from a normalized
/// statement.
fn strip_annotations(mut s: &str) -> &str {
    while let Some(rest) = s.strip_prefix('@') {
        let key_len = rest.find(|c: char| !is_ident_char(c)).unwrap_or(rest.len());
        let mut tail = &rest[key_len..];
        if tail.starts_with('(') {
            let mut in_str = false;
            let mut escaped = false;
            let close = tail.char_indices().find(|&(_, c)| {
                if in_str {
                    if escaped {
                        escaped = false;
                    } else if c == '\\' {
                        escaped = true;
                    } else if c == '"' {
                        in_str = false;
                    }
                    false
                } else {
                    if c == '"' {
                        in_str = true;
                    }
                    c == ')'
                }
            });
            match close {
                Some((i, _)) => tail = &tail[i + 1..],
                None => return s,
            }
        }
        s = tail.trim_start();
    }
    s
}

/// Why a block does not match its bundle, or `None` if it does.
fn mismatch(bundle: &str, block: &str) -> Option<String> {
    let bundle_norm = normalize(bundle);
    let (bundle_stmts, _) = statements(&bundle_norm);
    let block_norm = normalize(block);
    let (block_stmts, rest) = statements(&block_norm);
    if !rest.is_empty() {
        return Some(format!(
            "ends with an incomplete statement (no `;`): `{rest}`"
        ));
    }
    for s in &block_stmts {
        let annotated = strip_annotations(s) != *s;
        let found = bundle_stmts
            .iter()
            .any(|t| t == s || (!annotated && strip_annotations(t) == *s));
        if !found {
            return Some(format!("statement is not in the bundle: `{s}`"));
        }
    }
    // The other direction: a block may not leave out a statement of a
    // multi-statement bundle (say, the `forbid` that narrows a `permit`).
    let block_rules: Vec<&str> = block_stmts.iter().map(|s| strip_annotations(s)).collect();
    if let Some(t) = bundle_stmts
        .iter()
        .find(|t| !block_rules.contains(&strip_annotations(t)))
    {
        return Some(format!("bundle statement is missing from the block: `{t}`"));
    }
    None
}

fn starts_policy(normalized: &str) -> bool {
    let s = strip_annotations(normalized);
    ["permit(", "forbid("].iter().any(|kw| s.starts_with(kw))
}

/// A block holds a policy if any statement, or any single line, starts with
/// `permit (` or `forbid (` after its annotations. The per-line check catches
/// a rule that follows unterminated text (a caption, a heredoc line), which
/// the statement split would merge into the rule's statement.
fn is_policy_block(body: &str) -> bool {
    let norm = normalize(body);
    let (stmts, rest) = statements(&norm);
    stmts.into_iter().chain([rest]).any(starts_policy)
        || body.lines().any(|l| starts_policy(&normalize(l)))
}

struct Block {
    line: usize,
    marker: Option<String>,
    body: String,
}

/// Fenced blocks (```` ``` ```` or `~~~`) in a markdown file, each with the
/// marker on the nearest non-blank line above its opening fence (if that line
/// is a marker).
fn blocks(md: &str) -> Vec<Block> {
    let lines: Vec<&str> = md.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let open = lines[i].trim_start();
        let fence_char = open.chars().next().filter(|c| *c == '`' || *c == '~');
        let fence_len = fence_char.map_or(0, |f| open.chars().take_while(|c| *c == f).count());
        if let (Some(f), 3..) = (fence_char, fence_len) {
            let fence: String = std::iter::repeat_n(f, fence_len).collect();
            let start = i;
            let mut body = Vec::new();
            i += 1;
            while i < lines.len() && !lines[i].trim_start().starts_with(&fence) {
                body.push(lines[i]);
                i += 1;
            }
            let marker = lines[..start]
                .iter()
                .rev()
                .find(|l| !l.trim().is_empty())
                .and_then(|l| {
                    l.trim()
                        .strip_prefix(MARKER_PREFIX)
                        .and_then(|r| r.strip_suffix("-->"))
                        .map(|r| r.trim().to_string())
                });
            out.push(Block {
                line: start + 1,
                marker,
                body: body.join("\n"),
            });
        }
        i += 1;
    }
    out
}

#[test]
fn skill_policy_examples_match_their_bundles() {
    let root = package_root();
    let skills = root.join(".claude").join("skills");
    assert!(
        skills.is_dir(),
        "no skills directory at {}; the check would verify nothing",
        skills.display()
    );
    let mut files: Vec<PathBuf> = std::fs::read_dir(&skills)
        .expect("read .claude/skills")
        .filter_map(|e| e.ok())
        .map(|e| e.path().join("SKILL.md"))
        .filter(|p| p.exists())
        .collect();
    files.sort();

    let docs = root.join("dogwood-docs");
    let mut checked = 0usize;
    let mut failures = Vec::new();
    for file in &files {
        let rel = file
            .strip_prefix(&root)
            .unwrap_or(file)
            .display()
            .to_string();
        let md = std::fs::read_to_string(file).expect("read SKILL.md");
        for b in blocks(&md).into_iter().filter(|b| is_policy_block(&b.body)) {
            let at = format!("{rel}:{}", b.line);
            let Some(src) = b.marker else {
                failures.push(format!(
                    "{at}: policy example has no `{MARKER_PREFIX} examples/<bundle>/policy.dw -->` \
                     marker on the line above its fence"
                ));
                continue;
            };
            let bundle = docs.join(&src);
            let Ok(policy) = std::fs::read_to_string(&bundle) else {
                failures.push(format!("{at}: marker names `{src}`, which does not exist"));
                continue;
            };
            checked += 1;
            if let Some(why) = mismatch(&policy, &b.body) {
                failures.push(format!(
                    "{at}: example has diverged from `dogwood-docs/{src}`: {why}. \
                     Copy the policy from the bundle into the skill.\n\
                     --- skill ---\n{}\n--- bundle ---\n{}",
                    b.body.trim_end(),
                    policy.trim_end()
                ));
            }
        }
    }

    eprintln!(
        "dogwood-docs: {checked} skill policy example(s) checked, {} failure(s)",
        failures.len()
    );
    assert!(
        failures.is_empty(),
        "{} skill example problem(s):\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
    assert!(
        checked > 0,
        "no skill policy examples were detected; block or marker parsing may be broken"
    );
}

#[test]
fn normalize_ignores_comments_and_layout_but_not_strings_or_word_breaks() {
    assert_eq!(normalize("a ( b ) // c\n  d;"), "a(b)d;");
    assert_eq!(normalize(r#"x == "http://y" // z"#), r#"x=="http://y""#);
    assert_ne!(normalize(r#"x == "a b""#), normalize(r#"x == "ab""#));
    assert_ne!(
        normalize(r#"Read"::request{}"#),
        normalize(r#"Read"::response{}"#)
    );
    assert_ne!(normalize("principal in X"), normalize("principalin X"));
    assert_eq!(
        normalize("principal\n    in X"),
        normalize("principal in X")
    );
    assert_ne!(normalize("a = = b"), normalize("a == b"));
    assert_ne!(normalize("A: :B"), normalize("A::B"));
    assert_eq!(normalize("a == b"), normalize("a==b"));
}

const BUNDLE: &str = r#"// Permit small share sales, but never for AMZN.
@id("sell_small_non_amzn")
permit ( principal, action == Drupe::Action::"SellShares", resource )
when   { context.input.shares < 100 }
unless { context.input.stock == "AMZN" };
"#;

#[test]
fn mismatch_requires_whole_statements() {
    // Exact copy, reflowed copy, and a copy without annotations all match.
    assert_eq!(mismatch(BUNDLE, BUNDLE), None);
    assert_eq!(
        mismatch(
            BUNDLE,
            "permit(principal, action == Drupe::Action::\"SellShares\", resource)\n\
             when { context.input.shares < 100 }\n\
             unless { context.input.stock == \"AMZN\" };"
        ),
        None
    );
    // A complete statement that drops a clause, or keeps only the scope,
    // fails the per-statement comparison.
    let not_in_bundle = |block: &str| {
        mismatch(BUNDLE, block).is_some_and(|why| why.starts_with("statement is not in the bundle"))
    };
    let dropped_unless = BUNDLE.replace("\nunless { context.input.stock == \"AMZN\" };", ";");
    assert!(not_in_bundle(&dropped_unless));
    assert!(not_in_bundle(
        "permit (principal, action == Drupe::Action::\"SellShares\", resource);"
    ));
    // A block cut off before its `;` fails as incomplete.
    let incomplete = |block: &str| {
        mismatch(BUNDLE, block)
            .is_some_and(|why| why.starts_with("ends with an incomplete statement"))
    };
    assert!(incomplete(BUNDLE.split("unless").next().unwrap()));
    assert!(incomplete("when { context.input.shares < 10"));
    // A changed operator or a different annotation fails.
    assert!(mismatch(BUNDLE, &BUNDLE.replace("< 100", "<= 100")).is_some());
    assert!(mismatch(BUNDLE, &BUNDLE.replace("sell_small_non_amzn", "other")).is_some());
}

#[test]
fn mismatch_requires_every_bundle_statement() {
    let pair = "@id(\"permit-sell\")\n\
                permit ( principal, action == Drupe::Action::\"SellShares\", resource );\n\
                @id(\"forbid-amzn\")\n\
                forbid ( principal, action == Drupe::Action::\"SellShares\", resource )\n\
                when { context.input.stock == \"AMZN\" };";
    assert_eq!(mismatch(pair, pair), None);
    let permit_only = pair.split("@id(\"forbid-amzn\")").next().unwrap();
    assert!(
        mismatch(pair, permit_only)
            .is_some_and(|why| why.starts_with("bundle statement is missing"))
    );
}

#[test]
fn detects_policies_after_unterminated_text() {
    for prefix in [
        "Before:",
        "$ cat > probe.dw <<'EOF'",
        "policy.dw:",
        "# policy.dw",
    ] {
        let body = format!("{prefix}\npermit ( principal, action, resource )\nwhen {{ x < 1 }};");
        assert!(is_policy_block(&body), "{prefix}");
    }
}

#[test]
fn detects_tilde_fences_and_one_line_annotated_policies() {
    let md = "~~~text\n@id(\"x\") permit (principal, action, resource);\n~~~\n";
    let found = blocks(md);
    assert_eq!(found.len(), 1);
    assert!(is_policy_block(&found[0].body));
    assert!(!is_policy_block(
        "Namespace::…::Action::\"Id\"::kind{ field: pattern }"
    ));
    assert!(!is_policy_block("// permit (x) in a comment only"));
}
