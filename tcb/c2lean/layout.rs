//! Clang `#include` and target record-layout (`-fdump-record-layouts`) extraction.

use std::collections::HashMap;
use std::path::Path;
use std::process::Command;

use super::ir::{InitSlot, RecordField, RecordLayout};

/// Extract top-level active `#include` directives from `c_file` using `clang -E -dI`.
pub fn extract_active_includes(
    clang: &str,
    extra: &[String],
    c_file: &str,
) -> Result<Vec<String>, String> {
    let out = Command::new(clang)
        .args(extra)
        .args(["-E", "-dI", c_file])
        .output()
        .map_err(|e| format!("failed to run clang -E -dI: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "clang -E -dI failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let c_base = Path::new(c_file)
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| c_file.to_string());
    let text = String::from_utf8_lossy(&out.stdout);
    let mut in_main = false;
    let mut includes = Vec::new();
    for line in text.lines() {
        if line.starts_with("# ") && line.contains('"') {
            in_main = line.contains(&format!("/{c_base}\"")) || line.contains(&format!("\"{c_base}\""));
        } else if in_main {
            if let Some(rest) = line.strip_prefix("#include ") {
                let hdr = rest
                    .split("/*")
                    .next()
                    .unwrap_or(rest)
                    .trim()
                    .to_string();
                if !hdr.is_empty() && !includes.contains(&hdr) {
                    includes.push(hdr);
                }
            }
        }
    }
    Ok(includes)
}

/// Extract exact LP64 record layouts via `clang -Xclang -fdump-record-layouts -fsyntax-only`.
pub fn extract_record_layouts(
    clang: &str,
    extra: &[String],
    c_file: &str,
) -> Result<HashMap<String, RecordLayout>, String> {
    let out = Command::new(clang)
        .args(extra)
        .args(["-Xclang", "-fdump-record-layouts", "-c", c_file, "-o", "/dev/null"])
        .output()
        .map_err(|e| format!("could not run `{clang}` for the record layouts: {e}"))?;
    // The exit status is not checked: the layouts are printed during semantic analysis, which
    // `load_ast` has already seen succeed with the same flags, and Clang can still fail later
    // in code generation (an `alias` whose target another unit defines) with the dump complete.
    let text = String::from_utf8_lossy(&out.stdout);
    parse_record_layouts(&text)
}


/// Sanitize Clang anonymous/unnamed record tags into deterministic Lean-safe identifiers.
///
/// Clang formats anonymous/unnamed record tags inconsistently with or without an enclosing
/// `Outer::` scope prefix (`struct S::(unnamed at f.c:7:3)` vs
/// `struct (unnamed struct at f.c:7:3)`). Canonicalize purely by source location
/// (sanitized file basename + line + col) so layout headers and field references always
/// match while anonymous records at the same line:col in different headers stay distinct.
/// Example: `Outer::(unnamed at include/state.h:105:3)` -> `__anon_state_h_105_3`.
pub fn sanitize_record_tag(raw: &str) -> String {
    let trimmed = raw.trim();
    if !trimmed.contains('(') && !trimmed.contains(':') && !trimmed.contains(' ') {
        return trimmed.to_string();
    }
    // Extract trailing `(... at FILE:LINE:COL)` or `(...:LINE:COL)` numbers, dropping any
    // inconsistent `Outer::` prefix.
    if let Some((_, paren_rest)) = trimmed.rsplit_once('(') {
        let inside = paren_rest.trim_end_matches(')');
        let mut parts = inside.rsplit(':');
        let col = parts.next().and_then(|s| s.trim().parse::<usize>().ok());
        let line = parts.next().and_then(|s| s.trim().parse::<usize>().ok());
        if let (Some(l), Some(c)) = (line, col) {
            let file_stem = inside
                .split_once(" at ")
                .map(|(_, loc)| {
                    let path_part = loc
                        .rsplit_once(':')
                        .and_then(|(rest, _)| rest.rsplit_once(':'))
                        .map(|(p, _)| p)
                        .unwrap_or("");
                    let base = path_part.rsplit(['/', '\\']).next().unwrap_or("").trim();
                    let clean: String = base
                        .chars()
                        .map(|ch| {
                            if ch.is_ascii_alphanumeric() || ch == '_' {
                                ch
                            } else {
                                '_'
                            }
                        })
                        .collect();
                    clean.trim_matches('_').to_string()
                })
                .unwrap_or_default();
            if file_stem.is_empty() {
                return format!("__anon_{l}_{c}");
            }
            return format!("__anon_{file_stem}_{l}_{c}");
        }
    }
    let clean: String = trimmed
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    format!("__anon_{clean}")
}

/// Parse Clang's `-fdump-record-layouts` output into layouts keyed by record tag.
///
/// Layouts are found by tag alone, so one tag must name one record in a translation unit. C
/// allows a block to declare a different `struct S` that hides the file-scope one (C17 6.2.1p4,
/// 6.7.2.3p4); two such records with different layouts are an error here, not "the last wins".
pub fn parse_record_layouts(dump: &str) -> Result<HashMap<String, RecordLayout>, String> {
    let mut map: HashMap<String, RecordLayout> = HashMap::new();
    let lines: Vec<&str> = dump.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        if !lines[i].starts_with("*** Dumping AST Record Layout") {
            i += 1;
            continue;
        }
        i += 1;
        if i >= lines.len() {
            break;
        }
        let header = lines[i];
        let Some((_, rhs)) = header.split_once('|') else {
            continue;
        };
        let hdr_trim = rhs.trim();
        let (is_union, raw_tag) = if let Some(t) = hdr_trim.strip_prefix("struct ") {
            (false, t.trim())
        } else if let Some(t) = hdr_trim.strip_prefix("union ") {
            (true, t.trim())
        } else if !hdr_trim.is_empty() && !hdr_trim.contains(' ') && !hdr_trim.starts_with('[') {
            (false, hdr_trim)
        } else {
            i += 1;
            continue;
        };
        let tag = sanitize_record_tag(raw_tag);
        let mut fields = Vec::new();
        let mut size = 0usize;
        let mut align = 1usize;
        let mut anon_stack: Vec<(usize, bool, Vec<InitSlot>)> = Vec::new();
        let mut root_slots: Vec<InitSlot> = Vec::new();
        i += 1;
        while i < lines.len() && !lines[i].trim().is_empty() && !lines[i].starts_with("*** ") {
            let line = lines[i];
            if let Some((lhs, rhs)) = line.split_once('|') {
                let rhs_trim = rhs.trim();
                if rhs_trim.starts_with("[sizeof=") {
                    if let Some(s) = rhs_trim
                        .strip_prefix("[sizeof=")
                        .and_then(|r| r.split(',').next())
                    {
                        size = s.trim().parse().unwrap_or(0);
                    }
                    if let Some(a) = rhs_trim.split("align=").nth(1) {
                        align = a.trim_end_matches(']').trim().parse().unwrap_or(1);
                    }
                } else {
                    let indent = rhs.len() - rhs.trim_start_matches(' ').len();
                    while anon_stack.last().is_some_and(|(p, _, _)| indent <= *p) {
                        let (_, iu, sl) = anon_stack.pop().unwrap();
                        let node = InitSlot::AnonRecord {
                            is_union: iu,
                            slots: sl,
                        };
                        if let Some((_, _, parent)) = anon_stack.last_mut() {
                            parent.push(node);
                        } else {
                            root_slots.push(node);
                        }
                    }
                    let is_visible = indent == 3
                        || anon_stack.last().is_some_and(|(p, _, _)| indent == p + 2);
                    if is_visible {
                        let is_anon = rhs_trim.ends_with(')')
                            && (rhs_trim.contains("(unnamed at ")
                                || rhs_trim.contains("(anonymous at "));
                        if is_anon {
                            let anon_is_union = rhs_trim.starts_with("union ");
                            anon_stack.push((indent, anon_is_union, Vec::new()));
                        } else {
                            let lhs_trim = lhs.trim();
                            let (off_str, bit_offset) = if let Some((o, bits)) = lhs_trim.split_once(':') {
                                let bits = bits.trim();
                                let bo = if let Some((s, e)) = bits.split_once('-') {
                                    let (Ok(start), Ok(end)) = (s.trim().parse::<usize>(), e.trim().parse::<usize>()) else {
                                        i += 1;
                                        continue;
                                    };
                                    if end < start {
                                        i += 1;
                                        continue;
                                    }
                                    Some((start, end - start + 1))
                                } else {
                                    let Ok(start) = bits.parse::<usize>() else {
                                        i += 1;
                                        continue;
                                    };
                                    Some((start, 1))
                                };
                                (o.trim(), bo)
                            } else {
                                (lhs_trim, None)
                            };
                            if bit_offset.is_some() && rhs.ends_with(' ') {
                                i += 1;
                                continue;
                            }
                            if let Ok(offset) = off_str.parse::<usize>() {
                                if let Some((ty_str, fname)) = split_field_decl(rhs_trim) {
                                    if !fname.is_empty()
                                        && !fname.contains('(')
                                        && !fname.contains(')')
                                        && !fname.contains(':')
                                    {
                                        let fidx = fields.len();
                                        fields.push(RecordField {
                                            name: fname,
                                            offset,
                                            raw_ty: ty_str,
                                            bit_offset,
                                        });
                                        if let Some((_, _, parent)) = anon_stack.last_mut() {
                                            parent.push(InitSlot::Field(fidx));
                                        } else {
                                            root_slots.push(InitSlot::Field(fidx));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        while let Some((_, iu, sl)) = anon_stack.pop() {
            let node = InitSlot::AnonRecord {
                is_union: iu,
                slots: sl,
            };
            if let Some((_, _, parent)) = anon_stack.last_mut() {
                parent.push(node);
            } else {
                root_slots.push(node);
            }
        }
        if size > 0 {
            if let Some(old) = map.get(&tag) {
                // The members of a union are found by name, never by position, so two unions
                // that list the same members in another order are one layout (the type-punning
                // macros of musl's libm expand to such pairs at one source position).
                let same = |a: &RecordField, b: &RecordField| {
                    a.name == b.name && a.offset == b.offset && a.raw_ty == b.raw_ty && a.bit_offset == b.bit_offset
                };
                let same_fields = old.fields.len() == fields.len()
                    && if is_union {
                        old.fields.iter().all(|a| fields.iter().any(|b| same(a, b)))
                    } else {
                        old.fields.iter().zip(&fields).all(|(a, b)| same(a, b))
                    };
                if old.is_union != is_union || old.size != size || old.align != align || !same_fields {
                    return Err(format!(
                        "record tag `{tag}` names two records with different layouts in one \
                         translation unit (a block-scope redeclaration): not supported"
                    ));
                }
            }
            map.insert(
                tag.clone(),
                RecordLayout {
                    tag,
                    is_union,
                    size,
                    align,
                    fields,
                    init_tree: root_slots,
                },
            );
        }
    }
    Ok(map)
}

pub(super) fn split_field_decl(s: &str) -> Option<(String, String)> {
    // Handles `struct list_node * first`, `char data[16]`, `unsigned short ws_col`,
    // `int (*fn)(int)`, and Clang's layout dump format `int (*)(int) fn`.
    let s = s.trim();
    if let Some(pidx) = s.find("(*") {
        let start = pidx + 2;
        let end = s[start..].find(')')? + start;
        let inside = s[start..end].trim();
        let is_ident = !inside.is_empty()
            && inside != "const"
            && inside
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_');
        if is_ident {
            let name = inside.to_string();
            let ty = format!("{}(*){}", &s[..pidx], &s[end + 1..]);
            return Some((ty, name));
        }
        // Clang record layout prints `int (*)(int) fn` with field name after trailing space
        let last_space = s.rfind(' ')?;
        let left = s[..last_space].trim();
        let right = s[last_space + 1..].trim();
        if !right.is_empty() && !right.contains(')') {
            return Some((left.to_string(), right.to_string()));
        }
    }
    let last_space = s.rfind(' ')?;
    let (left, right) = (&s[..last_space], &s[last_space + 1..]);
    if let Some(bracket) = right.find('[') {
        let name = right[..bracket].to_string();
        let dims = &right[bracket..];
        Some((format!("{left} {dims}"), name))
    } else {
        let fname = right.trim();
        if matches!(
            fname,
            "int" | "char" | "short" | "long" | "signed" | "unsigned" | "_Bool" | "bool" | "void" | "float" | "double"
        ) {
            return None;
        }
        Some((left.trim().to_string(), fname.to_string()))
    }
}
