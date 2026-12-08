//! Lean 4 `Core.TranslationUnit` serializer.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

use super::ctype::parse_ctype_with;
use super::ir::{lean_str, lean_sym, CTy, FnDef, FnProto, GlobalDef};
use super::lower_tu::CoreConfig;

pub(super) fn emit_core_lean_tu(
    cfg: &CoreConfig,
    used_tags: &BTreeSet<String>,
    typedefs: &HashMap<String, CTy>,
    globals: &[GlobalDef],
    ext_protos: &BTreeMap<String, FnProto>,
    const_asserts: &BTreeMap<String, i128>,
    fns: &[FnDef],
) -> Result<String, String> {
    // Emit clean Lean 4 module importing ONLY `Core`
    let mut out = String::new();
    writeln!(out, "import Core\n").unwrap();
    writeln!(out, "/-!").unwrap();
    writeln!(out, "# Auto-translated Core-IR unit: `{}` (`{}`)", cfg.c_name, cfg.namespace).unwrap();
    writeln!(out, "Generated mechanically by `oss-proof c2lean --core`.").unwrap();
    writeln!(out, "Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.").unwrap();
    writeln!(out, "-/\n").unwrap();
    writeln!(out, "namespace {}\n", cfg.namespace).unwrap();
    writeln!(out, "open Core\n").unwrap();
    let max_init_depth = globals
        .iter()
        .filter_map(|g| g.init.as_ref().map(|i| i.max_depth()))
        .max()
        .unwrap_or(0);
    if max_init_depth >= 100 {
        let depth = (max_init_depth * 8).max(4096);
        writeln!(out, "set_option maxRecDepth {depth}\n").unwrap();
    }
    writeln!(out, "def {} : Core.TranslationUnit where", cfg.tu_name).unwrap();
    writeln!(out, "  tuId := {}", lean_str(&cfg.c_name)).unwrap();
    writeln!(out, "  cFile := {}", lean_str(&cfg.c_name)).unwrap();

    // includes
    let inc_items: Vec<String> = cfg.includes.iter().map(|h| lean_str(h)).collect();
    writeln!(out, "  includes := [{}]", inc_items.join(", ")).unwrap();

    // tags (RecordLayouts for _Static_assert checks)
    let mut tag_entries = Vec::new();
    for tag in used_tags {
        if tag == "__va_list_tag" {
            continue;
        }
        if let Some(lay) = cfg.layouts.get(tag) {
            let mut f_strs = Vec::with_capacity(lay.fields.len());
            for f in &lay.fields {
                let bo = match f.bit_offset {
                    Some((start, width)) => format!("some ({start}, {width})"),
                    None => "none".to_string(),
                };
                let fty = parse_ctype_with(&f.raw_ty, typedefs)?;
                f_strs.push(format!(
                    "{{ name := {}, offset := {}, ty := {}, bitOffset? := {} }}",
                    lean_str(&f.name),
                    f.offset,
                    fty.to_lean(),
                    bo
                ));
            }
            let is_union = lay.is_union || matches!(typedefs.get(&lay.tag), Some(CTy::Union(_)));
            tag_entries.push(format!(
                "    {{ tag := {}, isUnion := {}, size := {}, align := {}, fields := [{}] }}",
                lean_str(&lay.tag),
                if is_union { "true" } else { "false" },
                lay.size,
                lay.align,
                f_strs.join(", ")
            ));
        }
    }
    if tag_entries.is_empty() {
        writeln!(out, "  tags := []").unwrap();
    } else {
        writeln!(out, "  tags := [\n{}\n  ]", tag_entries.join(",\n")).unwrap();
    }

    // globals
    if globals.is_empty() {
        writeln!(out, "  globals := []").unwrap();
    } else {
        writeln!(out, "  globals := [").unwrap();
        for (idx, g) in globals.iter().enumerate() {
            let comma = if idx + 1 < globals.len() { "," } else { "" };
            let tu = if g.is_static { Some(cfg.c_name.as_str()) } else { None };
            let init_field = match &g.init {
                None => String::new(),
                Some(gi) => format!(", init? := some {}", gi.to_lean()),
            };
            writeln!(
                out,
                "    {{ sym := {}, ty := {}, isConst := {}{} }}{comma}",
                lean_sym(tu, &g.name),
                g.ty.to_lean(),
                if g.is_const { "true" } else { "false" },
                init_field
            )
            .unwrap();
        }
        writeln!(out, "  ]").unwrap();
    }

    // extProtos
    if ext_protos.is_empty() {
        writeln!(out, "  extProtos := []").unwrap();
    } else {
        writeln!(out, "  extProtos := [").unwrap();
        let len = ext_protos.len();
        for (idx, p) in ext_protos.values().enumerate() {
            let comma = if idx + 1 < len { "," } else { "" };
            let ps: Vec<String> = p.params.iter().map(|t| t.to_lean()).collect();
            writeln!(
                out,
                "    {{ sym := {}, retTy := {}, params := [{}], variadic := {} }}{comma}",
                lean_sym(None, &p.name),
                p.ret_ty.to_lean(),
                ps.join(", "),
                if p.variadic { "true" } else { "false" }
            )
            .unwrap();
        }
        writeln!(out, "  ]").unwrap();
    }

    // constAsserts
    if const_asserts.is_empty() {
        writeln!(out, "  constAsserts := []").unwrap();
    } else {
        let items: Vec<String> = const_asserts
            .iter()
            .map(|(k, v)| format!("({}, ({v} : Int))", lean_str(k)))
            .collect();
        writeln!(out, "  constAsserts := [{}]", items.join(", ")).unwrap();
    }

    // fns
    if fns.is_empty() {
        writeln!(out, "  fns := []").unwrap();
    } else {
        writeln!(out, "  fns := [").unwrap();
        for (idx, f) in fns.iter().enumerate() {
            let comma = if idx + 1 < fns.len() { "," } else { "" };
            let tu = if f.is_static { Some(cfg.c_name.as_str()) } else { None };
            let ps: Vec<String> = f
                .params
                .iter()
                .map(|(n, t)| format!("({}, {})", lean_str(n), t.to_lean()))
                .collect();
            let ls: Vec<String> = f
                .locals
                .iter()
                .map(|l| {
                    format!(
                        "{{ name := {}, ty := {}, isAddressTaken := {} }}",
                        lean_str(&l.name),
                        l.ty.to_lean(),
                        if l.is_address_taken { "true" } else { "false" }
                    )
                })
                .collect();
            writeln!(out, "    {{").unwrap();
            writeln!(out, "      sym := {}", lean_sym(tu, &f.name)).unwrap();
            writeln!(out, "      retTy := {}", f.ret_ty.to_lean()).unwrap();
            writeln!(out, "      params := [{}]", ps.join(", ")).unwrap();
            writeln!(out, "      variadic := {}", if f.variadic { "true" } else { "false" }).unwrap();
            writeln!(out, "      locals := [{}]", ls.join(", ")).unwrap();
            writeln!(out, "      body := {}", f.body.to_lean(8)).unwrap();
            writeln!(out, "    }}{comma}").unwrap();
        }
        writeln!(out, "  ]").unwrap();
    }

    writeln!(out, "\nend {}", cfg.namespace).unwrap();
    Ok(out)
}
