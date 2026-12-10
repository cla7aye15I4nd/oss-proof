//! Unit tests for `oss-proof c2lean` (`Core.IR` Lean & JSON backend).

use std::io::Cursor;

use super::clang_ast::{
    const_int, declarations_with_sources, fold_initialisers, load_ast_from_reader,
    scan_preprocessed_asm, scan_preprocessed_offsetofs_with_locs,
};
use super::emit_core::{self, CoreConfig};
use super::json::{parse_str, JsonValue};

#[test]
fn test_json_preserves_insertion_order_and_escapes() {
    let input = r#"{"z": 1, "a": "hello\n\"world\"\u0041\uD83D\uDE00", "m": [true, false, null, -42, 18446744073709551615]}"#;
    let val = parse_str(input).expect("parse valid JSON");
    let obj = val.as_object().expect("object");
    let keys: Vec<&str> = obj.iter().map(|(k, _)| k.as_str()).collect();
    assert_eq!(keys, vec!["z", "a", "m"]);
    assert_eq!(val.get_str("a"), Some("hello\n\"world\"A😀"));
    let arr = val.get_array("m").unwrap();
    assert_eq!(arr[0], JsonValue::Bool(true));
    assert_eq!(arr[1], JsonValue::Bool(false));
    assert_eq!(arr[2], JsonValue::Null);
    assert_eq!(arr[3], JsonValue::Int(-42));
    assert_eq!(arr[4], JsonValue::UInt(u64::MAX));
}

#[test]
fn test_json_deeply_nested_iterative_no_stack_overflow() {
    let depth = 5000;
    let mut s = String::with_capacity(depth * 2 + 1);
    for _ in 0..depth {
        s.push('[');
    }
    s.push('1');
    for _ in 0..depth {
        s.push(']');
    }
    let val = parse_str(&s).expect("deep JSON parses iteratively");
    let mut cur = &val;
    for _ in 0..depth {
        cur = &cur.as_array().unwrap()[0];
    }
    assert_eq!(cur, &JsonValue::Int(1));
}

#[test]
fn test_load_ast_from_reader_and_source_tracking() {
    let dump = r#"{
  "id": "0x1",
  "kind": "TranslationUnitDecl",
  "inner": [
    {
      "id": "0x2",
      "kind": "FunctionDecl",
      "loc": { "file": "a.c", "line": 1 },
      "name": "foo"
    },
    {
      "id": "0x3",
      "kind": "FunctionDecl",
      "loc": { "line": 5 },
      "name": "bar"
    }
  ]
}
"#;
    let mut cursor = Cursor::new(dump.as_bytes());
    let ast = load_ast_from_reader(&mut cursor).expect("stream parse");
    let pairs = declarations_with_sources(&ast);
    assert_eq!(pairs.len(), 2);
    assert_eq!(pairs[0].1.as_deref(), Some("a.c"));
    assert_eq!(pairs[1].1.as_deref(), Some("a.c"));
}

#[test]
fn test_const_int_and_fold_initialisers() {
    let expr = parse_str(
        r#"{
            "kind": "BinaryOperator",
            "opcode": "+",
            "type": { "qualType": "int" },
            "inner": [
                { "kind": "IntegerLiteral", "type": { "qualType": "int" }, "value": "10" },
                { "kind": "BinaryOperator", "opcode": "*", "type": { "qualType": "int" },
                  "inner": [
                    { "kind": "IntegerLiteral", "type": { "qualType": "int" }, "value": "3" },
                    { "kind": "IntegerLiteral", "type": { "qualType": "int" }, "value": "4" }
                  ]
                }
            ]
        }"#,
    )
    .unwrap();
    assert_eq!(const_int(&expr), Some(22));

    let mut deep = parse_str(r#"{"kind":"IntegerLiteral","type":{"qualType":"int"},"value":"1"}"#).unwrap();
    for _ in 0..20 {
        deep = JsonValue::Object(vec![
            ("kind".into(), JsonValue::Str("UnaryOperator".into())),
            ("opcode".into(), JsonValue::Str("+".into())),
            (
                "type".into(),
                JsonValue::Object(vec![("qualType".into(), JsonValue::Str("int".into()))]),
            ),
            ("inner".into(), JsonValue::Array(vec![deep])),
        ]);
    }
    let mut init = JsonValue::Object(vec![
        ("kind".into(), JsonValue::Str("InitListExpr".into())),
        ("inner".into(), JsonValue::Array(vec![deep])),
    ]);
    let mut notes = 0;
    fold_initialisers(&mut init, &mut notes);
    assert_eq!(notes, 1);
    let inner = init.get_array("inner").unwrap();
    assert_eq!(inner[0].get_str("kind"), Some("IntegerLiteral"));
    assert_eq!(inner[0].get_str("value"), Some("1"));
}

#[test]
fn test_parse_offsetof_from_preprocessed() {
    let pre = "# 10 \"demo.c\"\nsize_t x = __builtin_offsetof(struct  Foo, bar . baz[0]);\n";
    let entries = scan_preprocessed_offsetofs_with_locs(pre);
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].1, 10);
    assert_eq!(
        entries[0].2,
        Some(("struct Foo".to_string(), "bar.baz".to_string()))
    );
}

#[test]
fn test_lean_unit_raises_recursion_depth_only_for_long_lists() {
    use super::emit_lean::{longest_json_array, wrap_core_json_as_lean};
    assert_eq!(longest_json_array("{\"a\":[1,[2,3,4],{\"k\":[],\"s\":\"x,]\\\"[,,\"}],\"b\":[]}"), 3);
    assert_eq!(longest_json_array("[[],[ ]]"), 2);
    let small = format!("{{\"tuId\":\"t.c\",\"xs\":[{}]}}", vec!["1"; 4096].join(","));
    let unit = wrap_core_json_as_lean(&small, "t.c", "T.U", "tu");
    assert!(!unit.contains("maxRecDepth"));
    let big = format!("{{\"tuId\":\"t.c\",\"xs\":[{}]}}", vec!["1"; 5000].join(","));
    let unit = wrap_core_json_as_lean(&big, "t.c", "T.U", "tu");
    assert!(unit.contains("namespace T.U\n\nset_option maxRecDepth 11024 in\ncore_tu tu r###\"{\"tuId\""));
}

#[test]
fn test_scan_preprocessed_asm_no_op_only_for_empty_template_without_outputs() {
    let pre = "# 7 \"z.c\"\n\
        void z(void *b, unsigned long n) {\n\
        __asm__ __volatile__ (\"\" : : \"m\" (*(char (*)[n]) b) :);\n\
        asm volatile (\"\" \"\" : : \"r\"(b) : \"memory\");\n\
        __asm__(\"\");\n\
        __asm__ (\"nop\" : : \"r\"(b));\n\
        __asm__ (\"\" : \"=r\"(n) : \"r\"(b));\n\
        const char *s = \"asm (\\\"\\\")\";\n\
        }\n\
        extern int f(void) __asm__ (\"g\");\n";
    let found = scan_preprocessed_asm(pre);
    let flags: Vec<(u64, bool)> = found.iter().map(|(_, l, n)| (*l, *n)).collect();
    assert_eq!(
        flags,
        vec![(8, true), (9, true), (10, true), (11, false), (12, false), (15, false)]
    );
    assert!(found.iter().all(|(f, _, _)| f.ends_with("z.c")));
}

#[test]
fn test_parse_flags_make() {
    let tmp = std::env::temp_dir().join(format!("c2lean_flags_make_{}.make", std::process::id()));
    std::fs::write(
        &tmp,
        "C_DEFINES = -DHAVE_CONFIG_H -DAPP_STATICLIB\n\
         C_INCLUDES = -I/tmp/inc\n\
         C_FLAGS = -O2 -std=gnu99 -Wall -fPIC -m64\n",
    )
    .unwrap();
    let flags = super::parse_flags_make(&tmp).unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert_eq!(
        flags,
        vec![
            "-DHAVE_CONFIG_H",
            "-DAPP_STATICLIB",
            "-I/tmp/inc",
            "-O2",
            "-std=gnu99",
            "-fPIC",
            "-m64"
        ]
    );
}

#[test]
fn test_emit_core_lean_and_json_end_to_end() {
    if !std::path::Path::new("/usr/bin/clang").exists() {
        return;
    }
    let tmp = std::env::temp_dir().join(format!("c2lean_core_e2e_{}.c", std::process::id()));
    std::fs::write(
        &tmp,
        "struct Pair { int a; int b; };\n\
         int add_pair(struct Pair p) { return p.a + p.b; }\n\
         int main(void) { struct Pair p = { 19, 23 }; return add_pair(p); }\n",
    )
    .unwrap();
    let path_str = tmp.to_string_lossy().into_owned();
    let ast = super::clang_ast::load_ast("/usr/bin/clang", &["-Wno-everything".into()], &path_str).unwrap();
    let layouts = emit_core::extract_record_layouts("/usr/bin/clang", &["-Wno-everything".into()], &path_str);
    let offsetofs = super::clang_ast::offsetof_args("/usr/bin/clang", &["-Wno-everything".into()], &path_str, &ast);

    let lean_out = emit_core::translate_to_core_lean(
        &ast,
        &CoreConfig {
            source_name: path_str.clone(),
            namespace: "Test.E2E".into(),
            tu_name: "tu".into(),
            c_name: "e2e.c".into(),
            includes: vec![],
            layouts: layouts.clone(),
            offsetofs: offsetofs.clone(),
            emit_json: false,
        },
    )
    .unwrap();
    assert!(lean_out.contains("namespace Test.E2E"));
    assert!(lean_out.contains("import CoreLoader"));
    assert!(lean_out.contains("core_tu tu r###\""));
    assert!(lean_out.contains("add_pair"));
    assert!(lean_out.contains("main"));

    let json_out = emit_core::translate_to_core_lean(
        &ast,
        &CoreConfig {
            source_name: path_str,
            namespace: "Test.E2E".into(),
            tu_name: "tu".into(),
            c_name: "e2e.c".into(),
            includes: vec![],
            layouts,
            offsetofs,
            emit_json: true,
        },
    )
    .unwrap();
    let parsed = parse_str(&json_out).expect("valid core-json");
    assert_eq!(parsed.get_str("cFile"), Some("e2e.c"));
    assert_eq!(parsed.get_array("fns").unwrap().len(), 2);

    let _ = std::fs::remove_file(&tmp);
}

#[test]
fn test_attribute_noreturn_tentative_global_and_scoped_enum() {
    if !std::path::Path::new("/usr/bin/clang").exists() {
        return;
    }
    let tmp = std::env::temp_dir().join(format!("c2lean_reg_{}.c", std::process::id()));
    std::fs::write(
        &tmp,
        "extern void abort(void) __attribute__((noreturn));\n\
         int g;\n\
         enum { E = 40 };\n\
         int main(void) {\n\
           int r = 0;\n\
           { enum { E = 2 }; r = E; }\n\
           if (r == 99) abort();\n\
           return r + E + g;\n\
         }\n\
         int g = 13;\n",
    )
    .unwrap();
    let path_str = tmp.to_string_lossy().into_owned();
    let ast = super::clang_ast::load_ast("/usr/bin/clang", &["-Wno-everything".into()], &path_str).unwrap();
    let layouts = emit_core::extract_record_layouts("/usr/bin/clang", &["-Wno-everything".into()], &path_str);
    let offsetofs = super::clang_ast::offsetof_args("/usr/bin/clang", &["-Wno-everything".into()], &path_str, &ast);
    let json_out = emit_core::translate_to_core_lean(
        &ast,
        &CoreConfig {
            source_name: path_str,
            namespace: "Test.Reg".into(),
            tu_name: "tu".into(),
            c_name: "reg.c".into(),
            includes: vec![],
            layouts,
            offsetofs,
            emit_json: true,
        },
    )
    .unwrap();
    let _ = std::fs::remove_file(&tmp);
    let parsed = parse_str(&json_out).expect("valid json");
    // abort must have void return and 0 params, NOT i32(i32)
    let ext_protos = parsed.get_array("extProtos").unwrap();
    let abort_proto = ext_protos
        .iter()
        .find(|p| p.as_array().and_then(|a| a.first()).and_then(|s| s.as_array()).and_then(|s| s.get(1)).and_then(|n| n.as_str()) == Some("abort"))
        .expect("abort extProto");
    let ap = abort_proto.as_array().unwrap();
    assert_eq!(ap[1], JsonValue::Array(vec![JsonValue::Str("void".into())]));
    assert_eq!(ap[2].as_array().unwrap().len(), 0);
    // global `g` must be merged into 1 entry with initializer 13
    let globals = parsed.get_array("globals").unwrap();
    assert_eq!(globals.len(), 1);
    assert!(json_out.contains("\"13\""));
    // Both scoped enum constants 2 and 40 must appear in main's body
    assert!(json_out.contains("\"2\""));
    assert!(json_out.contains("\"40\""));
}

/// Translate C source `src` to compact Core-IR JSON. `None` when Clang is not installed.
fn core_json_of(tag: &str, src: &str) -> Option<String> {
    if !std::path::Path::new("/usr/bin/clang").exists() {
        return None;
    }
    let tmp = std::env::temp_dir().join(format!("c2lean_{tag}_{}.c", std::process::id()));
    std::fs::write(&tmp, src).unwrap();
    let path_str = tmp.to_string_lossy().into_owned();
    let ast = super::clang_ast::load_ast("/usr/bin/clang", &["-Wno-everything".into()], &path_str).unwrap();
    let layouts = emit_core::extract_record_layouts("/usr/bin/clang", &["-Wno-everything".into()], &path_str);
    let offsetofs = super::clang_ast::offsetof_args("/usr/bin/clang", &["-Wno-everything".into()], &path_str, &ast);
    let out = emit_core::translate_to_core_lean(
        &ast,
        &CoreConfig {
            source_name: path_str,
            namespace: "Test.Agg".into(),
            tu_name: "tu".into(),
            c_name: format!("{tag}.c"),
            includes: vec![],
            layouts,
            offsetofs,
            emit_json: true,
        },
    );
    let _ = std::fs::remove_file(&tmp);
    Some(out.unwrap())
}

/// The compact JSON text of the function named `name` in the translation unit `json`.
fn fn_json<'a>(json: &'a str, name: &str) -> &'a str {
    let start = json
        .find(&format!("\"{name}\"],\"retTy\""))
        .unwrap_or_else(|| panic!("function `{name}` not translated"));
    let len = json[start..].find("},{\"sym\"").unwrap_or(json.len() - start);
    &json[start..start + len]
}

#[test]
fn test_struct_and_union_params_are_spilled_to_stack_locals() {
    let Some(json) = core_json_of(
        "agg_param",
        "struct P { int a; int b; };\n\
         union U { int i; float f; };\n\
         int get(struct P p) { return p.b; }\n\
         int fwd(struct P q) { return get(q); }\n\
         int uni(union U u) { return u.i; }\n\
         int sc(int x) { int *px = &x; return *px; }\n\
         int main(void) { struct P p = { 1, 2 }; union U u; u.i = 3; return fwd(p) + uni(u) + sc(4); }\n",
    ) else {
        return;
    };
    // A struct parameter becomes a register parameter stored into an address-taken local of the
    // original name, exactly like the scalar `x` of `sc`.
    let get = fn_json(&json, "get");
    assert!(get.contains(r#""params":[["__param_p",["struct","P"]]]"#), "{get}");
    assert!(get.contains(r#"["p",["struct","P"],true]"#), "{get}");
    assert!(
        get.contains(
            r#"["store",["addrOfLocal","p",["struct","P"]],["struct","P"],["var","__param_p",["struct","P"]]]"#
        ),
        "{get}"
    );
    // A struct parameter that is only passed on is spilled too, and read back by a `load`.
    let fwd = fn_json(&json, "fwd");
    assert!(fwd.contains(r#""params":[["__param_q",["struct","P"]]]"#), "{fwd}");
    assert!(
        fwd.contains(r#"["load","__t0",["addrOfLocal","q",["struct","P"]],["struct","P"]]"#),
        "{fwd}"
    );
    assert!(!fwd.contains(r#"["var","q","#), "{fwd}");
    let uni = fn_json(&json, "uni");
    assert!(
        uni.contains(
            r#"["store",["addrOfLocal","u",["union","U"]],["union","U"],["var","__param_u",["union","U"]]]"#
        ),
        "{uni}"
    );
    let sc = fn_json(&json, "sc");
    assert!(
        sc.contains(
            r#"["store",["addrOfLocal","x",["int","i32"]],["int","i32"],["var","__param_x",["int","i32"]]]"#
        ),
        "{sc}"
    );
}

#[test]
fn test_struct_rvalues_are_values_not_pointers() {
    let Some(json) = core_json_of(
        "agg_rvalue",
        "struct P { int a; int b; };\n\
         struct P mk(int a, int b) { struct P p; p.a = a; p.b = b; return p; }\n\
         int member_of_call(void) { return mk(3, 4).b; }\n\
         void copy_call(struct P *d) { *d = mk(5, 6); }\n\
         struct P lit(void) { return (struct P){ 7, 8 }; }\n\
         int assign_value(struct P *d, struct P *s) { return (*d = *s).a; }\n\
         void assign_stmt(struct P *d, struct P *s) { *d = *s; }\n\
         struct P cond(int c, struct P *x, struct P *y) { return c ? *x : *y; }\n\
         int main(void) { struct P a = mk(1, 2), b; assign_stmt(&b, &a); copy_call(&b);\n\
           return member_of_call() + lit().a + assign_value(&b, &a) + cond(1, &a, &b).b; }\n",
    ) else {
        return;
    };
    let p = r#"["struct","P"]"#;
    // The struct a call returns is stored as a value; it is never used as the source pointer
    // of a `memmove`.
    for name in ["member_of_call", "copy_call", "lit", "assign_value", "assign_stmt", "cond", "main"] {
        let f = fn_json(&json, name);
        assert!(!f.contains(&format!(r#"["cast",["ptr",["const",["void"]]],["var","__t"#)), "{name}: {f}");
    }
    let member = fn_json(&json, "member_of_call");
    assert!(
        member.contains(&format!(r#"["store",["addrOfLocal","__t0",{p}],{p},["var","__t1",{p}]]"#)),
        "{member}"
    );
    let copy = fn_json(&json, "copy_call");
    assert!(
        copy.contains(&format!(r#"["store",["var","d",["ptr",{p}]],{p},["var","__t0",{p}]]"#)),
        "{copy}"
    );
    // A compound literal used as a value is read out of its unnamed object.
    let lit = fn_json(&json, "lit");
    assert!(lit.contains(&format!(r#"["load","__t1",["addrOfLocal","__t0",{p}],{p}]"#)), "{lit}");
    assert!(lit.contains(&format!(r#"["return",["var","__t1",{p}]]"#)), "{lit}");
    // The value of a struct assignment is the value of the left operand after the assignment;
    // an assignment statement does not read it.
    let asg = fn_json(&json, "assign_value");
    assert!(asg.contains(&format!(r#"["load","__t1",["var","d",["ptr",{p}]],{p}]"#)), "{asg}");
    assert!(asg.contains(&format!(r#"["store",["addrOfLocal","__t0",{p}],{p},["var","__t1",{p}]]"#)), "{asg}");
    let stmt = fn_json(&json, "assign_stmt");
    assert!(!stmt.contains(r#"["load""#), "{stmt}");
    assert!(stmt.contains(r#""memmove""#), "{stmt}");
    // A conditional of struct type selects between two loaded values.
    let cond = fn_json(&json, "cond");
    assert!(cond.contains(&format!(r#"["load","__t0",["var","x",["ptr",{p}]],{p}]"#)), "{cond}");
    assert!(cond.contains(&format!(r#"["setLocal","__t2",["var","__t0",{p}]]"#)), "{cond}");
    assert!(cond.contains(&format!(r#"["setLocal","__t2",["var","__t1",{p}]]"#)), "{cond}");
    assert!(cond.contains(&format!(r#"["return",["var","__t2",{p}]]"#)), "{cond}");
}

#[test]
fn test_anon_nested_record_tags_match_between_layout_and_fields() {
    let Some(json1) = core_json_of(
        "anon_nested_20100708",
        "struct S {\n\
           double for_alignment;\n\
           struct { int x, y, z; } a[16];\n\
         };\n\
         void f(struct S *s) { s->a[0].x = 1; s->a[1].y = 2; }\n\
         int main(void) { struct S s; f(&s); return 0; }\n",
    ) else {
        return;
    };
    let parsed1 = parse_str(&json1).expect("valid json");
    let tags1 = parsed1.get_array("tags").unwrap();
    let tag_names1: Vec<&str> = tags1.iter().filter_map(|t| t.get_str("tag")).collect();
    assert!(tag_names1.contains(&"S"), "tags1={tag_names1:?}");
    let inner_tag1 = tag_names1
        .iter()
        .copied()
        .find(|t| t.starts_with("__anon_"))
        .unwrap_or_else(|| panic!("missing inner anon struct tag in {tag_names1:?}"));
    // Field `a` in `S` and `fieldAddr` in `f` must both reference the exact emitted tag.
    assert!(json1.contains(&format!(r#"["struct","{inner_tag1}"]"#)), "{json1}");
    assert!(
        fn_json(&json1, "f").contains(&format!(r#""{inner_tag1}","x""#)),
        "{}",
        fn_json(&json1, "f")
    );

    let Some(json2) = core_json_of(
        "anon_nested_931102",
        "typedef union {\n\
           struct {\n\
             char h, l;\n\
           } b;\n\
         } T;\n\
         int main(void) { T reg; reg.b.l = 2; return reg.b.l; }\n",
    ) else {
        return;
    };
    let parsed2 = parse_str(&json2).expect("valid json");
    let tags2 = parsed2.get_array("tags").unwrap();
    let tag_names2: Vec<&str> = tags2.iter().filter_map(|t| t.get_str("tag")).collect();
    assert!(tag_names2.contains(&"T"), "tags2={tag_names2:?}");
    let inner_tag2 = tag_names2
        .iter()
        .copied()
        .find(|t| t.starts_with("__anon_"))
        .unwrap_or_else(|| panic!("missing inner anon struct tag in {tag_names2:?}"));
    assert!(
        fn_json(&json2, "main").contains(&format!(r#""{inner_tag2}","l""#)),
        "{}",
        fn_json(&json2, "main")
    );
}

#[test]
fn test_block_scope_extern_unmasks_outer_local_and_restores_on_exit() {
    let Some(json) = core_json_of(
        "scope_extern",
        "int v = 3;\n\
         int f(void) {\n\
           int v = 4;\n\
           int r = 0;\n\
           {\n\
             extern int v;\n\
             r = v;\n\
           }\n\
           {\n\
             extern int v;\n\
             (void)&v;\n\
           }\n\
           return r * 10 + v;\n\
         }\n\
         int main(void) { return f(); }\n",
    ) else {
        return;
    };
    let f = fn_json(&json, "f");
    // Inside the block, `v` must resolve to global `v` via `addrOfGlobal`, NOT a new local `v`.
    assert!(f.contains(r#"["addrOfGlobal",[null,"v"],["int","i32"]]"#), "{f}");
    assert!(!f.contains(r#"["scope",[["v""#), "{f}");
    // After leaving the second block (which added no locals), `v` must still resolve to local `v`.
    assert!(
        f.contains(r#"["load","__t2",["addrOfLocal","v",["int","i32"]],["int","i32"]]"#),
        "{f}"
    );
}

#[test]
fn test_wide_string_literals_array_init_and_rvalue_hoist() {
    let Some(json) = core_json_of(
        "wide_str",
        "#include <stddef.h>\n\
         const wchar_t gws[] = L\"foo\";\n\
         int main(void) {\n\
           wchar_t lws[] = L\"foo\";\n\
           int a = (L\"a\" \"b\"[1] == L'b');\n\
           return a + (gws[0] == lws[0]);\n\
         }\n",
    ) else {
        return;
    };
    let parsed = parse_str(&json).expect("valid json");
    let globals = parsed.get_array("globals").unwrap();
    // Global `gws` must use `list` of `i32` intLits [102, 111, 111, 0], NOT `strLit`.
    assert!(
        json.contains(
            r#"["list",[["expr",["intLit","i32","102"]],["expr",["intLit","i32","111"]],["expr",["intLit","i32","111"]],["expr",["intLit","i32","0"]]]]"#
        ),
        "{json}"
    );
    assert!(!json.contains(r#"["strLit""#), "{json}");
    // Rvalue `L"a" "b"[1]` must hoist a `static const` global array `[const i32; 3]` with [97, 98, 0]
    // and reference it via `addrOfGlobal`.
    assert!(
        globals.len() >= 2,
        "expected hoisted wide string global alongside gws: {json}"
    );
    assert!(
        json.contains(r#""__wstr_main_0""#)
            && json.contains(
                r#"["list",[["expr",["intLit","i32","97"]],["expr",["intLit","i32","98"]],["expr",["intLit","i32","0"]]]]"#
            ),
        "{json}"
    );
    let main_fn = fn_json(&json, "main");
    assert!(main_fn.contains(r#"["addrOfGlobal",["wide_str.c","__wstr_main_0"]"#), "{main_fn}");
    // Local `lws` must initialize via memset + elementwise `i32` stores.
    assert!(main_fn.contains(r#"["store",["ptrAdd",["addrOfLocal","lws""#), "{main_fn}");
}

#[test]
fn test_void_pointer_dereference_emits_no_void_load() {
    let Some(json) = core_json_of(
        "void_indir",
        "int side = 0;\n\
         void *bump(void *p) { side = 1; return p; }\n\
         int main(void) {\n\
           int i = 0;\n\
           int *pi = &i;\n\
           * ((void *) pi);\n\
           * bump((void *) pi);\n\
           return side;\n\
         }\n",
    ) else {
        return;
    };
    let main_fn = fn_json(&json, "main");
    // No `load` may have `["void"]` element type; only the `i32` load of `side` should exist.
    assert!(!main_fn.contains(r#"["load","__t0""#), "{main_fn}");
    assert!(!main_fn.contains(r#"["load","__t1""#), "{main_fn}");
    assert!(
        main_fn.contains(r#"["load","__t2",["addrOfGlobal",[null,"side"],["int","i32"]],["int","i32"]]"#),
        "{main_fn}"
    );
    assert!(main_fn.contains(r#""bump""#), "side effect must be kept: {main_fn}");
}

#[test]
fn test_knr_narrow_param_promotion_register_and_addr_taken() {
    let Some(json) = core_json_of(
        "knr_narrow",
        "int f(c)\n\
           unsigned char c;\n\
         {\n\
           return c == 0xFF;\n\
         }\n\
         int g(a, b)\n\
           unsigned char a;\n\
           unsigned long b;\n\
         {\n\
           unsigned char *pa = &a;\n\
           return (int)(*pa + b);\n\
         }\n\
         int main(void) {\n\
           return f(-1) + g(-1, 2UL);\n\
         }\n",
    ) else {
        return;
    };
    let f = fn_json(&json, "f");
    // Formal param must use promoted ABI type `i32` (`__knr_c`) and cast into local `c : u8`.
    assert!(f.contains(r#""params":[["__knr_c",["int","i32"]]]"#), "{f}");
    assert!(f.contains(r#"["c",["int","u8"],false]"#), "{f}");
    assert!(
        f.contains(r#"["setLocal","c",["cast",["int","u8"],["var","__knr_c",["int","i32"]]]]"#),
        "{f}"
    );
    let g = fn_json(&json, "g");
    // Address-taken K&R narrow param `a` must be cast and stored into stack local `&a : u8`.
    assert!(
        g.contains(r#""params":[["__knr_a",["int","i32"]],["b",["int","u64"]]]"#),
        "{g}"
    );
    assert!(g.contains(r#"["a",["int","u8"],true]"#), "{g}");
    assert!(
        g.contains(
            r#"["store",["addrOfLocal","a",["int","u8"]],["int","u8"],["cast",["int","u8"],["var","__knr_a",["int","i32"]]]]"#
        ),
        "{g}"
    );
}

#[test]
fn test_hex_float_parsing_f64_and_f32() {
    use super::ir::CTy;
    use super::lower_expr::parse_c_float_bits;
    assert_eq!(
        parse_c_float_bits("0x1.8p+1", &CTy::Flt("f64")),
        ("f64", 3.0_f64.to_bits())
    );
    assert_eq!(
        parse_c_float_bits("0x1p-4", &CTy::Flt("f64")),
        ("f64", 0.0625_f64.to_bits())
    );
    assert_eq!(
        parse_c_float_bits("0x1.fffffffffffffp+1023", &CTy::Flt("f64")),
        ("f64", f64::MAX.to_bits())
    );
    assert_eq!(
        parse_c_float_bits("0x1p-1074", &CTy::Flt("f64")),
        ("f64", 1u64)
    );
    assert_eq!(
        parse_c_float_bits("0x1.8p+1f", &CTy::Flt("f32")),
        ("f32", 3.0_f32.to_bits() as u64)
    );
    assert_eq!(parse_c_float_bits("0x0.0p0", &CTy::Flt("f64")), ("f64", 0u64));
}

#[test]
fn test_p0_lowering_for_scope_seal_bool_casts_and_compound_assign() {
    let Some(json) = core_json_of(
        "p0_lower",
        "struct S { const int c; int m; };\n\
         struct BF { unsigned a : 31; };\n\
         int test_for(void) {\n\
           int x = 1;\n\
           for (int x = 0; x < 3; x++) {}\n\
           return x;\n\
         }\n\
         int test_const(const int p) {\n\
           const int *pp = &p;\n\
           const int k = 7;\n\
           const int *pk = &k;\n\
           struct S s = { 1, 2 };\n\
           const int *cl = &(const int){ 9 };\n\
           return *pp + *pk + s.c + *cl;\n\
         }\n\
         int test_mix(double d, int *p, struct BF *bf) {\n\
           int x = 1;\n\
           x += 1.5;\n\
           _Bool b1 = d;\n\
           _Bool b2 = p;\n\
           bf->a++;\n\
           return x + (int)b1 + (int)b2;\n\
         }\n\
         int test_switch(int k) {\n\
           int r = 0;\n\
           switch (k) {\n\
             int uninit_y = 99;\n\
             case 1:\n\
               if (k) { case 2: r = 20; }\n\
               break;\n\
           }\n\
           return r;\n\
         }\n",
    ) else {
        return;
    };
    let tf = fn_json(&json, "test_for");
    assert!(tf.contains(r#"["scope",[["x",["int","i32"],false]]"#), "{tf}");
    let tc = fn_json(&json, "test_const");
    assert!(tc.contains(r#"["sealLocal","p"]"#), "{tc}");
    assert!(tc.contains(r#"["sealLocal","k"]"#), "{tc}");
    assert!(tc.contains(r#"["sealLocal","s"]"#), "{tc}");
    assert!(tc.contains(r#"["sealLocal","__t"#), "{tc}");
    let tm = fn_json(&json, "test_mix");
    // Mixed int += double must cast LHS to f64, add in f64, cast back to i32
    assert!(tm.contains(r#"["cast",["flt","f64"],["var","x",["int","i32"]]]"#), "{tm}");
    // FloatingToBoolean and PointerToBoolean must emit cast to bool
    assert!(tm.contains(r#"["cast",["bool"],["var","d",["flt","f64"]]]"#), "{tm}");
    assert!(tm.contains(r#"["cast",["bool"],["var","p",["ptr",["int","i32"]]]]"#), "{tm}");
    // 31-bit unsigned bitfield ++ must promote to i32
    assert!(tm.contains(r#"["cast",["int","i32"],["var","__t"#), "{tm}");
    let ts = fn_json(&json, "test_switch");
    // Nested case + pre-case decl must use label/goto dispatch
    assert!(ts.contains(r#"["goto","__sw0_c0"]"#), "{ts}");
    assert!(ts.contains(r#"["goto","__sw0_c1"]"#), "{ts}");
    assert!(ts.contains(r#"["label","__sw0_c1""#), "{ts}");
}

#[test]
fn test_function_alias_attr_same_tu_chain_and_cross_tu() {
    let Some(json) = core_json_of(
        "fn_alias",
        "#define weak_alias(old, new) extern __typeof(old) new __attribute__((__weak__, __alias__(#old)))\n\
         static int impl_add(int x, int y) { return x + y; }\n\
         weak_alias(impl_add, pub_add);\n\
         weak_alias(pub_add, pub_add2);\n\
         extern int ext_fn(int a);\n\
         extern int ext_alias(int a) __attribute__((__alias__(\"ext_fn\")));\n\
         extern void ext_void(int a);\n\
         weak_alias(ext_void, ext_void_alias);\n",
    ) else {
        return;
    };
    let pa = fn_json(&json, "pub_add");
    assert!(json.contains(r#""sym":[null,"pub_add"]"#), "{json}");
    assert!(pa.contains(r#""params":[["x",["int","i32"]],["y",["int","i32"]]]"#), "{pa}");
    assert!(pa.contains(r#"["binary","add""#), "{pa}");
    let pa2 = fn_json(&json, "pub_add2");
    assert!(json.contains(r#""sym":[null,"pub_add2"]"#), "{json}");
    assert!(pa2.contains(r#""params":[["x",["int","i32"]],["y",["int","i32"]]]"#), "{pa2}");
    let ea = fn_json(&json, "ext_alias");
    assert!(json.contains(r#""sym":[null,"ext_alias"]"#), "{json}");
    assert!(ea.contains(r#"["addrOfFn",[null,"ext_fn"]"#), "{ea}");
    let eva = fn_json(&json, "ext_void_alias");
    assert!(json.contains(r#""sym":[null,"ext_void_alias"]"#), "{json}");
    assert!(eva.contains(r#"["addrOfFn",[null,"ext_void"]"#), "{eva}");
}

#[test]
fn test_offsetof_in_case_stmt() {
    let Some(json) = core_json_of(
        "case_offsetof",
        "#include <stddef.h>\n\
         struct Pair { int a; long b; };\n\
         int pick(size_t off) {\n\
           switch (off) {\n\
             case __builtin_offsetof(struct Pair, a): return 1;\n\
             case __builtin_offsetof(struct Pair, b): return 2;\n\
             default: return 0;\n\
           }\n\
         }\n",
    ) else {
        return;
    };
    let p = fn_json(&json, "pick");
    assert!(p.contains(r#"["switchCase","0""#), "{p}");
    assert!(p.contains(r#"["switchCase","8""#), "{p}");
}

#[test]
fn test_offsetof_in_reordered_designated_array_init() {
    let Some(json) = core_json_of(
        "desig_offsetof",
        "#include <stddef.h>\n\
         struct Triple { char a[3]; char b[5]; char c[7]; };\n\
         static const unsigned short offs[] = {\n\
           [2] = __builtin_offsetof(struct Triple, c),\n\
           [0] = __builtin_offsetof(struct Triple, a),\n\
           [1] = __builtin_offsetof(struct Triple, b),\n\
         };\n\
         int get(int i) { return offs[i]; }\n",
    ) else {
        return;
    };
    // Must match semantic index order [0]=0 (a), [1]=3 (b), [2]=8 (c), NOT source order (8, 0, 3).
    assert!(
        json.contains(r#"["list",[["expr",["intLit","u16","0"]],["expr",["intLit","u16","3"]],["expr",["intLit","u16","8"]]]]"#),
        "{json}"
    );
}

#[test]
fn test_float_classify_builtins_lowered_to_libm() {
    let Some(json) = core_json_of(
        "flt_classify",
        "int f(float a, double b) {\n\
           return __builtin_isnan(a) + __builtin_isinf_sign(b) + __builtin_signbit(a);\n\
         }\n",
    ) else {
        return;
    };
    let body = fn_json(&json, "f");
    assert!(body.contains(r#""isnan""#), "{body}");
    assert!(body.contains(r#""isinf""#), "{body}");
    assert!(body.contains(r#""__signbit""#), "{body}");
    assert!(!body.contains("__builtin_isnan"), "{body}");
    assert!(!body.contains("__builtin_isinf_sign"), "{body}");
}
