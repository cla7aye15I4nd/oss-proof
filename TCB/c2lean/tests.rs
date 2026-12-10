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
    let layouts = emit_core::extract_record_layouts("/usr/bin/clang", &["-Wno-everything".into()], &path_str).unwrap();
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
    let layouts = emit_core::extract_record_layouts("/usr/bin/clang", &["-Wno-everything".into()], &path_str).unwrap();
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

/// Translate C source `src` to compact Core-IR JSON, or the translator's error.
/// `None` when Clang is not installed.
fn core_json_result(tag: &str, src: &str) -> Option<Result<String, String>> {
    if !std::path::Path::new("/usr/bin/clang").exists() {
        return None;
    }
    let tmp = std::env::temp_dir().join(format!("c2lean_{tag}_{}.c", std::process::id()));
    std::fs::write(&tmp, src).unwrap();
    let path_str = tmp.to_string_lossy().into_owned();
    let flags = ["-Wno-everything".to_string()];
    let ast = super::clang_ast::load_ast("/usr/bin/clang", &flags, &path_str).unwrap();
    let offsetofs = super::clang_ast::offsetof_args("/usr/bin/clang", &flags, &path_str, &ast);
    let out = emit_core::extract_record_layouts("/usr/bin/clang", &flags, &path_str).and_then(|layouts| {
        emit_core::translate_to_core_lean(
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
        )
    });
    let _ = std::fs::remove_file(&tmp);
    Some(out)
}

/// Translate C source `src` to compact Core-IR JSON. `None` when Clang is not installed.
fn core_json_of(tag: &str, src: &str) -> Option<String> {
    core_json_result(tag, src).map(|r| r.unwrap())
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
        Ok(("f64", 3.0_f64.to_bits()))
    );
    assert_eq!(
        parse_c_float_bits("0x1p-4", &CTy::Flt("f64")),
        Ok(("f64", 0.0625_f64.to_bits()))
    );
    assert_eq!(
        parse_c_float_bits("0x1.fffffffffffffp+1023", &CTy::Flt("f64")),
        Ok(("f64", f64::MAX.to_bits()))
    );
    assert_eq!(
        parse_c_float_bits("0x1p-1074", &CTy::Flt("f64")),
        Ok(("f64", 1u64))
    );
    assert_eq!(
        parse_c_float_bits("0x1.8p+1f", &CTy::Flt("f32")),
        Ok(("f32", 3.0_f32.to_bits() as u64))
    );
    assert_eq!(parse_c_float_bits("0x0.0p0", &CTy::Flt("f64")), Ok(("f64", 0u64)));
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

#[test]
fn test_const_fold_evaluates_each_operator_in_its_c_type() {
    let Some(json) = core_json_of(
        "const_fold_typed",
        "unsigned g1 = (0u - 1) / 2;\n\
         unsigned long g2 = ~(unsigned long)0 >> 1;\n\
         unsigned g3 = ~0u >> 4;\n\
         long g10 = 0x80000000u * 2;\n\
         unsigned g13 = -1 < 0u;\n\
         long g14 = (0u - 1) + 0L;\n\
         int g4 = -7 / 2;\n\
         long g7 = (long)(float)16777217;\n\
         int ovf = 2147483647 + 1;\n\
         int shl = 1 << 40;\n",
    ) else {
        return;
    };
    let has = |frag: &str| assert!(json.contains(frag), "missing {frag} in {json}");
    has(r#"[[null,"g1"],["int","u32"],false,["expr",["intLit","u32","2147483647"]]]"#);
    has(r#"[[null,"g2"],["int","u64"],false,["expr",["intLit","u64","9223372036854775807"]]]"#);
    has(r#"[[null,"g3"],["int","u32"],false,["expr",["intLit","u32","268435455"]]]"#);
    has(r#"[[null,"g10"],["int","i64"],false,["expr",["intLit","i64","0"]]]"#);
    has(r#"[[null,"g13"],["int","u32"],false,["expr",["intLit","u32","0"]]]"#);
    has(r#"[[null,"g14"],["int","i64"],false,["expr",["intLit","i64","4294967295"]]]"#);
    has(r#"[[null,"g4"],["int","i32"],false,["expr",["intLit","i32","-3"]]]"#);
    // Not folded: a conversion through floating point, and undefined arithmetic (signed
    // overflow, a shift count not below the width) are left to the semantics.
    has(r#"[[null,"g7"],["int","i64"],false,["expr",["cast""#);
    has(r#"[[null,"ovf"],["int","i32"],false,["expr",["binary""#);
    has(r#"[[null,"shl"],["int","i32"],false,["expr",["binary""#);
}

#[test]
fn test_init_list_with_array_filler_is_not_a_zero_initialiser() {
    let Some(json) = core_json_of(
        "array_filler_init",
        "struct Map { int id; };\n\
         struct Loc { const struct Map *cat[6]; };\n\
         static const struct Map m = {7};\n\
         const struct Loc g = { .cat[0] = &m };\n\
         struct T { int id; int a[4]; };\n\
         struct T t = { 1, {2, 3} };\n\
         int f(void) { struct T l = { 1, {[2] = 5} }; return l.a[2]; }\n",
    ) else {
        return;
    };
    assert!(json.contains(r#"["list",[["list",[["expr",["addrOfGlobal",["array_filler_init.c","m"]"#), "{json}");
    assert!(
        json.contains(r#"["list",[["expr",["intLit","i32","1"]],["list",[["expr",["intLit","i32","2"]],["expr",["intLit","i32","3"]]]]]]"#),
        "{json}"
    );
    let f = fn_json(&json, "f");
    assert!(f.contains(r#"["intLit","i32","5"]"#), "{f}");
}

#[test]
fn test_enum_underlying_type_follows_values_packing_and_scope() {
    let Some(json) = core_json_of(
        "enum_types",
        "enum Big { BA = 1, BB = 0x100000000 };\n\
         enum Neg { NA = -1, NB = 5 };\n\
         enum __attribute__((packed)) Pk { P1, P2 };\n\
         enum Plain { X, Y };\n\
         long f(void) {\n\
           enum Big b = BB; enum Neg n = NA; enum Pk p = P2; enum Plain q = Y;\n\
           enum { LA = -2 } anon = LA;\n\
           return (long)b + (long)n + (long)p + (long)q + (long)anon;\n\
         }\n",
    ) else {
        return;
    };
    let f = fn_json(&json, "f");
    assert!(f.contains(r#"["b",["int","u64"],false]"#), "{f}");
    assert!(f.contains(r#"["n",["int","i32"],false]"#), "{f}");
    assert!(f.contains(r#"["p",["int","u8"],false]"#), "{f}");
    assert!(f.contains(r#"["q",["int","u32"],false]"#), "{f}");
    assert!(f.contains(r#"["anon",["int","i32"],false]"#), "{f}");
}

#[test]
fn test_literal_parsers_reject_text_that_is_not_a_number() {
    use super::ir::CTy;
    use super::lower_expr::{parse_c_float_bits, parse_c_int_literal};
    assert_eq!(parse_c_float_bits("+Inf", &CTy::Flt("f64")), Ok(("f64", f64::INFINITY.to_bits())));
    assert_eq!(parse_c_float_bits("+Inf", &CTy::Flt("f32")), Ok(("f32", f32::INFINITY.to_bits() as u64)));
    assert_eq!(parse_c_float_bits("-Inf", &CTy::Flt("f64")), Ok(("f64", f64::NEG_INFINITY.to_bits())));
    assert_eq!(parse_c_float_bits("1.5", &CTy::Flt("f64")), Ok(("f64", 1.5_f64.to_bits())));
    assert!(parse_c_float_bits("nan", &CTy::Flt("f64")).is_err());
    assert!(parse_c_float_bits("infinity", &CTy::Flt("f64")).is_err());
    assert!(parse_c_float_bits("", &CTy::Flt("f32")).is_err());
    assert_eq!(parse_c_int_literal("18446744073709551615"), Ok(u64::MAX as i128));
    assert_eq!(parse_c_int_literal("0x10"), Ok(16));
    assert!(parse_c_int_literal("twelve").is_err());
    assert!(parse_c_int_literal("").is_err());
}

#[test]
fn test_scalar_hidden_by_an_aggregate_of_the_same_name_is_a_stack_object() {
    let Some(json) = core_json_of(
        "shadow_agg",
        "int f(int p) {\n\
           int x = 5;\n\
           { struct { int a; } x; x.a = 1; }\n\
           { int p[2] = {1, 2}; (void)p; }\n\
           return x + p;\n\
         }\n",
    ) else {
        return;
    };
    let f = fn_json(&json, "f");
    // One decision per name: both `x` and both `p` are stack objects, read through their address.
    assert!(!f.contains(r#"["var","x""#), "{f}");
    assert!(!f.contains(r#"["setLocal","x""#), "{f}");
    assert!(f.contains(r#"["x",["int","i32"],true]"#), "{f}");
    assert!(f.contains(r#""__param_p""#), "{f}");
}

#[test]
fn test_block_local_labels_of_one_name_get_distinct_names() {
    let Some(json) = core_json_of(
        "local_labels",
        "#define FIND(a, n, v) ({ __label__ out; int r = -1; \\\n\
           for (int i = 0; i < n; i++) if (a[i] == v) { r = i; goto out; } out: ; r; })\n\
         int f(int *a) { int x = FIND(a, 4, 3); x += FIND(a, 4, 2); return x; }\n",
    ) else {
        return;
    };
    let f = fn_json(&json, "f");
    assert_eq!(f.matches(r#"["label","out","#).count(), 1, "{f}");
    assert_eq!(f.matches(r#"["label","out__1","#).count(), 1, "{f}");
    assert_eq!(f.matches(r#"["goto","out"]"#).count(), 1, "{f}");
    assert_eq!(f.matches(r#"["goto","out__1"]"#).count(), 1, "{f}");
}

#[test]
fn test_anonymous_struct_in_anonymous_union_static_init() {
    let Some(json) = core_json_of(
        "anon_static_init",
        "struct W { int t; union { struct { short x, y; }; int z; }; };\n\
         struct W gw = { 1, { { 3, 4 } } };\n",
    ) else {
        return;
    };
    assert!(
        json.contains(r#"["list",[["expr",["intLit","i32","1"]],["expr",["intLit","i16","3"]],["expr",["intLit","i16","4"]],["zero"]]]"#),
        "{json}"
    );
    // A named union whose first member is an anonymous struct has no `GlobalInit` form.
    let err = core_json_result(
        "anon_union_named",
        "union U { struct { int a, b; }; long l; };\nunion U gu = { {1, 2} };\n",
    )
    .unwrap()
    .unwrap_err();
    assert!(err.contains("anonymous member of union `U`"), "{err}");
}

#[test]
fn test_extern_object_with_initialiser_is_defined() {
    let Some(json) = core_json_of(
        "extern_init",
        "extern int e = 5;\nextern int only_declared;\nint f(void) { return e + only_declared; }\n",
    ) else {
        return;
    };
    assert!(json.contains(r#"[[null,"e"],["int","i32"],false,["expr",["intLit","i32","5"]]]"#), "{json}");
    assert!(!json.contains(r#"[[null,"only_declared"],["int","i32"],false"#), "{json}");
}

#[test]
fn test_generated_temporaries_are_a_set_not_a_name_prefix() {
    let Some(json) = core_json_of(
        "tmp_names",
        "long f(void) {\n\
           long r = 0;\n\
           { char __tmp = 100; r += __tmp; }\n\
           { long __tmp = 100000; r += __tmp; }\n\
           return r + ({ long __tz = 1L << 40; __tz; }) + ({ char __tz = 3; __tz; });\n\
         }\n",
    ) else {
        return;
    };
    let f = fn_json(&json, "f");
    // Each block keeps its own `__tmp` / `__tz` with its own type.
    assert!(f.contains(r#"["scope",[["__tmp",["int","i8"],false]]"#), "{f}");
    assert!(f.contains(r#"["scope",[["__tmp",["int","i64"],false]]"#), "{f}");
    assert!(f.contains(r#"["scope",[["__tz",["int","i64"],false]]"#), "{f}");
    assert!(f.contains(r#"["scope",[["__tz",["int","i8"],false]]"#), "{f}");
    let err = core_json_result("tmp_clash", "int g(void) { int __t0 = 5; return __t0 > 3 ? __t0 : 0; }\n")
        .unwrap()
        .unwrap_err();
    assert!(err.contains("local `__t0` has the form of a name the translator generates"), "{err}");
}

#[test]
fn test_constructs_without_a_faithful_lowering_are_rejected() {
    let cases: &[(&str, &str, &str)] = &[
        ("rej_ctor", "__attribute__((constructor)) static void init(void) { }\n", "attribute `Constructor` on function `init`"),
        ("rej_dtor", "static void fini(void) __attribute__((destructor));\nstatic void fini(void) { }\n", "attribute `Destructor` on function `fini`"),
        ("rej_cleanup", "static void done(int *p) { (void)p; }\nint f(void) { int x __attribute__((cleanup(done))) = 3; return x; }\n", "attribute `Cleanup` on local `x`"),
        ("rej_assume", "int f(int x) { __attribute__((assume(x > 0))); return x; }\n", "statement attribute `CXXAssumeAttr`"),
        ("rej_vector", "typedef int v4 __attribute__((vector_size(16)));\nint f(void) { v4 a = {1, 2, 3, 4}; return a[0]; }\n", "vector_size"),
        ("rej_alignas", "_Alignas(64) static char buf[3];\nchar *f(void) { return buf; }\n", "object `buf` is aligned above the alignment of its type"),
        ("rej_aligned_local", "int f(void) { char b[7] __attribute__((aligned(16))); b[0] = 1; return b[0]; }\n", "local `b` is aligned above the alignment of its type"),
        ("rej_aligned_typedef", "typedef int aint __attribute__((aligned(64)));\ntypedef const aint caint;\nstatic caint v = 1;\nconst int *f(void) { return &v; }\n", "object `v` is aligned above the alignment of its type"),
        ("rej_fam_init", "struct F { int n; char d[]; };\nstruct F gs = {3, \"ab\"};\n", "flexible array member `d`"),
        ("rej_fam_zero_init", "struct F { int n; int d[]; };\nstatic struct F gz = {1, {0, 0}};\nint f(void) { return gz.n; }\n", "flexible array member `d`"),
        ("rej_builtin", "unsigned long f(char *p) { return __builtin_object_size(p, 0); }\n", "builtin `__builtin_object_size` has no rule in the model"),
        ("rej_to_union", "union U { int i; float f; };\nint f(void) { union U u = (union U)3; return u.i; }\n", "cast kind `ToUnion`"),
        ("rej_compat", "int f(void) { int c = __builtin_types_compatible_p(int, int); return c; }\n", "type trait"),
        ("rej_alignof_expr", "int f(void) { int v __attribute__((aligned(4))); v = 0; return (int)__alignof__(v) + v; }\n", "`__alignof__` applied to an expression"),
        ("rej_tag_scope", "struct S { int a; };\nint f(void) { struct S { char c[100]; } i; i.c[0] = 1; return i.c[0]; }\nstruct S o;\n", "record tag `S` names two records"),
        ("rej_var_alias", "int target;\nstatic int al __attribute__((alias(\"target\")));\nint f(void) { return al; }\n", "attribute `Alias` on object `al`"),
        ("rej_label_name", "int f(int x) { if (x) goto __sw0_c1; return 0; __sw0_c1: return 1; }\n", "label `__sw0_c1` has the form"),
    ];
    for (tag, src, want) in cases {
        let Some(res) = core_json_result(tag, src) else {
            return;
        };
        match res {
            Ok(json) => panic!("{tag}: translated instead of being rejected: {json}"),
            Err(e) => assert!(e.contains(want), "{tag}: error `{e}` does not mention `{want}`"),
        }
    }
    // The same attributes where they have no effect on the execution are accepted.
    let ok = core_json_result(
        "acc_attrs",
        "_Alignas(4) static int a4;\n\
         typedef int uint_unaligned __attribute__((aligned(1)));\n\
         typedef int aint __attribute__((aligned(64)));\n\
         static uint_unaligned u1; static aint *pa; struct WithAligned { char c; aint v; }; static struct WithAligned wa;\n\
         __attribute__((noinline, cold, unused)) static int g(int x) { return x; }\n\
         int f(int x) { switch (x) { case 1: x++; __attribute__((fallthrough)); case 2: x++; } return g(x) + a4; }\n",
    );
    assert!(ok.unwrap().is_ok());
}

#[test]
fn test_offsetof_from_one_macro_use_pairs_only_when_the_order_is_known() {
    use super::clang_ast::{match_offsetofs, AstOffsetOf};
    let node = |id: &str, pos: (u64, u64), in_init_list: bool| AstOffsetOf {
        id: id.to_string(),
        file: "a.c".to_string(),
        line: 7,
        pos,
        in_init_list,
    };
    let text = |m: &str| ("a.c".to_string(), 7u64, Some(("struct S".to_string(), m.to_string())));
    let pair = |m: &str| ("struct S".to_string(), m.to_string());
    // Distinct positions: paired by position, whatever order the AST lists them in.
    let m = match_offsetofs(&[node("b", (20, 120), true), node("a", (5, 105), true)], &[text("x"), text("y")]);
    assert_eq!(m.get("a"), Some(&pair("x")));
    assert_eq!(m.get("b"), Some(&pair("y")));
    // One macro use, plain expression: evaluation order is text order.
    let m = match_offsetofs(&[node("a", (5, 105), false), node("b", (5, 105), false)], &[text("x"), text("y")]);
    assert_eq!(m.get("a"), Some(&pair("x")));
    assert_eq!(m.get("b"), Some(&pair("y")));
    // One macro use inside an initialiser list: the dump is in member order, so no pairing ...
    let m = match_offsetofs(&[node("a", (5, 105), true), node("b", (5, 105), true)], &[text("x"), text("y")]);
    assert!(m.is_empty(), "{m:?}");
    // ... unless the texts are the same anyway.
    let m = match_offsetofs(&[node("a", (5, 105), true), node("b", (5, 105), true)], &[text("x"), text("x")]);
    assert_eq!(m.len(), 2);
    // A count mismatch pairs nothing (there is no positional fallback).
    let m = match_offsetofs(&[node("a", (5, 105), false)], &[text("x"), text("y")]);
    assert!(m.is_empty());
    // End to end: the translation unit is rejected, not given a swapped member.
    let Some(res) = core_json_result(
        "offsetof_macro_init",
        "#include <stddef.h>\n\
         struct S { char a; int x; long y; char z; };\n\
         struct P { unsigned long a, b, c; };\n\
         #define OFFS { .c = offsetof(struct S, z), .b = offsetof(struct S, y), .a = offsetof(struct S, x) }\n\
         struct P p = OFFS;\n",
    ) else {
        return;
    };
    assert!(res.unwrap_err().contains("OffsetOfExpr missing source metadata"));
}

#[test]
fn test_flags_that_change_the_data_model_are_rejected() {
    let flags = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    assert!(super::check_data_model_flags(&flags(&["-O2", "-std=gnu17", "-fPIC", "-m64", "-fno-strict-aliasing", "-DX=1"])).is_ok());
    for bad in ["-m32", "-funsigned-char", "-fshort-enums", "-fshort-wchar", "-fpack-struct=1", "-ffast-math", "-fgnu89-inline", "--target=aarch64-linux-gnu", "-mlong-double-64"] {
        let err = super::check_data_model_flags(&flags(&["-O2", bad])).unwrap_err();
        assert!(err.contains(bad), "{err}");
    }
    let err = super::check_data_model_flags(&flags(&["-O2", "-w"])).unwrap_err();
    assert!(err.contains("`-w` hides the diagnostics"), "{err}");
}

#[test]
fn test_declaration_reached_again_by_a_backward_goto_gets_a_scope_of_its_own() {
    let Some(json) = core_json_of(
        "goto_decl",
        "int f(int n) {\n again:;\n int x;\n if (n == 0) { x = 5; n = 1; goto again; }\n return x;\n}\n\
         int g(int n) {\n int x;\n again:\n if (n == 0) { x = 5; n = 1; goto again; }\n return x;\n}\n\
         int h(int n) {\n top:;\n int k = n * 2;\n if (--n > 0) goto top;\n return k;\n}\n",
    ) else {
        return;
    };
    // `x` follows the label: its declaration and the rest of the block are one scope, entered
    // anew (and `x` made indeterminate, C17 6.2.4p6) each time control falls into it.
    let f = fn_json(&json, "f");
    assert!(f.contains(r#"["label","again",["skip"]],["scope",[["x",["int","i32"],false]],"#), "{f}");
    // Declared before the label, or declared with an initialiser: nothing changes.
    for name in ["g", "h"] {
        let other = fn_json(&json, name);
        assert!(!other.contains(r#"["scope","#), "{other}");
    }
}

#[test]
fn test_local_that_needs_an_address_only_during_lowering_is_a_stack_object_everywhere() {
    let Some(json) = core_json_of(
        "late_addr",
        "int f(void) {\n int x = { 7 };\n _Generic(0, int: x, default: x) = 12;\n return x;\n}\n",
    ) else {
        return;
    };
    let f = fn_json(&json, "f");
    assert!(f.contains(r#"["x",["int","i32"],true]"#), "{f}");
    assert!(!f.contains(r#"["var","x","#) && !f.contains(r#"["setLocal","x","#), "{f}");
}

#[test]
fn test_const_fold_of_128_bit_case_labels() {
    let Some(json) = core_json_of(
        "case128",
        "typedef unsigned __int128 u128;\n\
         int f(u128 x) { switch (x) { case (u128)1 << 64: return 1; case -2: return 2; default: return 0; } }\n",
    ) else {
        return;
    };
    let f = fn_json(&json, "f");
    assert!(f.contains("18446744073709551616"), "{f}");
    assert!(f.contains("340282366920938463463374607431768211454"), "{f}");
}

#[test]
fn test_builtins_are_lowered_by_their_rule() {
    let Some(json) = core_json_of(
        "builtins",
        "static int n;\nstatic int bump(void) { return ++n; }\n\
         unsigned long len(const char *s) { return __builtin_strlen(s); }\n\
         int cp(void) { return __builtin_constant_p(bump()) + __builtin_constant_p(3 + sizeof(int)) * 10; }\n\
         int as(int x) { __builtin_assume(x > 0); __builtin_assume(bump() > 0); __builtin_ia32_pause(); return x; }\n\
         int as2(int x) { __builtin_assume(x++ > 0); return x; }\n",
    ) else {
        return;
    };
    // The library builtin is a call of the library function, with a prototype of that name.
    let len = fn_json(&json, "len");
    assert!(len.contains(r#"["addrOfFn",[null,"strlen"]"#), "{len}");
    assert!(!json.contains("__builtin_strlen"), "{json}");
    // `__builtin_constant_p` does not evaluate its operand: 0 for the call, 1 for the constant.
    let cp = fn_json(&json, "cp");
    assert!(!cp.contains(r#"["call""#) && !cp.contains("__builtin_constant_p"), "{cp}");
    assert!(cp.contains(r#"["intLit","i32","0"]"#) && cp.contains(r#"["intLit","i32","1"]"#), "{cp}");
    // A side-effect-free assumption is checked; one with a call is dropped unevaluated; the
    // pause hint is nothing.
    let asf = fn_json(&json, "as");
    assert_eq!(asf.matches(r#"["addrOfFn",[null,"__builtin_unreachable"]"#).count(), 1, "{asf}");
    assert!(!asf.contains("bump") && !asf.contains("__builtin_assume") && !asf.contains("pause"), "{asf}");
    // An assignment to a local of the program is a side effect too: nothing is evaluated.
    let as2 = fn_json(&json, "as2");
    assert!(!as2.contains("__builtin_unreachable") && !as2.contains(r#"["setLocal""#), "{as2}");
}

#[test]
fn test_loop_flag_is_set_on_entry_when_the_body_has_a_label() {
    let Some(json) = core_json_of(
        "loop_flag",
        "int f(int s) { int i = s, r = 0; if (s) goto in; for (i = 0; i < 5; i++) { if (i == 1) continue; in: r += i; } return r; }\n\
         int g(void) { int i, r = 0; for (i = 0; i < 5; i++) { if (i == 1) continue; r += i; } return r; }\n",
    ) else {
        return;
    };
    // `f`: the flag is 0 before the body, so a pass entered at `in` is not taken for the first.
    let f = fn_json(&json, "f");
    assert!(f.contains(r#""body":["seq",["setLocal","__t3",["intLit","i32","0"]],"#), "{f}");
    assert!(f.contains(r#"["setLocal","__t3",["intLit","i32","1"]],["whileLoop","#), "{f}");
    // `g` has no label in the loop: nothing is added.
    let g = fn_json(&json, "g");
    assert!(!g.contains(r#""body":["seq",["setLocal","__t"#), "{g}");
}

#[test]
fn test_statement_expression_may_end_in_a_labelled_expression() {
    let Some(json) = core_json_of(
        "stmt_expr_label",
        "int f(int *a) { return ({ __label__ out; int r = -1; if (a[0] == 3) { r = 0; goto out; } out: r; }); }\n",
    ) else {
        return;
    };
    let f = fn_json(&json, "f");
    assert_eq!(f.matches(r#"["label","out",["skip"]]"#).count(), 1, "{f}");
    assert_eq!(f.matches(r#"["goto","out"]"#).count(), 1, "{f}");
}

#[test]
fn test_variable_length_arrays_are_a_translation_error() {
    if !std::path::Path::new("/usr/bin/clang").exists() {
        return;
    }
    let flags = ["-Wno-everything".to_string()];
    let load = |tag: &str, src: &str| {
        let tmp = std::env::temp_dir().join(format!("c2lean_{tag}_{}.c", std::process::id()));
        std::fs::write(&tmp, src).unwrap();
        let res = super::clang_ast::load_ast("/usr/bin/clang", &flags, &tmp.to_string_lossy());
        let _ = std::fs::remove_file(&tmp);
        res.map(|_| ())
    };
    // The AST dump shows `int *a` for both parameters; the bound `n++` would be dropped.
    for (tag, src) in [
        ("vla_param", "int f(int n, int a[n++]) { return a[0] + n; }\n"),
        ("vla_param_proto", "int f(int n, int a[n]);\n"),
        ("vla_local", "int f(int n) { int a[n]; a[0] = 1; return a[0]; }\n"),
    ] {
        let err = load(tag, src).unwrap_err();
        assert!(err.contains("variable length array"), "{tag}: {err}");
    }
    // Array parameters with a constant bound, `static` or none are not variable length arrays.
    assert!(load("array_params", "enum { K = 4 };\nint f(int a[K], int b[static 2], char *c[], int d[sizeof(int)]) { return a[0] + b[0] + d[0] + (c != 0); }\n").is_ok());
}
