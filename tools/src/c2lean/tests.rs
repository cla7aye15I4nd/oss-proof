//! Unit tests for `oss-proof c2lean` (`Core.IR` Lean & JSON backend).

use std::io::Cursor;

use super::clang_ast::{
    const_int, declarations_with_sources, fold_initialisers, load_ast_from_reader,
    parse_offsetof_from_preprocessed,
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
    let pre = "size_t x = __builtin_offsetof(struct  Foo, bar . baz[0]);";
    let ids = vec!["0xabc".to_string()];
    let map = parse_offsetof_from_preprocessed(pre, &ids);
    assert_eq!(
        map.get("0xabc"),
        Some(&("struct Foo".to_string(), "bar.baz".to_string()))
    );
}

#[test]
fn test_parse_flags_make() {
    let tmp = std::env::temp_dir().join(format!("c2lean_flags_make_{}.make", std::process::id()));
    std::fs::write(
        &tmp,
        "C_DEFINES = -DHAVE_CONFIG_H -DCURL_STATICLIB\n\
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
            "-DCURL_STATICLIB",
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
    let ast = super::clang_ast::load_ast("/usr/bin/clang", &[], &path_str).unwrap();
    let layouts = emit_core::extract_record_layouts("/usr/bin/clang", &[], &path_str);
    let offsetofs = super::clang_ast::offsetof_args("/usr/bin/clang", &[], &path_str, &ast);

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
    assert!(lean_out.contains("def tu : Core.TranslationUnit where"));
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
    let ast = super::clang_ast::load_ast("/usr/bin/clang", &[], &path_str).unwrap();
    let layouts = emit_core::extract_record_layouts("/usr/bin/clang", &[], &path_str);
    let offsetofs = super::clang_ast::offsetof_args("/usr/bin/clang", &[], &path_str, &ast);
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
