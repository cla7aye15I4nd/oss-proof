//! Unit tests for `tools/c2lean`.

use std::collections::HashSet;
use std::io::Cursor;
use std::path::PathBuf;

use super::clang_ast::{
    const_int, declarations_with_sources, fold_initialisers, load_ast_from_reader,
    parse_offsetof_from_preprocessed, parse_text_ast_from_reader, split_top,
};
use super::emit_dsl::{C2Lean, Config};
use super::headers::{parse_diagnostic_pragma, parse_line_marker, HeaderContext};
use super::json::{parse_str, JsonValue};
use super::types::{
    find_anon_record_types, fn_type_parts, match_ptr_to_array, split_ptr_type,
    strip_outer_restrict, TypeState,
};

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
fn test_split_ptr_type_and_fn_ptr_types() {
    assert_eq!(
        split_ptr_type("const unsigned char **"),
        ("const unsigned char".into(), "* *".into(), "".into())
    );
    assert_eq!(
        split_ptr_type("int * const [4][8]"),
        ("int".into(), "* const".into(), "[4][8]".into())
    );
    assert_eq!(
        fn_type_parts("int (const char *, int)"),
        Some(("int", "const char *, int"))
    );
    assert_eq!(fn_type_parts("_Atomic(int)"), None);
    assert_eq!(
        match_ptr_to_array("const unsigned char (*)[16]"),
        Some(("const unsigned char ", "*", "[16]"))
    );
    assert_eq!(
        strip_outer_restrict("const int *restrict"),
        Some("const int *".into())
    );
    assert_eq!(
        strip_outer_restrict("int *const __restrict"),
        Some("int *const ".into())
    );
    assert_eq!(strip_outer_restrict("int *const"), None);

    let mut ts = TypeState::default();
    let mut none: Option<fn(&str) -> Result<String, String>> = None;
    assert_eq!(
        ts.fmt_decl("void (*)(int, char *)", "cb", &mut none).unwrap(),
        "void (*cb)(int, char *)"
    );
    assert_eq!(
        ts.fmt_decl("void (**)(int)", "cbp", &mut none).unwrap(),
        "c2lean_fp_1 *cbp"
    );
    assert_eq!(ts.new_typedefs[0], "c_typedef void (*c2lean_fp_1)(int);");
    assert_eq!(
        ts.fmt_decl("unsigned char (*)[8]", "row", &mut none).unwrap(),
        "c2lean_arr_2 *row"
    );
    assert_eq!(
        ts.new_typedefs[2],
        "c_typedef unsigned char c2lean_arr_2[8];"
    );
    // Redundant Clang parens
    assert_eq!(
        ts.fmt_decl("void (*(*)(int))", "f", &mut none).unwrap(),
        "void * (*f)(int)"
    );
}

#[test]
fn test_anon_record_matcher() {
    let s = "const struct (unnamed struct at /tmp/a.c:12:5) [3]";
    let matches = find_anon_record_types(s);
    assert_eq!(matches.len(), 1);
    assert_eq!(matches[0].2, "struct");
    assert_eq!(matches[0].3, "/tmp/a.c:12:5");

    let s2 = "union (anonymous at foo.h:4:9)";
    let matches2 = find_anon_record_types(s2);
    assert_eq!(matches2.len(), 1);
    assert_eq!(matches2[0].2, "union");
    assert_eq!(matches2[0].3, "foo.h:4:9");
}

#[test]
fn test_lean_string_escaping_and_raw_bytes() {
    assert_eq!(C2Lean::lean_string(r#""hello\n""#), r#""hello\x0a""#);
    assert_eq!(C2Lean::lean_string(r#""a\"b\\c""#), r#""a\"b\\c""#);
    assert_eq!(C2Lean::lean_string(r#""\0\377""#), r#"__c_bytes "00ff""#);
    assert_eq!(C2Lean::lean_string(r#""\xc3\xa9""#), r#""\u00e9""#);
    assert_eq!(C2Lean::lean_string(r#"L"wide""#), r#"L"wide""#);
}

#[test]
fn test_const_int_and_fold_initialisers() {
    // (int)(-7 / 2) == -3 in C truncation towards zero
    let div_expr = parse_str(
        r#"{
          "kind": "BinaryOperator",
          "opcode": "/",
          "type": {"qualType": "int"},
          "inner": [
            {"kind": "UnaryOperator", "opcode": "-", "type": {"qualType": "int"},
             "inner": [{"kind": "IntegerLiteral", "value": "7", "type": {"qualType": "int"}}]},
            {"kind": "IntegerLiteral", "value": "2", "type": {"qualType": "int"}}
          ]
        }"#,
    )
    .unwrap();
    assert_eq!(const_int(&div_expr), Some(-3));

    // Unsigned 8-bit wraparound: (unsigned char)(-1) == 255
    let cast_expr = parse_str(
        r#"{
          "kind": "CStyleCastExpr",
          "castKind": "IntegralCast",
          "type": {"qualType": "unsigned char"},
          "inner": [
            {"kind": "UnaryOperator", "opcode": "-", "type": {"qualType": "int"},
             "inner": [{"kind": "IntegerLiteral", "value": "1", "type": {"qualType": "int"}}]}
          ]
        }"#,
    )
    .unwrap();
    assert_eq!(const_int(&cast_expr), Some(255));

    // Build an expression with >16 AST nodes and confirm fold_initialisers folds it
    let mut nested = parse_str(
        r#"{"kind": "IntegerLiteral", "value": "1", "type": {"qualType": "int"}}"#,
    )
    .unwrap();
    for _ in 0..10 {
        nested = JsonValue::Object(vec![
            ("kind".into(), JsonValue::Str("BinaryOperator".into())),
            ("opcode".into(), JsonValue::Str("+".into())),
            (
                "type".into(),
                JsonValue::Object(vec![("qualType".into(), JsonValue::Str("int".into()))]),
            ),
            (
                "inner".into(),
                JsonValue::Array(vec![
                    nested,
                    parse_str(
                        r#"{"kind": "IntegerLiteral", "value": "1", "type": {"qualType": "int"}}"#,
                    )
                    .unwrap(),
                ]),
            ),
        ]);
    }
    let mut init_list = JsonValue::Object(vec![
        ("kind".into(), JsonValue::Str("InitListExpr".into())),
        ("inner".into(), JsonValue::Array(vec![nested])),
    ]);
    let mut notes = 0;
    fold_initialisers(&mut init_list, &mut notes);
    assert_eq!(notes, 1);
    let elem = &init_list.get_array("inner").unwrap()[0];
    assert_eq!(elem.get_str("kind"), Some("IntegerLiteral"));
    assert_eq!(elem.get_str("value"), Some("11"));
}

#[test]
fn test_split_top_and_offsetof() {
    assert_eq!(
        split_top(r#""mov %0, %1" : "=r"(x) : "r"(a ? b : c) : "cc""#, ':'),
        vec![
            r#""mov %0, %1" "#,
            r#" "=r"(x) "#,
            r#" "r"(a ? b : c) "#,
            r#" "cc""#
        ]
    );
    let pre = "size_t a = __builtin_offsetof(struct foo, bar.baz[0]); size_t b = __builtin_offsetof(my_t, x);";
    let ids = vec!["0x1".to_string(), "0x2".to_string()];
    let parsed = parse_offsetof_from_preprocessed(pre, &ids);
    assert_eq!(
        parsed.get("0x1"),
        Some(&("struct foo".to_string(), "bar.baz".to_string()))
    );
    assert_eq!(
        parsed.get("0x2"),
        Some(&("my_t".to_string(), "x".to_string()))
    );
}

#[test]
fn test_header_context_markers_and_pragmas() {
    assert_eq!(
        parse_line_marker(r#"# 42 "/usr/include/stdio.h" 1 3 4"#),
        Some((42, "/usr/include/stdio.h".to_string(), " 1 3 4"))
    );
    assert_eq!(
        parse_diagnostic_pragma(r#"  #pragma clang diagnostic ignored "-Wreserved-identifier""#),
        Some(("ignored", r#" "-Wreserved-identifier""#))
    );

    let pre = concat!(
        "# 1 \"/usr/include/sys.h\" 1 3\n",
        "typedef int sys_t;\n",
        "# 1 \"/proj/a.c\" 1\n",
        "#pragma clang diagnostic push\n",
        "#pragma clang diagnostic ignored \"-Wreserved-identifier\"\n",
        "int _foo(void);\n",
        "#pragma clang diagnostic pop\n",
        "int bar(void);\n",
    );
    let mut ctx = HeaderContext::from_reader(Cursor::new(pre.as_bytes()), |p| {
        p.strip_prefix("/proj/").map(|s| s.to_string())
    })
    .unwrap();
    assert!(ctx.system.contains("/usr/include/sys.h"));
    let dummy = JsonValue::empty_object();
    let (before, after) = ctx.wrappers(Some("/usr/include/sys.h"), &dummy, |p| {
        p.strip_prefix("/proj/").map(|s| s.to_string())
    });
    assert_eq!(before, vec!["c_pp \"/* c2lean:system-begin */\""]);
    assert_eq!(after, vec!["c_pp \"/* c2lean:system-end */\""]);
    assert!(ctx
        .ignored
        .get("/proj/a.c")
        .is_some_and(|ls| ls.contains(&3)));
}

#[test]
fn test_streaming_load_ast_and_text_metadata() {
    let dump = concat!(
        "{\n",
        "  \"id\": \"0x1\",\n",
        "  \"kind\": \"TranslationUnitDecl\",\n",
        "  \"inner\": [\n",
        "    {\n",
        "      \"id\": \"0x2\",\n",
        "      \"kind\": \"FunctionDecl\",\n",
        "      \"loc\": {\"file\": \"/tmp/t.c\", \"line\": 1},\n",
        "      \"name\": \"helper\",\n",
        "      \"type\": {\"qualType\": \"int (int)\"},\n",
        "      \"inner\": [\n",
        "        {\"id\": \"0x3\", \"kind\": \"ParmVarDecl\", \"name\": \"x\", \"type\": {\"qualType\": \"int\"}},\n",
        "        {\"id\": \"0x4\", \"kind\": \"VisibilityAttr\"},\n",
        "        {\"id\": \"0x5\", \"kind\": \"CompoundStmt\", \"inner\": [\n",
        "          {\"id\": \"0x6\", \"kind\": \"AttributedStmt\", \"inner\": [\n",
        "            {\"id\": \"0x7\", \"kind\": \"FallThroughAttr\"},\n",
        "            {\"id\": \"0x8\", \"kind\": \"NullStmt\"}\n",
        "          ]},\n",
        "          {\"id\": \"0x9\", \"kind\": \"ReturnStmt\", \"inner\": [\n",
        "            {\"id\": \"0xa\", \"kind\": \"DeclRefExpr\", \"referencedDecl\": {\"id\": \"0x3\", \"name\": \"x\"}}\n",
        "          ]}\n",
        "        ]}\n",
        "      ]\n",
        "    }\n",
        "  ]\n",
        "}\n"
    );
    let ast = load_ast_from_reader(&mut Cursor::new(dump.as_bytes())).unwrap();
    let decls = declarations_with_sources(&ast);
    assert_eq!(decls.len(), 1);
    assert_eq!(decls[0].1.as_deref(), Some("/tmp/t.c"));

    let txt = "|-FunctionDecl 0xdead <line:1:1, col:30> helper 'int (int)'\n\
               | |-VisibilityAttr 0xbeef <col:1> Hidden\n\
               | `-FallThroughAttr 0xcafe <col:5>\n";
    let meta = parse_text_ast_from_reader(&mut Cursor::new(txt.as_bytes()), &ast).unwrap();
    assert_eq!(meta.visibility.get("0x4").map(|s| s.as_str()), Some("Hidden"));

    let mut tr = C2Lean::new(Config {
        source_name: "/tmp/t.c".into(),
        namespace: "Test.T".into(),
        tu_name: "tTU".into(),
        c_name: "t.c".into(),
        extra_imports: vec![],
        extra_includes: vec![],
        local_includes: vec![],
        emit_decls: true,
        self_contained: true,
        compiler_headers: HashSet::new(),
        project_headers: None::<PathBuf>,
        generated_headers: None::<PathBuf>,
    });
    tr.visibility = meta.visibility;
    tr.attr_args = meta.attr_args;
    let out = tr.translate(&ast).unwrap();
    // Unified C99.DSL: no `#[unproved]`, preserves `__c_fallthrough;` and hidden visibility!
    assert!(!out.contains("#[unproved]"), "must not emit #[unproved]:\n{out}");
    assert!(out.contains("c_link_alias C2L_HIDDEN := hidden"), "{out}");
    assert!(out.contains("c_pp \"#undef C99_HIDDEN\""), "{out}");
    assert!(out.contains("c_fn int C2L_HIDDEN helper(int x) {"), "{out}");
    assert!(out.contains("  __c_fallthrough;"), "{out}");
    assert!(out.contains("  return x;"), "{out}");
}
