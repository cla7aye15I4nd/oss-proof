//! Modular Core-IR lowering & emission facade.
//!
//! Splits the Clang AST -> `Core.TranslationUnit` pipeline cleanly across:
//! - `ir`: Core-IR Rust AST types and Lean pretty-printing helpers
//! - `layout`: Clang `#include` and `-fdump-record-layouts` extraction
//! - `ctype`: Strict C type parsing, `sizeof`/`alignof`, and `offsetof` resolution
//! - `lower_init`: `FnLowerCtx` and local/global initializer lowering
//! - `lower_expr`: Expression, lvalue, and C literal ANF lowering
//! - `lower_stmt`: Statement, loop, switch, and scope lowering
//! - `lower_tu`: Top-level TU lowering, typedefs, and constant folding
//! - `emit_lean` / `emit_json`: Lean 4 and lossless compact JSON emitters

pub use super::layout::{extract_active_includes, extract_record_layouts};
pub use super::lower_tu::{translate_to_core_lean, CoreConfig};

#[cfg(test)]
mod tests {
    use super::super::ctype::parse_ctype;
    use super::super::ir::{CTy, InitSlot};
    use super::super::layout::{parse_record_layouts, sanitize_record_tag, split_field_decl};
    use super::super::lower_expr::{
        normalize_int_for_kind, unescape_c_string, unescape_wide_c_string,
    };

    #[test]
    fn test_parse_ctype_fn_struct_and_const_ptr() {
        let ty = parse_ctype("struct list_wc *(struct list_wc *, const char *)");
        assert!(matches!(ty, CTy::FnPtr { .. }));
        if let CTy::FnPtr { ret, params, variadic } = ty {
            assert_eq!(*ret, CTy::Ptr(Box::new(CTy::Struct("list_wc".into()))));
            assert_eq!(params.len(), 2);
            assert!(!variadic);
        }
        let ptr_const_ptr = parse_ctype("char *const *");
        assert_eq!(
            ptr_const_ptr,
            CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::Ptr(Box::new(CTy::Int("i8")))))))
        );
        assert_eq!(
            parse_ctype("const char *restrict"),
            CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::Int("i8")))))
        );
        assert_eq!(
            parse_ctype("struct _IO_FILE *__restrict"),
            CTy::Ptr(Box::new(CTy::Struct("_IO_FILE".into())))
        );
        assert_eq!(
            parse_ctype("struct timeval *restrict"),
            CTy::Ptr(Box::new(CTy::Struct("timeval".into())))
        );
        assert_eq!(
            parse_ctype("void *restrict"),
            CTy::Ptr(Box::new(CTy::Void))
        );
        assert_eq!(
            parse_ctype("char *const restrict"),
            CTy::Const(Box::new(CTy::Ptr(Box::new(CTy::Int("i8")))))
        );
        assert_eq!(
            parse_ctype("struct restrict_info *"),
            CTy::Ptr(Box::new(CTy::Struct("restrict_info".into())))
        );
    }

    #[test]
    fn test_parse_record_layouts_basic() {
        let dump = "\
*** Dumping AST Record Layout
         0 | struct list_wc
         0 |   struct list_node * first
         8 |   struct list_node * last
     16:0-0 |   unsigned int flag0
     16:1-1 |   unsigned int flag1
     16:2-25 |   int flags24
           | [sizeof=24, align=8]
";
        let map = parse_record_layouts(dump).unwrap();
        let lay = map.get("list_wc").expect("list_wc layout");
        assert_eq!(lay.size, 24);
        assert_eq!(lay.align, 8);
        assert_eq!(lay.fields.len(), 5);
        assert_eq!(lay.fields[0].name, "first");
        assert_eq!(lay.fields[0].offset, 0);
        assert_eq!(lay.fields[0].bit_offset, None);
        assert_eq!(lay.fields[1].name, "last");
        assert_eq!(lay.fields[1].offset, 8);
        assert_eq!(lay.fields[2].bit_offset, Some((0, 1)));
        assert_eq!(lay.fields[3].bit_offset, Some((1, 1)));
        assert_eq!(lay.fields[4].bit_offset, Some((2, 24)));
    }

    #[test]
    fn test_parse_ctype_ptr_to_array_multidim_and_anon_union() {
        assert_eq!(
            parse_ctype("const unsigned char (*)[16]"),
            CTy::Ptr(Box::new(CTy::Array(
                Box::new(CTy::Const(Box::new(CTy::Int("u8")))),
                16
            )))
        );
        assert_eq!(
            parse_ctype("int [3][4]"),
            CTy::Array(Box::new(CTy::Array(Box::new(CTy::Int("i32")), 4)), 3)
        );
        assert_eq!(
            parse_ctype("union (unnamed union at include/des.h:43:5) *"),
            CTy::Ptr(Box::new(CTy::Union("__anon_des_h_43_5".into())))
        );
        assert_eq!(
            sanitize_record_tag("(unnamed struct at include/point.h:28:9)"),
            sanitize_record_tag("(unnamed at include/point.h:28:9)")
        );
        assert_eq!(
            sanitize_record_tag("Outer::(unnamed at foo.h:10:3)"),
            "__anon_foo_h_10_3"
        );
        assert_eq!(
            sanitize_record_tag("S::(unnamed at execute/20100708-1.c:7:3)"),
            sanitize_record_tag("(unnamed struct at execute/20100708-1.c:7:3)")
        );
        assert_eq!(
            sanitize_record_tag("(unnamed at execute/931102-1.c:3:3)"),
            sanitize_record_tag("T::(unnamed at execute/931102-1.c:3:3)")
        );
        assert_ne!(
            sanitize_record_tag("buf_chunk::(unnamed at lib/bufq.c:38:3)"),
            sanitize_record_tag("ifaddrs::(unnamed at /usr/include/ifaddrs.h:38:3)")
        );
    }

    #[test]
    fn test_parse_record_layouts_unnamed_typedef_and_nested_anon() {
        let dump = "\
*** Dumping AST Record Layout
         0 | gz_state
         0 |   int mode
         8 |   union (anonymous at foo.h:10:3)
         8 |     struct (anonymous at foo.h:11:5)
         8 |       int lo
        12 |       int hi
         8 |     unsigned long full
           | [sizeof=16, align=8]
";
        let map = parse_record_layouts(dump).unwrap();
        let lay = map.get("gz_state").expect("gz_state layout");
        assert_eq!(lay.size, 16);
        let names: Vec<&str> = lay.fields.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, vec!["mode", "lo", "hi", "full"]);
        assert_eq!(lay.fields[1].offset, 8);
        assert_eq!(lay.fields[2].offset, 12);
        assert_eq!(lay.fields[3].offset, 8);
    }

    #[test]
    fn test_octal_escape_fnptr_field_and_const_fnptr() {
        assert_eq!(
            unescape_c_string("\"a\\00012\\077\\x0a\""),
            vec![b'a', 0, b'1', b'2', b'?', b'\n']
        );
        assert_eq!(
            split_field_decl("int (*)(int) fn"),
            Some(("int (*)(int)".to_string(), "fn".to_string()))
        );
        assert_eq!(
            parse_ctype("int (*const)(int)"),
            CTy::Const(Box::new(CTy::FnPtr {
                ret: Box::new(CTy::Int("i32")),
                params: vec![CTy::Int("i32")],
                variadic: false,
            }))
        );
    }

    #[test]
    fn test_int128_fnptr_array_and_anon_init_tree() {
        assert_eq!(parse_ctype("__int128"), CTy::Int("i128"));
        assert_eq!(parse_ctype("unsigned __int128"), CTy::Int("u128"));
        assert_eq!(
            parse_ctype("int (**)(void)"),
            CTy::Ptr(Box::new(CTy::FnPtr {
                ret: Box::new(CTy::Int("i32")),
                params: vec![],
                variadic: false,
            }))
        );
        assert_eq!(
            parse_ctype("int (*[8])(void)"),
            CTy::Array(
                Box::new(CTy::FnPtr {
                    ret: Box::new(CTy::Int("i32")),
                    params: vec![],
                    variadic: false,
                }),
                8
            )
        );
        let dump = "\
*** Dumping AST Record Layout
         0 | struct s
         0 |   int a
         4 |   struct s::(anonymous at t.c:1:12)
         4 |     int b
         8 |     int c
        12 |   int d
           | [sizeof=16, align=4]
";
        let map = parse_record_layouts(dump).unwrap();
        let lay = map.get("s").expect("struct s");
        assert_eq!(lay.init_tree.len(), 3);
        assert!(matches!(lay.init_tree[0], InitSlot::Field(0)));
        assert!(matches!(lay.init_tree[1], InitSlot::AnonRecord { is_union: false, ref slots } if slots.len() == 2));
        assert!(matches!(lay.init_tree[2], InitSlot::Field(3)));
        assert_eq!(normalize_int_for_kind(0xffffffff_i128, "i8"), -1);
        assert_eq!(
            normalize_int_for_kind(0xf000000000000000_u64 as i128, "i64"),
            -1152921504606846976_i128
        );
        assert_eq!(split_field_decl("unsigned int "), None);
        assert_eq!(split_field_decl("unsigned int s"), Some(("unsigned int".to_string(), "s".to_string())));
    }

    #[test]
    fn test_fnptr_param_and_const_fnptr_array() {
        assert_eq!(
            parse_ctype("void (struct bufref *, const void *, unsigned long, void (*)(void *))"),
            CTy::FnPtr {
                ret: Box::new(CTy::Void),
                params: vec![
                    CTy::Ptr(Box::new(CTy::Struct("bufref".to_string()))),
                    CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::Void)))),
                    CTy::Int("u64"),
                    CTy::FnPtr {
                        ret: Box::new(CTy::Void),
                        params: vec![CTy::Ptr(Box::new(CTy::Void))],
                        variadic: false,
                    },
                ],
                variadic: false,
            }
        );
        assert_eq!(
            parse_ctype("int (*const[6])(void)"),
            CTy::Array(
                Box::new(CTy::Const(Box::new(CTy::FnPtr {
                    ret: Box::new(CTy::Int("i32")),
                    params: vec![],
                    variadic: false,
                }))),
                6
            )
        );
        assert_eq!(
            parse_ctype("int (*const *)(void)"),
            CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::FnPtr {
                ret: Box::new(CTy::Int("i32")),
                params: vec![],
                variadic: false,
            }))))
        );
        assert_eq!(parse_ctype("enum StatusCode"), CTy::Int("u32"));
    }

    #[test]
    fn test_unescape_wide_and_utf_string_literals() {
        assert_eq!(unescape_wide_c_string(r#"L"foo""#), vec![102, 111, 111]);
        assert_eq!(unescape_wide_c_string(r#"L"\304""#), vec![196]);
        assert_eq!(
            unescape_wide_c_string(r#"L"\304\x20AC\x1F600""#),
            vec![0xC4, 0x20AC, 0x1F600]
        );
        // Clang splits adjacent segments after `\x...` when followed by a hex digit.
        assert_eq!(
            unescape_wide_c_string(r#"L"\x1234""A""#),
            vec![0x1234, 0x41]
        );
        // UTF-16 encodes code points above U+FFFF into surrogate pairs; raw `\x` stays single unit.
        assert_eq!(
            unescape_wide_c_string(r#"u"foo\304\u20AC\U0001F600""#),
            vec![102, 111, 111, 0xC4, 0x20AC, 0xD83D, 0xDE00]
        );
        assert_eq!(unescape_wide_c_string(r#"u"\xD800""#), vec![0xD800]);
        assert_eq!(
            unescape_wide_c_string(r#"U"foo\304\u20AC\U0001F600""#),
            vec![102, 111, 111, 0xC4, 0x20AC, 0x1F600]
        );
        // Raw UTF-8 characters inside wide literals decode to Unicode code points.
        assert_eq!(unescape_wide_c_string("L\"Ä\""), vec![0xC4]);
        // UTF-8 prefix `u8"..."` and additional standard escapes `\a\b\f\v\?`.
        assert_eq!(
            unescape_c_string(r#"u8"foo\303\204""#),
            vec![b'f', b'o', b'o', 0xC3, 0x84]
        );
        assert_eq!(
            unescape_c_string(r#""\a\b\f\n\r\t\v\\\'\"\?""#),
            vec![0x07, 0x08, 0x0c, b'\n', b'\r', b'\t', 0x0b, b'\\', b'\'', b'"', b'?']
        );
        assert_eq!(unescape_wide_c_string(r#"L"""#), Vec::<u32>::new());
        assert_eq!(unescape_c_string(r#""""#), Vec::<u8>::new());
    }
}
