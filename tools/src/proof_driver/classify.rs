//! AST/token-level feature extraction and bottom-up C0–C5 classification.
//!
//! Tiers (with C4 + C5 cleanly partitioning legacy `CLASS_4_HARD`):
//!   - `C0` (`CLASS_0_TRIVIAL`)     : pure leaf (no loops, no calls, no ptr deref/write, no globals)
//!   - `C1` (`CLASS_1_ACCESSOR`)    : no loops, no external calls (at most C0 internal callees),
//!                                    fixed struct/pointer/global access, LOC <= 45
//!   - `C2` (`CLASS_2_WRAPPER`)     : no loops, thin null-guard / forwarding / malloc / free wrapper
//!   - `C3` (`CLASS_3_SIMPLE_LOOP`) : single non-nested loop without alloc, unsafe ext calls, or complex ptr arith
//!   - `C4` (`CLASS_4_COMPLEX`)     : multi-loop / nested loops, dynamic alloc, recursion, goto,
//!                                    complex ptr arith, large body, or orchestrating C4/C5 callees
//!   - `C5` (`CLASS_5_SYSTEM`)      : inline asm, concurrency/atomics, variadic/va_list,
//!                                    stdio/POSIX I/O, qsort/bsearch/setjmp/longjmp, fn-ptr callbacks

use std::collections::{BTreeSet, HashSet};
use std::sync::Mutex;
use std::thread;

use super::dag::CallGraphResult;
use super::dedup::{CanonicalFn, DedupLibrary};
use super::parser::{find_matching, tokenize, TokKind, Token};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Tier {
    C0,
    C1,
    C2,
    C3,
    C4,
    C5,
}

impl Tier {
    pub const ALL: [Tier; 6] = [Tier::C0, Tier::C1, Tier::C2, Tier::C3, Tier::C4, Tier::C5];

    pub fn short_name(self) -> &'static str {
        match self {
            Tier::C0 => "C0",
            Tier::C1 => "C1",
            Tier::C2 => "C2",
            Tier::C3 => "C3",
            Tier::C4 => "C4",
            Tier::C5 => "C5",
        }
    }

    pub fn full_name(self) -> &'static str {
        match self {
            Tier::C0 => "CLASS_0_TRIVIAL",
            Tier::C1 => "CLASS_1_ACCESSOR",
            Tier::C2 => "CLASS_2_WRAPPER",
            Tier::C3 => "CLASS_3_SIMPLE_LOOP",
            Tier::C4 => "CLASS_4_COMPLEX",
            Tier::C5 => "CLASS_5_SYSTEM",
        }
    }

    pub fn legacy_name(self) -> &'static str {
        match self {
            Tier::C0 => "CLASS_0_TRIVIAL",
            Tier::C1 => "CLASS_1_ACCESSOR",
            Tier::C2 => "CLASS_2_WRAPPER",
            Tier::C3 => "CLASS_3_SIMPLE_LOOP",
            Tier::C4 | Tier::C5 => "CLASS_4_HARD",
        }
    }

    pub fn is_hard(self) -> bool {
        matches!(self, Tier::C4 | Tier::C5)
    }
}

#[derive(Debug, Clone, Default)]
pub struct FnFeatures {
    pub loc: usize,
    pub loop_count: usize,
    pub max_loop_depth: usize,
    pub has_goto: bool,
    pub has_switch: bool,
    pub switch_arms: usize,
    pub has_asm: bool,
    pub is_variadic: bool,
    pub has_va_arg: bool,
    pub has_fn_ptr_param: bool,
    pub has_alloc: bool,
    pub has_free: bool,
    pub has_stdio_io: bool,
    pub has_concurrency: bool,
    pub has_complex_algo_call: bool,
    pub has_bitfield_access: bool,
    pub has_ptr_deref: bool,
    pub has_ptr_write: bool,
    pub has_ptr_arith: bool,
    pub has_complex_ptr_arith: bool,
    pub has_double_ptr: bool,
    pub has_null_guard: bool,
    pub uses_globals: Vec<String>,
    pub uses_mutable_globals: Vec<String>,
    pub writes_globals: Vec<String>,
    pub indirect_calls: Vec<String>,
    pub macro_calls: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct FnAnalysis {
    pub features: FnFeatures,
    pub internal_call_ids: Vec<usize>,
    pub internal_calls: Vec<String>,
    pub external_calls: Vec<String>,
    pub scc_id: usize,
    pub is_recursive: bool,
    pub wave: usize,
    pub tier: Tier,
    pub reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Keyword & Standard-Library Classification Tables
// ---------------------------------------------------------------------------

fn is_c_keyword(s: &str) -> bool {
    matches!(
        s,
        "auto"
            | "break"
            | "case"
            | "char"
            | "const"
            | "continue"
            | "default"
            | "do"
            | "double"
            | "else"
            | "enum"
            | "extern"
            | "float"
            | "for"
            | "goto"
            | "if"
            | "inline"
            | "int"
            | "long"
            | "register"
            | "restrict"
            | "return"
            | "short"
            | "signed"
            | "sizeof"
            | "static"
            | "struct"
            | "switch"
            | "typedef"
            | "union"
            | "unsigned"
            | "void"
            | "volatile"
            | "while"
            | "_Bool"
            | "_Complex"
            | "_Imaginary"
            | "_Alignof"
            | "_Alignas"
            | "_Atomic"
            | "_Generic"
            | "_Noreturn"
            | "_Static_assert"
            | "typeof"
            | "__typeof__"
            | "__alignof__"
            | "__extension__"
            | "__attribute__"
            | "NULL"
            | "true"
            | "false"
    )
}

fn is_c_type_word(s: &str) -> bool {
    matches!(
        s,
        "void"
            | "char"
            | "short"
            | "int"
            | "long"
            | "float"
            | "double"
            | "signed"
            | "unsigned"
            | "const"
            | "volatile"
            | "restrict"
            | "struct"
            | "union"
            | "enum"
            | "static"
            | "extern"
            | "inline"
            | "register"
            | "_Bool"
            | "_Atomic"
            | "size_t"
            | "ssize_t"
            | "ptrdiff_t"
            | "intptr_t"
            | "uintptr_t"
            | "int8_t"
            | "uint8_t"
            | "int16_t"
            | "uint16_t"
            | "int32_t"
            | "uint32_t"
            | "int64_t"
            | "uint64_t"
            | "bool"
            | "va_list"
    )
}

fn is_alloc_fn(s: &str) -> bool {
    matches!(
        s,
        "malloc"
            | "calloc"
            | "realloc"
            | "reallocarray"
            | "aligned_alloc"
            | "posix_memalign"
            | "valloc"
            | "alloca"
            | "__builtin_alloca"
            | "strdup"
            | "strndup"
            | "zcalloc"
    )
}

fn is_free_fn(s: &str) -> bool {
    matches!(s, "free" | "zcfree")
}

pub fn is_safe_ext_libc(s: &str) -> bool {
    matches!(
        s,
        "free"
            | "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "memchr"
            | "strlen"
            | "strnlen"
            | "strcmp"
            | "strncmp"
            | "strchr"
            | "strrchr"
            | "strstr"
            | "strcpy"
            | "strncpy"
            | "strcat"
            | "strncat"
            | "strcasecmp"
            | "strncasecmp"
            | "tolower"
            | "toupper"
            | "isalpha"
            | "isdigit"
            | "isxdigit"
            | "isspace"
            | "isalnum"
            | "islower"
            | "isupper"
            | "isascii"
            | "strerror"
            | "abs"
            | "labs"
            | "llabs"
    )
}

fn is_stdio_io_fn(s: &str) -> bool {
    matches!(
        s,
        "fopen"
            | "fdopen"
            | "freopen"
            | "fclose"
            | "fread"
            | "fwrite"
            | "fgets"
            | "fputs"
            | "fgetc"
            | "fputc"
            | "getc"
            | "putc"
            | "ungetc"
            | "fflush"
            | "fseek"
            | "fseeko"
            | "ftell"
            | "ftello"
            | "rewind"
            | "feof"
            | "ferror"
            | "fileno"
            | "printf"
            | "fprintf"
            | "sprintf"
            | "snprintf"
            | "vprintf"
            | "vfprintf"
            | "vsprintf"
            | "vsnprintf"
            | "scanf"
            | "fscanf"
            | "sscanf"
            | "open"
            | "open64"
            | "close"
            | "read"
            | "write"
            | "pread"
            | "pwrite"
            | "lseek"
            | "lseek64"
            | "fcntl"
            | "ioctl"
            | "stat"
            | "fstat"
            | "lstat"
            | "mmap"
            | "munmap"
            | "perror"
    )
}

fn is_concurrency_tok(s: &str) -> bool {
    matches!(
        s,
        "pthread_mutex_lock"
            | "pthread_mutex_unlock"
            | "pthread_mutex_trylock"
            | "pthread_mutex_init"
            | "pthread_mutex_destroy"
            | "pthread_once"
            | "pthread_rwlock_rdlock"
            | "pthread_rwlock_wrlock"
            | "pthread_rwlock_unlock"
            | "pthread_create"
            | "pthread_join"
            | "mtx_lock"
            | "mtx_unlock"
            | "call_once"
            | "_Atomic"
            | "atomic_load"
            | "atomic_store"
            | "atomic_fetch_add"
            | "atomic_compare_exchange_weak"
            | "atomic_compare_exchange_strong"
            | "__sync_synchronize"
            | "__atomic_load_n"
            | "__atomic_store_n"
            | "__atomic_exchange_n"
    )
}

fn is_complex_algo_fn(s: &str) -> bool {
    matches!(s, "qsort" | "qsort_r" | "bsearch" | "setjmp" | "longjmp" | "_longjmp")
}

fn is_asm_tok(s: &str) -> bool {
    matches!(s, "asm" | "__asm" | "__asm__" | "c_asm")
}

// ---------------------------------------------------------------------------
// Token-Level Loop & Pointer Analysis
// ---------------------------------------------------------------------------

pub fn compute_loop_stats(src: &str, tokens: &[Token]) -> (usize, usize) {
    let mut loop_count = 0usize;
    let mut max_depth = 0usize;
    let mut brace_stack: Vec<bool> = Vec::new();
    let mut pending_loops = 0usize;
    let mut active_loops = 0usize;
    let mut single_loop_depths: Vec<usize> = Vec::new();

    let n = tokens.len();
    let mut i = 0usize;
    while i < n {
        let tok = tokens[i];
        match tok.kind {
            TokKind::Ident => {
                let s = tok.text(src);
                if s == "do" {
                    loop_count += 1;
                    pending_loops += 1;
                    i += 1;
                    continue;
                }
                if s == "for" || s == "while" {
                    if i + 1 < n && tokens[i + 1].kind == TokKind::LParen {
                        if let Some(rp) = find_matching(tokens, i + 1, TokKind::LParen, TokKind::RParen) {
                            let is_do_while_tail = s == "while"
                                && rp + 1 < n
                                && tokens[rp + 1].kind == TokKind::Semi
                                && i > 0
                                && tokens[i - 1].kind == TokKind::RBrace;
                            if !is_do_while_tail {
                                loop_count += 1;
                                pending_loops += 1;
                            }
                            i = rp + 1;
                            continue;
                        }
                    }
                    loop_count += 1;
                    pending_loops += 1;
                }
            }
            TokKind::LBrace => {
                if pending_loops > 0 {
                    active_loops += pending_loops;
                    max_depth = max_depth.max(active_loops);
                    brace_stack.push(true);
                    for _ in 0..(pending_loops - 1) {
                        single_loop_depths.push(brace_stack.len() - 1);
                    }
                    pending_loops = 0;
                } else {
                    brace_stack.push(false);
                }
            }
            TokKind::RBrace => {
                if let Some(was_loop) = brace_stack.pop() {
                    if was_loop {
                        active_loops = active_loops.saturating_sub(1);
                    }
                    while single_loop_depths.last().copied() == Some(brace_stack.len()) {
                        single_loop_depths.pop();
                        active_loops = active_loops.saturating_sub(1);
                    }
                }
            }
            TokKind::Semi => {
                if pending_loops > 0 {
                    active_loops += pending_loops;
                    max_depth = max_depth.max(active_loops);
                    active_loops -= pending_loops;
                    pending_loops = 0;
                }
                while single_loop_depths.last().copied() == Some(brace_stack.len()) {
                    single_loop_depths.pop();
                    active_loops = active_loops.saturating_sub(1);
                }
            }
            _ => {}
        }
        i += 1;
    }

    if pending_loops > 0 {
        max_depth = max_depth.max(active_loops + pending_loops);
    }
    (loop_count, max_depth)
}

/// Find the matching `(` searching backward from a `)` at `close_idx`.
fn find_matching_lparen_back(tokens: &[Token], close_idx: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut idx = close_idx;
    loop {
        match tokens[idx].kind {
            TokKind::RParen => depth += 1,
            TokKind::LParen => {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
        if idx == 0 {
            return None;
        }
        idx -= 1;
    }
}

/// Determine whether `tokens[star_idx]` (a `TokKind::Star`) is a unary pointer dereference `*expr`
/// rather than binary multiplication (`75 * (d < 26)`) or a pointer declaration (`const uint32_t *s_end = ...`).
pub fn is_unary_star(src: &str, tokens: &[Token], star_idx: usize) -> bool {
    if star_idx == 0 {
        return true;
    }
    let prev = tokens[star_idx - 1];
    match prev.kind {
        TokKind::LParen
        | TokKind::LBracket
        | TokKind::LBrace
        | TokKind::Comma
        | TokKind::Semi
        | TokKind::Eq
        | TokKind::PlusEq
        | TokKind::MinusEq
        | TokKind::StarEq
        | TokKind::SlashEq
        | TokKind::PercentEq
        | TokKind::AmpEq
        | TokKind::PipeEq
        | TokKind::CaretEq
        | TokKind::ShlEq
        | TokKind::ShrEq
        | TokKind::Bang
        | TokKind::Amp
        | TokKind::AmpAmp
        | TokKind::Pipe
        | TokKind::PipePipe
        | TokKind::Caret
        | TokKind::Tilde
        | TokKind::Question
        | TokKind::Colon
        | TokKind::Plus
        | TokKind::Minus
        | TokKind::Lt
        | TokKind::Gt
        | TokKind::LtEq
        | TokKind::GtEq
        | TokKind::EqEq
        | TokKind::BangEq
        | TokKind::Shl
        | TokKind::Shr
        | TokKind::Star
        | TokKind::Slash
        | TokKind::Percent => true,
        TokKind::Ident => matches!(prev.text(src), "return" | "case" | "else" | "do"),
        TokKind::RParen => {
            // Unary if `)` closes an `if (...)`, `while (...)`, or `for (...)` condition,
            // e.g. `if (p) *p = 1;` — NOT `(a + b) * c` or `sizeof(int) * n`!
            if let Some(lp) = find_matching_lparen_back(tokens, star_idx - 1) {
                if lp > 0 && tokens[lp - 1].kind == TokKind::Ident {
                    return matches!(tokens[lp - 1].text(src), "if" | "while" | "for");
                }
            }
            false
        }
        _ => false,
    }
}

fn is_stmt_boundary(tokens: &[Token], idx: usize) -> bool {
    if idx == 0 {
        return true;
    }
    matches!(
        tokens[idx - 1].kind,
        TokKind::Semi | TokKind::LBrace | TokKind::RBrace | TokKind::Colon
    )
}

fn is_decl_type_starter(s: &str, all_typedefs: &BTreeSet<String>) -> bool {
    is_c_type_word(s) || all_typedefs.contains(s)
}

fn resolve_internal_call(lib: &DedupLibrary, rep_tu_idx: usize, cname: &str) -> Option<usize> {
    if let Some(&cid) = lib.tu_fn_lookup.get(&(rep_tu_idx, cname.to_string())) {
        return Some(cid);
    }
    if let Some(&cid) = lib.extern_fn_lookup.get(cname) {
        return Some(cid);
    }
    if let Some(ids) = lib.all_fn_lookup.get(cname) {
        if ids.len() == 1 {
            return Some(ids[0]);
        }
    }
    None
}

pub fn extract_features_for_fn(cf: &CanonicalFn, lib: &DedupLibrary) -> FnAnalysis {
    let fn_rec = &cf.rep;
    let decls = &lib.decls;
    let mut feat = FnFeatures {
        loc: fn_rec.loc,
        is_variadic: fn_rec.params.iter().any(|p| p.raw == "..."),
        has_fn_ptr_param: fn_rec.params.iter().any(|p| p.is_fn_ptr),
        ..Default::default()
    };

    // Build expanded body (1-level macro expansion when project defines macros)
    let mut expanded_src = fn_rec.body_src.clone();
    let base_toks = tokenize(&fn_rec.body_src);
    let mut used_macros = BTreeSet::new();
    if !decls.macros.is_empty() {
        for t in &base_toks {
            if t.kind == TokKind::Ident {
                let s = t.text(&fn_rec.body_src);
                if let Some(rhs) = decls.macros.get(s) {
                    if used_macros.insert(s.to_string()) {
                        expanded_src.push('\n');
                        expanded_src.push_str(rhs);
                    }
                }
            }
        }
    }
    let tokens = if used_macros.is_empty() {
        base_toks
    } else {
        tokenize(&expanded_src)
    };
    let src = &expanded_src;
    let n = tokens.len();

    feat.macro_calls = used_macros.into_iter().collect();

    // Loops
    let (lc, ld) = compute_loop_stats(src, &tokens);
    feat.loop_count = lc;
    feat.max_loop_depth = ld;

    // Pre-collect identifiers present in body for O(|body|) filtering
    let mut body_idents: HashSet<&str> = HashSet::with_capacity(n / 2 + 8);
    for t in &tokens {
        if t.kind == TokKind::Ident {
            body_idents.insert(t.text(src));
        }
    }

    // Control-flow & low-level token features
    for (idx, t) in tokens.iter().enumerate() {
        if t.kind == TokKind::Ident {
            let s = t.text(src);
            match s {
                "goto" => feat.has_goto = true,
                "switch" => feat.has_switch = true,
                "case" | "default" => feat.switch_arms += 1,
                "va_list" | "va_start" | "va_arg" | "va_end" | "va_copy" => feat.has_va_arg = true,
                _ => {
                    if is_asm_tok(s) {
                        feat.has_asm = true;
                    }
                    if is_concurrency_tok(s) {
                        feat.has_concurrency = true;
                    }
                }
            }
        } else if t.kind == TokKind::Star
            && idx + 2 < n
            && tokens[idx + 1].kind == TokKind::Star
            && matches!(tokens[idx + 2].kind, TokKind::Ident | TokKind::LParen)
        {
            feat.has_double_ptr = true;
        }
    }
    if fn_rec
        .params
        .iter()
        .any(|p| p.type_str.bytes().filter(|&b| b == b'*').count() >= 2)
    {
        feat.has_double_ptr = true;
    }

    // Active pointer typedefs for this library
    let tu_ptrs = &decls.ptr_typedefs;

    // Identify pointer vars, fn-ptr vars, and local variables (for accurate shadowing)
    let mut ptr_vars: HashSet<String> = fn_rec
        .params
        .iter()
        .filter(|p| p.is_ptr && !p.name.is_empty())
        .map(|p| p.name.clone())
        .collect();
    let mut fn_ptr_vars: HashSet<String> = fn_rec
        .params
        .iter()
        .filter(|p| p.is_fn_ptr && !p.name.is_empty())
        .map(|p| p.name.clone())
        .collect();
    let mut local_vars: HashSet<String> = fn_rec
        .params
        .iter()
        .filter(|p| !p.name.is_empty())
        .map(|p| p.name.clone())
        .collect();

    // Scan local variable declarations at statement boundaries
    let mut i = 0usize;
    while i < n {
        if is_stmt_boundary(&tokens, i) && tokens[i].kind == TokKind::Ident {
            let first = tokens[i].text(src);
            if first != "return"
                && first != "goto"
                && first != "case"
                && first != "else"
                && first != "if"
                && first != "while"
                && first != "for"
                && first != "switch"
                && first != "do"
                && first != "break"
                && first != "continue"
                && is_decl_type_starter(first, &decls.all_typedef_names)
            {
                let is_local_static = first == "static";
                let mut base_is_ptr_td =
                    tu_ptrs.contains(first) || decls.ptr_typedefs.contains(first);
                let mut j = i + 1;
                // Consume leading type words / tags (`unsigned long`, `struct Foo`, `const T`)
                while j < n && tokens[j].kind == TokKind::Ident {
                    let w = tokens[j].text(src);
                    if tu_ptrs.contains(w) || decls.ptr_typedefs.contains(w) {
                        base_is_ptr_td = true;
                    }
                    // If followed by `;`, `=`, `,`, `[`, or `)` then `tokens[j]` is the declarator name!
                    if j + 1 < n
                        && matches!(
                            tokens[j + 1].kind,
                            TokKind::Semi | TokKind::Eq | TokKind::Comma | TokKind::LBracket
                        )
                    {
                        break;
                    }
                    if !is_decl_type_starter(w, &decls.all_typedef_names)
                        && !(j > i
                            && tokens[j - 1].kind == TokKind::Ident
                            && matches!(tokens[j - 1].text(src), "struct" | "union" | "enum"))
                    {
                        break;
                    }
                    j += 1;
                }
                // Parse comma-separated declarators up to `;`
                let mut paren = 0usize;
                let mut brace = 0usize;
                let mut saw_star = false;
                let mut in_init = false;
                while j < n {
                    match tokens[j].kind {
                        TokKind::Semi if paren == 0 && brace == 0 => break,
                        TokKind::LParen => {
                            // Local function-pointer declaration: `T (*fp)(...)`
                            if !in_init
                                && paren == 0
                                && brace == 0
                                && j + 2 < n
                                && tokens[j + 1].kind == TokKind::Star
                                && tokens[j + 2].kind == TokKind::Ident
                            {
                                let fp = tokens[j + 2].text(src).to_string();
                                if !is_local_static {
                                    local_vars.insert(fp.clone());
                                }
                                ptr_vars.insert(fp.clone());
                                fn_ptr_vars.insert(fp);
                            }
                            paren += 1;
                        }
                        TokKind::RParen => paren = paren.saturating_sub(1),
                        TokKind::LBrace => brace += 1,
                        TokKind::RBrace => brace = brace.saturating_sub(1),
                        TokKind::Eq if paren == 0 && brace == 0 => {
                            in_init = true;
                        }
                        TokKind::Comma if paren == 0 && brace == 0 => {
                            in_init = false;
                            saw_star = false;
                        }
                        TokKind::Star if !in_init && paren == 0 && brace == 0 => {
                            saw_star = true;
                        }
                        TokKind::Ident if !in_init && paren == 0 && brace == 0 => {
                            let vname = tokens[j].text(src);
                            if !is_c_keyword(vname) && !is_c_type_word(vname) {
                                let next_is_decl_end = j + 1 < n
                                    && matches!(
                                        tokens[j + 1].kind,
                                        TokKind::Semi
                                            | TokKind::Eq
                                            | TokKind::Comma
                                            | TokKind::LBracket
                                    );
                                if next_is_decl_end {
                                    if !is_local_static {
                                        local_vars.insert(vname.to_string());
                                    }
                                    if saw_star || base_is_ptr_td {
                                        ptr_vars.insert(vname.to_string());
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    j += 1;
                }
            }
        }
        i += 1;
    }

    // Calls: indirect, internal, external
    let mut internal_call_ids = BTreeSet::new();
    let mut internal_calls = BTreeSet::new();
    let mut external_calls = BTreeSet::new();
    let mut indirect_calls = BTreeSet::new();

    for idx in 0..n {
        // `->fn(` or `.fn(` -> indirect call
        if matches!(tokens[idx].kind, TokKind::Arrow | TokKind::Dot)
            && idx + 2 < n
            && tokens[idx + 1].kind == TokKind::Ident
            && tokens[idx + 2].kind == TokKind::LParen
        {
            indirect_calls.insert(tokens[idx + 1].text(src).to_string());
            continue;
        }
        // `(*fn)(` -> indirect call
        if tokens[idx].kind == TokKind::LParen
            && idx + 4 < n
            && tokens[idx + 1].kind == TokKind::Star
            && tokens[idx + 2].kind == TokKind::Ident
            && tokens[idx + 3].kind == TokKind::RParen
            && tokens[idx + 4].kind == TokKind::LParen
        {
            indirect_calls.insert(tokens[idx + 2].text(src).to_string());
            continue;
        }
        // Direct call `cname(`
        if tokens[idx].kind == TokKind::Ident
            && idx + 1 < n
            && tokens[idx + 1].kind == TokKind::LParen
        {
            let cname = tokens[idx].text(src);
            if is_c_keyword(cname)
                || is_c_type_word(cname)
                || decls.macros.contains_key(cname)
                || tu_ptrs.contains(cname)
                || decls.ptr_typedefs.contains(cname)
            {
                continue;
            }
            if idx > 0 && matches!(tokens[idx - 1].kind, TokKind::Arrow | TokKind::Dot) {
                indirect_calls.insert(cname.to_string());
                continue;
            }
            // Ignore parenthesized typedef cast like `(my_type)(x)`
            if idx > 0
                && tokens[idx - 1].kind == TokKind::LParen
                && decls.all_typedef_names.contains(cname)
            {
                continue;
            }
            if fn_ptr_vars.contains(cname) {
                indirect_calls.insert(cname.to_string());
                continue;
            }
            if let Some(cid) = resolve_internal_call(lib, cf.rep_tu_idx, cname) {
                internal_call_ids.insert(cid);
                internal_calls.insert(cname.to_string());
            } else {
                external_calls.insert(cname.to_string());
            }
        }
    }

    for c in internal_calls.iter().chain(external_calls.iter()) {
        if is_alloc_fn(c) {
            feat.has_alloc = true;
        }
        if is_free_fn(c) {
            feat.has_free = true;
        }
        if is_stdio_io_fn(c) {
            feat.has_stdio_io = true;
        }
        if is_complex_algo_fn(c) {
            feat.has_complex_algo_call = true;
        }
    }

    // Global variable usage & mutation (scoped to header + extern + TU static globals)
    let mut uses_globals = BTreeSet::new();
    let mut uses_mutable_globals = BTreeSet::new();
    let mut writes_globals = BTreeSet::new();

    for idx in 0..n {
        if tokens[idx].kind != TokKind::Ident {
            continue;
        }
        if idx > 0 && matches!(tokens[idx - 1].kind, TokKind::Arrow | TokKind::Dot) {
            continue;
        }
        let gname = tokens[idx].text(src);
        if gname == fn_rec.name || local_vars.contains(gname) {
            continue;
        }
        if let Some(gdecl) = decls.lookup_global_for_tu(cf.rep_tu_idx, gname) {
            // Skip if it's a function call `gname(...)` unless `gdecl` is a fn-ptr global
            if idx + 1 < n && tokens[idx + 1].kind == TokKind::LParen && !gdecl.raw_type.contains("(*") {
                continue;
            }
            uses_globals.insert(gname.to_string());
            if !gdecl.is_const {
                uses_mutable_globals.insert(gname.to_string());
            }
            let written = (idx + 1 < n
                && (tokens[idx + 1].kind.is_assign_op()
                    || matches!(tokens[idx + 1].kind, TokKind::PlusPlus | TokKind::MinusMinus)))
                || (idx > 0
                    && matches!(tokens[idx - 1].kind, TokKind::PlusPlus | TokKind::MinusMinus));
            if written {
                writes_globals.insert(gname.to_string());
            }
        }
    }

    // Pointer dereferences, writes, arithmetic, bitfields, null guards
    let mut has_arrow = false;
    let mut has_index = false;
    let mut has_star_deref = false;
    let mut has_arrow_write = false;
    let mut has_idx_write = false;
    let mut has_star_write = false;
    let mut has_ptr_arith = false;
    let mut has_complex_ptr_arith = false;
    let mut has_null_guard = false;

    for idx in 0..n {
        match tokens[idx].kind {
            TokKind::Arrow => {
                has_arrow = true;
                if idx + 1 < n && tokens[idx + 1].kind == TokKind::Ident {
                    let fld = tokens[idx + 1].text(src);
                    if decls.bitfield_names.contains(fld) {
                        feat.has_bitfield_access = true;
                    }
                    // Check `++p->f` / `--p->f`
                    if idx >= 2
                        && tokens[idx - 1].kind == TokKind::Ident
                        && matches!(tokens[idx - 2].kind, TokKind::PlusPlus | TokKind::MinusMinus)
                    {
                        has_arrow_write = true;
                    }
                    // Follow `.field` / `[expr]` chain after `->fld`
                    let mut k = idx + 2;
                    while k < n {
                        if tokens[k].kind == TokKind::Dot
                            && k + 1 < n
                            && tokens[k + 1].kind == TokKind::Ident
                        {
                            k += 2;
                        } else if tokens[k].kind == TokKind::LBracket {
                            if let Some(rb) =
                                find_matching(&tokens, k, TokKind::LBracket, TokKind::RBracket)
                            {
                                k = rb + 1;
                            } else {
                                break;
                            }
                        } else {
                            break;
                        }
                    }
                    if k < n
                        && (tokens[k].kind.is_assign_op()
                            || matches!(tokens[k].kind, TokKind::PlusPlus | TokKind::MinusMinus))
                    {
                        has_arrow_write = true;
                    }
                }
            }
            TokKind::Star => {
                if is_unary_star(src, &tokens, idx) {
                    // Check `*pvar` or `*(expr)`
                    if idx + 1 < n {
                        if tokens[idx + 1].kind == TokKind::Ident {
                            let target = tokens[idx + 1].text(src);
                            if ptr_vars.contains(target) {
                                has_star_deref = true;
                            }
                            let mut k = idx + 2;
                            if k < n
                                && matches!(tokens[k].kind, TokKind::PlusPlus | TokKind::MinusMinus)
                            {
                                k += 1;
                            }
                            if k < n && tokens[k].kind.is_assign_op() {
                                has_star_write = true;
                                has_star_deref = true;
                            }
                        } else if tokens[idx + 1].kind == TokKind::LParen {
                            has_star_deref = true;
                            if let Some(rp) =
                                find_matching(&tokens, idx + 1, TokKind::LParen, TokKind::RParen)
                            {
                                let mut k = rp + 1;
                                // Handle cast deref `*(T *)p = ...`
                                if k < n && tokens[k].kind == TokKind::Ident {
                                    k += 1;
                                }
                                if k < n
                                    && matches!(
                                        tokens[k].kind,
                                        TokKind::PlusPlus | TokKind::MinusMinus
                                    )
                                {
                                    k += 1;
                                }
                                if k < n && tokens[k].kind.is_assign_op() {
                                    has_star_write = true;
                                }
                            }
                        }
                    }
                    // `(*p) = ...`
                    if idx > 0
                        && tokens[idx - 1].kind == TokKind::LParen
                        && idx + 2 < n
                        && tokens[idx + 1].kind == TokKind::Ident
                        && tokens[idx + 2].kind == TokKind::RParen
                        && idx + 3 < n
                        && tokens[idx + 3].kind.is_assign_op()
                    {
                        has_star_write = true;
                        has_star_deref = true;
                    }
                }
            }
            TokKind::PlusPlus | TokKind::MinusMinus => {
                // `++*p` / `--*p`
                if idx + 2 < n
                    && tokens[idx + 1].kind == TokKind::Star
                    && matches!(tokens[idx + 2].kind, TokKind::Ident | TokKind::LParen)
                {
                    has_star_write = true;
                    has_star_deref = true;
                }
                // `++pvar` / `--pvar`
                if idx + 1 < n && tokens[idx + 1].kind == TokKind::Ident {
                    if ptr_vars.contains(tokens[idx + 1].text(src)) {
                        has_ptr_arith = true;
                    }
                }
            }
            TokKind::Ident => {
                let id = tokens[idx].text(src);
                // Indexing `p[i]` or `glob[i]`
                if idx + 1 < n && tokens[idx + 1].kind == TokKind::LBracket {
                    let is_ptr_or_glob = ptr_vars.contains(id)
                        || (uses_globals.contains(id) && !local_vars.contains(id));
                    if is_ptr_or_glob {
                        has_index = true;
                        if let Some(rb) =
                            find_matching(&tokens, idx + 1, TokKind::LBracket, TokKind::RBracket)
                        {
                            let mut k = rb + 1;
                            while k < n && tokens[k].kind == TokKind::Dot && k + 1 < n {
                                k += 2;
                            }
                            if k < n
                                && (tokens[k].kind.is_assign_op()
                                    || matches!(
                                        tokens[k].kind,
                                        TokKind::PlusPlus | TokKind::MinusMinus
                                    ))
                            {
                                has_idx_write = true;
                            }
                        }
                    }
                }
                // Pointer arithmetic `p++`, `p--`, `p += ...`, `p -= ...`
                if ptr_vars.contains(id) && idx + 1 < n {
                    match tokens[idx + 1].kind {
                        TokKind::PlusPlus | TokKind::MinusMinus => {
                            has_ptr_arith = true;
                        }
                        TokKind::PlusEq | TokKind::MinusEq => {
                            has_ptr_arith = true;
                            if idx + 2 < n {
                                let rhs_is_one = tokens[idx + 2].kind == TokKind::Number
                                    && tokens[idx + 2].text(src) == "1"
                                    && (idx + 3 >= n || tokens[idx + 3].kind == TokKind::Semi);
                                if !rhs_is_one
                                    && matches!(
                                        tokens[idx + 2].kind,
                                        TokKind::Ident | TokKind::LParen
                                    )
                                {
                                    has_complex_ptr_arith = true;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                // Null guard inside `if (...)`
                if id == "if"
                    && !ptr_vars.is_empty()
                    && !has_null_guard
                    && idx + 1 < n
                    && tokens[idx + 1].kind == TokKind::LParen
                {
                    if let Some(rp) =
                        find_matching(&tokens, idx + 1, TokKind::LParen, TokKind::RParen)
                    {
                        let cond = &tokens[idx + 2..rp];
                        if cond_checks_ptr_null(src, cond, &ptr_vars) {
                            has_null_guard = true;
                        }
                    }
                }
            }
            TokKind::Question => {
                // Ternary null guard: `p ? p->x : 0`, `(p != NULL) ? ... : ...`, `!p ? ... : ...`
                if !ptr_vars.is_empty() && !has_null_guard {
                    let cond = extract_cond_prefix_before(src, &tokens, idx, false);
                    if cond_checks_ptr_null(src, cond, &ptr_vars) {
                        has_null_guard = true;
                    }
                }
            }
            TokKind::AmpAmp | TokKind::PipePipe => {
                // Short-circuit null guard: `p && p->x`, `p != NULL && p->x`, `!p || p->x`, `p == NULL || p->x`
                if !ptr_vars.is_empty() && !has_null_guard {
                    let lhs = extract_cond_prefix_before(src, &tokens, idx, true);
                    if cond_checks_ptr_null(src, lhs, &ptr_vars) {
                        has_null_guard = true;
                    }
                }
            }
            _ => {}
        }
    }

    if feat.has_double_ptr && (has_arrow_write || has_idx_write || has_star_write) {
        has_complex_ptr_arith = true;
    }

    // Keep unused warning quiet for body_idents while retaining O(1) lookup potential
    let _ = body_idents.len();

    feat.has_ptr_deref = has_arrow || has_index || has_star_deref;
    feat.has_ptr_write = has_arrow_write || has_idx_write || has_star_write;
    feat.has_ptr_arith = has_ptr_arith;
    feat.has_complex_ptr_arith = has_complex_ptr_arith;
    feat.has_null_guard = has_null_guard;
    feat.uses_globals = uses_globals.into_iter().collect();
    feat.uses_mutable_globals = uses_mutable_globals.into_iter().collect();
    feat.writes_globals = writes_globals.into_iter().collect();
    feat.indirect_calls = indirect_calls.into_iter().collect();

    FnAnalysis {
        features: feat,
        internal_call_ids: internal_call_ids.into_iter().collect(),
        internal_calls: internal_calls.into_iter().collect(),
        external_calls: external_calls.into_iter().collect(),
        scc_id: 0,
        is_recursive: false,
        wave: 0,
        tier: Tier::C4,
        reasons: Vec::new(),
    }
}

/// Scan backward from `op_idx` (a `?`, `&&`, or `||` token) to extract the condition / LHS
/// sub-expression slice immediately preceding it at balanced parenthesis/bracket depth.
fn extract_cond_prefix_before<'a>(
    src: &str,
    tokens: &'a [Token],
    op_idx: usize,
    stop_at_logic: bool,
) -> &'a [Token] {
    if op_idx == 0 {
        return &tokens[0..0];
    }
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut k = op_idx;
    while k > 0 {
        k -= 1;
        match tokens[k].kind {
            TokKind::RParen => paren += 1,
            TokKind::LParen => {
                if paren == 0 {
                    return &tokens[k + 1..op_idx];
                }
                paren -= 1;
            }
            TokKind::RBracket => bracket += 1,
            TokKind::LBracket => {
                if bracket == 0 {
                    return &tokens[k + 1..op_idx];
                }
                bracket -= 1;
            }
            TokKind::Semi
            | TokKind::LBrace
            | TokKind::RBrace
            | TokKind::Comma
            | TokKind::Colon
            | TokKind::Question
                if paren == 0 && bracket == 0 =>
            {
                return &tokens[k + 1..op_idx];
            }
            TokKind::AmpAmp | TokKind::PipePipe
                if stop_at_logic && paren == 0 && bracket == 0 =>
            {
                return &tokens[k + 1..op_idx];
            }
            kind if paren == 0 && bracket == 0 && kind.is_assign_op() => {
                return &tokens[k + 1..op_idx];
            }
            TokKind::Ident
                if paren == 0
                    && bracket == 0
                    && matches!(tokens[k].text(src), "return" | "case") =>
            {
                return &tokens[k + 1..op_idx];
            }
            _ => {}
        }
    }
    &tokens[0..op_idx]
}

fn cond_checks_ptr_null(src: &str, cond: &[Token], ptr_vars: &HashSet<String>) -> bool {
    let m = cond.len();
    for j in 0..m {
        if cond[j].kind != TokKind::Ident {
            continue;
        }
        let name = cond[j].text(src);
        if !ptr_vars.contains(name) {
            continue;
        }
        // Skip dereferenced pointer expressions like `!p->x`, `p->x == 0`, `p[0] == 0`, or `q->p`.
        if j > 0 && matches!(cond[j - 1].kind, TokKind::Arrow | TokKind::Dot) {
            continue;
        }
        if j + 1 < m && matches!(cond[j + 1].kind, TokKind::Arrow | TokKind::Dot | TokKind::LBracket) {
            continue;
        }
        // `!p`
        if j > 0 && cond[j - 1].kind == TokKind::Bang {
            return true;
        }
        // `p == NULL` / `p != 0` / `p == ((void *)0)`
        if j + 2 < m && matches!(cond[j + 1].kind, TokKind::EqEq | TokKind::BangEq) {
            let rhs = cond[j + 2].text(src);
            if rhs == "NULL" || rhs == "0" || cond[j + 2].kind == TokKind::LParen {
                return true;
            }
        }
        // `NULL == p` / `0 != p`
        if j >= 2 && matches!(cond[j - 1].kind, TokKind::EqEq | TokKind::BangEq) {
            let lhs = cond[j - 2].text(src);
            if lhs == "NULL" || lhs == "0" || cond[j - 2].kind == TokKind::RParen {
                return true;
            }
        }
        // Bare `if (p)` or `if (p && ...)` or `if (... || p)`
        let prev_ok = j == 0
            || matches!(
                cond[j - 1].kind,
                TokKind::AmpAmp | TokKind::PipePipe | TokKind::LParen
            );
        let next_ok = j + 1 == m
            || matches!(
                cond[j + 1].kind,
                TokKind::AmpAmp | TokKind::PipePipe | TokKind::RParen
            );
        if prev_ok && next_ok {
            return true;
        }
    }
    false
}

/// Extract features for all canonical functions in parallel using `std::thread::scope`.
pub fn extract_all_features(lib: &DedupLibrary, threads: usize) -> Vec<FnAnalysis> {
    let total = lib.canonical_fns.len();
    if total == 0 {
        return Vec::new();
    }
    let worker_count = threads.max(1).min(total);
    if worker_count == 1 || total < 64 {
        return lib
            .canonical_fns
            .iter()
            .map(|cf| extract_features_for_fn(cf, lib))
            .collect();
    }

    let next_idx = Mutex::new(0usize);
    let slots: Vec<Mutex<Option<FnAnalysis>>> = (0..total).map(|_| Mutex::new(None)).collect();

    thread::scope(|s| {
        for _ in 0..worker_count {
            let next_idx = &next_idx;
            let slots = &slots;
            s.spawn(move || loop {
                let start = {
                    let mut guard = next_idx.lock().unwrap();
                    if *guard >= total {
                        break;
                    }
                    let cur = *guard;
                    *guard = (cur + 32).min(total);
                    cur
                };
                let end = (start + 32).min(total);
                for idx in start..end {
                    let res = extract_features_for_fn(&lib.canonical_fns[idx], lib);
                    *slots[idx].lock().unwrap() = Some(res);
                }
            });
        }
    });

    slots
        .into_iter()
        .map(|slot| slot.into_inner().unwrap().unwrap())
        .collect()
}

/// Classify all canonical functions into C0–C5 in bottom-up Tarjan SCC order.
pub fn classify_bottom_up(
    lib: &DedupLibrary,
    dag: &CallGraphResult,
    analyses: &mut [FnAnalysis],
) {
    for comp in &dag.sccs {
        for &cid in comp {
            let (tier, reasons) = classify_one(cid, lib, analyses);
            analyses[cid].tier = tier;
            analyses[cid].reasons = reasons;
        }
    }
}

fn classify_one(cid: usize, _lib: &DedupLibrary, analyses: &[FnAnalysis]) -> (Tier, Vec<String>) {
    let a = &analyses[cid];
    let f = &a.features;

    // C5 system/unsupported-feature checks
    let mut sys_reasons: Vec<String> = Vec::new();
    if f.has_asm {
        sys_reasons.push("inline asm".to_string());
    }
    if f.has_concurrency {
        sys_reasons.push("concurrency/atomics".to_string());
    }
    if f.is_variadic || f.has_va_arg {
        sys_reasons.push("variadic/va_list".to_string());
    }
    if f.has_fn_ptr_param || !f.indirect_calls.is_empty() {
        let label = if f.indirect_calls.is_empty() {
            "param".to_string()
        } else {
            f.indirect_calls.join(", ")
        };
        sys_reasons.push(format!("function pointers/callbacks ({})", label));
    }
    if f.has_complex_algo_call {
        sys_reasons.push("qsort/bsearch/longjmp".to_string());
    }
    if f.has_stdio_io {
        sys_reasons.push("stdio/file I/O".to_string());
    }

    // C4 algorithmic hard checks
    let mut c4_reasons: Vec<String> = Vec::new();
    if a.is_recursive {
        c4_reasons.push("recursive SCC".to_string());
    }
    let is_thin_malloc_wrapper = f.has_alloc
        && a.external_calls.len() == 1
        && a.external_calls[0] == "malloc"
        && a.internal_calls.is_empty()
        && f.loop_count == 0
        && !f.has_ptr_deref
        && !f.has_ptr_write
        && f.uses_globals.is_empty()
        && f.loc <= 8;
    if f.has_alloc && !is_thin_malloc_wrapper {
        c4_reasons.push("dynamic allocation".to_string());
    }
    if f.has_goto {
        c4_reasons.push("goto control flow".to_string());
    }
    if f.loop_count >= 2 {
        c4_reasons.push(format!("multi-loop ({} loops)", f.loop_count));
    }
    if f.max_loop_depth >= 2 {
        c4_reasons.push(format!("nested loops (depth {})", f.max_loop_depth));
    }

    if !sys_reasons.is_empty() {
        sys_reasons.extend(c4_reasons);
        return (Tier::C5, sys_reasons);
    }
    if !c4_reasons.is_empty() {
        return (Tier::C4, c4_reasons);
    }

    if is_thin_malloc_wrapper {
        return (
            Tier::C2,
            vec!["thin allocator wrapper around malloc".to_string()],
        );
    }

    let callee_tiers: Vec<(usize, Tier)> = a
        .internal_call_ids
        .iter()
        .copied()
        .map(|id| (id, analyses[id].tier))
        .collect();
    let has_hard_callee = callee_tiers.iter().any(|&(_, t)| t.is_hard());
    let has_loop_callee = callee_tiers.iter().any(|&(_, t)| t == Tier::C3);
    let unsafe_ext_calls: Vec<&str> = a
        .external_calls
        .iter()
        .map(String::as_str)
        .filter(|c| !is_safe_ext_libc(c))
        .collect();

    // Single-loop functions -> C3 vs C4
    if f.loop_count == 1 {
        let mut loop_hard = Vec::new();
        if has_hard_callee {
            loop_hard.push("loop calls hard callee(s)".to_string());
        }
        if !unsafe_ext_calls.is_empty() {
            loop_hard.push(format!(
                "loop calls external: {}",
                unsafe_ext_calls.join(", ")
            ));
        }
        if f.has_complex_ptr_arith {
            loop_hard.push("complex/data-dependent pointer arithmetic in loop".to_string());
        }
        if f.loc > 55 && f.has_ptr_write {
            loop_hard.push(format!("large mutating loop ({} LOC)", f.loc));
        }
        if !loop_hard.is_empty() {
            return (Tier::C4, loop_hard);
        }
        return (
            Tier::C3,
            vec!["single non-nested loop without dynamic alloc or complex aliasing".to_string()],
        );
    }

    // No loops below this point
    let has_any_calls = !a.internal_calls.is_empty() || !a.external_calls.is_empty();

    // C0: pure leaf
    if !has_any_calls && !f.has_ptr_deref && !f.has_ptr_write && f.uses_globals.is_empty() {
        let reason = if f.has_switch {
            format!("pure switch table ({} arms)", f.switch_arms)
        } else if f.loc <= 5 {
            "pure constant/expression leaf".to_string()
        } else {
            "pure scalar/arithmetic/branch leaf".to_string()
        };
        return (Tier::C0, vec![reason]);
    }

    // C1: accessor (no external calls, only C0 internal callees if any, no complex ptr arith, LOC <= 45)
    let only_trivial_callees = a.external_calls.is_empty()
        && callee_tiers.iter().all(|&(_, t)| t == Tier::C0);
    if only_trivial_callees && !f.has_complex_ptr_arith && f.loc <= 45 {
        let mut reasons = Vec::new();
        if !f.uses_globals.is_empty() {
            let preview: Vec<&str> = f.uses_globals.iter().take(3).map(String::as_str).collect();
            reasons.push(format!("global access ({})", preview.join(", ")));
        }
        if f.has_ptr_write {
            reasons.push("fixed field/pointer write".to_string());
        } else if f.has_ptr_deref {
            reasons.push("fixed field/pointer read".to_string());
        }
        if f.has_null_guard {
            reasons.push("null-guarded".to_string());
        }
        if !a.internal_calls.is_empty() {
            reasons.push(format!("calls pure helper(s): {}", a.internal_calls.join(", ")));
        }
        if reasons.is_empty() {
            reasons.push("simple accessor".to_string());
        }
        return (Tier::C1, reasons);
    }

    // C2: thin wrapper / delegator
    let all_callees_small = unsafe_ext_calls.is_empty()
        && callee_tiers
            .iter()
            .all(|&(_, t)| matches!(t, Tier::C0 | Tier::C1 | Tier::C2));
    let is_thin_delegator = f.loc <= 18
        && !f.has_ptr_write
        && !f.has_complex_ptr_arith
        && unsafe_ext_calls.is_empty()
        && (a.internal_calls.len() + a.external_calls.len()) <= 2;

    if (all_callees_small && f.loc <= 30 && !f.has_complex_ptr_arith) || is_thin_delegator {
        let mut reasons = Vec::new();
        if f.has_null_guard {
            reasons.push("null-guarded wrapper".to_string());
        }
        if !a.internal_calls.is_empty() {
            reasons.push(format!("forwards to {}", a.internal_calls.join(", ")));
        }
        if !a.external_calls.is_empty() {
            reasons.push(format!("wraps external {}", a.external_calls.join(", ")));
        }
        if has_hard_callee || has_loop_callee {
            reasons.push("thin delegator (discharges once callee spec exists)".to_string());
        }
        if reasons.is_empty() {
            reasons.push("thin wrapper".to_string());
        }
        return (Tier::C2, reasons);
    }

    // Otherwise C4
    let mut reasons = Vec::new();
    if has_hard_callee {
        reasons.push("orchestrates hard callee(s)".to_string());
    }
    if !unsafe_ext_calls.is_empty() {
        reasons.push(format!("calls external: {}", unsafe_ext_calls.join(", ")));
    }
    if f.has_complex_ptr_arith {
        reasons.push("complex/double-pointer arithmetic".to_string());
    }
    if f.loc > 35 {
        reasons.push(format!("large non-trivial body ({} LOC)", f.loc));
    }
    if reasons.is_empty() {
        reasons.push("complex non-loop logic".to_string());
    }
    (Tier::C4, reasons)
}
