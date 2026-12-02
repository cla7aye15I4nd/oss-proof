//! Fast, zero-regex, single-pass C-in-Lean DSL lexer and parser with multi-threaded file scanning.

use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::thread;

// ---------------------------------------------------------------------------
// 64-bit FNV-1a Canonical Hashing
// ---------------------------------------------------------------------------

pub const FNV1A_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
pub const FNV1A_PRIME: u64 = 0x0000_0100_0000_01b3;

#[inline]
pub fn fnv1a_update(mut hash: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        hash ^= b as u64;
        hash = hash.wrapping_mul(FNV1A_PRIME);
    }
    hash
}

pub fn fnv1a_tokens(src: &str, tokens: &[Token]) -> u64 {
    let mut h = FNV1A_OFFSET_BASIS;
    for tok in tokens {
        h = fnv1a_update(h, tok.text(src).as_bytes());
        h = fnv1a_update(h, &[0x1f]);
    }
    h
}

pub fn format_hash_hex(h: u64) -> String {
    format!("{:016x}", h)
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokKind {
    Ident,
    Number,
    StringLit,
    CharLit,
    Guillemet,
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Semi,
    Comma,
    Colon,
    Dot,
    Arrow,
    Ellipsis,
    Question,
    ColonEq,
    Eq,
    EqEq,
    BangEq,
    LtEq,
    GtEq,
    Lt,
    Gt,
    Shl,
    Shr,
    ShlEq,
    ShrEq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    PlusPlus,
    MinusMinus,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    AmpAmp,
    PipePipe,
    Amp,
    Pipe,
    Caret,
    Tilde,
    Bang,
    Other,
}

impl TokKind {
    #[inline]
    pub fn is_assign_op(self) -> bool {
        matches!(
            self,
            TokKind::Eq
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
        )
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Token {
    pub kind: TokKind,
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub at_line_start: bool,
}

impl Token {
    #[inline]
    pub fn text<'a>(&self, src: &'a str) -> &'a str {
        &src[self.start as usize..self.end as usize]
    }
}

#[inline]
fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Tokenize C-in-Lean DSL source into a flat stream of tokens, stripping:
/// - nested Lean block comments `/- ... -/`
/// - Lean line comments `-- ...` (without clobbering C `--x` / `x--`)
/// - C block comments `/* ... */`
/// - C line comments `// ...`
pub fn tokenize(src: &str) -> Vec<Token> {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut tokens = Vec::with_capacity(n / 6 + 16);
    let mut i: usize = 0;
    let mut line: u32 = 1;
    let mut at_line_start = true;

    while i < n {
        let b = bytes[i];

        // Whitespace
        if matches!(b, b' ' | b'\t' | b'\r') {
            i += 1;
            continue;
        }
        if b == b'\n' {
            line += 1;
            at_line_start = true;
            i += 1;
            continue;
        }

        // Nested Lean block comment `/- ... -/`
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'-' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if bytes[i] == b'/' && i + 1 < n && bytes[i + 1] == b'-' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'-' && i + 1 < n && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        // C block comment `/* ... */`
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            i += 2;
            while i < n {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if bytes[i] == b'*' && i + 1 < n && bytes[i + 1] == b'/' {
                    i += 2;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        // C line comment `// ...`
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Lean line comment `-- ...` (only when preceded by SOL/whitespace and followed by ws/'-'/EOL)
        if b == b'-' && i + 1 < n && bytes[i + 1] == b'-' {
            let prev_is_ws = i == 0 || matches!(bytes[i - 1], b' ' | b'\t' | b'\r' | b'\n');
            let next_is_lean_comment = i + 2 >= n
                || matches!(bytes[i + 2], b' ' | b'\t' | b'\r' | b'\n' | b'-');
            if prev_is_ws && next_is_lean_comment {
                i += 2;
                while i < n && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
        }

        let start = i;
        let tok_line = line;
        let tok_sol = at_line_start;
        at_line_start = false;

        // String literal `"..."`
        if b == b'"' {
            i += 1;
            while i < n {
                if bytes[i] == b'\\' && i + 1 < n {
                    if bytes[i + 1] == b'\n' {
                        line += 1;
                    }
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            tokens.push(Token {
                kind: TokKind::StringLit,
                start: start as u32,
                end: i as u32,
                line: tok_line,
                at_line_start: tok_sol,
            });
            continue;
        }

        // Char literal `'a'`, `'\n'`, `'\x00'` (avoid Lean primed identifiers like `vals'`)
        if b == b'\'' {
            let prev_ident = start > 0
                && (is_ident_cont(bytes[start - 1]) || bytes[start - 1] == b'\'');
            if !prev_ident {
                let mut j = i + 1;
                let limit = (i + 12).min(n);
                let mut found_end = None;
                while j < limit {
                    if bytes[j] == b'\\' && j + 1 < limit {
                        j += 2;
                        continue;
                    }
                    if bytes[j] == b'\n' {
                        break;
                    }
                    if bytes[j] == b'\'' {
                        found_end = Some(j + 1);
                        break;
                    }
                    j += 1;
                }
                if let Some(end_idx) = found_end {
                    i = end_idx;
                    tokens.push(Token {
                        kind: TokKind::CharLit,
                        start: start as u32,
                        end: i as u32,
                        line: tok_line,
                        at_line_start: tok_sol,
                    });
                    continue;
                }
            }
            i += 1;
            tokens.push(Token {
                kind: TokKind::Other,
                start: start as u32,
                end: i as u32,
                line: tok_line,
                at_line_start: tok_sol,
            });
            continue;
        }

        // Lean guillemet identifier `«...»` (UTF-8: 0xC2 0xAB ... 0xC2 0xBB)
        if b == 0xC2 && i + 1 < n && bytes[i + 1] == 0xAB {
            i += 2;
            while i < n {
                if bytes[i] == 0xC2 && i + 1 < n && bytes[i + 1] == 0xBB {
                    i += 2;
                    break;
                }
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                    break;
                }
                i += 1;
            }
            tokens.push(Token {
                kind: TokKind::Guillemet,
                start: start as u32,
                end: i as u32,
                line: tok_line,
                at_line_start: tok_sol,
            });
            continue;
        }

        // Identifier
        if is_ident_start(b) {
            i += 1;
            while i < n && is_ident_cont(bytes[i]) {
                i += 1;
            }
            tokens.push(Token {
                kind: TokKind::Ident,
                start: start as u32,
                end: i as u32,
                line: tok_line,
                at_line_start: tok_sol,
            });
            continue;
        }

        // Number literal (hex, octal, decimal, float, integer suffixes)
        if b.is_ascii_digit() {
            i += 1;
            while i < n
                && (bytes[i].is_ascii_alphanumeric()
                    || bytes[i] == b'_'
                    || (bytes[i] == b'.' && i + 1 < n && bytes[i + 1] != b'.'))
            {
                if matches!(bytes[i], b'e' | b'E' | b'p' | b'P')
                    && i + 1 < n
                    && matches!(bytes[i + 1], b'+' | b'-')
                {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            tokens.push(Token {
                kind: TokKind::Number,
                start: start as u32,
                end: i as u32,
                line: tok_line,
                at_line_start: tok_sol,
            });
            continue;
        }

        // 3-char operators
        if i + 2 < n {
            let tri = &bytes[i..i + 3];
            let kind3 = match tri {
                b"..." => Some(TokKind::Ellipsis),
                b"<<=" => Some(TokKind::ShlEq),
                b">>=" => Some(TokKind::ShrEq),
                _ => None,
            };
            if let Some(k) = kind3 {
                i += 3;
                tokens.push(Token {
                    kind: k,
                    start: start as u32,
                    end: i as u32,
                    line: tok_line,
                    at_line_start: tok_sol,
                });
                continue;
            }
        }

        // 2-char operators
        if i + 1 < n {
            let bi = &bytes[i..i + 2];
            let kind2 = match bi {
                b"->" => Some(TokKind::Arrow),
                b":=" => Some(TokKind::ColonEq),
                b"==" => Some(TokKind::EqEq),
                b"!=" => Some(TokKind::BangEq),
                b"<=" => Some(TokKind::LtEq),
                b">=" => Some(TokKind::GtEq),
                b"<<" => Some(TokKind::Shl),
                b">>" => Some(TokKind::Shr),
                b"&&" => Some(TokKind::AmpAmp),
                b"||" => Some(TokKind::PipePipe),
                b"++" => Some(TokKind::PlusPlus),
                b"--" => Some(TokKind::MinusMinus),
                b"+=" => Some(TokKind::PlusEq),
                b"-=" => Some(TokKind::MinusEq),
                b"*=" => Some(TokKind::StarEq),
                b"/=" => Some(TokKind::SlashEq),
                b"%=" => Some(TokKind::PercentEq),
                b"&=" => Some(TokKind::AmpEq),
                b"|=" => Some(TokKind::PipeEq),
                b"^=" => Some(TokKind::CaretEq),
                _ => None,
            };
            if let Some(k) = kind2 {
                i += 2;
                tokens.push(Token {
                    kind: k,
                    start: start as u32,
                    end: i as u32,
                    line: tok_line,
                    at_line_start: tok_sol,
                });
                continue;
            }
        }

        // 1-char tokens (handle UTF-8 multi-byte gracefully)
        let kind1 = match b {
            b'(' => TokKind::LParen,
            b')' => TokKind::RParen,
            b'{' => TokKind::LBrace,
            b'}' => TokKind::RBrace,
            b'[' => TokKind::LBracket,
            b']' => TokKind::RBracket,
            b';' => TokKind::Semi,
            b',' => TokKind::Comma,
            b':' => TokKind::Colon,
            b'.' => TokKind::Dot,
            b'?' => TokKind::Question,
            b'=' => TokKind::Eq,
            b'<' => TokKind::Lt,
            b'>' => TokKind::Gt,
            b'+' => TokKind::Plus,
            b'-' => TokKind::Minus,
            b'*' => TokKind::Star,
            b'/' => TokKind::Slash,
            b'%' => TokKind::Percent,
            b'&' => TokKind::Amp,
            b'|' => TokKind::Pipe,
            b'^' => TokKind::Caret,
            b'~' => TokKind::Tilde,
            b'!' => TokKind::Bang,
            _ => TokKind::Other,
        };
        if b < 0x80 {
            i += 1;
        } else {
            let ch = src[i..].chars().next().unwrap();
            i += ch.len_utf8();
        }
        tokens.push(Token {
            kind: kind1,
            start: start as u32,
            end: i as u32,
            line: tok_line,
            at_line_start: tok_sol,
        });
    }

    tokens
}

// ---------------------------------------------------------------------------
// AST Data Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamInfo {
    pub raw: String,
    pub type_str: String,
    pub name: String,
    pub is_ptr: bool,
    pub is_fn_ptr: bool,
}

#[derive(Debug, Clone)]
pub struct DefineConst {
    pub name: String,
    pub int_val: Option<i64>,
    pub str_val: Option<String>,
}

#[derive(Debug, Clone)]
pub struct MacroDecl {
    pub name: String,
    pub rhs: String,
}

#[derive(Debug, Clone)]
pub struct EnumDecl {
    pub tag: Option<String>,
    pub alias: Option<String>,
    pub items: Vec<(String, i64)>,
    pub is_unsigned: bool,
}

#[derive(Debug, Clone)]
pub struct TypedefDecl {
    pub alias: String,
    pub target: String,
    pub is_ptr: bool,
}

#[derive(Debug, Clone)]
pub struct StructFieldDecl {
    pub name: String,
    pub raw_type: String,
}

#[derive(Debug, Clone)]
pub struct StructDecl {
    pub tag: String,
    pub aliases: Vec<String>,
    pub fields: Vec<StructFieldDecl>,
    pub bitfield_names: Vec<String>,
    pub has_bitfield: bool,
    pub has_nested_agg: bool,
    pub is_union: bool,
}

#[derive(Debug, Clone)]
pub struct GlobalDecl {
    pub name: String,
    pub raw_type: String,
    pub is_array: bool,
    pub array_len: Option<usize>,
    pub is_const: bool,
    pub is_static: bool,
}

#[derive(Debug, Clone)]
pub struct ParsedFn {
    pub name: String,
    pub file: PathBuf,
    pub lean_module: String,
    pub namespace: String,
    pub tu_name: String,
    pub start_line: u32,
    pub end_line: u32,
    pub loc: usize,
    pub ret_type: String,
    pub qualifiers: Vec<String>,
    pub is_static: bool,
    pub is_inline: bool,
    pub params: Vec<ParamInfo>,
    pub requires: Vec<String>,
    pub modifies: Vec<String>,
    pub ensures: Vec<String>,
    pub normalized_sig: String,
    pub normalized_body_hash: u64,
    pub body_src: String,
}

#[derive(Debug, Clone)]
pub struct ParsedUnit {
    pub path: PathBuf,
    pub is_header: bool,
    pub namespace: String,
    pub tu_name: String,
    pub source_c_path: String,
    pub static_aliases: Vec<String>,
    pub link_aliases: Vec<(String, String)>,
    pub define_consts: Vec<DefineConst>,
    pub macros: Vec<MacroDecl>,
    pub enums: Vec<EnumDecl>,
    pub typedefs: Vec<TypedefDecl>,
    pub structs: Vec<StructDecl>,
    pub globals: Vec<GlobalDecl>,
    pub proto_count: usize,
    pub functions: Vec<ParsedFn>,
}

// ---------------------------------------------------------------------------
// Token Helper Utilities
// ---------------------------------------------------------------------------

pub fn find_matching(tokens: &[Token], open_idx: usize, open_k: TokKind, close_k: TokKind) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, tok) in tokens.iter().enumerate().skip(open_idx) {
        if tok.kind == open_k {
            depth += 1;
        } else if tok.kind == close_k {
            depth -= 1;
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn find_top_level_semi(tokens: &[Token], start: usize) -> Option<usize> {
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut bracket = 0usize;
    for (idx, tok) in tokens.iter().enumerate().skip(start) {
        match tok.kind {
            TokKind::LParen => paren += 1,
            TokKind::RParen => paren = paren.saturating_sub(1),
            TokKind::LBrace => brace += 1,
            TokKind::RBrace => brace = brace.saturating_sub(1),
            TokKind::LBracket => bracket += 1,
            TokKind::RBracket => bracket = bracket.saturating_sub(1),
            TokKind::Semi if paren == 0 && brace == 0 && bracket == 0 => return Some(idx),
            _ => {}
        }
    }
    None
}

pub fn join_tokens(src: &str, tokens: &[Token]) -> String {
    let mut out = String::new();
    for (i, t) in tokens.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(t.text(src));
    }
    out
}

fn split_top_level_tokens<'a>(tokens: &'a [Token], sep: TokKind) -> Vec<&'a [Token]> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut bracket = 0usize;
    for (idx, tok) in tokens.iter().enumerate() {
        match tok.kind {
            TokKind::LParen => paren += 1,
            TokKind::RParen => paren = paren.saturating_sub(1),
            TokKind::LBrace => brace += 1,
            TokKind::RBrace => brace = brace.saturating_sub(1),
            TokKind::LBracket => bracket += 1,
            TokKind::RBracket => bracket = bracket.saturating_sub(1),
            k if k == sep && paren == 0 && brace == 0 && bracket == 0 => {
                parts.push(&tokens[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start < tokens.len() {
        parts.push(&tokens[start..]);
    }
    parts
}

fn unquote_str_lit(raw: &str) -> String {
    if raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"') {
        raw[1..raw.len() - 1].to_string()
    } else {
        raw.to_string()
    }
}

// ---------------------------------------------------------------------------
// Recursive-Descent Integer Constant Evaluator (for enums / c_define_const)
// ---------------------------------------------------------------------------

pub fn eval_int_const_tokens(src: &str, tokens: &[Token], env: &HashMap<String, i64>) -> Option<i64> {
    if tokens.is_empty() {
        return None;
    }
    let mut ev = ConstEval {
        src,
        tokens,
        pos: 0,
        env,
    };
    let val = ev.parse_bitor()?;
    if ev.pos == tokens.len() {
        Some(val)
    } else {
        None
    }
}

struct ConstEval<'a> {
    src: &'a str,
    tokens: &'a [Token],
    pos: usize,
    env: &'a HashMap<String, i64>,
}

impl<'a> ConstEval<'a> {
    fn peek(&self) -> Option<TokKind> {
        self.tokens.get(self.pos).map(|t| t.kind)
    }

    fn parse_bitor(&mut self) -> Option<i64> {
        let mut lhs = self.parse_bitxor()?;
        while self.peek() == Some(TokKind::Pipe) {
            self.pos += 1;
            lhs |= self.parse_bitxor()?;
        }
        Some(lhs)
    }

    fn parse_bitxor(&mut self) -> Option<i64> {
        let mut lhs = self.parse_bitand()?;
        while self.peek() == Some(TokKind::Caret) {
            self.pos += 1;
            lhs ^= self.parse_bitand()?;
        }
        Some(lhs)
    }

    fn parse_bitand(&mut self) -> Option<i64> {
        let mut lhs = self.parse_shift()?;
        while self.peek() == Some(TokKind::Amp) {
            self.pos += 1;
            lhs &= self.parse_shift()?;
        }
        Some(lhs)
    }

    fn parse_shift(&mut self) -> Option<i64> {
        let mut lhs = self.parse_add()?;
        loop {
            match self.peek() {
                Some(TokKind::Shl) => {
                    self.pos += 1;
                    let rhs = self.parse_add()?;
                    if !(0..64).contains(&rhs) {
                        return None;
                    }
                    lhs = lhs.wrapping_shl(rhs as u32);
                }
                Some(TokKind::Shr) => {
                    self.pos += 1;
                    let rhs = self.parse_add()?;
                    if !(0..64).contains(&rhs) {
                        return None;
                    }
                    lhs = lhs.wrapping_shr(rhs as u32);
                }
                _ => break,
            }
        }
        Some(lhs)
    }

    fn parse_add(&mut self) -> Option<i64> {
        let mut lhs = self.parse_mul()?;
        loop {
            match self.peek() {
                Some(TokKind::Plus) => {
                    self.pos += 1;
                    lhs = lhs.wrapping_add(self.parse_mul()?);
                }
                Some(TokKind::Minus) => {
                    self.pos += 1;
                    lhs = lhs.wrapping_sub(self.parse_mul()?);
                }
                _ => break,
            }
        }
        Some(lhs)
    }

    fn parse_mul(&mut self) -> Option<i64> {
        let mut lhs = self.parse_unary()?;
        loop {
            match self.peek() {
                Some(TokKind::Star) => {
                    self.pos += 1;
                    lhs = lhs.wrapping_mul(self.parse_unary()?);
                }
                Some(TokKind::Slash) => {
                    self.pos += 1;
                    let rhs = self.parse_unary()?;
                    if rhs == 0 {
                        return None;
                    }
                    lhs = lhs.wrapping_div(rhs);
                }
                Some(TokKind::Percent) => {
                    self.pos += 1;
                    let rhs = self.parse_unary()?;
                    if rhs == 0 {
                        return None;
                    }
                    lhs = lhs.wrapping_rem(rhs);
                }
                _ => break,
            }
        }
        Some(lhs)
    }

    fn is_int_type_cast_at(&self, lparen_idx: usize) -> Option<usize> {
        let rparen = find_matching(self.tokens, lparen_idx, TokKind::LParen, TokKind::RParen)?;
        if rparen <= lparen_idx + 1 {
            return None;
        }
        let inner = &self.tokens[lparen_idx + 1..rparen];
        let all_type_words = inner.iter().all(|t| {
            t.kind == TokKind::Ident
                && matches!(
                    t.text(self.src),
                    "signed"
                        | "unsigned"
                        | "short"
                        | "long"
                        | "int"
                        | "char"
                        | "size_t"
                        | "int8_t"
                        | "uint8_t"
                        | "int16_t"
                        | "uint16_t"
                        | "int32_t"
                        | "uint32_t"
                        | "int64_t"
                        | "uint64_t"
                )
        });
        if all_type_words && rparen + 1 < self.tokens.len() {
            Some(rparen)
        } else {
            None
        }
    }

    fn parse_unary(&mut self) -> Option<i64> {
        match self.peek()? {
            TokKind::Plus => {
                self.pos += 1;
                self.parse_unary()
            }
            TokKind::Minus => {
                self.pos += 1;
                Some(self.parse_unary()?.wrapping_neg())
            }
            TokKind::Tilde => {
                self.pos += 1;
                Some(!self.parse_unary()?)
            }
            TokKind::LParen => {
                if let Some(rparen) = self.is_int_type_cast_at(self.pos) {
                    self.pos = rparen + 1;
                    return self.parse_unary();
                }
                self.pos += 1;
                let v = self.parse_bitor()?;
                if self.peek() != Some(TokKind::RParen) {
                    return None;
                }
                self.pos += 1;
                Some(v)
            }
            TokKind::Number => {
                let raw = self.tokens[self.pos].text(self.src);
                self.pos += 1;
                parse_c_int_literal(raw)
            }
            TokKind::Ident => {
                let name = self.tokens[self.pos].text(self.src);
                self.pos += 1;
                self.env.get(name).copied()
            }
            _ => None,
        }
    }
}

pub fn parse_c_int_literal(raw: &str) -> Option<i64> {
    let trimmed = raw.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
    if trimmed.is_empty() {
        return None;
    }
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok().map(|v| v as i64)
    } else if let Some(bin) = trimmed.strip_prefix("0b").or_else(|| trimmed.strip_prefix("0B")) {
        u64::from_str_radix(bin, 2).ok().map(|v| v as i64)
    } else if trimmed.len() > 1 && trimmed.starts_with('0') && trimmed.bytes().all(|b| b.is_ascii_digit()) {
        u64::from_str_radix(trimmed, 8).ok().map(|v| v as i64)
    } else {
        trimmed.parse::<i64>().ok().or_else(|| trimmed.parse::<u64>().ok().map(|v| v as i64))
    }
}

// ---------------------------------------------------------------------------
// Declaration & Function Parsers
// ---------------------------------------------------------------------------

fn parse_enum_items(src: &str, body_tokens: &[Token], env: &mut HashMap<String, i64>) -> (Vec<(String, i64)>, bool) {
    let mut items = Vec::new();
    let mut cur: i64 = 0;
    let mut is_unsigned = true;

    for part in split_top_level_tokens(body_tokens, TokKind::Comma) {
        if part.is_empty() {
            continue;
        }
        if part[0].kind != TokKind::Ident {
            continue;
        }
        let name = part[0].text(src).to_string();
        if part.len() >= 3 && part[1].kind == TokKind::Eq {
            if let Some(val) = eval_int_const_tokens(src, &part[2..], env) {
                cur = val;
            } else {
                continue;
            }
        }
        env.insert(name.clone(), cur);
        items.push((name, cur));
        if cur < 0 {
            is_unsigned = false;
        }
        cur = cur.wrapping_add(1);
    }
    (items, is_unsigned)
}

fn parse_struct_body(src: &str, body_tokens: &[Token]) -> (Vec<StructFieldDecl>, Vec<String>, bool, bool) {
    let mut fields = Vec::new();
    let mut bitfield_names = Vec::new();
    let mut has_bitfield = false;
    let mut has_nested_agg = false;

    for stmt in split_top_level_tokens(body_tokens, TokKind::Semi) {
        if stmt.is_empty() {
            continue;
        }
        let has_brace = stmt.iter().any(|t| matches!(t.kind, TokKind::LBrace | TokKind::RBrace));
        if has_brace {
            has_nested_agg = true;
            continue;
        }
        if stmt.iter().any(|t| t.kind == TokKind::Colon) {
            has_bitfield = true;
            // Record bitfield identifier if present before `:`
            if let Some(col_idx) = stmt.iter().position(|t| t.kind == TokKind::Colon) {
                if col_idx > 0 && stmt[col_idx - 1].kind == TokKind::Ident {
                    bitfield_names.push(stmt[col_idx - 1].text(src).to_string());
                }
            }
            continue;
        }
        if stmt.iter().any(|t| matches!(t.kind, TokKind::LParen | TokKind::LBracket)) {
            has_nested_agg = true;
            continue;
        }
        // Handle comma-separated field declarators like `int a, b;` or single `T field`
        if let Some(last) = stmt.last() {
            if last.kind == TokKind::Ident && stmt.len() >= 2 {
                // Check for comma-separated declarators
                if stmt.iter().any(|t| t.kind == TokKind::Comma) {
                    // Find base type prefix up to first declarator
                    let parts = split_top_level_tokens(stmt, TokKind::Comma);
                    if let Some(first) = parts.first() {
                        if first.len() >= 2 && first.last().unwrap().kind == TokKind::Ident {
                            let fname0 = first.last().unwrap().text(src).to_string();
                            let base_end = first.len() - 1;
                            let mut non_ptr_end = base_end;
                            while non_ptr_end > 0 && first[non_ptr_end - 1].kind == TokKind::Star {
                                non_ptr_end -= 1;
                            }
                            let base_ty = join_tokens(src, &first[..non_ptr_end]);
                            let full_ty0 = join_tokens(src, &first[..base_end]);
                            fields.push(StructFieldDecl {
                                name: fname0,
                                raw_type: full_ty0,
                            });
                            for extra in parts.iter().skip(1) {
                                if let Some(el) = extra.last() {
                                    if el.kind == TokKind::Ident {
                                        let stars = join_tokens(src, &extra[..extra.len() - 1]);
                                        let ty = if stars.is_empty() {
                                            base_ty.clone()
                                        } else {
                                            format!("{} {}", base_ty, stars)
                                        };
                                        fields.push(StructFieldDecl {
                                            name: el.text(src).to_string(),
                                            raw_type: ty,
                                        });
                                    }
                                }
                            }
                        }
                    }
                } else {
                    let fname = last.text(src).to_string();
                    let raw_ty = join_tokens(src, &stmt[..stmt.len() - 1]);
                    fields.push(StructFieldDecl {
                        name: fname,
                        raw_type: raw_ty,
                    });
                }
            }
        }
    }

    (fields, bitfield_names, has_bitfield, has_nested_agg)
}

fn parse_param_tokens(src: &str, toks: &[Token]) -> ParamInfo {
    let raw = join_tokens(src, toks);
    if toks.len() == 1 && toks[0].kind == TokKind::Ellipsis {
        return ParamInfo {
            raw,
            type_str: "...".to_string(),
            name: "...".to_string(),
            is_ptr: false,
            is_fn_ptr: false,
        };
    }

    // Function pointer parameter: `... (* [name] ) ( ... )`
    for idx in 0..toks.len() {
        if toks[idx].kind == TokKind::LParen
            && idx + 1 < toks.len()
            && toks[idx + 1].kind == TokKind::Star
        {
            if let Some(rp) = find_matching(toks, idx, TokKind::LParen, TokKind::RParen) {
                if rp + 1 < toks.len() && toks[rp + 1].kind == TokKind::LParen {
                    let mut name = String::new();
                    for t in &toks[idx + 2..rp] {
                        if t.kind == TokKind::Ident {
                            name = t.text(src).to_string();
                            break;
                        }
                    }
                    return ParamInfo {
                        raw: raw.clone(),
                        type_str: raw,
                        name,
                        is_ptr: true,
                        is_fn_ptr: true,
                    };
                }
            }
        }
    }

    // Array parameter `T name[...]` decays to `T *`
    if let Some(lb) = toks.iter().position(|t| t.kind == TokKind::LBracket) {
        if lb > 0 && toks[lb - 1].kind == TokKind::Ident {
            let name = toks[lb - 1].text(src).to_string();
            let base = join_tokens(src, &toks[..lb - 1]);
            let type_str = if base.is_empty() {
                "*".to_string()
            } else {
                format!("{} *", base)
            };
            return ParamInfo {
                raw,
                type_str,
                name,
                is_ptr: true,
                is_fn_ptr: false,
            };
        }
    }

    // Regular parameter `<type> <name>` (unless last token is a type keyword or `*`)
    if let Some(last) = toks.last() {
        if last.kind == TokKind::Ident && toks.len() >= 2 {
            let last_s = last.text(src);
            let is_unnamed_type_kw = matches!(
                last_s,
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
                    | "_Bool"
            );
            let prev_is_tag_kw = toks.len() >= 2
                && toks[toks.len() - 2].kind == TokKind::Ident
                && matches!(toks[toks.len() - 2].text(src), "struct" | "union" | "enum");
            if !is_unnamed_type_kw && !prev_is_tag_kw {
                let type_str = join_tokens(src, &toks[..toks.len() - 1]);
                let is_ptr = toks[..toks.len() - 1].iter().any(|t| t.kind == TokKind::Star);
                return ParamInfo {
                    raw,
                    type_str,
                    name: last_s.to_string(),
                    is_ptr,
                    is_fn_ptr: false,
                };
            }
        }
    }

    let is_ptr = toks.iter().any(|t| t.kind == TokKind::Star);
    ParamInfo {
        raw: raw.clone(),
        type_str: raw,
        name: String::new(),
        is_ptr,
        is_fn_ptr: false,
    }
}

fn parse_global_decl_tokens(
    src: &str,
    decl_toks: &[Token],
    static_aliases: &BTreeSet<String>,
    all_link_aliases: &BTreeSet<String>,
) -> Option<GlobalDecl> {
    if decl_toks.is_empty() {
        return None;
    }
    let is_const = decl_toks
        .iter()
        .any(|t| t.kind == TokKind::Ident && t.text(src) == "const");
    let is_static = decl_toks
        .iter()
        .any(|t| t.kind == TokKind::Ident && static_aliases.contains(t.text(src)));

    // Strip storage/linkage qualifiers for type reconstruction
    let filtered: Vec<Token> = decl_toks
        .iter()
        .copied()
        .filter(|t| {
            !(t.kind == TokKind::Ident
                && (matches!(
                    t.text(src),
                    "static" | "extern" | "register" | "ZEXPORT" | "ZLIB_INTERNAL" | "FAR" | "C2L_HIDDEN" | "C2L_EXTERN_HIDDEN"
                ) || all_link_aliases.contains(t.text(src))))
        })
        .collect();
    if filtered.is_empty() {
        return None;
    }

    // Function-pointer global: `void (*cb)(...)`
    for idx in 0..filtered.len() {
        if filtered[idx].kind == TokKind::LParen
            && idx + 1 < filtered.len()
            && filtered[idx + 1].kind == TokKind::Star
        {
            if let Some(rp) = find_matching(&filtered, idx, TokKind::LParen, TokKind::RParen) {
                for t in &filtered[idx + 2..rp] {
                    if t.kind == TokKind::Ident {
                        return Some(GlobalDecl {
                            name: t.text(src).to_string(),
                            raw_type: join_tokens(src, &filtered),
                            is_array: false,
                            array_len: None,
                            is_const,
                            is_static,
                        });
                    }
                }
            }
        }
    }

    // Array global: `... name[N]` or `... name[]` or multi-dim `... name[N][M]`
    if let Some(lb) = filtered.iter().position(|t| t.kind == TokKind::LBracket) {
        if lb > 0 && filtered[lb - 1].kind == TokKind::Ident {
            let name = filtered[lb - 1].text(src).to_string();
            let raw_type = join_tokens(src, &filtered[..lb - 1]);
            let rb = find_matching(&filtered, lb, TokKind::LBracket, TokKind::RBracket);
            let array_len = rb.and_then(|r| {
                if r == lb + 2 && filtered[lb + 1].kind == TokKind::Number {
                    parse_c_int_literal(filtered[lb + 1].text(src)).and_then(|v| usize::try_from(v).ok())
                } else {
                    None
                }
            });
            return Some(GlobalDecl {
                name,
                raw_type,
                is_array: true,
                array_len,
                is_const,
                is_static,
            });
        }
    }

    // Scalar / pointer / struct global
    let last = filtered.last()?;
    if last.kind != TokKind::Ident || filtered.len() < 2 {
        return None;
    }
    Some(GlobalDecl {
        name: last.text(src).to_string(),
        raw_type: join_tokens(src, &filtered[..filtered.len() - 1]),
        is_array: false,
        array_len: None,
        is_const,
        is_static,
    })
}

fn is_known_fn_qualifier(tok: &str, static_aliases: &BTreeSet<String>, link_aliases: &BTreeSet<String>) -> bool {
    static_aliases.contains(tok)
        || link_aliases.contains(tok)
        || matches!(
            tok,
            "static"
                | "inline"
                | "extern"
                | "ZEXPORT"
                | "ZEXPORTVA"
                | "ZLIB_INTERNAL"
                | "FAR"
                | "__inline__"
                | "__always_inline__"
                | "C2L_HIDDEN"
                | "C2L_EXTERN_HIDDEN"
                | "__attribute__"
        )
}

/// Parse a single `.c.lean` or `.h.lean` file from source text.
pub fn parse_source(
    src: &str,
    path: PathBuf,
    _library: String,
    lean_module: String,
) -> ParsedUnit {
    let tokens = tokenize(src);
    let n = tokens.len();

    let is_header = path
        .file_name()
        .and_then(|s| s.to_str())
        .map(|s| s.ends_with(".h.lean"))
        .unwrap_or(false);

    let fallback_tu = {
        let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("unit");
        let stem = fname
            .strip_suffix(".c.lean")
            .or_else(|| fname.strip_suffix(".h.lean"))
            .or_else(|| fname.strip_suffix(".lean"))
            .unwrap_or(fname);
        format!("{}TU", stem)
    };

    let mut namespace = String::new();
    let mut tu_name = fallback_tu;
    let mut source_c_path = String::new();
    let mut static_aliases_set: BTreeSet<String> = BTreeSet::from(["static".to_string()]);
    let mut link_aliases_set: BTreeSet<String> = BTreeSet::new();
    let mut static_aliases = Vec::new();
    let mut link_aliases = Vec::new();
    let mut define_consts = Vec::new();
    let mut macros = Vec::new();
    let mut enums = Vec::new();
    let mut enum_env: HashMap<String, i64> = HashMap::new();
    let mut typedefs = Vec::new();
    let mut structs = Vec::new();
    let mut globals = Vec::new();
    let mut proto_count = 0usize;
    let mut functions = Vec::new();

    let mut i = 0usize;
    while i < n {
        let tok = tokens[i];
        if !tok.at_line_start || tok.kind != TokKind::Ident {
            i += 1;
            continue;
        }
        let kw = tok.text(src);
        match kw {
            "namespace" => {
                let mut j = i + 1;
                let line = tok.line;
                let mut parts = String::new();
                while j < n && tokens[j].line == line {
                    parts.push_str(tokens[j].text(src));
                    j += 1;
                }
                if namespace.is_empty() && !parts.is_empty() {
                    namespace = parts;
                }
                i = j;
            }
            "c_tu_begin" | "c_header_begin" => {
                if i + 1 < n && tokens[i + 1].kind == TokKind::Ident {
                    tu_name = tokens[i + 1].text(src).to_string();
                    if i + 2 < n && tokens[i + 2].kind == TokKind::StringLit {
                        source_c_path = unquote_str_lit(tokens[i + 2].text(src));
                        i += 3;
                    } else {
                        i += 2;
                    }
                } else {
                    i += 1;
                }
            }
            "c_link_alias" => {
                // `c_link_alias <alias> := <target>`
                if i + 3 < n
                    && tokens[i + 1].kind == TokKind::Ident
                    && tokens[i + 2].kind == TokKind::ColonEq
                    && tokens[i + 3].kind == TokKind::Ident
                {
                    let alias = tokens[i + 1].text(src).to_string();
                    let target = tokens[i + 3].text(src).to_string();
                    if target == "static" {
                        static_aliases_set.insert(alias.clone());
                        static_aliases.push(alias.clone());
                    }
                    link_aliases_set.insert(alias.clone());
                    link_aliases.push((alias, target));
                    i += 4;
                } else {
                    i += 1;
                }
            }
            "c_define_const" => {
                // `c_define_const <name> := <rhs_on_line>`
                if i + 2 < n
                    && tokens[i + 1].kind == TokKind::Ident
                    && tokens[i + 2].kind == TokKind::ColonEq
                {
                    let name = tokens[i + 1].text(src).to_string();
                    let line = tok.line;
                    let mut j = i + 3;
                    while j < n && tokens[j].line == line {
                        j += 1;
                    }
                    let rhs_toks = &tokens[i + 3..j];
                    let str_val = if rhs_toks.len() == 1 && rhs_toks[0].kind == TokKind::StringLit {
                        Some(unquote_str_lit(rhs_toks[0].text(src)))
                    } else {
                        None
                    };
                    let int_val = eval_int_const_tokens(src, rhs_toks, &enum_env);
                    if let Some(v) = int_val {
                        enum_env.insert(name.clone(), v);
                    }
                    define_consts.push(DefineConst {
                        name,
                        int_val,
                        str_val,
                    });
                    i = j;
                } else {
                    i += 1;
                }
            }
            "c_stmt_macro" | "c_expr_macro" | "c_macro" | "c_define" => {
                if i + 1 < n && tokens[i + 1].kind == TokKind::Ident {
                    let mname = tokens[i + 1].text(src).to_string();
                    let mut j = i + 2;
                    if j < n && tokens[j].kind == TokKind::LParen {
                        if let Some(rp) = find_matching(&tokens, j, TokKind::LParen, TokKind::RParen) {
                            j = rp + 1;
                        }
                    }
                    if j < n && tokens[j].kind == TokKind::ColonEq {
                        j += 1;
                        if j < n {
                            let rhs_start_byte = tokens[j].start as usize;
                            let end_idx = if tokens[j].kind == TokKind::LBrace {
                                find_matching(&tokens, j, TokKind::LBrace, TokKind::RBrace)
                                    .map(|cb| cb + 1)
                                    .unwrap_or(j + 1)
                            } else {
                                let rhs_line = tokens[j].line;
                                let mut k = j;
                                while k < n && tokens[k].line == rhs_line {
                                    k += 1;
                                }
                                k
                            };
                            let rhs_end_byte = tokens[end_idx.saturating_sub(1)].end as usize;
                            let rhs = src[rhs_start_byte..rhs_end_byte].to_string();
                            // Also record string/int macro constants for zero-arg c_expr_macro
                            if kw == "c_expr_macro" && end_idx == j + 1 {
                                if tokens[j].kind == TokKind::StringLit {
                                    define_consts.push(DefineConst {
                                        name: mname.clone(),
                                        int_val: None,
                                        str_val: Some(unquote_str_lit(tokens[j].text(src))),
                                    });
                                } else if let Some(v) = eval_int_const_tokens(src, &tokens[j..end_idx], &enum_env) {
                                    enum_env.insert(mname.clone(), v);
                                    define_consts.push(DefineConst {
                                        name: mname.clone(),
                                        int_val: Some(v),
                                        str_val: None,
                                    });
                                }
                            }
                            macros.push(MacroDecl { name: mname, rhs });
                            i = end_idx;
                            continue;
                        }
                    }
                }
                i += 1;
            }
            "c_enum" => {
                // `c_enum [tag] { ... };`
                let mut j = i + 1;
                let mut tag = None;
                if j < n && tokens[j].kind == TokKind::Ident {
                    tag = Some(tokens[j].text(src).to_string());
                    j += 1;
                }
                if j < n && tokens[j].kind == TokKind::LBrace {
                    if let Some(cb) = find_matching(&tokens, j, TokKind::LBrace, TokKind::RBrace) {
                        let (items, is_unsigned) =
                            parse_enum_items(src, &tokens[j + 1..cb], &mut enum_env);
                        enums.push(EnumDecl {
                            tag,
                            alias: None,
                            items,
                            is_unsigned,
                        });
                        i = cb + 1;
                        if i < n && tokens[i].kind == TokKind::Semi {
                            i += 1;
                        }
                        continue;
                    }
                }
                i += 1;
            }
            "c_struct" | "c_union" => {
                // `c_struct tag { ... };`
                let is_union = kw == "c_union";
                if i + 2 < n
                    && tokens[i + 1].kind == TokKind::Ident
                    && tokens[i + 2].kind == TokKind::LBrace
                {
                    let tag = tokens[i + 1].text(src).to_string();
                    if let Some(cb) = find_matching(&tokens, i + 2, TokKind::LBrace, TokKind::RBrace) {
                        let (fields, bitfield_names, has_bitfield, has_nested_agg) =
                            parse_struct_body(src, &tokens[i + 3..cb]);
                        structs.push(StructDecl {
                            tag: tag.clone(),
                            aliases: vec![tag],
                            fields,
                            bitfield_names,
                            has_bitfield,
                            has_nested_agg,
                            is_union,
                        });
                        i = cb + 1;
                        if i < n && tokens[i].kind == TokKind::Semi {
                            i += 1;
                        }
                        continue;
                    }
                }
                i += 1;
            }
            "c_typedef" => {
                if let Some(semi) = find_top_level_semi(&tokens, i + 1) {
                    let decl = &tokens[i + 1..semi];
                    parse_typedef_decl(
                        src,
                        decl,
                        &mut enum_env,
                        &mut enums,
                        &mut structs,
                        &mut typedefs,
                    );
                    i = semi + 1;
                    continue;
                }
                i += 1;
            }
            "c_global" => {
                if let Some(semi) = find_top_level_semi(&tokens, i + 1) {
                    // Find top-level `=` before `semi`
                    let mut eq_pos = None;
                    let mut paren = 0usize;
                    let mut brace = 0usize;
                    let mut bracket = 0usize;
                    for (idx, t) in tokens[i + 1..semi].iter().enumerate() {
                        match t.kind {
                            TokKind::LParen => paren += 1,
                            TokKind::RParen => paren = paren.saturating_sub(1),
                            TokKind::LBrace => brace += 1,
                            TokKind::RBrace => brace = brace.saturating_sub(1),
                            TokKind::LBracket => bracket += 1,
                            TokKind::RBracket => bracket = bracket.saturating_sub(1),
                            TokKind::Eq if paren == 0 && brace == 0 && bracket == 0 => {
                                eq_pos = Some(i + 1 + idx);
                                break;
                            }
                            _ => {}
                        }
                    }
                    let decl_end = eq_pos.unwrap_or(semi);
                    if let Some(g) = parse_global_decl_tokens(
                        src,
                        &tokens[i + 1..decl_end],
                        &static_aliases_set,
                        &link_aliases_set,
                    ) {
                        globals.push(g);
                    }
                    i = semi + 1;
                    continue;
                }
                i += 1;
            }
            "c_proto" => {
                if let Some(semi) = find_top_level_semi(&tokens, i + 1) {
                    proto_count += 1;
                    i = semi + 1;
                    continue;
                }
                i += 1;
            }
            "c_fn" => {
                if let Some((parsed_fn, next_i)) = parse_c_fn(
                    src,
                    &tokens,
                    i,
                    &path,
                    &lean_module,
                    &namespace,
                    &tu_name,
                    &static_aliases_set,
                    &link_aliases_set,
                ) {
                    functions.push(parsed_fn);
                    i = next_i;
                    continue;
                }
                i += 1;
            }
            _ => {
                i += 1;
            }
        }
    }

    ParsedUnit {
        path,
        is_header,
        namespace,
        tu_name,
        source_c_path,
        static_aliases,
        link_aliases,
        define_consts,
        macros,
        enums,
        typedefs,
        structs,
        globals,
        proto_count,
        functions,
    }
}

fn parse_typedef_decl(
    src: &str,
    decl: &[Token],
    enum_env: &mut HashMap<String, i64>,
    enums: &mut Vec<EnumDecl>,
    structs: &mut Vec<StructDecl>,
    typedefs: &mut Vec<TypedefDecl>,
) {
    if decl.is_empty() {
        return;
    }

    // `c_typedef enum [tag] { ... } alias;`
    if decl[0].kind == TokKind::Ident && decl[0].text(src) == "enum" {
        if let Some(lb) = decl.iter().position(|t| t.kind == TokKind::LBrace) {
            if let Some(cb) = find_matching(decl, lb, TokKind::LBrace, TokKind::RBrace) {
                let tag_opt = if lb == 2 && decl[1].kind == TokKind::Ident {
                    Some(decl[1].text(src).to_string())
                } else {
                    None
                };
                if cb + 1 < decl.len() && decl[cb + 1].kind == TokKind::Ident {
                    let alias = decl[cb + 1].text(src).to_string();
                    let tag = tag_opt.unwrap_or_else(|| alias.clone());
                    let (items, is_unsigned) =
                        parse_enum_items(src, &decl[lb + 1..cb], enum_env);
                    enums.push(EnumDecl {
                        tag: Some(tag.clone()),
                        alias: Some(alias.clone()),
                        items,
                        is_unsigned,
                    });
                    typedefs.push(TypedefDecl {
                        alias,
                        target: format!("enum {}", tag),
                        is_ptr: false,
                    });
                }
                return;
            }
        }
    }

    // `c_typedef struct|union [tag] { ... } alias;`
    if decl[0].kind == TokKind::Ident
        && matches!(decl[0].text(src), "struct" | "union")
    {
        let is_union = decl[0].text(src) == "union";
        if let Some(lb) = decl.iter().position(|t| t.kind == TokKind::LBrace) {
            if let Some(cb) = find_matching(decl, lb, TokKind::LBrace, TokKind::RBrace) {
                let tag_opt = if lb == 2 && decl[1].kind == TokKind::Ident {
                    Some(decl[1].text(src).to_string())
                } else {
                    None
                };
                // Handle `alias` or `*alias`
                let tail = &decl[cb + 1..];
                if let Some(last) = tail.last() {
                    if last.kind == TokKind::Ident {
                        let alias = last.text(src).to_string();
                        let tag = tag_opt.unwrap_or_else(|| alias.clone());
                        let is_ptr = tail[..tail.len() - 1]
                            .iter()
                            .any(|t| t.kind == TokKind::Star);
                        let (fields, bitfield_names, has_bitfield, has_nested_agg) =
                            parse_struct_body(src, &decl[lb + 1..cb]);
                        let kw_str = if is_union { "union" } else { "struct" };
                        let mut aliases = vec![tag.clone()];
                        if !is_ptr && alias != tag {
                            aliases.push(alias.clone());
                        }
                        structs.push(StructDecl {
                            tag: tag.clone(),
                            aliases,
                            fields,
                            bitfield_names,
                            has_bitfield,
                            has_nested_agg,
                            is_union,
                        });
                        typedefs.push(TypedefDecl {
                            alias,
                            target: if is_ptr {
                                format!("{} {} *", kw_str, tag)
                            } else {
                                format!("{} {}", kw_str, tag)
                            },
                            is_ptr,
                        });
                    }
                }
                return;
            }
        }
    }

    // Function-pointer typedef: `c_typedef ret (*alias)(params);`
    for idx in 0..decl.len() {
        if decl[idx].kind == TokKind::LParen
            && idx + 1 < decl.len()
            && decl[idx + 1].kind == TokKind::Star
        {
            if let Some(rp) = find_matching(decl, idx, TokKind::LParen, TokKind::RParen) {
                for t in &decl[idx + 2..rp] {
                    if t.kind == TokKind::Ident {
                        typedefs.push(TypedefDecl {
                            alias: t.text(src).to_string(),
                            target: join_tokens(src, decl),
                            is_ptr: true,
                        });
                        return;
                    }
                }
            }
        }
    }

    // Regular typedef: `c_typedef <target> <alias>[...];`
    let name_end = decl
        .iter()
        .position(|t| t.kind == TokKind::LBracket)
        .unwrap_or(decl.len());
    if name_end >= 2 && decl[name_end - 1].kind == TokKind::Ident {
        let alias = decl[name_end - 1].text(src).to_string();
        let lhs = &decl[..name_end - 1];
        let is_ptr = lhs.iter().any(|t| t.kind == TokKind::Star);
        typedefs.push(TypedefDecl {
            alias,
            target: join_tokens(src, lhs),
            is_ptr,
        });
    }
}

#[allow(clippy::too_many_arguments)]
fn parse_c_fn(
    src: &str,
    tokens: &[Token],
    fn_kw_idx: usize,
    path: &Path,
    lean_module: &str,
    namespace: &str,
    tu_name: &str,
    static_aliases: &BTreeSet<String>,
    link_aliases: &BTreeSet<String>,
) -> Option<(ParsedFn, usize)> {
    let n = tokens.len();
    let start_line = tokens[fn_kw_idx].line;

    // Locate parameter list `(`
    let mut open_paren = None;
    for (idx, t) in tokens.iter().enumerate().skip(fn_kw_idx + 1) {
        if t.kind == TokKind::LParen {
            open_paren = Some(idx);
            break;
        }
        if t.kind == TokKind::LBrace || t.kind == TokKind::Semi {
            return None;
        }
    }
    let open_paren = open_paren?;

    // Handle function-pointer return type: `c_fn ret (*name(params))(ret_params) { ... }`
    let (fn_name, header_toks, params_toks, after_sig_idx) =
        if open_paren + 1 < n && tokens[open_paren + 1].kind == TokKind::Star {
            let outer_rp = find_matching(tokens, open_paren, TokKind::LParen, TokKind::RParen)?;
            let inner_lp = (open_paren + 2..outer_rp)
                .find(|&k| tokens[k].kind == TokKind::LParen)?;
            let inner_rp = find_matching(tokens, inner_lp, TokKind::LParen, TokKind::RParen)?;
            if inner_lp <= open_paren + 2 || tokens[inner_lp - 1].kind != TokKind::Ident {
                return None;
            }
            let name = tokens[inner_lp - 1].text(src).to_string();
            let mut after = outer_rp + 1;
            if after < n && tokens[after].kind == TokKind::LParen {
                if let Some(rp2) = find_matching(tokens, after, TokKind::LParen, TokKind::RParen) {
                    after = rp2 + 1;
                }
            }
            (
                name,
                &tokens[fn_kw_idx + 1..open_paren],
                &tokens[inner_lp + 1..inner_rp],
                after,
            )
        } else {
            let close_paren = find_matching(tokens, open_paren, TokKind::LParen, TokKind::RParen)?;
            let header = &tokens[fn_kw_idx + 1..open_paren];
            // Function name is the last Ident before `(`
            let name_pos = header.iter().rposition(|t| t.kind == TokKind::Ident)?;
            let name = header[name_pos].text(src).to_string();
            (
                name,
                &header[..name_pos],
                &tokens[open_paren + 1..close_paren],
                close_paren + 1,
            )
        };

    // Find opening `{` of function body, collecting requires/modifies/ensures clauses between `)` and `{`
    let mut open_brace = None;
    for (idx, t) in tokens.iter().enumerate().skip(after_sig_idx) {
        if t.kind == TokKind::LBrace {
            open_brace = Some(idx);
            break;
        }
        // Bail out if we hit another top-level directive
        if t.at_line_start
            && t.kind == TokKind::Ident
            && matches!(
                t.text(src),
                "c_fn" | "c_proto" | "c_global" | "c_struct" | "c_union" | "c_typedef" | "c_tu_end"
            )
        {
            return None;
        }
    }
    let open_brace = open_brace?;
    let close_brace = find_matching(tokens, open_brace, TokKind::LBrace, TokKind::RBrace)?;
    let end_line = tokens[close_brace].line;

    // Parse contract clauses (`requires ...;`, `modifies ...;`, `ensures ...;`)
    let mut requires = Vec::new();
    let mut modifies = Vec::new();
    let mut ensures = Vec::new();
    let contract_toks = &tokens[after_sig_idx..open_brace];
    let mut ci = 0usize;
    while ci < contract_toks.len() {
        if contract_toks[ci].kind == TokKind::Ident {
            let ck = contract_toks[ci].text(src);
            if matches!(ck, "requires" | "modifies" | "ensures") {
                if let Some(semi) = find_top_level_semi(contract_toks, ci + 1) {
                    let clause = join_tokens(src, &contract_toks[ci + 1..semi]);
                    match ck {
                        "requires" => requires.push(clause),
                        "modifies" => modifies.push(clause),
                        "ensures" => ensures.push(clause),
                        _ => {}
                    }
                    ci = semi + 1;
                    continue;
                }
            }
        }
        ci += 1;
    }

    // Parse qualifiers and return type
    let mut qualifiers = Vec::new();
    let mut ret_toks = Vec::new();
    for &ht in header_toks {
        if ht.kind == TokKind::Ident
            && is_known_fn_qualifier(ht.text(src), static_aliases, link_aliases)
        {
            qualifiers.push(ht.text(src).to_string());
        } else {
            ret_toks.push(ht);
        }
    }
    let is_static = qualifiers.iter().any(|q| static_aliases.contains(q));
    let is_inline = qualifiers
        .iter()
        .any(|q| matches!(q.as_str(), "inline" | "__inline__" | "__always_inline__"));
    let ret_type = if ret_toks.is_empty() {
        join_tokens(src, header_toks)
    } else {
        join_tokens(src, &ret_toks)
    };

    // Parse parameters
    let mut params = Vec::new();
    if !(params_toks.is_empty()
        || (params_toks.len() == 1
            && params_toks[0].kind == TokKind::Ident
            && params_toks[0].text(src) == "void"))
    {
        for ptoks in split_top_level_tokens(params_toks, TokKind::Comma) {
            if ptoks.is_empty()
                || (ptoks.len() == 1
                    && ptoks[0].kind == TokKind::Ident
                    && ptoks[0].text(src) == "void")
            {
                continue;
            }
            params.push(parse_param_tokens(src, ptoks));
        }
    }

    // Canonical normalized signature
    let param_sigs: Vec<&str> = params.iter().map(|p| p.raw.as_str()).collect();
    let normalized_sig = format!("{} ( {} )", ret_type, param_sigs.join(" , "));

    // Body tokens, LOC, and 64-bit FNV-1a canonical normalized body hash
    let body_toks = &tokens[open_brace + 1..close_brace];
    let normalized_body_hash = fnv1a_tokens(src, body_toks);
    let loc = {
        let mut last_line = 0u32;
        let mut count = 0usize;
        for t in body_toks {
            if t.line != last_line {
                last_line = t.line;
                count += 1;
            }
        }
        count
    };

    let body_start = tokens[open_brace].end as usize;
    let body_end = tokens[close_brace].start as usize;
    let body_src = if body_start <= body_end && body_end <= src.len() {
        src[body_start..body_end].to_string()
    } else {
        String::new()
    };

    Some((
        ParsedFn {
            name: fn_name,
            file: path.to_path_buf(),
            lean_module: lean_module.to_string(),
            namespace: namespace.to_string(),
            tu_name: tu_name.to_string(),
            start_line,
            end_line,
            loc,
            ret_type,
            qualifiers,
            is_static,
            is_inline,
            params,
            requires,
            modifies,
            ensures,
            normalized_sig,
            normalized_body_hash,
            body_src,
        },
        close_brace + 1,
    ))
}

// ---------------------------------------------------------------------------
// Directory Discovery & Parallel File Parsing
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct DiscoveredFile {
    pub path: PathBuf,
    pub library: String,
    pub lean_module: String,
}

fn format_lean_segment(seg: &str) -> String {
    if seg.contains('.') || seg.contains('-') {
        format!("«{}»", seg)
    } else {
        seg.to_string()
    }
}

pub fn infer_library_name(path: &Path, input_root: &Path, project_override: Option<&str>) -> String {
    if let Some(p) = project_override {
        return p.to_string();
    }
    let comps: Vec<String> = path
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    // 1. PR #10 corpus: `.../translation-<lib>/...`
    for c in &comps {
        if let Some(lib) = c.strip_prefix("translation-") {
            if !lib.is_empty() {
                return lib.to_string();
            }
        }
    }
    // 2. In-repo project: `.../lean/projects/<Name>/...`
    for w in comps.windows(3) {
        if w[0] == "lean" && w[1] == "projects" {
            return w[2].clone();
        }
    }
    // 3. Explicit `<Project>/Code` directory
    if input_root.file_name().and_then(|s| s.to_str()) == Some("Code") {
        if let Some(parent_name) = input_root
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|s| s.to_str())
        {
            return parent_name.to_string();
        }
    }
    input_root
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("default")
        .to_string()
}

pub fn compute_lean_module(
    file_path: &Path,
    input_root: &Path,
    module_prefix: Option<&str>,
) -> String {
    if let Some(prefix) = module_prefix {
        let rel = file_path.strip_prefix(input_root).unwrap_or(file_path);
        let mut segs: Vec<String> = Vec::new();
        if !prefix.is_empty() {
            segs.push(prefix.trim_end_matches('.').to_string());
        }
        let parts: Vec<String> = rel
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect();
        for (idx, mut p) in parts.into_iter().enumerate() {
            if idx + 1 == rel.components().count() {
                if let Some(stripped) = p.strip_suffix(".lean") {
                    p = stripped.to_string();
                }
            }
            segs.push(format_lean_segment(&p));
        }
        return segs.join(".");
    }

    // Auto-detect `lean/projects/<Name>/...`
    let comps: Vec<String> = file_path
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    for idx in 0..comps.len().saturating_sub(2) {
        if comps[idx] == "lean" && comps[idx + 1] == "projects" {
            let mut slice = comps[idx + 2..].to_vec();
            if let Some(last) = slice.last_mut() {
                if let Some(stripped) = last.strip_suffix(".lean") {
                    *last = stripped.to_string();
                }
            }
            return slice
                .iter()
                .map(|s| format_lean_segment(s))
                .collect::<Vec<_>>()
                .join(".");
        }
    }

    // Fallback: relative to `Code/` parent or `input_root`
    for idx in (0..comps.len()).rev() {
        if comps[idx] == "Code" {
            let mut slice = comps[idx..].to_vec();
            if let Some(last) = slice.last_mut() {
                if let Some(stripped) = last.strip_suffix(".lean") {
                    *last = stripped.to_string();
                }
            }
            return slice
                .iter()
                .map(|s| format_lean_segment(s))
                .collect::<Vec<_>>()
                .join(".");
        }
    }

    let rel = file_path.strip_prefix(input_root).unwrap_or(file_path);
    let mut parts: Vec<String> = rel
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    if let Some(last) = parts.last_mut() {
        if let Some(stripped) = last.strip_suffix(".lean") {
            *last = stripped.to_string();
        }
    }
    parts
        .iter()
        .map(|s| format_lean_segment(s))
        .collect::<Vec<_>>()
        .join(".")
}

fn collect_lean_files_rec(
    dir: &Path,
    input_root: &Path,
    project_override: Option<&str>,
    module_prefix: Option<&str>,
    out: &mut Vec<DiscoveredFile>,
) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to read directory {}: {}", dir.display(), e))?;
    let mut paths: Vec<PathBuf> = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("read_dir entry error in {}: {}", dir.display(), e))?;
        paths.push(entry.path());
    }
    paths.sort();

    for p in paths {
        if p.is_dir() {
            collect_lean_files_rec(&p, input_root, project_override, module_prefix, out)?;
        } else if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
            if name.ends_with(".c.lean") || name.ends_with(".h.lean") {
                let lib = infer_library_name(&p, input_root, project_override);
                let lmod = compute_lean_module(&p, input_root, module_prefix);
                out.push(DiscoveredFile {
                    path: p,
                    library: lib,
                    lean_module: lmod,
                });
            }
        }
    }
    Ok(())
}

pub fn discover_files(
    inputs: &[PathBuf],
    project_override: Option<&str>,
    module_prefix: Option<&str>,
) -> Result<Vec<DiscoveredFile>, String> {
    let mut raw = Vec::new();
    for inp in inputs {
        let canon = inp
            .canonicalize()
            .map_err(|e| format!("cannot access {}: {}", inp.display(), e))?;
        if canon.is_file() {
            let parent = canon.parent().unwrap_or_else(|| Path::new("."));
            let lib = infer_library_name(&canon, parent, project_override);
            let lmod = compute_lean_module(&canon, parent, module_prefix);
            raw.push(DiscoveredFile {
                path: canon,
                library: lib,
                lean_module: lmod,
            });
        } else if canon.is_dir() {
            collect_lean_files_rec(&canon, &canon, project_override, module_prefix, &mut raw)?;
        } else {
            return Err(format!("input path is neither file nor directory: {}", inp.display()));
        }
    }

    // Deduplicate by path preserving deterministic order
    let mut seen = BTreeSet::new();
    let mut deduped = Vec::with_capacity(raw.len());
    raw.sort_by(|a, b| a.path.cmp(&b.path));
    for f in raw {
        if seen.insert(f.path.clone()) {
            deduped.push(f);
        }
    }
    Ok(deduped)
}

/// Parse all discovered `.h.lean` and `.c.lean` files in parallel using `std::thread::scope`.
pub fn parse_files_parallel(
    files: &[DiscoveredFile],
    threads: usize,
) -> Result<Vec<ParsedUnit>, String> {
    if files.is_empty() {
        return Ok(Vec::new());
    }
    let worker_count = threads.max(1).min(files.len());
    if worker_count == 1 {
        let mut units = Vec::with_capacity(files.len());
        for f in files {
            let src = fs::read_to_string(&f.path)
                .map_err(|e| format!("failed to read {}: {}", f.path.display(), e))?;
            units.push(parse_source(
                &src,
                f.path.clone(),
                f.library.clone(),
                f.lean_module.clone(),
            ));
        }
        return Ok(units);
    }

    let next_idx = Mutex::new(0usize);
    let results: Vec<Mutex<Option<Result<ParsedUnit, String>>>> =
        (0..files.len()).map(|_| Mutex::new(None)).collect();

    thread::scope(|s| {
        for _ in 0..worker_count {
            let next_idx = &next_idx;
            let results = &results;
            s.spawn(move || loop {
                let idx = {
                    let mut guard = next_idx.lock().unwrap();
                    if *guard >= files.len() {
                        break;
                    }
                    let cur = *guard;
                    *guard += 1;
                    cur
                };
                let f = &files[idx];
                let res = fs::read_to_string(&f.path)
                    .map_err(|e| format!("failed to read {}: {}", f.path.display(), e))
                    .map(|src| {
                        parse_source(
                            &src,
                            f.path.clone(),
                            f.library.clone(),
                            f.lean_module.clone(),
                        )
                    });
                *results[idx].lock().unwrap() = Some(res);
            });
        }
    });

    let mut ordered = Vec::with_capacity(files.len());
    for slot in results {
        let res = slot
            .into_inner()
            .unwrap()
            .ok_or_else(|| "internal error: missing parsed unit slot".to_string())?;
        ordered.push(res?);
    }
    Ok(ordered)
}
