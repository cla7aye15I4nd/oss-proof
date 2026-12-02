//! POSIX shell word splitting (matching Python `shlex.split` in POSIX mode).

pub fn split(input: &str) -> Result<Vec<String>, String> {
    let mut words = Vec::new();
    let mut cur = String::new();
    let mut in_word = false;
    let mut chars = input.chars().peekable();

    while let Some(ch) = chars.next() {
        match ch {
            ' ' | '\t' | '\n' | '\r' => {
                if in_word {
                    words.push(std::mem::take(&mut cur));
                    in_word = false;
                }
            }
            '\'' => {
                in_word = true;
                let mut closed = false;
                for c in chars.by_ref() {
                    if c == '\'' {
                        closed = true;
                        break;
                    }
                    cur.push(c);
                }
                if !closed {
                    return Err("unterminated single quote in shell command".to_string());
                }
            }
            '"' => {
                in_word = true;
                let mut closed = false;
                while let Some(c) = chars.next() {
                    if c == '"' {
                        closed = true;
                        break;
                    }
                    if c == '\\' {
                        if let Some(&next) = chars.peek() {
                            if matches!(next, '"' | '\\' | '$' | '`' | '\n') {
                                chars.next();
                                if next != '\n' {
                                    cur.push(next);
                                }
                                continue;
                            }
                        }
                        cur.push('\\');
                    } else {
                        cur.push(c);
                    }
                }
                if !closed {
                    return Err("unterminated double quote in shell command".to_string());
                }
            }
            '\\' => {
                in_word = true;
                if let Some(next) = chars.next() {
                    if next != '\n' {
                        cur.push(next);
                    }
                }
            }
            other => {
                in_word = true;
                cur.push(other);
            }
        }
    }

    if in_word {
        words.push(cur);
    }
    Ok(words)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_shlex_split_basic_and_quotes() {
        assert_eq!(
            split(r#"clang -O2 -DNAME="foo \"bar\"" '-I/a b/c' src\ file.c -o out.o"#).unwrap(),
            vec![
                "clang",
                "-O2",
                r#"-DNAME=foo "bar""#,
                "-I/a b/c",
                "src file.c",
                "-o",
                "out.o"
            ]
        );
        assert_eq!(split(r#""""#).unwrap(), vec![""]);
        assert!(split("'unterminated").is_err());
    }
}
