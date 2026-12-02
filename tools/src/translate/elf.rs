//! Localize byte differences in regular ELF64 little-endian relocatable objects.
//!
//! Pure-`std` Rust replacement for `scripts/translation_elf.py`.

use std::collections::{BTreeMap, BTreeSet};

use crate::proof_driver::json::JsonValue;

const SECTION_SIZE: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
struct SectionInfo {
    kind: u32,
    flags: u64,
    address: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entry_size: u64,
    contents: Vec<u8>,
}

fn read_u16_le(data: &[u8], off: usize) -> Option<u16> {
    let s = data.get(off..off + 2)?;
    Some(u16::from_le_bytes([s[0], s[1]]))
}

fn read_u32_le(data: &[u8], off: usize) -> Option<u32> {
    let s = data.get(off..off + 4)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn read_u64_le(data: &[u8], off: usize) -> Option<u64> {
    let s = data.get(off..off + 8)?;
    Some(u64::from_le_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}

fn sections(data: &[u8]) -> Option<BTreeMap<(String, usize), SectionInfo>> {
    if data.len() < 64 || &data[..6] != b"\x7fELF\x02\x01" {
        return None;
    }
    let table = usize::try_from(read_u64_le(data, 40)?).ok()?;
    let stride = usize::from(read_u16_le(data, 58)?);
    let count = usize::from(read_u16_le(data, 60)?);
    let strings = usize::from(read_u16_le(data, 62)?);
    if count == 0 || strings >= count || stride < SECTION_SIZE {
        return None;
    }
    let end_table = table.checked_add(count.checked_mul(stride)?)?;
    if end_table > data.len() {
        return None;
    }

    let mut entries = Vec::with_capacity(count);
    for i in 0..count {
        let base = table + i * stride;
        let sh_name = usize::try_from(read_u32_le(data, base)?).ok()?;
        let sh_type = read_u32_le(data, base + 4)?;
        let sh_flags = read_u64_le(data, base + 8)?;
        let sh_addr = read_u64_le(data, base + 16)?;
        let sh_offset = usize::try_from(read_u64_le(data, base + 24)?).ok()?;
        let sh_size = read_u64_le(data, base + 32)?;
        let sh_link = read_u32_le(data, base + 40)?;
        let sh_info = read_u32_le(data, base + 44)?;
        let sh_addralign = read_u64_le(data, base + 48)?;
        let sh_entsize = read_u64_le(data, base + 56)?;
        entries.push((
            sh_name,
            sh_type,
            sh_flags,
            sh_addr,
            sh_offset,
            sh_size,
            sh_link,
            sh_info,
            sh_addralign,
            sh_entsize,
        ));
    }

    let (_, _, _, _, str_off, str_size_u64, _, _, _, _) = entries[strings];
    let str_size = usize::try_from(str_size_u64).ok()?;
    let str_end = str_off.checked_add(str_size)?;
    if str_end > data.len() {
        return None;
    }
    let names = &data[str_off..str_end];

    let mut numbered: BTreeMap<String, usize> = BTreeMap::new();
    let mut result = BTreeMap::new();

    for (index, &(start, kind, flags, address, offset, size_u64, link, info, align, entry_size)) in
        entries.iter().enumerate()
    {
        if index == 0 {
            continue;
        }
        if start > names.len() {
            return None;
        }
        let rel_nul = names[start..].iter().position(|&b| b == 0)?;
        let size = usize::try_from(size_u64).ok()?;
        let contents = if kind != 8 {
            let end_off = offset.checked_add(size)?;
            if end_off > data.len() {
                return None;
            }
            data[offset..end_off].to_vec()
        } else {
            Vec::new()
        };
        let name = ascii_backslashreplace(&names[start..start + rel_nul]);
        let num = *numbered.entry(name.clone()).or_insert(0);
        *numbered.get_mut(&name).unwrap() += 1;
        result.insert(
            (name, num),
            SectionInfo {
                kind,
                flags,
                address,
                size: size_u64,
                link,
                info,
                align,
                entry_size,
                contents,
            },
        );
    }

    Some(result)
}

fn ascii_backslashreplace(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len());
    for &b in bytes {
        if b < 0x80 {
            s.push(b as char);
        } else {
            s.push_str(&format!("\\x{b:02x}"));
        }
    }
    s
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElfDiff {
    pub category: String,
    pub sections: Vec<String>,
}

impl ElfDiff {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::obj([
            ("category", JsonValue::str(&self.category)),
            (
                "sections",
                JsonValue::arr(self.sections.iter().map(JsonValue::str)),
            ),
        ])
    }
}

pub fn difference(reference: &[u8], candidate: &[u8]) -> Option<ElfDiff> {
    if reference == candidate {
        return None;
    }
    let left = sections(reference)?;
    let right = sections(candidate)?;

    let mut diff_names = BTreeSet::new();
    for k in left.keys().chain(right.keys()) {
        if left.get(k) != right.get(k) {
            diff_names.insert(k.0.clone());
        }
    }
    let names: Vec<String> = diff_names.into_iter().collect();

    let categories: &[(&str, &[&str])] = &[
        ("code", &[".text"]),
        ("data", &[".rodata", ".data", ".bss", ".tdata", ".tbss"]),
        ("relocations", &[".rela", ".rel"]),
        ("symbols or strings", &[".symtab", ".strtab"]),
        ("debug information", &[".debug", ".zdebug", ".BTF"]),
    ];
    for &(label, prefixes) in categories {
        if names
            .iter()
            .any(|n| prefixes.iter().any(|p| n.starts_with(p)))
        {
            return Some(ElfDiff {
                category: label.to_string(),
                sections: names,
            });
        }
    }
    let category = if names.is_empty() {
        "ELF layout or header"
    } else {
        "other sections"
    };
    Some(ElfDiff {
        category: category.to_string(),
        sections: names,
    })
}
