//! Comprehensive unit and integration tests for `translate`, `translate-batch`,
//! and `shard-translation` (porting all tests from `scripts/test_shard_translation.py`
//! and `scripts/test_translation_batch.py` plus unit tests for ELF diff, system header
//! restoration, DSL body updater, and pkg-config dependency checks).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::{Arc, Mutex};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

use crate::common::{detect_repo_root, TempDirGuard};
use crate::proof_driver::json::{self, escape_string, to_pretty_string, JsonValue};

use super::ar::{build_disambiguated_inventory, parse_ar_archive, AR_MAGIC};
use super::aux::{check_link_dependencies, preview_update};
use super::batch::{
    build_inventory, invoke_real, merge_shards, namespace, original_warnings, proof_model,
    restore_system_headers, run_batch_with_hooks, BatchArgs, LeanBuilderFn, PipelineHooks,
};
use super::build::which;
use super::elf::difference;
use super::report::{read_tsv_dicts, stable_members, summarize};
use super::shard::{
    build_workflow_matrix, cache_lookup, cache_restore_unit, cache_store_unit,
    compute_dsl_hash, compute_preprocessed_sha256, load_lakefile, make_cache_key, partition_units,
    read_json, run_shard_cli,
};

fn sv(xs: &[&str]) -> Vec<String> {
    xs.iter().map(|s| s.to_string()).collect()
}

fn find_cc() -> Option<String> {
    for c in ["clang-18", "clang", "gcc", "cc"] {
        if let Some(p) = which(c) {
            return Some(p.to_string_lossy().into_owned());
        }
    }
    None
}

fn compile_c(
    cc: &str,
    src: &Path,
    obj: &Path,
    cwd: &Path,
    extra_flags: Option<&[&str]>,
) -> Vec<String> {
    let flags: Vec<String> = match extra_flags {
        Some(fs) => fs.iter().map(|s| s.to_string()).collect(),
        None => vec!["-O2".to_string()],
    };
    let rel_src = src
        .strip_prefix(cwd)
        .unwrap_or(src)
        .to_string_lossy()
        .into_owned();
    let rel_obj = obj
        .strip_prefix(cwd)
        .unwrap_or(obj)
        .to_string_lossy()
        .into_owned();
    let mut argv = vec![cc.to_string(), "-c".to_string()];
    argv.extend(flags);
    argv.push(rel_src);
    argv.push("-o".to_string());
    argv.push(rel_obj);

    let st = Command::new(&argv[0])
        .args(&argv[1..])
        .current_dir(cwd)
        .status()
        .expect("failed to run C compiler");
    assert!(st.success(), "compiler failed: {:?}", argv);
    argv
}

/// Construct a valid GNU SVR4 or BSD `ar` archive in memory (supporting duplicate names).
fn build_ar_bytes(
    members: &[(&str, &[u8])],
    bsd_long_names: bool,
    include_symtab: bool,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(AR_MAGIC);

    let push_entry = |buf: &mut Vec<u8>, name_field: &str, payload: &[u8]| {
        let hdr = format!(
            "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
            name_field,
            "0",
            "0",
            "0",
            "100644",
            payload.len()
        );
        assert_eq!(hdr.len(), 60);
        buf.extend_from_slice(hdr.as_bytes());
        buf.extend_from_slice(payload);
        if (payload.len() & 1) == 1 {
            buf.push(b'\n');
        }
    };

    if include_symtab {
        push_entry(&mut out, "/", &[0, 0, 0, 0]);
    }

    if !bsd_long_names {
        let mut long_table = Vec::new();
        let mut offsets: BTreeMap<String, usize> = BTreeMap::new();
        for &(name, _) in members {
            if name.len() > 15 && !offsets.contains_key(name) {
                offsets.insert(name.to_string(), long_table.len());
                long_table.extend_from_slice(format!("{name}/\n").as_bytes());
            }
        }
        if !long_table.is_empty() {
            push_entry(&mut out, "//", &long_table);
        }
        for &(name, payload) in members {
            if name.len() > 15 {
                let field = format!("/{}", offsets[name]);
                push_entry(&mut out, &field, payload);
            } else {
                let field = format!("{name}/");
                push_entry(&mut out, &field, payload);
            }
        }
    } else {
        for &(name, payload) in members {
            let nb = name.as_bytes();
            if nb.len() > 15 || name.contains('/') {
                let pad_len = (4 - (nb.len() % 4)) % 4;
                let mut combined = Vec::with_capacity(nb.len() + pad_len + payload.len());
                combined.extend_from_slice(nb);
                combined.extend(std::iter::repeat(0u8).take(pad_len));
                combined.extend_from_slice(payload);
                let field = format!("#1/{}", nb.len() + pad_len);
                push_entry(&mut out, &field, &combined);
            } else {
                push_entry(&mut out, name, payload);
            }
        }
    }
    out
}

fn make_fake_frontend(path: &Path) -> PathBuf {
    fs::create_dir_all(path).unwrap();
    let binary = path.join("oss-proof");
    fs::write(&binary, "#!/bin/sh\n# mock oss-proof\n").unwrap();
    #[cfg(unix)]
    fs::set_permissions(&binary, fs::Permissions::from_mode(0o755)).unwrap();
    path.to_path_buf()
}

/// Deterministic mock for `oss-proof c2lean` and `lake env lean` that still invokes
/// the real host C compiler in `compare()`.
struct MockPipelineState {
    fail_gen_units: BTreeSet<String>,
    fail_emit_units: BTreeSet<String>,
    mismatch_units: BTreeSet<String>,
    emit_companion_header: bool,
    gen_calls: Mutex<Vec<String>>,
    emit_calls: Mutex<Vec<String>>,
    lean_build_calls: Mutex<usize>,
}

impl MockPipelineState {
    fn new(
        fail_gen: &[&str],
        fail_emit: &[&str],
        mismatch: &[&str],
        emit_companion_header: bool,
    ) -> Arc<Self> {
        Arc::new(Self {
            fail_gen_units: fail_gen.iter().map(|s| s.to_string()).collect(),
            fail_emit_units: fail_emit.iter().map(|s| s.to_string()).collect(),
            mismatch_units: mismatch.iter().map(|s| s.to_string()).collect(),
            emit_companion_header,
            gen_calls: Mutex::new(Vec::new()),
            emit_calls: Mutex::new(Vec::new()),
            lean_build_calls: Mutex::new(0),
        })
    }

    fn make_hooks(self: &Arc<Self>, tree_rev: &str) -> PipelineHooks {
        let rev = tree_rev.to_string();
        let st_invoke = Arc::clone(self);
        let st_lean = Arc::clone(self);

        PipelineHooks {
            verify_frontend: Box::new(move |_, _| Ok(rev.clone())),
            invoke: Box::new(move |cmd, cwd, log, timeout| {
                if let Some(p) = log.parent() {
                    let _ = fs::create_dir_all(p);
                }
                // 1. Mock `oss-proof c2lean`
                if cmd.len() >= 2
                    && Path::new(&cmd[0]).file_name().and_then(|s| s.to_str()) == Some("oss-proof")
                    && cmd[1] == "c2lean"
                {
                    let find_arg = |flag: &str| -> String {
                        let idx = cmd.iter().position(|x| x == flag).unwrap();
                        cmd[idx + 1].clone()
                    };
                    let out_path = PathBuf::from(find_arg("--out"));
                    let idx_path = PathBuf::from(find_arg("--function-index"));
                    let ns = find_arg("--namespace");
                    let c_name = find_arg("--c-name");
                    let sep = cmd.iter().position(|x| x == "--").unwrap();
                    let input_arg = &cmd[sep - 1];
                    st_invoke.gen_calls.lock().unwrap().push(c_name.clone());
                    if st_invoke.fail_gen_units.contains(&c_name) {
                        let _ = fs::write(log, "ValueError: simulated generate failure\n");
                        return Some("simulated generate failure".to_string());
                    }
                    let src_text = fs::read_to_string(cwd.join(input_arg)).unwrap();
                    let mut quoted_src = String::new();
                    escape_string(&src_text, &mut quoted_src);
                    let lean_body = format!(
                        "namespace {ns}\nc_tu_begin \"{c_name}\"\n-- C_SOURCE_JSON:{quoted_src}\nend {ns}\n"
                    );
                    fs::write(&out_path, lean_body).unwrap();
                    let idx_json = JsonValue::Array(vec![JsonValue::Array(vec![
                        JsonValue::str(&c_name),
                        JsonValue::str("fn_mock"),
                        JsonValue::usize(1),
                        JsonValue::usize(1),
                    ])]);
                    fs::write(&idx_path, to_pretty_string(&idx_json)).unwrap();
                    let _ = fs::write(log, "ok\n");
                    return None;
                }

                // 2. Mock `lake env lean ... Emit.lean`
                if cmd.len() >= 3 && cmd[0] == "lake" && cmd[1] == "env" && cmd[2] == "lean" {
                    let runner = PathBuf::from(cmd.last().unwrap());
                    let work = runner.parent().unwrap();
                    let runner_text = fs::read_to_string(&runner).unwrap();
                    let mut unit_name = String::new();
                    let mut src_text = String::new();
                    let mut dest = PathBuf::new();
                    for line in runner_text.lines() {
                        if let Some(rest) = line.strip_prefix("c_tu_begin \"") {
                            if let Some(u) = rest.strip_suffix('"') {
                                unit_name = u.to_string();
                            }
                        } else if let Some(rest) = line.strip_prefix("-- C_SOURCE_JSON:") {
                            src_text = json::parse(rest).unwrap().as_str().unwrap().to_string();
                        } else if let Some(pos) = line.find("let dest : System.FilePath :=") {
                            let rhs = line[pos + "let dest : System.FilePath :=".len()..].trim();
                            dest = PathBuf::from(
                                json::parse(rhs).unwrap().as_str().unwrap().to_string(),
                            );
                        }
                    }
                    st_invoke.emit_calls.lock().unwrap().push(unit_name.clone());
                    if st_invoke.fail_emit_units.contains(&unit_name) {
                        let _ = fs::write(
                            log,
                            "Emit.lean:1:0: error: simulated elaboration failure\n",
                        );
                        return Some("simulated elaboration failure".to_string());
                    }
                    if st_invoke.mismatch_units.contains(&unit_name) {
                        src_text.push_str(
                            "\nint extra_mismatch_symbol_for_test(void) { return 999; }\n",
                        );
                    }
                    if st_invoke.emit_companion_header {
                        let hdr_name = "mock_inline_helper.h";
                        fs::write(
                            work.join(hdr_name),
                            "/* companion header */\nstatic inline int mock_id(int v) { return v; }\n",
                        )
                        .unwrap();
                        src_text = format!("#include \"{hdr_name}\"\n{src_text}");
                    }
                    fs::write(&dest, src_text).unwrap();
                    fs::write(work.join("names.txt"), "fn_mock\n").unwrap();
                    let _ = fs::write(log, "ok\n");
                    return None;
                }

                // 3. Real compiler invocation during `compare()`
                invoke_real(cmd, cwd, log, timeout)
            }),
            make_lean_builder: Box::new(move |_| -> LeanBuilderFn {
                let st = Arc::clone(&st_lean);
                Box::new(move || {
                    *st.lean_build_calls.lock().unwrap() += 1;
                    Ok(())
                })
            }),
            has_lake: Box::new(|| true),
        }
    }
}

// ===========================================================================
// Tests 1-10: Ported from scripts/test_shard_translation.py
// ===========================================================================

#[test]
fn test_gnu_ar_duplicate_and_long_members() {
    let td = TempDirGuard::new("gnu-ar").unwrap();
    let arch = td.path().join("libk5crypto.a");
    fs::write(
        &arch,
        build_ar_bytes(
            &[
                ("cmac.o", b"ELF-cmac-builtin-impl"),
                ("cmac.o", b"ELF-cmac-openssl-impl-longer"),
                ("very_long_krb5_cipher_name.o", b"ELF-long-name"),
            ],
            false,
            true,
        ),
    )
    .unwrap();
    let members = parse_ar_archive(&arch, Some("krb5/libk5crypto.a"), true).unwrap();
    assert_eq!(members.len(), 3);
    assert_eq!(members[0].canonical_key, "krb5/libk5crypto.a::cmac.o#0");
    assert_eq!(members[1].canonical_key, "krb5/libk5crypto.a::cmac.o#1");
    assert_eq!(
        members[2].canonical_key,
        "krb5/libk5crypto.a::very_long_krb5_cipher_name.o"
    );
    assert_ne!(members[0].sha256, members[1].sha256);
    assert_eq!(members[0].data, b"ELF-cmac-builtin-impl");
    assert_eq!(members[1].data, b"ELF-cmac-openssl-impl-longer");
}

#[test]
fn test_bsd_ar_extended_names_and_symdef() {
    let td = TempDirGuard::new("bsd-ar").unwrap();
    let arch = td.path().join("libldap.a");
    fs::write(
        &arch,
        build_ar_bytes(
            &[
                ("__.SYMDEF SORTED", b"symtab"),
                ("version.o", b"ldap-v1"),
                ("version.o", b"lber-v2"),
                ("sub/really_long_openldap_member.o", b"sub-obj"),
            ],
            true,
            false,
        ),
    )
    .unwrap();
    let members = parse_ar_archive(&arch, Some("openldap/libldap.a"), true).unwrap();
    assert_eq!(members.len(), 3);
    let keys: Vec<&str> = members.iter().map(|m| m.canonical_key.as_str()).collect();
    assert_eq!(
        keys,
        vec![
            "openldap/libldap.a::version.o#0",
            "openldap/libldap.a::version.o#1",
            "openldap/libldap.a::sub/really_long_openldap_member.o",
        ]
    );
}

#[test]
fn test_inventory_matches_duplicate_basenames_cleanly() {
    let td = TempDirGuard::new("dup-inv").unwrap();
    let root = td.path();
    let src = root.join("src");
    let bld = root.join("build");
    fs::create_dir_all(src.join("builtin")).unwrap();
    fs::create_dir_all(src.join("openssl")).unwrap();
    fs::create_dir_all(bld.join("builtin")).unwrap();
    fs::create_dir_all(bld.join("openssl")).unwrap();

    let s1 = src.join("builtin/cmac.c");
    let s2 = src.join("openssl/cmac.c");
    fs::write(&s1, "int cmac_builtin(void) { return 1; }\n").unwrap();
    fs::write(&s2, "int cmac_openssl(void) { return 2; }\n").unwrap();

    let o1 = bld.join("builtin/cmac.o");
    let o2 = bld.join("openssl/cmac.o");
    fs::write(&o1, b"OBJ-BUILTIN-CMAC-1111").unwrap();
    fs::write(&o2, b"OBJ-OPENSSL-CMAC-22222222").unwrap();

    let a1 = bld.join("libk5crypto.a");
    let a2 = bld.join("libkrb5.a");
    fs::write(
        &a1,
        build_ar_bytes(
            &[
                ("cmac.o", &fs::read(&o1).unwrap()),
                ("cmac.o", &fs::read(&o2).unwrap()),
            ],
            false,
            true,
        ),
    )
    .unwrap();
    fs::write(
        &a2,
        build_ar_bytes(&[("cmac.o", &fs::read(&o2).unwrap())], false, true),
    )
    .unwrap();

    let db = bld.join("compile_commands.json");
    let db_json = JsonValue::Array(vec![
        JsonValue::obj([
            (
                "directory",
                JsonValue::str(bld.join("builtin").to_string_lossy().into_owned()),
            ),
            ("file", JsonValue::str(s1.to_string_lossy().into_owned())),
            (
                "arguments",
                JsonValue::arr(
                    [
                        "clang",
                        "-c",
                        "-O2",
                        &s1.to_string_lossy(),
                        "-o",
                        "cmac.o",
                    ]
                    .into_iter()
                    .map(JsonValue::str),
                ),
            ),
        ]),
        JsonValue::obj([
            (
                "directory",
                JsonValue::str(bld.join("openssl").to_string_lossy().into_owned()),
            ),
            ("file", JsonValue::str(s2.to_string_lossy().into_owned())),
            (
                "arguments",
                JsonValue::arr(
                    [
                        "clang",
                        "-c",
                        "-O2",
                        &s2.to_string_lossy(),
                        "-o",
                        "cmac.o",
                    ]
                    .into_iter()
                    .map(JsonValue::str),
                ),
            ),
        ]),
    ]);
    fs::write(&db, to_pretty_string(&db_json)).unwrap();

    let snap = root.join("out/references");
    let inv =
        build_disambiguated_inventory(&[a1, a2], &db, &src, Some(&snap), Some("krb5")).unwrap();
    let units = inv.get_array("units").unwrap();
    assert_eq!(units.len(), 3);
    for u in units {
        assert!(u.get("issue").is_none());
    }
    let ckeys: Vec<&str> = units
        .iter()
        .map(|u| u.get_str("canonical_key").unwrap())
        .collect();
    assert_eq!(
        ckeys,
        vec![
            "build/libk5crypto.a::cmac.o#0",
            "build/libk5crypto.a::cmac.o#1",
            "build/libkrb5.a::cmac.o",
        ]
    );
    let unit_names: Vec<&str> = units.iter().map(|u| u.get_str("unit").unwrap()).collect();
    assert_eq!(
        unit_names,
        vec!["builtin/cmac.c", "openssl/cmac.c", "openssl/cmac.c"]
    );
    let snap0 = root.join("out").join(units[0].get_str("snapshot").unwrap());
    let snap1 = root.join("out").join(units[1].get_str("snapshot").unwrap());
    assert_eq!(fs::read(&snap0).unwrap(), b"OBJ-BUILTIN-CMAC-1111");
    assert_eq!(fs::read(&snap1).unwrap(), b"OBJ-OPENSSL-CMAC-22222222");
}

fn make_openssl_like_units(count: usize) -> Vec<JsonValue> {
    let dirs = [
        "crypto/evp",
        "crypto/x509",
        "crypto/bn",
        "crypto/asn1",
        "crypto/bio",
        "crypto/ec",
        "crypto/rsa",
        "crypto/sha",
        "crypto/aes",
        "crypto/cms",
        "crypto/pkcs7",
        "crypto/ocsp",
        "crypto/rand",
        "crypto/err",
        "crypto/pem",
        "ssl",
        "ssl/record",
        "ssl/statem",
        "providers/implementations/ciphers",
        "providers/implementations/kdfs",
        "providers/common",
    ];
    let sizes = [800usize, 1600, 3200, 6400, 12000, 28000, 65000];
    let mut seed: u64 = 42;
    let mut units = Vec::with_capacity(count);
    for i in 0..count {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let d = dirs[i % dirs.len()];
        let arch = if d.starts_with("ssl") {
            "build/libssl.a"
        } else {
            "build/libcrypto.a"
        };
        let sz = sizes[((seed >> 33) as usize) % sizes.len()];
        units.push(JsonValue::obj([
            ("key", JsonValue::str(format!("00-{i:05}"))),
            (
                "canonical_key",
                JsonValue::str(format!("{arch}::obj_{i:04}.o")),
            ),
            ("archive_id", JsonValue::str(arch)),
            ("member", JsonValue::str(format!("obj_{i:04}.o"))),
            ("unit", JsonValue::str(format!("{d}/file_{i:04}.c"))),
            ("source_size_bytes", JsonValue::usize(sz)),
        ]));
    }
    units
}

#[test]
fn test_openssl_1130_balanced_8_way_shards() {
    let units = make_openssl_like_units(1130);
    let (bins, plan) = partition_units(&units, 8, 0.2).unwrap();
    assert_eq!(bins.len(), 8);
    let all_keys: Vec<&str> = bins
        .iter()
        .flat_map(|b| b.iter())
        .map(|r| r.get_str("canonical_key").unwrap())
        .collect();
    assert_eq!(all_keys.len(), 1130);
    let uniq: BTreeSet<&str> = all_keys.iter().copied().collect();
    assert_eq!(uniq.len(), 1130);
    assert!(plan.get("load_skew_ratio").unwrap().as_f64().unwrap() < 1.05);

    // Determinism under arbitrary permutation
    let mut shuffled = units.clone();
    let mut rng: u64 = 999;
    for i in (1..shuffled.len()).rev() {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
        let j = ((rng >> 33) as usize) % (i + 1);
        shuffled.swap(i, j);
    }
    let (bins2, plan2) = partition_units(&shuffled, 8, 0.2).unwrap();
    let k1: Vec<Vec<&str>> = bins
        .iter()
        .map(|b| b.iter().map(|r| r.get_str("canonical_key").unwrap()).collect())
        .collect();
    let k2: Vec<Vec<&str>> = bins2
        .iter()
        .map(|b| b.iter().map(|r| r.get_str("canonical_key").unwrap()).collect())
        .collect();
    assert_eq!(k1, k2);
    assert_eq!(plan, plan2);
}

#[test]
fn test_cli_shard_and_github_matrix() {
    let units = make_openssl_like_units(100);
    let td = TempDirGuard::new("cli-shard").unwrap();
    let root = td.path();
    let inv_path = root.join("inventory.json");
    let inv_json = JsonValue::obj([
        ("build", JsonValue::obj([("project", JsonValue::str("openssl"))])),
        ("units", JsonValue::Array(units)),
    ]);
    fs::write(&inv_path, to_pretty_string(&inv_json)).unwrap();

    let shard3 = root.join("shard3.json");
    let rc = run_shard_cli(&sv(&[
        "shard",
        "--inventory",
        &inv_path.to_string_lossy(),
        "--shards",
        "8",
        "--shard-index",
        "3",
        "--out",
        &shard3.to_string_lossy(),
    ]))
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    let data = read_json(&shard3).unwrap();
    assert_eq!(data.get("shard").unwrap().get_usize("shard_index"), Some(3));
    assert_eq!(data.get("shard").unwrap().get_usize("shards"), Some(8));
    assert!(!data.get_array("units").unwrap().is_empty());

    let out_dir = root.join("all_shards");
    let rc = run_shard_cli(&sv(&[
        "shard",
        "--inventory",
        &inv_path.to_string_lossy(),
        "--shards",
        "8",
        "--out-dir",
        &out_dir.to_string_lossy(),
    ]))
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    let mut total = 0usize;
    for i in 0..8 {
        let f = read_json(&out_dir.join(format!("shard_{i:02}_of_08.json"))).unwrap();
        total += f.get_array("units").unwrap().len();
    }
    assert_eq!(total, 100);
}

#[test]
fn test_dsl_hash_deterministic() {
    let repo = detect_repo_root(None).unwrap();
    let h1 = compute_dsl_hash(&repo).unwrap();
    let h2 = compute_dsl_hash(&repo).unwrap();
    assert_eq!(h1.len(), 64);
    assert_eq!(h1, h2);
}

#[test]
fn test_preprocessed_cache_key_stability_and_invalidation() {
    let Some(cc) = find_cc() else {
        return;
    };
    let repo = detect_repo_root(None).unwrap();
    let td = TempDirGuard::new("pp-cache").unwrap();
    let root = td.path();
    let c1 = root.join("checkout_runner_A");
    let c2 = root.join("checkout_runner_B");
    for d in [&c1, &c2] {
        fs::create_dir_all(d).unwrap();
        fs::write(d.join("defs.h"), "#define FACTOR 7\n").unwrap();
        fs::write(
            d.join("foo.c"),
            "#include \"defs.h\"\nint f(int x) { return x * FACTOR; }\n",
        )
        .unwrap();
    }

    let make_row = |dir: &Path| {
        JsonValue::obj([
            ("canonical_key", JsonValue::str("build/libfoo.a::foo.o")),
            ("unit", JsonValue::str("foo.c")),
            (
                "file",
                JsonValue::str(dir.join("foo.c").to_string_lossy().into_owned()),
            ),
            ("cwd", JsonValue::str(dir.to_string_lossy().into_owned())),
            (
                "command",
                JsonValue::arr(
                    [cc.as_str(), "-c", "-I.", "-O2", "foo.c", "-o", "foo.o"]
                        .into_iter()
                        .map(JsonValue::str),
                ),
            ),
        ])
    };
    let row1 = make_row(&c1);
    let row2 = make_row(&c2);

    let pp1 = compute_preprocessed_sha256(&row1, "preprocess", None, 120).unwrap();
    let pp2 = compute_preprocessed_sha256(&row2, "preprocess", None, 120).unwrap();
    assert_eq!(pp1, pp2);

    let dsl_h = compute_dsl_hash(&repo).unwrap();
    let key1 = make_cache_key(&pp1, "rev_aaa", &dsl_h, "frontend", "");
    let key2 = make_cache_key(&pp2, "rev_aaa", &dsl_h, "frontend", "");
    assert_eq!(key1, key2);
    assert_ne!(key1, make_cache_key(&pp1, "rev_bbb", &dsl_h, "frontend", ""));
    assert_ne!(
        key1,
        make_cache_key(&pp1, "rev_aaa", &"0".repeat(64), "frontend", "")
    );

    let cache_dir = root.join("cache");
    let lean_artifact = root.join("foo.c.lean");
    fs::write(&lean_artifact, "-- cached lean TU\n").unwrap();
    let mut meta = BTreeMap::new();
    meta.insert("unit".into(), JsonValue::str("foo.c"));
    meta.insert("matched".into(), JsonValue::Bool(true));
    cache_store_unit(&cache_dir, &key1, &lean_artifact, meta, None).unwrap();

    let restored = root.join("restored/foo.c.lean");
    let hit = cache_restore_unit(&cache_dir, &key2, root, Path::new("restored/foo.c.lean"), false).unwrap();
    assert!(hit.is_some());
    assert_eq!(fs::read_to_string(&restored).unwrap(), "-- cached lean TU\n");

    fs::write(c2.join("defs.h"), "#define FACTOR 9\n").unwrap();
    let pp2_changed = compute_preprocessed_sha256(&row2, "preprocess", None, 120).unwrap();
    assert_ne!(pp1, pp2_changed);
    let key2_changed = make_cache_key(&pp2_changed, "rev_aaa", &dsl_h, "frontend", "");
    assert!(cache_lookup(&cache_dir, &key2_changed).is_none());
}

#[test]
fn test_dialect_extra_files_and_corruption_detection() {
    let td = TempDirGuard::new("dialect-cache").unwrap();
    let root = td.path();
    let cache_dir = root.join("cache");
    let k_a = make_cache_key(&"p".repeat(64), "rev1", &"d".repeat(64), "generate", "x86_64:gnu17");
    let k_b = make_cache_key(&"p".repeat(64), "rev1", &"d".repeat(64), "generate", "x86_64:c2y");
    assert_ne!(k_a, k_b);

    let lean_src = root.join("u.c.lean");
    fs::write(&lean_src, "-- lean\n").unwrap();
    let idx_src = root.join("index.json");
    fs::write(&idx_src, "[[\"u.c\", \"f\", 1, 1]]\n").unwrap();

    let mut meta = BTreeMap::new();
    meta.insert("unit".into(), JsonValue::str("u.c"));
    let mut extras = BTreeMap::new();
    extras.insert("index.json".into(), idx_src);
    cache_store_unit(&cache_dir, &k_a, &lean_src, meta, Some(&extras)).unwrap();

    let restore_dir = root.join("restore");
    let hit = cache_restore_unit(
        &cache_dir,
        &k_a,
        &restore_dir,
        Path::new("u.c.lean"),
        true,
    ).unwrap();
    assert!(hit.is_some());
    assert_eq!(
        fs::read_to_string(restore_dir.join("index.json")).unwrap(),
        "[[\"u.c\", \"f\", 1, 1]]\n"
    );

    let extra_cached = cache_dir.join(&k_a[..2]).join(format!("{k_a}.extra/index.json"));
    fs::write(&extra_cached, "CORRUPTED").unwrap();
    assert!(cache_lookup(&cache_dir, &k_a).is_none());
}

#[test]
fn cache_key_cli_confines_inventory_paths_and_reports_restore_errors() {
    let temp = TempDirGuard::new("cache-key-restore").unwrap();
    let root = temp.path();
    let source = root.join("sample.c");
    let inventory = root.join("inventory.json");
    let cache = root.join("cache");
    let restore = root.join("restore");
    let result = root.join("result.json");
    fs::write(&source, "int sample(void) { return 0; }").unwrap();
    let row = |key: &str| JsonValue::obj([
        ("key", JsonValue::str(key)), ("file", JsonValue::str(source.to_str().unwrap())),
    ]);
    let run = |key: &str| {
        let inv = JsonValue::obj([("units", JsonValue::Array(vec![row(key)]))]);
        fs::write(&inventory, to_pretty_string(&inv)).unwrap();
        run_shard_cli(&sv(&[
            "cache-key", "--inventory", inventory.to_str().unwrap(), "--hash-mode", "source",
            "--frontend-rev", "rev", "--dsl-hash", "dsl", "--cache-dir", cache.to_str().unwrap(),
            "--restore-dir", restore.to_str().unwrap(), "--out", result.to_str().unwrap(),
        ]))
    };
    let sha = compute_preprocessed_sha256(&row("ok"), "source", None, 1).unwrap();
    let digest = make_cache_key(&sha, "rev", "dsl", "frontend", "");
    let model = root.join("cached.lean");
    fs::write(&model, "-- cached").unwrap();
    cache_store_unit(&cache, &digest, &model, BTreeMap::new(), None).unwrap();

    let outside = root.join("outside");
    for bad in ["../outside", outside.to_str().unwrap(), ".", "", "a/../outside"] {
        assert!(run(bad).is_err(), "accepted key {bad:?}");
        assert!(!outside.exists());
    }
    fs::create_dir_all(&restore).unwrap();
    fs::write(restore.join("blocked"), "file").unwrap();
    assert!(run("blocked").is_err());
    #[cfg(unix)]
    {
        fs::create_dir(&outside).unwrap();
        std::os::unix::fs::symlink(&outside, restore.join("linked")).unwrap();
        assert!(run("linked").is_err());
        assert!(!outside.join("sample.c.lean").exists());
    }
    assert_eq!(run("00-00001").unwrap(), ExitCode::SUCCESS);
    assert_eq!(read_json(&result).unwrap().get_usize("hits"), Some(1));
    assert_eq!(fs::read(restore.join("00-00001/sample.c.lean")).unwrap(), b"-- cached");
}

#[test]
fn batch_rejects_inventory_paths_before_writing_stage_results() {
    let temp = TempDirGuard::new("batch-inventory-paths").unwrap();
    let root = temp.path();
    let out = root.join("batch");
    let frontend = make_fake_frontend(&root.join("tool"));
    let pipe = MockPipelineState::new(&[], &[], &[], false);
    let hooks = pipe.make_hooks("tree");
    let repo = detect_repo_root(None).unwrap();
    let victim = root.join("victim");
    fs::create_dir(&out).unwrap();
    fs::create_dir(&victim).unwrap();
    let result = victim.join("compare.json");
    fs::write(&result, "outside").unwrap();
    let run = |key: &str| {
        let row = JsonValue::obj([("key", JsonValue::str(key))]);
        let inv = JsonValue::obj([
            ("frontend_tree", JsonValue::str("tree")),
            ("units", JsonValue::Array(vec![row])),
        ]);
        fs::write(out.join("inventory.json"), to_pretty_string(&inv)).unwrap();
        run_batch_with_hooks(
            &sv(&["compare", "--out", out.to_str().unwrap(),
                "--frontend", frontend.to_str().unwrap()]), &repo, &hooks,
        )
    };
    for key in ["../../victim", victim.to_str().unwrap()] {
        assert!(run(key).is_err());
        assert_eq!(fs::read(&result).unwrap(), b"outside");
    }
    #[cfg(unix)]
    {
        fs::create_dir(out.join("frontend")).unwrap();
        std::os::unix::fs::symlink(&victim, out.join("frontend/unit")).unwrap();
        assert!(run("unit").is_err());
        assert_eq!(fs::read(&result).unwrap(), b"outside");
    }
}

#[test]
fn cache_manifest_confines_extra_files_before_copying() {
    let temp = TempDirGuard::new("cache-manifest").unwrap();
    let root = temp.path();
    let key = "a".repeat(64);
    let cache = root.join("cache");
    let restore = root.join("restore");
    let model = root.join("source.lean");
    let target = root.join("sentinel");
    fs::write(&model, "model").unwrap();
    fs::write(&target, "outside").unwrap();
    let mut files = BTreeMap::from([("headers/index.h".into(), model.clone())]);
    let meta_path = cache_store_unit(&cache, &key, &model, BTreeMap::new(), Some(&files)).unwrap();
    let base = read_json(&meta_path).unwrap();
    // Both the cache and the restore root have a reachable parent target.
    fs::write(cache.join("aa/sentinel"), "cached outside extra").unwrap();
    for bad in ["../sentinel", target.to_str().unwrap(), "headers/../../sentinel", "."] {
        let mut meta = base.clone();
        meta.as_object_mut().unwrap().insert("extra_files".into(), JsonValue::obj([(bad, JsonValue::str(""))]));
        fs::write(&meta_path, to_pretty_string(&meta)).unwrap();
        assert!(cache_restore_unit(&cache, &key, &restore, Path::new("u.lean"), true).unwrap().is_none());
        assert!(!restore.exists());
        assert_eq!(fs::read(&target).unwrap(), b"outside");
        files.insert(bad.into(), model.clone());
        assert!(cache_store_unit(&cache, &key, &model, BTreeMap::new(), Some(&files)).is_err());
        files.remove(bad);
    }
    fs::write(&meta_path, to_pretty_string(&base)).unwrap();
    assert!(cache_restore_unit(&cache, &key, &restore, Path::new("u.lean"), true).unwrap().is_some());
    assert_eq!(fs::read(restore.join("headers/index.h")).unwrap(), b"model");
}

#[cfg(unix)]
#[test]
fn cache_preserves_access_permissions_without_importing_special_bits() {
    let temp = TempDirGuard::new("cache-permissions").unwrap();
    let root = temp.path();
    let model = root.join("private.lean");
    let cache = root.join("cache");
    let restore = root.join("restore");
    let key = "a".repeat(64);
    fs::write(&model, "private model").unwrap();
    for (mode, expected) in [(0o600, 0o600), (0o7751, 0o751)] {
        let permissions = fs::Permissions::from_mode(mode);
        fs::set_permissions(&model, permissions.clone()).unwrap();
        let meta = cache_store_unit(&cache, &key, &model, BTreeMap::new(), None).unwrap();
        let cached = meta.with_extension("lean");
        assert_eq!(fs::metadata(&cached).unwrap().permissions().mode() & 0o7777, expected);
        fs::set_permissions(cached, permissions).unwrap();
        assert!(cache_restore_unit(&cache, &key, &restore, Path::new("u.lean"), false).unwrap().is_some());
        assert_eq!(
            fs::metadata(restore.join("u.lean")).unwrap().permissions().mode() & 0o7777, expected
        );
    }
}

#[cfg(unix)]
#[test]
fn cache_rejects_links_in_cache_and_restore_paths() {
    use std::os::unix::fs::symlink;
    let temp = TempDirGuard::new("cache-links").unwrap();
    let root = temp.path();
    let key = "a".repeat(64);
    let cache = root.join("cache");
    let restore = root.join("restore");
    let model = root.join("source.lean");
    fs::write(&model, "model").unwrap();
    let files = BTreeMap::from([("headers/index.h".into(), model.clone())]);
    cache_store_unit(&cache, &key, &model, BTreeMap::new(), Some(&files)).unwrap();
    let bucket = cache.join("aa");
    let extra = bucket.join(format!("{key}.extra"));
    for path in [extra.join("headers/index.h"), extra.join("headers"), extra,
                 bucket.join(format!("{key}.lean")), bucket.join(format!("{key}.json")), bucket] {
        let external = root.join("external");
        fs::rename(&path, &external).unwrap();
        symlink(&external, &path).unwrap();
        assert!(cache_lookup(&cache, &key).is_none(), "followed {}", path.display());
        assert!(cache_store_unit(&cache, &key, &model, BTreeMap::new(), Some(&files)).is_err());
        fs::remove_file(&path).unwrap();
        fs::rename(&external, &path).unwrap();
    }

    let outside = root.join("outside");
    fs::create_dir(&outside).unwrap();
    let marker = outside.join("index.h");
    fs::write(&marker, "outside").unwrap();
    fs::create_dir(&restore).unwrap();
    let check = || cache_restore_unit(&cache, &key, &restore, Path::new("u.lean"), true);
    symlink(&outside, restore.join("headers")).unwrap();
    assert!(check().is_err());
    assert!(!restore.join("u.lean").exists());
    fs::remove_file(restore.join("headers")).unwrap();
    fs::create_dir(restore.join("headers")).unwrap();
    let header = restore.join("headers/index.h");
    symlink(&marker, &header).unwrap();
    assert!(check().is_err());
    fs::remove_file(&header).unwrap();
    fs::hard_link(&marker, &header).unwrap();
    assert!(check().unwrap().is_some());
    assert_eq!(fs::read(&header).unwrap(), b"model");
    assert_eq!(fs::read(marker).unwrap(), b"outside");
}

#[test]
fn test_libtool_and_proximity_disambiguation() {
    let td = TempDirGuard::new("libtool-prox").unwrap();
    let root = td.path();
    let src = root.join("src");
    let lber_src = src.join("libraries/liblber");
    let ldap_src = src.join("libraries/libldap");
    fs::create_dir_all(lber_src.join(".libs")).unwrap();
    fs::create_dir_all(ldap_src.join(".libs")).unwrap();
    fs::write(lber_src.join("version.c"), "/* empty */\n").unwrap();
    fs::write(ldap_src.join("version.c"), "/* empty */\n").unwrap();

    let stub = b"IDENTICAL-EMPTY-STUB-OBJECT";
    fs::write(lber_src.join("version.o"), stub).unwrap();
    fs::write(lber_src.join(".libs/version.o"), stub).unwrap();
    fs::write(ldap_src.join("version.o"), stub).unwrap();

    let a_lber = lber_src.join(".libs/liblber.a");
    let a_ldap = ldap_src.join(".libs/libldap.a");
    fs::write(&a_lber, build_ar_bytes(&[("version.o", stub)], false, true)).unwrap();
    fs::write(&a_ldap, build_ar_bytes(&[("version.o", stub)], false, true)).unwrap();

    let db = root.join("build/compile_commands.json");
    fs::create_dir_all(db.parent().unwrap()).unwrap();
    let db_val = JsonValue::Array(vec![
        JsonValue::obj([
            ("directory", JsonValue::str(lber_src.to_string_lossy().into_owned())),
            ("file", JsonValue::str(lber_src.join("version.c").to_string_lossy().into_owned())),
            ("arguments", JsonValue::arr(["clang", "-c", "-O2", "version.c", "-o", "version.o"].into_iter().map(JsonValue::str))),
        ]),
        JsonValue::obj([
            ("directory", JsonValue::str(lber_src.to_string_lossy().into_owned())),
            ("file", JsonValue::str(lber_src.join("version.c").to_string_lossy().into_owned())),
            ("arguments", JsonValue::arr(["clang", "-c", "-O2", "version.c", "-o", ".libs/version.o"].into_iter().map(JsonValue::str))),
        ]),
        JsonValue::obj([
            ("directory", JsonValue::str(ldap_src.to_string_lossy().into_owned())),
            ("file", JsonValue::str(ldap_src.join("version.c").to_string_lossy().into_owned())),
            ("arguments", JsonValue::arr(["clang", "-c", "-O2", "version.c", "-o", "version.o"].into_iter().map(JsonValue::str))),
        ]),
    ]);
    fs::write(&db, to_pretty_string(&db_val)).unwrap();

    let inv = build_disambiguated_inventory(&[a_lber, a_ldap], &db, &src, None, Some("openldap"))
        .unwrap();
    let units = inv.get_array("units").unwrap();
    assert_eq!(units.len(), 2);
    for u in units {
        assert!(u.get("issue").is_none());
    }
    let names: Vec<&str> = units.iter().map(|u| u.get_str("unit").unwrap()).collect();
    assert_eq!(
        names,
        vec!["libraries/liblber/version.c", "libraries/libldap/version.c"]
    );
}

#[test]
fn test_workflow_matrix_cli() {
    let repo = detect_repo_root(None).unwrap();
    let td = TempDirGuard::new("wf-matrix").unwrap();
    let out = td.path().join("gh_output.txt");
    let rc = run_shard_cli(&sv(&[
        "workflow-matrix",
        "--root",
        &repo.to_string_lossy(),
        "--github-output",
        &out.to_string_lossy(),
    ]))
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);

    let text = fs::read_to_string(&out).unwrap();
    let mut kv: BTreeMap<String, String> = BTreeMap::new();
    for line in text.lines() {
        if let Some((k, v)) = line.split_once('=') {
            kv.insert(k.to_string(), v.to_string());
        }
    }
    let projects = json::parse(&kv["projects"]).unwrap();
    let sharded = json::parse(&kv["sharded_projects"]).unwrap();
    let entries = projects.as_array().unwrap();
    let sharded_arr = sharded.as_array().unwrap();
    let unique_projs: BTreeSet<&str> = entries
        .iter()
        .map(|p| p.get_str("project").unwrap())
        .collect();
    assert_eq!(unique_projs.len(), 15);
    assert_eq!(
        entries
            .iter()
            .filter(|p| p.get_str("project") == Some("openssl"))
            .count(),
        8
    );
    assert!(sharded_arr
        .iter()
        .any(|s| s.get_str("project") == Some("openssl") && s.get_usize("shards") == Some(8)));
    assert_eq!(kv["c2lean_pin"].len(), 16);
    assert_eq!(kv["dsl_hash"].len(), 64);

    // Also verify matrix invariants from TestTranslationWorkflowYAML
    let matrix = build_workflow_matrix(&repo).unwrap();
    let m_entries = matrix.get_array("projects").unwrap();
    let mut counts: Vec<usize> = m_entries
        .iter()
        .map(|e| e.get_usize("shard_count").unwrap())
        .collect();
    let mut sorted_desc = counts.clone();
    sorted_desc.sort_by(|a, b| b.cmp(a));
    assert_eq!(counts, sorted_desc);
    counts.clear();
    let sharded_names: Vec<&str> = matrix
        .get_array("sharded_projects")
        .unwrap()
        .iter()
        .map(|s| s.get_str("project").unwrap())
        .collect();
    assert_eq!(
        sharded_names,
        vec!["openssl", "krb5", "libunistring", "curl", "openldap"]
    );
}

// ===========================================================================
// Tests 11-16: Ported from scripts/test_translation_batch.py
// ===========================================================================

fn build_synthetic_project(root: &Path, cc: &str, unit_count: usize, real_ar: bool) -> PathBuf {
    let src = root.join("src");
    let bld = root.join("build");
    fs::create_dir_all(&bld).unwrap();
    let dirs = ["crypto/aes", "crypto/sha", "crypto/bn", "ssl/record"];
    let mut db_entries = Vec::new();
    let mut arch1_objs: Vec<(String, PathBuf)> = Vec::new();
    let mut arch2_objs: Vec<(String, PathBuf)> = Vec::new();

    for i in 0..unit_count {
        let sub = dirs[i % dirs.len()];
        fs::create_dir_all(src.join(sub)).unwrap();
        let obj_dir = bld.join(format!("obj_{i:02}"));
        fs::create_dir_all(&obj_dir).unwrap();
        let (c_path, o_name) = if (i == 0 || i == 1) && unit_count >= 4 && !real_ar {
            (src.join(sub).join(format!("cmac_{i}.c")), "cmac.o".to_string())
        } else {
            let stem = format!("unit_{i:02}");
            (src.join(sub).join(format!("{stem}.c")), format!("{stem}.o"))
        };
        let mut body = format!("int fn_{i}(int x) {{ return x + {}; }}\n", i * 17 + 3);
        for _ in 0..(i * 5) {
            body.push_str("/* pad */\n");
        }
        fs::write(&c_path, body).unwrap();
        let o_path = obj_dir.join(&o_name);
        let argv = compile_c(cc, &c_path, &o_path, &obj_dir, None);
        db_entries.push(JsonValue::obj([
            ("directory", JsonValue::str(obj_dir.to_string_lossy().into_owned())),
            ("file", JsonValue::str(c_path.to_string_lossy().into_owned())),
            ("arguments", JsonValue::arr(argv.into_iter().map(JsonValue::str))),
        ]));
        if sub.starts_with("ssl") {
            arch2_objs.push((o_name, o_path));
        } else {
            arch1_objs.push((o_name, o_path));
        }
    }

    let mut archives = Vec::new();
    for (aname, items) in [("libcrypto.a", arch1_objs), ("libssl.a", arch2_objs)] {
        if items.is_empty() {
            continue;
        }
        let apath = bld.join(aname);
        if real_ar {
            let mut ar_cmd = Command::new("ar");
            ar_cmd.arg("qc").arg(&apath);
            for (_, p) in &items {
                ar_cmd.arg(p);
            }
            assert!(ar_cmd.status().unwrap().success());
            assert!(Command::new("ranlib").arg(&apath).status().unwrap().success());
        } else {
            let loaded: Vec<(String, Vec<u8>)> = items
                .iter()
                .map(|(n, p)| (n.clone(), fs::read(p).unwrap()))
                .collect();
            let refs: Vec<(&str, &[u8])> = loaded
                .iter()
                .map(|(n, b)| (n.as_str(), b.as_slice()))
                .collect();
            fs::write(&apath, build_ar_bytes(&refs, false, true)).unwrap();
        }
        archives.push(apath);
    }

    let db = bld.join("compile_commands.json");
    fs::write(&db, to_pretty_string(&JsonValue::Array(db_entries))).unwrap();
    let build_json = bld.join("build.json");
    let manifest = JsonValue::obj([
        ("project", JsonValue::str("synthetic_openssl")),
        ("source", JsonValue::str(src.to_string_lossy().into_owned())),
        ("database", JsonValue::str(db.to_string_lossy().into_owned())),
        (
            "archives",
            JsonValue::arr(
                archives
                    .iter()
                    .map(|a| JsonValue::str(a.to_string_lossy().into_owned())),
            ),
        ),
    ]);
    fs::write(&build_json, to_pretty_string(&manifest)).unwrap();
    build_json
}

#[test]
fn test_krb5_cmac_and_openldap_version_duplicates_end_to_end() {
    let Some(cc) = find_cc() else { return };
    let repo = detect_repo_root(None).unwrap();
    let td = TempDirGuard::new("dup-e2e").unwrap();
    let root = td.path();
    let src = root.join("src");
    let bld = root.join("build");
    for d in ["builtin", "openssl", "liblber", "libldap"] {
        fs::create_dir_all(src.join(d)).unwrap();
    }
    fs::create_dir_all(&bld).unwrap();

    let files = [
        (src.join("builtin/cmac.c"), bld.join("builtin_dir"), "cmac.o", "int krb5_cmac_builtin(int x) { return x + 1; }\n"),
        (src.join("openssl/cmac.c"), bld.join("openssl_dir"), "cmac.o", "int krb5_cmac_openssl(int x) { return x * 3 + 7; }\n"),
        (src.join("liblber/version.c"), bld.join("liblber_dir"), "version.o", "int lber_ver(void) { return 101; }\n"),
        (src.join("libldap/version.c"), bld.join("libldap_dir"), "version.o", "int ldap_ver(void) { return 202; }\n"),
    ];
    let mut db_entries = Vec::new();
    let mut objs = Vec::new();
    for (c_path, obj_dir, obj_name, code) in &files {
        fs::write(c_path, code).unwrap();
        fs::create_dir_all(obj_dir).unwrap();
        let o_path = obj_dir.join(obj_name);
        let argv = compile_c(&cc, c_path, &o_path, obj_dir, None);
        db_entries.push(JsonValue::obj([
            ("directory", JsonValue::str(obj_dir.to_string_lossy().into_owned())),
            ("file", JsonValue::str(c_path.to_string_lossy().into_owned())),
            ("arguments", JsonValue::arr(argv.into_iter().map(JsonValue::str))),
        ]));
        objs.push(fs::read(&o_path).unwrap());
    }

    let a1 = bld.join("libk5crypto.a");
    let a2 = bld.join("libldap.a");
    fs::write(
        &a1,
        build_ar_bytes(&[("cmac.o", &objs[0]), ("cmac.o", &objs[1])], false, true),
    )
    .unwrap();
    fs::write(
        &a2,
        build_ar_bytes(
            &[("version.o", &objs[2]), ("version.o", &objs[3]), ("cmac.o", &objs[1])],
            false,
            true,
        ),
    )
    .unwrap();

    let db = bld.join("compile_commands.json");
    fs::write(&db, to_pretty_string(&JsonValue::Array(db_entries))).unwrap();
    let build_json = bld.join("build.json");
    fs::write(
        &build_json,
        to_pretty_string(&JsonValue::obj([
            ("project", JsonValue::str("dup_test")),
            ("source", JsonValue::str(src.to_string_lossy().into_owned())),
            ("database", JsonValue::str(db.to_string_lossy().into_owned())),
            (
                "archives",
                JsonValue::arr([&a1, &a2].into_iter().map(|p| JsonValue::str(p.to_string_lossy().into_owned()))),
            ),
        ])),
    )
    .unwrap();

    let frontend = make_fake_frontend(&root.join("frontend"));
    let out = root.join("results");
    let pipe = MockPipelineState::new(&[], &[], &[], false);
    let hooks = pipe.make_hooks("tree_dup_test");

    let rc = run_batch_with_hooks(
        &sv(&[
            "run",
            "--build",
            &build_json.to_string_lossy(),
            "--frontend",
            &frontend.to_string_lossy(),
            "--out",
            &out.to_string_lossy(),
            "--jobs",
            "2",
        ]),
        &repo,
        &hooks,
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);

    let inv = read_json(&out.join("inventory.json")).unwrap();
    let units = inv.get_array("units").unwrap();
    assert_eq!(units.len(), 5);
    for u in units {
        assert!(u.get("issue").is_none());
    }
    let ckeys: Vec<&str> = units.iter().map(|u| u.get_str("canonical_key").unwrap()).collect();
    assert_eq!(
        ckeys,
        vec![
            "build/libk5crypto.a::cmac.o#0",
            "build/libk5crypto.a::cmac.o#1",
            "build/libldap.a::version.o#0",
            "build/libldap.a::version.o#1",
            "build/libldap.a::cmac.o",
        ]
    );
    let ns_set: BTreeSet<String> = units.iter().map(|u| namespace(&inv, u)).collect();
    assert_eq!(ns_set.len(), 5);

    let summary = read_json(&out.join("frontend/summary.json")).unwrap();
    assert_eq!(summary.get_usize("total"), Some(5));
    assert_eq!(summary.get_usize("generated"), Some(5));
    assert_eq!(summary.get_usize("elaborated"), Some(5));
    assert_eq!(summary.get_usize("matched"), Some(5));

    let rows = read_tsv_dicts(&out.join("frontend/coverage.tsv")).unwrap();
    let (members, err) = stable_members(&rows, None);
    assert!(err.is_none());
    assert_eq!(members.unwrap().len(), 5);

    let metrics_cur = root.join("metrics_cur/translation-metrics-dup_test/frontend");
    let metrics_prev = root.join("metrics_prev/translation-metrics-dup_test/frontend");
    fs::create_dir_all(&metrics_cur).unwrap();
    fs::create_dir_all(&metrics_prev).unwrap();
    for name in ["coverage.tsv", "summary.json"] {
        fs::copy(out.join("frontend").join(name), metrics_cur.join(name)).unwrap();
        fs::copy(out.join("frontend").join(name), metrics_prev.join(name)).unwrap();
    }
    let cov_out = root.join("coverage_report");
    summarize(
        &root.join("metrics_cur"),
        &cov_out,
        &["dup_test".to_string()],
        Some(&root.join("metrics_prev")),
    )
    .unwrap();
    let cov_json = read_json(&cov_out.join("coverage.json")).unwrap();
    let cmp_proj = cov_json
        .get("comparison")
        .unwrap()
        .get("frontend")
        .unwrap()
        .get("dup_test")
        .unwrap();
    assert_eq!(cmp_proj.get_str("status"), Some("compared"));
    assert_eq!(cmp_proj.get_usize("shared_members"), Some(5));
}

#[test]
fn test_8_way_sharding_and_merge_equals_unsharded_identically() {
    let Some(cc) = find_cc() else { return };
    let repo = detect_repo_root(None).unwrap();
    let td = TempDirGuard::new("shard-8way").unwrap();
    let root = td.path();
    let build_json = build_synthetic_project(root, &cc, 20, false);
    let frontend = make_fake_frontend(&root.join("frontend"));

    let pipe = MockPipelineState::new(
        &["crypto/bn/unit_02.c"],
        &["ssl/record/unit_03.c", "crypto/bn/unit_06.c"],
        &["crypto/aes/unit_04.c"],
        false,
    );
    let hooks = pipe.make_hooks("tree_shard_rt");

    let unsharded_out = root.join("unsharded");
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_json.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &unsharded_out.to_string_lossy(), "--jobs", "2",
        ]),
        &repo,
        &hooks,
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    let rc = run_batch_with_hooks(
        &sv(&[
            "emit", "--engine", "proof",
            "--frontend", &frontend.to_string_lossy(),
            "--out", &unsharded_out.to_string_lossy(), "--jobs", "2",
        ]),
        &repo,
        &hooks,
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    let rc = run_batch_with_hooks(
        &sv(&[
            "compare", "--engine", "proof",
            "--frontend", &frontend.to_string_lossy(),
            "--out", &unsharded_out.to_string_lossy(), "--jobs", "2",
        ]),
        &repo,
        &hooks,
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);

    let shards_root = root.join("shards");
    for k in 0..8 {
        let s_out = shards_root.join(format!("shard-{k}"));
        let ks = k.to_string();
        let rc = run_batch_with_hooks(
            &sv(&[
                "run", "--build", &build_json.to_string_lossy(),
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(), "--jobs", "2",
                "--shard-index", &ks, "--shard-count", "8",
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
        let rc = run_batch_with_hooks(
            &sv(&[
                "emit", "--engine", "proof",
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(), "--jobs", "2",
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
        let rc = run_batch_with_hooks(
            &sv(&[
                "compare", "--engine", "proof",
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(), "--jobs", "2",
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
    }

    let merged_out = root.join("merged");
    let glob_pat = format!("{}/shard-*", shards_root.display());
    let rc = run_batch_with_hooks(
        &sv(&[
            "merge-shards",
            "--shards-glob", &glob_pat,
            "--all-engines",
            "--expected-shards", "8",
            "--out", &merged_out.to_string_lossy(),
        ]),
        &repo,
        &hooks,
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);

    for eng in ["frontend", "proof"] {
        let u_sum = read_json(&unsharded_out.join(eng).join("summary.json")).unwrap();
        let m_sum = read_json(&merged_out.join(eng).join("summary.json")).unwrap();
        assert_eq!(m_sum, u_sum);
        assert_eq!(
            fs::read_to_string(merged_out.join(eng).join("coverage.tsv")).unwrap(),
            fs::read_to_string(unsharded_out.join(eng).join("coverage.tsv")).unwrap(),
        );
        assert_eq!(
            fs::read_to_string(merged_out.join(eng).join("summary.md")).unwrap(),
            fs::read_to_string(unsharded_out.join(eng).join("summary.md")).unwrap(),
        );
    }

    // Compact `--merge-metrics <glob> --out <json>` shorthand
    let compact_root = root.join("compact_ci");
    for k in 0..8 {
        let dst = compact_root
            .join(format!("translation-shard-metrics-synthetic_openssl-shard-{k}"))
            .join("frontend");
        fs::create_dir_all(&dst).unwrap();
        for fn_name in ["coverage.tsv", "summary.json"] {
            fs::copy(
                shards_root.join(format!("shard-{k}/frontend")).join(fn_name),
                dst.join(fn_name),
            )
            .unwrap();
        }
    }
    let json_out = root.join("merged_json/metrics.json");
    let compact_glob = format!(
        "{}/translation-shard-metrics-synthetic_openssl-shard-*/frontend/summary.json",
        compact_root.display()
    );
    let rc = run_batch_with_hooks(
        &sv(&[
            "--merge-metrics", &compact_glob,
            "--out", &json_out.to_string_lossy(),
        ]),
        &repo,
        &hooks,
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    let u_fe = read_json(&unsharded_out.join("frontend/summary.json")).unwrap();
    assert_eq!(read_json(&json_out).unwrap(), u_fe);

    // Error checks: missing shard, duplicate shard, wrong expected-shards
    let s0_6: Vec<PathBuf> = (0..7).map(|k| shards_root.join(format!("shard-{k}"))).collect();
    assert!(merge_shards(&repo, &s0_6, "frontend", &root.join("bad_missing"), None, None, false, "ar", "ranlib").is_err());
    let dup = vec![shards_root.join("shard-0"), shards_root.join("shard-0")];
    assert!(merge_shards(&repo, &dup, "frontend", &root.join("bad_dup"), None, None, false, "ar", "ranlib").is_err());
    let s0_7: Vec<PathBuf> = (0..8).map(|k| shards_root.join(format!("shard-{k}"))).collect();
    assert!(merge_shards(&repo, &s0_7, "frontend", &root.join("bad_expected"), None, Some(4), false, "ar", "ranlib").is_err());
}

#[test]
fn test_all_passing_real_ar_archive_rebuild_and_empty_shards() {
    let Some(cc) = find_cc() else { return };
    if which("ar").is_none() || which("ranlib").is_none() {
        return;
    }
    let repo = detect_repo_root(None).unwrap();
    let td = TempDirGuard::new("real-ar").unwrap();
    let root = td.path();
    let build_json = build_synthetic_project(root, &cc, 3, true);
    let frontend = make_fake_frontend(&root.join("frontend"));
    let pipe = MockPipelineState::new(&[], &[], &[], false);
    let hooks = pipe.make_hooks("tree_empty_shards");

    let unsharded = root.join("unsharded");
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_json.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &unsharded.to_string_lossy(), "--jobs", "2",
        ]),
        &repo,
        &hooks,
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);

    let shards_dir = root.join("shards");
    let mut empty_count = 0usize;
    for k in 0..8 {
        let s_out = shards_dir.join(format!("s-{k}"));
        let ks = k.to_string();
        let rc = run_batch_with_hooks(
            &sv(&[
                "run", "--build", &build_json.to_string_lossy(),
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(), "--jobs", "2",
                "--shard-index", &ks, "--shard-count", "8",
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
        let s_sum = read_json(&s_out.join("frontend/summary.json")).unwrap();
        if s_sum.get_usize("total") == Some(0) {
            empty_count += 1;
        }
    }
    assert_eq!(empty_count, 5);

    let merged = root.join("merged");
    let glob_pat = format!("{}/s-*", shards_dir.display());
    let rc = run_batch_with_hooks(
        &sv(&[
            "merge-shards",
            "--shards-glob", &glob_pat,
            "--engine", "frontend",
            "--expected-shards", "8",
            "--out", &merged.to_string_lossy(),
        ]),
        &repo,
        &hooks,
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);

    let u_sum = read_json(&unsharded.join("frontend/summary.json")).unwrap();
    let m_sum = read_json(&merged.join("frontend/summary.json")).unwrap();
    assert_eq!(m_sum, u_sum);
    for a_info in m_sum.get_object("archives").unwrap().values() {
        assert_eq!(a_info.get_bool("matched"), Some(true));
        assert!(a_info.get_str("emitted_sha256").is_some());
    }
}

#[test]
fn test_sharded_expected_members_and_minimum_percent_thresholds() {
    let Some(cc) = find_cc() else { return };
    let repo = detect_repo_root(None).unwrap();
    let td = TempDirGuard::new("thresholds").unwrap();
    let root = td.path();
    let src = root.join("src");
    let bld = root.join("build");
    fs::create_dir_all(&src).unwrap();
    fs::create_dir_all(&bld).unwrap();

    let expected_names = ["auth_none", "auth_gss", "pmap_prot2", "svc_raw"];
    let mut db_entries = Vec::new();
    let mut member_bufs: Vec<(String, Vec<u8>)> = Vec::new();
    for (idx, stem) in expected_names.iter().enumerate() {
        let c_path = src.join(format!("{stem}.c"));
        fs::write(&c_path, format!("int {stem}_fn(int x) {{ return x + {}; }}\n", idx + 1)).unwrap();
        let o_path = bld.join(format!("{stem}.o"));
        let argv = compile_c(&cc, &c_path, &o_path, &bld, None);
        db_entries.push(JsonValue::obj([
            ("directory", JsonValue::str(bld.to_string_lossy().into_owned())),
            ("file", JsonValue::str(c_path.to_string_lossy().into_owned())),
            ("arguments", JsonValue::arr(argv.into_iter().map(JsonValue::str))),
        ]));
        member_bufs.push((format!("{stem}.o"), fs::read(&o_path).unwrap()));
    }
    let arch = bld.join("libgssrpc.a");
    let m_refs: Vec<(&str, &[u8])> = member_bufs.iter().map(|(n, b)| (n.as_str(), b.as_slice())).collect();
    fs::write(&arch, build_ar_bytes(&m_refs, false, true)).unwrap();
    let db = bld.join("compile_commands.json");
    fs::write(&db, to_pretty_string(&JsonValue::Array(db_entries))).unwrap();
    let build_json = bld.join("build.json");
    fs::write(
        &build_json,
        to_pretty_string(&JsonValue::obj([
            ("project", JsonValue::str("krb5")),
            ("source", JsonValue::str(src.to_string_lossy().into_owned())),
            ("database", JsonValue::str(db.to_string_lossy().into_owned())),
            ("archives", JsonValue::arr([JsonValue::str(arch.to_string_lossy().into_owned())])),
        ])),
    )
    .unwrap();
    let frontend = make_fake_frontend(&root.join("frontend"));

    // Passing case across 4 shards
    let pass_pipe = MockPipelineState::new(&[], &[], &[], false);
    let pass_hooks = pass_pipe.make_hooks("tree_thresh");
    let pass_shards = root.join("pass_shards");
    for k in 0..4 {
        let ks = k.to_string();
        let rc = run_batch_with_hooks(
            &sv(&[
                "run", "--build", &build_json.to_string_lossy(),
                "--frontend", &frontend.to_string_lossy(),
                "--out", &pass_shards.join(format!("s{k}")).to_string_lossy(),
                "--jobs", "1", "--shard-index", &ks, "--shard-count", "4",
            ]),
            &repo,
            &pass_hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
    }
    let ps_vec: Vec<PathBuf> = (0..4).map(|k| pass_shards.join(format!("s{k}"))).collect();
    let (summary, _) = merge_shards(
        &repo, &ps_vec, "frontend", &root.join("merged_pass"),
        None, Some(4), false, "ar", "ranlib",
    )
    .unwrap();
    assert_eq!(summary.get_array("missing_expected").unwrap().len(), 0);
    assert_eq!(summary.get_usize("matched"), Some(4));

    // Failing case: 1 expected member fails -> caught on merge!
    let fail_pipe = MockPipelineState::new(&[], &[], &["svc_raw.c"], false);
    let fail_hooks = fail_pipe.make_hooks("tree_thresh");
    let fail_shards = root.join("fail_shards");
    for k in 0..4 {
        let ks = k.to_string();
        let rc = run_batch_with_hooks(
            &sv(&[
                "run", "--build", &build_json.to_string_lossy(),
                "--frontend", &frontend.to_string_lossy(),
                "--out", &fail_shards.join(format!("s{k}")).to_string_lossy(),
                "--jobs", "1", "--shard-index", &ks, "--shard-count", "4",
            ]),
            &repo,
            &fail_hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
    }
    let fs_vec: Vec<PathBuf> = (0..4).map(|k| fail_shards.join(format!("s{k}"))).collect();
    let err = merge_shards(
        &repo, &fs_vec, "frontend", &root.join("merged_fail"),
        None, Some(4), false, "ar", "ranlib",
    )
    .unwrap_err();
    assert!(err.contains("libgssrpc.a/svc_raw.o"), "unexpected err: {err}");

    // minimum-object-percent = 90 (ngtcp2) deferred on partial shards, enforced on merge
    let src2 = root.join("src_ngtcp2");
    let bld2 = root.join("bld_ngtcp2");
    fs::create_dir_all(&src2).unwrap();
    fs::create_dir_all(&bld2).unwrap();
    let mut db2 = Vec::new();
    let mut m2: Vec<(String, Vec<u8>)> = Vec::new();
    for idx in 0..10 {
        let cp = src2.join(format!("u{idx}.c"));
        fs::write(&cp, format!("int ngtcp2_u{idx}(int x) {{ return x + {}; }}\n", idx + 5)).unwrap();
        let op = bld2.join(format!("u{idx}.o"));
        let argv = compile_c(&cc, &cp, &op, &bld2, None);
        db2.push(JsonValue::obj([
            ("directory", JsonValue::str(bld2.to_string_lossy().into_owned())),
            ("file", JsonValue::str(cp.to_string_lossy().into_owned())),
            ("arguments", JsonValue::arr(argv.into_iter().map(JsonValue::str))),
        ]));
        m2.push((format!("u{idx}.o"), fs::read(&op).unwrap()));
    }
    let a_ngtcp2 = bld2.join("libngtcp2.a");
    let m2_refs: Vec<(&str, &[u8])> = m2.iter().map(|(n, b)| (n.as_str(), b.as_slice())).collect();
    fs::write(&a_ngtcp2, build_ar_bytes(&m2_refs, false, true)).unwrap();
    let db2_path = bld2.join("compile_commands.json");
    fs::write(&db2_path, to_pretty_string(&JsonValue::Array(db2))).unwrap();
    let bj2 = bld2.join("build.json");
    fs::write(
        &bj2,
        to_pretty_string(&JsonValue::obj([
            ("project", JsonValue::str("ngtcp2")),
            ("source", JsonValue::str(src2.to_string_lossy().into_owned())),
            ("database", JsonValue::str(db2_path.to_string_lossy().into_owned())),
            ("archives", JsonValue::arr([JsonValue::str(a_ngtcp2.to_string_lossy().into_owned())])),
        ])),
    )
    .unwrap();

    // 9/10 = 90% passes on merge even if one shard is 4/5 = 80%
    let pipe90 = MockPipelineState::new(&[], &[], &["u0.c"], false);
    let hooks90 = pipe90.make_hooks("tree_ngtcp2");
    let sh90 = root.join("ngtcp2_90");
    for k in 0..2 {
        let ks = k.to_string();
        let rc = run_batch_with_hooks(
            &sv(&[
                "run", "--build", &bj2.to_string_lossy(),
                "--frontend", &frontend.to_string_lossy(),
                "--out", &sh90.join(format!("s{k}")).to_string_lossy(),
                "--jobs", "1", "--shard-index", &ks, "--shard-count", "2",
            ]),
            &repo,
            &hooks90,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
    }
    let (sum90, _) = merge_shards(
        &repo,
        &[sh90.join("s0"), sh90.join("s1")],
        "frontend",
        &root.join("ngtcp2_90_merged"),
        None,
        Some(2),
        false,
        "ar",
        "ranlib",
    )
    .unwrap();
    assert_eq!(sum90.get_usize("matched"), Some(9));
    assert_eq!(sum90.get_usize("total"), Some(10));
    assert_eq!(sum90.get_usize("minimum_object_percent"), Some(90));

    // 8/10 = 80% < 90% fails on merge!
    let pipe80 = MockPipelineState::new(&[], &[], &["u0.c", "u1.c"], false);
    let hooks80 = pipe80.make_hooks("tree_ngtcp2");
    let sh80 = root.join("ngtcp2_80");
    for k in 0..2 {
        let ks = k.to_string();
        let rc = run_batch_with_hooks(
            &sv(&[
                "run", "--build", &bj2.to_string_lossy(),
                "--frontend", &frontend.to_string_lossy(),
                "--out", &sh80.join(format!("s{k}")).to_string_lossy(),
                "--jobs", "1", "--shard-index", &ks, "--shard-count", "2",
            ]),
            &repo,
            &hooks80,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
    }
    let err2 = merge_shards(
        &repo,
        &[sh80.join("s0"), sh80.join("s1")],
        "frontend",
        &root.join("ngtcp2_80_merged"),
        None,
        Some(2),
        false,
        "ar",
        "ranlib",
    )
    .unwrap_err();
    assert!(err2.contains("below 90%"), "unexpected err: {err2}");
}

#[test]
fn test_ci_separate_phase_cli_sequence_and_registered_compat() {
    let Some(cc) = find_cc() else { return };
    let repo = detect_repo_root(None).unwrap();
    let td = TempDirGuard::new("ci-seq").unwrap();
    let root = td.path();
    let build_json = build_synthetic_project(root, &cc, 6, false);
    let frontend = make_fake_frontend(&root.join("frontend"));
    let cache_dir = root.join("cache");
    let dsl_h = compute_dsl_hash(&repo).unwrap();

    // `translate registered` direct `build_inventory` compatibility (unsharded default)
    let reg_tmp = root.join("reg_tmp");
    fs::create_dir_all(&reg_tmp).unwrap();
    let reg_inv = build_inventory(&BatchArgs {
        build: Some(build_json.clone()),
        out: reg_tmp,
        ..BatchArgs::default()
    })
    .unwrap();
    assert_eq!(reg_inv.get_array("units").unwrap().len(), 6);
    assert!(reg_inv.get("shard").is_none());

    let pipe = MockPipelineState::new(&[], &[], &[], false);
    let hooks = pipe.make_hooks("tree_ci_seq");
    let shards_dir = root.join("ci_shards");
    for k in 0..2 {
        let s_out = shards_dir.join(format!("shard-{k}"));
        let ks = k.to_string();
        let bad_ks = (1 - k).to_string();

        let rc = run_batch_with_hooks(
            &sv(&[
                "inventory",
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(),
                "--build", &build_json.to_string_lossy(),
                "--shard-index", &ks, "--shard-count", "2",
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);

        // Conflicting shard-index on an already-sharded inventory must fail cleanly
        assert!(run_batch_with_hooks(
            &sv(&[
                "generate",
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(),
                "--shard-index", &bad_ks, "--shard-count", "2",
            ]),
            &repo,
            &hooks,
        )
        .is_err());

        let rc = run_batch_with_hooks(
            &sv(&[
                "generate",
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(), "--jobs", "2",
                "--cache-dir", &cache_dir.to_string_lossy(), "--dsl-hash", &dsl_h,
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);

        // Flags BEFORE and AFTER phase
        let rc = run_batch_with_hooks(
            &sv(&[
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(), "--jobs", "2",
                "emit", "--engine", "frontend",
                "--cache-dir", &cache_dir.to_string_lossy(), "--dsl-hash", &dsl_h,
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
        let rc = run_batch_with_hooks(
            &sv(&[
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(), "--jobs", "2",
                "compare", "--engine", "frontend",
                "--export", &s_out.join("frontend/matched").to_string_lossy(),
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
        let rc = run_batch_with_hooks(
            &sv(&[
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(), "--jobs", "2",
                "emit", "--engine", "proof",
                "--cache-dir", &cache_dir.to_string_lossy(), "--dsl-hash", &dsl_h,
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
        let rc = run_batch_with_hooks(
            &sv(&[
                "--frontend", &frontend.to_string_lossy(),
                "--out", &s_out.to_string_lossy(), "--jobs", "2",
                "compare", "--engine", "proof",
                "--export", &s_out.join("proof/matched").to_string_lossy(),
            ]),
            &repo,
            &hooks,
        )
        .unwrap();
        assert_eq!(rc, ExitCode::SUCCESS);
    }

    let metrics_root = root.join("metrics");
    let merged_proj = metrics_root.join("translation-metrics-synthetic_openssl");
    let glob_pat = format!("{}/shard-*", shards_dir.display());
    let rc = run_batch_with_hooks(
        &sv(&[
            "merge-shards",
            "--shards-glob", &glob_pat,
            "--all-engines", "--expected-shards", "2",
            "--out", &merged_proj.to_string_lossy(),
        ]),
        &repo,
        &hooks,
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);

    let cov_out = root.join("roadmap");
    summarize(&metrics_root, &cov_out, &["synthetic_openssl".to_string()], None).unwrap();
    let cov_json = read_json(&cov_out.join("coverage.json")).unwrap();
    let fe_p = cov_json.get("frontend").unwrap().get("projects").unwrap().get("synthetic_openssl").unwrap();
    let pr_p = cov_json.get("proof").unwrap().get("projects").unwrap().get("synthetic_openssl").unwrap();
    assert_eq!(fe_p.get_usize("matched"), Some(6));
    assert_eq!(pr_p.get_usize("matched"), Some(6));
    assert_eq!(fe_p.get("member_identity_error"), Some(&JsonValue::Null));
}

fn make_cache_checkout(base: &Path, cc: &str, header_val: i32) -> PathBuf {
    let src = base.join("src");
    let bld = base.join("build");
    fs::create_dir_all(&src).unwrap();
    fs::create_dir_all(&bld).unwrap();
    fs::write(src.join("shared.h"), format!("#define SHARED_VAL {header_val}\n")).unwrap();
    fs::write(src.join("other.h"), "#define OTHER_VAL 11\n").unwrap();

    let units_code = [
        ("a.c", "#include \"shared.h\"\nint fn_a(int x) { return x + SHARED_VAL; }\n"),
        ("b.c", "#include \"other.h\"\nint fn_b(int x) { return x + OTHER_VAL; }\n"),
        ("c.c", "#include \"other.h\"\nint fn_c(int x) { return x * OTHER_VAL; }\n"),
    ];
    let inc_flag = format!("-I{}", src.display());
    let cflags = ["-O2", "-Werror", "-ffunction-sections", inc_flag.as_str()];
    let mut db_entries = Vec::new();
    let mut members: Vec<(String, Vec<u8>)> = Vec::new();

    for (name, code) in units_code {
        let c_path = src.join(name);
        fs::write(&c_path, code).unwrap();
        let o_name = format!("{}.o", &name[..name.len() - 2]);
        let o_path = bld.join(&o_name);
        let argv = compile_c(cc, &c_path, &o_path, &bld, Some(&cflags));
        db_entries.push(JsonValue::obj([
            ("directory", JsonValue::str(bld.to_string_lossy().into_owned())),
            ("file", JsonValue::str(c_path.to_string_lossy().into_owned())),
            ("arguments", JsonValue::arr(argv.into_iter().map(JsonValue::str))),
        ]));
        members.push((o_name, fs::read(&o_path).unwrap()));
    }

    let arch = bld.join("libcachetest.a");
    let m_refs: Vec<(&str, &[u8])> = members.iter().map(|(n, b)| (n.as_str(), b.as_slice())).collect();
    fs::write(&arch, build_ar_bytes(&m_refs, false, true)).unwrap();
    let db = bld.join("compile_commands.json");
    fs::write(&db, to_pretty_string(&JsonValue::Array(db_entries))).unwrap();
    let build_json = bld.join("build.json");
    fs::write(
        &build_json,
        to_pretty_string(&JsonValue::obj([
            ("project", JsonValue::str("cache_test")),
            ("source", JsonValue::str(src.to_string_lossy().into_owned())),
            ("database", JsonValue::str(db.to_string_lossy().into_owned())),
            ("archives", JsonValue::arr([JsonValue::str(arch.to_string_lossy().into_owned())])),
        ])),
    )
    .unwrap();
    build_json
}

#[test]
fn test_cache_hit_miss_and_invalidation_on_c_rev_dsl_dialect() {
    let Some(cc) = find_cc() else { return };
    let repo = detect_repo_root(None).unwrap();
    let td = TempDirGuard::new("cache-inv").unwrap();
    let root = td.path();
    let cache_dir = root.join("tu_cache");
    let frontend = make_fake_frontend(&root.join("frontend"));
    let dsl_h1 = "1".repeat(64);
    let dsl_h2 = "2".repeat(64);

    // Runner A (cold cache)
    let build_a = make_cache_checkout(&root.join("runner_A"), &cc, 7);
    let pipe_cold = MockPipelineState::new(&[], &[], &[], true);
    let out_a = root.join("out_A");
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_a.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &out_a.to_string_lossy(), "--jobs", "2",
            "--cache-dir", &cache_dir.to_string_lossy(),
            "--dsl-hash", &dsl_h1, "--dialect", "gnu17",
        ]),
        &repo,
        &pipe_cold.make_hooks("rev_v1"),
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    assert_eq!(pipe_cold.gen_calls.lock().unwrap().len(), 3);
    assert_eq!(pipe_cold.emit_calls.lock().unwrap().len(), 3);
    assert_eq!(*pipe_cold.lean_build_calls.lock().unwrap(), 3);
    let gen_stats = read_json(&out_a.join("units/cache-stats.json")).unwrap();
    assert_eq!(gen_stats.get_usize("hits"), Some(0));
    assert_eq!(gen_stats.get_usize("misses"), Some(3));
    assert_eq!(gen_stats.get_usize("stores"), Some(3));
    assert_eq!(read_json(&out_a.join("frontend/summary.json")).unwrap().get_usize("matched"), Some(3));

    // Runner B (different checkout path, identical C + headers) -> 100% cache hit!
    let build_b = make_cache_checkout(&root.join("runner_B"), &cc, 7);
    let pipe_warm = MockPipelineState::new(&[], &[], &[], true);
    let out_b = root.join("out_B");
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_b.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &out_b.to_string_lossy(), "--jobs", "2",
            "--cache-dir", &cache_dir.to_string_lossy(),
            "--dsl-hash", &dsl_h1, "--dialect", "gnu17",
        ]),
        &repo,
        &pipe_warm.make_hooks("rev_v1"),
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    assert!(pipe_warm.gen_calls.lock().unwrap().is_empty());
    assert!(pipe_warm.emit_calls.lock().unwrap().is_empty());
    assert_eq!(*pipe_warm.lean_build_calls.lock().unwrap(), 0);
    let gen_b = read_json(&out_b.join("units/cache-stats.json")).unwrap();
    let emit_b = read_json(&out_b.join("frontend/cache-stats.json")).unwrap();
    assert_eq!((gen_b.get_usize("hits"), gen_b.get_usize("misses")), (Some(3), Some(0)));
    assert_eq!((emit_b.get_usize("hits"), emit_b.get_usize("misses")), (Some(3), Some(0)));
    assert_eq!(read_json(&out_b.join("frontend/summary.json")).unwrap().get_usize("matched"), Some(3));

    // Edit included header `shared.h` (used only by a.c) -> 1 miss, 2 hits
    let build_c = make_cache_checkout(&root.join("runner_C"), &cc, 42);
    let pipe_hdr = MockPipelineState::new(&[], &[], &[], true);
    let out_c = root.join("out_C");
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_c.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &out_c.to_string_lossy(), "--jobs", "2",
            "--cache-dir", &cache_dir.to_string_lossy(),
            "--dsl-hash", &dsl_h1, "--dialect", "gnu17",
        ]),
        &repo,
        &pipe_hdr.make_hooks("rev_v1"),
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    assert_eq!(*pipe_hdr.gen_calls.lock().unwrap(), vec!["a.c".to_string()]);
    assert_eq!(*pipe_hdr.emit_calls.lock().unwrap(), vec!["a.c".to_string()]);
    assert_eq!(read_json(&out_c.join("frontend/summary.json")).unwrap().get_usize("matched"), Some(3));

    // Change frontend rev -> all 3 miss
    let pipe_rev = MockPipelineState::new(&[], &[], &[], true);
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_b.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &root.join("out_rev").to_string_lossy(), "--jobs", "2",
            "--cache-dir", &cache_dir.to_string_lossy(),
            "--dsl-hash", &dsl_h1, "--dialect", "gnu17",
        ]),
        &repo,
        &pipe_rev.make_hooks("rev_v2"),
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    let mut g = pipe_rev.gen_calls.lock().unwrap().clone();
    g.sort();
    assert_eq!(g, vec!["a.c", "b.c", "c.c"]);

    // Change dsl_hash -> all 3 miss
    let pipe_dsl = MockPipelineState::new(&[], &[], &[], true);
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_b.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &root.join("out_dsl").to_string_lossy(), "--jobs", "2",
            "--cache-dir", &cache_dir.to_string_lossy(),
            "--dsl-hash", &dsl_h2, "--dialect", "gnu17",
        ]),
        &repo,
        &pipe_dsl.make_hooks("rev_v1"),
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    let mut g2 = pipe_dsl.gen_calls.lock().unwrap().clone();
    g2.sort();
    assert_eq!(g2, vec!["a.c", "b.c", "c.c"]);

    // Change dialect -> all 3 miss
    let pipe_dial = MockPipelineState::new(&[], &[], &[], true);
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_b.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &root.join("out_dial").to_string_lossy(), "--jobs", "2",
            "--cache-dir", &cache_dir.to_string_lossy(),
            "--dsl-hash", &dsl_h1, "--dialect", "c2y",
        ]),
        &repo,
        &pipe_dial.make_hooks("rev_v1"),
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    let mut g3 = pipe_dial.gen_calls.lock().unwrap().clone();
    g3.sort();
    assert_eq!(g3, vec!["a.c", "b.c", "c.c"]);
}

// ===========================================================================
// Tests 17-20: ELF diff, system headers, DSL body updater, pkg-config deps
// ===========================================================================

#[test]
fn test_elf_difference_categories() {
    let Some(cc) = find_cc() else { return };
    let td = TempDirGuard::new("elf-diff").unwrap();
    let root = td.path();
    let c1 = root.join("a.c");
    let c2 = root.join("b.c");
    fs::write(&c1, "int foo(int x) { return x + 1; }\n").unwrap();
    fs::write(&c2, "int foo(int x) { return x + 2; }\n").unwrap();
    let o1 = root.join("a.o");
    let o2 = root.join("b.o");
    compile_c(&cc, &c1, &o1, root, None);
    compile_c(&cc, &c2, &o2, root, None);

    let b1 = fs::read(&o1).unwrap();
    let b2 = fs::read(&o2).unwrap();
    assert!(difference(&b1, &b1).is_none());
    let d = difference(&b1, &b2).expect("expected ELF diff");
    assert_eq!(d.category, "code");
    assert!(d.sections.iter().any(|s| s.starts_with(".text")));
}

#[test]
fn test_restore_system_headers() {
    let td = TempDirGuard::new("sys-hdr").unwrap();
    let c_file = td.path().join("u.c");
    fs::write(
        &c_file,
        "/* c2lean:system-begin */\nextern int a(void);\n/* c2lean:system-end */\n/* c2lean:system-begin */\nextern int b(void);\n/* c2lean:system-end */\nint user(void) { return a() + b(); }\n",
    )
    .unwrap();
    restore_system_headers(&c_file).unwrap();
    let rewritten = fs::read_to_string(&c_file).unwrap();
    assert!(rewritten.contains("#include \"c2lean-system-1.h\""));
    assert!(!rewritten.contains("c2lean-system-2.h"));
    let hdr = fs::read_to_string(td.path().join("c2lean-system-1.h")).unwrap();
    assert!(hdr.starts_with("#pragma clang system_header\n"));
    assert!(hdr.contains("extern int a(void);"));
    assert!(hdr.contains("extern int b(void);"));

    // Unbalanced marker rejected
    let bad = td.path().join("bad.c");
    fs::write(&bad, "/* c2lean:system-begin */\nint x;\n").unwrap();
    assert!(restore_system_headers(&bad).is_err());
}

#[test]
fn test_dsl_update_2way_and_3way() {
    let td = TempDirGuard::new("dsl-upd").unwrap();
    let root = td.path();
    let orig = root.join("sample.c.lean");
    let prev = root.join("prev.c.lean");
    let gen = root.join("gen.c.lean");

    let base_code = "\
/- header /- nested -/ comment -/
c_fn int add(int a, int b)
  requires true;
  ensures true;
{
  return a + b;
}

c_fn int keep_local(int x) {
  return x + 10;
}

c_fn int conflict_fn(int x) {
  return x + 1;
}
";
    let maintained = "\
/- header /- nested -/ comment -/
c_fn int add(int a, int b)
  requires true;
  ensures true;
{
  return a + b;
}

c_fn int keep_local(int x) {
  return x + 99;
}

c_fn int conflict_fn(int x) {
  return x + 2;
}
";
    let upstream_new = "\
c_fn int add(int a, int b) {
  return (a + b) + 0;
}

c_fn int keep_local(int x) {
  return x + 10;
}

c_fn int conflict_fn(int x) {
  return x + 3;
}

c_fn int brand_new(int z) {
  return z;
}
";
    fs::write(&prev, base_code).unwrap();
    fs::write(&orig, maintained).unwrap();
    fs::write(&gen, upstream_new).unwrap();

    let out3 = root.join("out_3way");
    preview_update(&orig, &gen, &out3, Some(&prev)).unwrap();
    let after = fs::read_to_string(out3.join("sample.c.lean")).unwrap();
    // Contracts preserved, `add` updated, `keep_local` untouched, `conflict_fn` flagged
    assert!(after.contains("requires true;\n  ensures true;\n{\n  return (a + b) + 0;\n}"));
    assert!(after.contains("return x + 99;"));
    assert!(after.contains("return x + 2;"));

    let review = read_json(&out3.join("review.json")).unwrap();
    assert_eq!(review.get_str("add"), Some("body changed"));
    assert_eq!(
        review.get_str("conflict_fn"),
        Some("both upstream and maintained body differ from baseline")
    );
    assert_eq!(
        review.get_str("brand_new"),
        Some("new upstream function requires review")
    );
    assert!(review.get("keep_local").is_none());

    let patch = fs::read_to_string(out3.join("bodies.patch")).unwrap();
    assert!(patch.contains("-  return a + b;"));
    assert!(patch.contains("+  return (a + b) + 0;"));
}

#[test]
fn test_check_link_dependencies() {
    let repo = detect_repo_root(None).unwrap();
    let cfg = load_lakefile(&repo).unwrap();
    // Check against real curl recipe in lakefile.toml if link-dependencies exists
    let trans = cfg.get_table("translation").unwrap();
    if let Some((proj, _)) = trans
        .iter()
        .find(|(_, spec)| spec.get_table("link-dependencies").is_some())
    {
        let (ok, md) = check_link_dependencies(proj, "test.pc", "-lunknown_unregistered_xyz", &cfg).unwrap();
        assert!(!ok);
        assert!(md.contains("unregistered"));
    }
}

#[test]
fn test_proof_model_preserves_fallthrough_and_extern_hidden() {
    let src = "\
c_link_alias C2L_EXTERN_HIDDEN := externHidden
c_global C2L_EXTERN_HIDDEN int g_sym;
#[unproved]
c_fn int f(int x) {
  switch (x) {
  case 0:
    __c_fallthrough;
  default:
    return 1;
  }
}
";
    let out = proof_model(src);
    assert!(!out.contains("#[unproved]"));
    assert!(out.contains("__c_fallthrough;"));
    assert!(out.contains("c_link_alias C2L_EXTERN_HIDDEN := externHidden"));
    assert!(out.contains("c_global C2L_EXTERN_HIDDEN int g_sym;"));
}

#[test]
fn test_original_warnings_extracts_unique_nonfatal_groups() {
    let td = TempDirGuard::new("orig-warns").unwrap();
    let log = td.path().join("generate.log");
    fs::write(
        &log,
        "foo.c:10:5: warning: unannotated fall-through [-Wimplicit-fallthrough]\n\
         foo.c:20:5: warning: unannotated fall-through [-Wimplicit-fallthrough]\n\
         bar.c:30:9: warning: comparison always false [-Wtautological-constant-out-of-range-compare]\n\
         baz.c:40:1: error: hard error [-Werror,-Wunused-value]\n\
         note: attributes not carried over: ErrorAttr\n",
    )
    .unwrap();
    assert_eq!(
        original_warnings(&log),
        vec![
            "implicit-fallthrough".to_string(),
            "tautological-constant-out-of-range-compare".to_string(),
        ]
    );
    assert!(original_warnings(&td.path().join("missing.log")).is_empty());
}

#[test]
fn test_compare_forwards_preexisting_warnings_across_cache_hit() {
    let Some(cc) = find_cc() else { return };
    let repo = detect_repo_root(None).unwrap();
    let td = TempDirGuard::new("warn-cache").unwrap();
    let root = td.path();
    let cache_dir = root.join("tu_cache");
    let frontend = make_fake_frontend(&root.join("frontend"));
    let dsl_h = "a".repeat(64);

    let make_warn_checkout = |base: &Path| -> PathBuf {
        let src = base.join("src");
        let bld = base.join("bld");
        fs::create_dir_all(&src).unwrap();
        fs::create_dir_all(&bld).unwrap();
        let c_file = src.join("warn.c");
        fs::write(&c_file, "int warn_fn(int x) { int unused = 1; return x; }\n").unwrap();
        let o_file = bld.join("warn.o");
        let cmd = compile_c(&cc, &c_file, &o_file, &bld, Some(&["-O2", "-Wunused-variable"]));
        let arch = bld.join("libwarn.a");
        fs::write(&arch, build_ar_bytes(&[("warn.o", &fs::read(&o_file).unwrap())], false, true))
            .unwrap();
        let db = bld.join("compile_commands.json");
        let db_val = JsonValue::Array(vec![JsonValue::obj([
            ("directory", JsonValue::str(bld.to_string_lossy().into_owned())),
            ("file", JsonValue::str(c_file.to_string_lossy().into_owned())),
            ("arguments", JsonValue::arr(cmd.into_iter().map(JsonValue::str))),
        ])]);
        fs::write(&db, to_pretty_string(&db_val)).unwrap();
        let build_json = bld.join("build.json");
        let bj_val = JsonValue::obj([
            ("project", JsonValue::str("warnproj")),
            ("source", JsonValue::str(src.to_string_lossy().into_owned())),
            ("database", JsonValue::str(db.to_string_lossy().into_owned())),
            ("archives", JsonValue::arr([JsonValue::str(arch.to_string_lossy().into_owned())])),
        ]);
        fs::write(&build_json, to_pretty_string(&bj_val)).unwrap();
        build_json
    };

    let make_warn_hooks = |pipe: &Arc<MockPipelineState>| -> PipelineHooks {
        let base_hooks = pipe.make_hooks("rev_warn");
        let inner_invoke = base_hooks.invoke;
        PipelineHooks {
            verify_frontend: base_hooks.verify_frontend,
            invoke: Box::new(move |cmd, cwd, log, timeout| {
                let res = (inner_invoke)(cmd, cwd, log, timeout);
                if res.is_none()
                    && cmd.len() >= 2
                    && Path::new(&cmd[0]).file_name().and_then(|s| s.to_str()) == Some("oss-proof")
                    && cmd[1] == "c2lean"
                {
                    let _ = fs::write(
                        log,
                        "warn.c:1:26: warning: unused variable 'unused' [-Wunused-variable]\n",
                    );
                }
                res
            }),
            make_lean_builder: base_hooks.make_lean_builder,
            has_lake: base_hooks.has_lake,
        }
    };

    // Cold run: generate writes warning to generate.log, caches it, compare passes -Wno-error=unused-variable
    let build_a = make_warn_checkout(&root.join("run_a"));
    let out_a = root.join("out_a");
    let pipe_a = MockPipelineState::new(&[], &[], &[], false);
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_a.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &out_a.to_string_lossy(), "--jobs", "1",
            "--cache-dir", &cache_dir.to_string_lossy(),
            "--dsl-hash", &dsl_h, "--dialect", "gnu17",
        ]),
        &repo,
        &make_warn_hooks(&pipe_a),
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    assert_eq!(
        read_json(&out_a.join("frontend/summary.json")).unwrap().get_usize("matched"),
        Some(1)
    );

    // Warm run: cache hit restores generate.log so compare still passes -Wno-error=unused-variable
    let build_b = make_warn_checkout(&root.join("run_b"));
    let out_b = root.join("out_b");
    let pipe_b = MockPipelineState::new(&[], &[], &[], false);
    let rc = run_batch_with_hooks(
        &sv(&[
            "run", "--build", &build_b.to_string_lossy(),
            "--frontend", &frontend.to_string_lossy(),
            "--out", &out_b.to_string_lossy(), "--jobs", "1",
            "--cache-dir", &cache_dir.to_string_lossy(),
            "--dsl-hash", &dsl_h, "--dialect", "gnu17",
        ]),
        &repo,
        &make_warn_hooks(&pipe_b),
    )
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
    assert!(pipe_b.gen_calls.lock().unwrap().is_empty());
    assert_eq!(
        read_json(&out_b.join("frontend/summary.json")).unwrap().get_usize("matched"),
        Some(1)
    );
}
