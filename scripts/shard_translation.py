#!/usr/bin/env python3
"""Deterministic N-way sharding, canonical archive-member disambiguation, and
content-addressed caching for batch C-to-Lean translation.

Designed to interoperate directly with `scripts/translation_batch.py` (`build.json`,
`compile_commands.json`, and `inventory.json`):

1. Canonical archive-member keys (`archive_relpath::member_name` or
   `archive_relpath::member_name#<idx>` for duplicate members inside the same archive):
   Parses GNU SVR4 and BSD `ar` archives directly in Python so duplicate basenames
   (e.g., `krb5/cmac.o`, `openldap/version.o`) are extracted cleanly without clobbering
   and disambiguated against `compile_commands.json` by exact object SHA-256.

2. Deterministic balanced N-way sharding (`--shards N --shard-index k`):
   Partitions large libraries (e.g., OpenSSL's ~1,130 objects) using directory-aware
   Longest-Processing-Time-First (LPT) bin packing by source/object size so parallel CI
   runners finish in ~1/N wall time with minimal skew.

3. Content-addressed cache keys `(preprocessed_sha256, frontend_rev, dsl_hash)`:
   Preprocesses each TU (`clang -E -P`) and combines its hash with the pinned frontend
   revision and the hash of `lean/framework/C99/{AST,EmitC,DSL}` + `lean-toolchain`, so
   unchanged TUs skip re-translation and re-elaboration on subsequent runs.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import threading
import tomllib
from typing import Any


ROOT = Path(__file__).resolve().parents[1]

AR_MAGIC = b"!<arch>\n"
AR_HEADER_SIZE = 60

DSL_HASH_GLOBS = (
    "lean-toolchain",
    "lean/framework/C99/AST.lean",
    "lean/framework/C99/EmitC.lean",
    "lean/framework/C99/DSL.lean",
    "lean/framework/C99/DSL/**/*.lean",
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _tmp_path(path: Path) -> Path:
    return path.with_name(f"{path.name}.{os.getpid()}.{threading.get_ident()}.tmp")


def save_json(path: Path, value: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = _tmp_path(path)
    tmp.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    tmp.replace(path)


def read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. Pure-Python `ar` archive parser & canonical member keys
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ArchiveMember:
    archive_relpath: str
    member_name: str
    occurrence_index: int
    canonical_key: str
    size_bytes: int
    sha256: str
    data: bytes = b""


def _normalize_relpath(path_str: str) -> str:
    return path_str.replace("\\", "/").lstrip("./")


def canonical_member_key(
    archive_relpath: str,
    member_name: str,
    occurrence_index: int = 0,
    total_occurrences: int = 1,
) -> str:
    """Compute canonical key `archive_relpath::member_name` (appending `#<idx>` only when
    the same archive contains multiple members with identical `member_name`)."""
    arch = _normalize_relpath(archive_relpath)
    mem = _normalize_relpath(member_name)
    if total_occurrences > 1:
        return f"{arch}::{mem}#{occurrence_index}"
    return f"{arch}::{mem}"


def parse_ar_archive(
    archive_path: Path,
    archive_relpath: str | None = None,
    include_data: bool = True,
) -> list[ArchiveMember]:
    """Parse a GNU SVR4 or BSD `ar` archive directly without invoking `ar x`.

    Handles:
      - Standard short member names (`foo.o/`)
      - GNU long-filename table (`//` member referenced by `/<offset>`)
      - BSD extended member names (`#1/<len>`)
      - Duplicate member names inside the same archive (disambiguated via `#<idx>`)
      - Skips symbol index entries (`/`, `/SYM64/`, `__.SYMDEF`, `__.SYMDEF SORTED`)
    """
    raw = archive_path.read_bytes()
    if not raw.startswith(AR_MAGIC):
        raise ValueError(f"not a valid ar archive (missing magic): {archive_path}")

    rel = archive_relpath if archive_relpath is not None else archive_path.name
    pos = len(AR_MAGIC)
    n = len(raw)
    gnu_strtab: bytes = b""
    parsed_raw: list[tuple[str, bytes]] = []

    while pos + AR_HEADER_SIZE <= n:
        hdr = raw[pos : pos + AR_HEADER_SIZE]
        if hdr[58:60] != b"`\n":
            raise ValueError(f"corrupt ar member header at offset {pos} in {archive_path}")
        name_field = hdr[0:16].decode("ascii", errors="replace").rstrip(" ")
        size_str = hdr[48:58].decode("ascii", errors="replace").strip()
        try:
            size = int(size_str)
        except ValueError as exc:
            raise ValueError(f"invalid member size {size_str!r} at offset {pos} in {archive_path}") from exc
        data_start = pos + AR_HEADER_SIZE
        data_end = data_start + size
        if data_end > n:
            raise ValueError(f"truncated ar member {name_field!r} in {archive_path}")
        payload = raw[data_start:data_end]
        # Advance to next 2-byte aligned offset
        pos = data_end + (size & 1)

        # GNU symbol table or 64-bit symbol table
        if name_field in ("/", "/SYM64/"):
            continue
        # GNU long filename table
        if name_field == "//":
            gnu_strtab = payload
            continue
        # BSD extended filename `#1/<length>`
        if name_field.startswith("#1/"):
            ext_len = int(name_field[3:])
            member_name = payload[:ext_len].rstrip(b"\x00").decode("utf-8", errors="replace")
            payload = payload[ext_len:]
        elif name_field.startswith("/") and name_field[1:].isdigit():
            off = int(name_field[1:])
            # GNU strtab terminates names with "/\n" (or "\n" / "\0")
            end_slash = gnu_strtab.find(b"/\n", off)
            end_nl = gnu_strtab.find(b"\n", off)
            if end_slash >= 0 and (end_nl < 0 or end_slash < end_nl):
                member_name = gnu_strtab[off:end_slash].decode("utf-8", errors="replace")
            elif end_nl >= 0:
                member_name = gnu_strtab[off:end_nl].rstrip(b"/").decode("utf-8", errors="replace")
            else:
                member_name = gnu_strtab[off:].rstrip(b"/\x00").decode("utf-8", errors="replace")
        else:
            member_name = name_field.rstrip("/")

        if member_name.startswith("__.SYMDEF"):
            continue
        parsed_raw.append((member_name, payload))

    totals = Counter(name for name, _ in parsed_raw)
    seen: Counter[str] = Counter()
    members: list[ArchiveMember] = []
    for name, payload in parsed_raw:
        occ = seen[name]
        seen[name] += 1
        ckey = canonical_member_key(rel, name, occ, totals[name])
        members.append(
            ArchiveMember(
                archive_relpath=_normalize_relpath(rel),
                member_name=_normalize_relpath(name),
                occurrence_index=occ,
                canonical_key=ckey,
                size_bytes=len(payload),
                sha256=sha256_bytes(payload),
                data=payload if include_data else b"",
            )
        )
    return members


def archive_relpaths(archives: list[Path], source: Path | None, build_dir: Path | None) -> dict[Path, str]:
    """Compute stable relative paths for a list of archive paths."""
    roots: list[tuple[str, Path]] = []
    if source is not None:
        roots.append(("source", source.resolve()))
    if build_dir is not None:
        roots.append(("build", build_dir.resolve()))

    resolved = [p.resolve() for p in archives]
    external = [p for p in resolved if not any(p.is_relative_to(r) for _, r in roots)]
    if external:
        common = Path(os.path.commonpath([str(p.parent) for p in external]))
        roots.append(("external", common))

    result: dict[Path, str] = {}
    for orig, res in zip(archives, resolved):
        matched = False
        for prefix, root in roots:
            if res.is_relative_to(root):
                result[orig] = _normalize_relpath(str(Path(prefix) / res.relative_to(root)))
                matched = True
                break
        if not matched:
            result[orig] = res.name
    if len(set(result.values())) != len(archives):
        raise ValueError("two archives resolved to the same logical relative path")
    return result


def load_compile_commands(database: Path) -> dict[str, list[tuple[Path, str, str, list[str]]]]:
    """Index Clang `compile_commands.json` entries by output object basename."""
    result: dict[str, list[tuple[Path, str, str, list[str]]]] = defaultdict(list)
    for entry in read_json(database):
        cwd = Path(entry["directory"])
        src = (cwd / entry["file"]).resolve()
        argv = list(entry.get("arguments") or shlex.split(entry["command"]))
        if "-c" not in argv:
            continue
        if "-o" in argv:
            idx = argv.index("-o")
            output = argv[idx + 1]
        else:
            output = entry.get("output", src.with_suffix(".o").name)
            joined = next((a[2:] for a in argv if a.startswith("-o") and a.endswith(".o")), None)
            if joined:
                output = joined
        obj = (cwd / output).resolve()
        result[obj.name].append((obj, str(src), str(cwd), argv))
    return result


def build_disambiguated_inventory(
    archives: list[Path],
    database: Path,
    source: Path,
    snapshot_dir: Path | None = None,
    project: str | None = None,
) -> dict[str, Any]:
    """Build a PR #8-compatible `inventory.json` that cleanly resolves duplicate archive members."""
    source_res = source.resolve()
    db_res = database.resolve()
    build_dir = db_res.parent
    entries = load_compile_commands(db_res)
    rel_map = archive_relpaths(archives, source_res, build_dir)

    # Pre-cache SHA-256 of built `.o` objects mentioned in compile_commands.json
    obj_sha_cache: dict[Path, str | None] = {}

    def _obj_sha(obj_path: Path) -> str | None:
        if obj_path not in obj_sha_cache:
            obj_sha_cache[obj_path] = sha256_file(obj_path) if obj_path.is_file() else None
        return obj_sha_cache[obj_path]

    units: list[dict[str, Any]] = []
    archive_hashes: dict[str, str] = {}

    for lib_idx, archive in enumerate(archives):
        arch_res = archive.resolve()
        archive_hashes[str(arch_res)] = sha256_file(arch_res)
        arch_rel = rel_map[archive]
        members = parse_ar_archive(arch_res, archive_relpath=arch_rel, include_data=(snapshot_dir is not None))
        if not members:
            raise ValueError(f"empty archive: {archive}")

        for mem in members:
            key = f"{lib_idx:02d}-{len(units):05d}"
            row: dict[str, Any] = {
                "key": key,
                "canonical_key": mem.canonical_key,
                "archive": str(arch_res),
                "archive_id": arch_rel,
                "member": mem.member_name,
                "occurrence_index": mem.occurrence_index,
                "object_size_bytes": mem.size_bytes,
                "reference_sha256": mem.sha256,
            }
            if snapshot_dir is not None:
                snap_subdir = snapshot_dir / str(lib_idx)
                snap_subdir.mkdir(parents=True, exist_ok=True)
                safe_stem = re.sub(r"[^A-Za-z0-9._-]", "_", Path(mem.member_name).name)
                snap_path = snap_subdir / f"{safe_stem}.{mem.sha256[:12]}.o"
                snap_path.write_bytes(mem.data)
                row["snapshot"] = str(snap_path.relative_to(snapshot_dir.parent))

            # Match by basename + exact SHA-256 bytes (handles duplicate basenames cleanly!)
            basename = Path(mem.member_name).name
            candidates = entries.get(basename, [])
            matches = [e for e in candidates if _obj_sha(e[0]) == mem.sha256]
            # Deduplicate identical compilations (e.g. libtool writing both .libs/foo.o and foo.o)
            if len(matches) > 1:
                dedup: dict[tuple[Any, ...], tuple[Path, str, str, list[str]]] = {}
                for e in matches:
                    try:
                        cc, flags, inp = extract_compiler_args({"file": e[1], "cwd": e[2], "command": e[3]})
                        sig: tuple[Any, ...] = (e[1], e[2], cc, tuple(flags), inp)
                    except ValueError:
                        sig = (e[1], e[2], tuple(e[3]))
                    dedup[sig] = e
                matches = list(dedup.values())
            # If member name carries subdirectories (e.g. `sub/foo.o`), disambiguate by path suffix
            if len(matches) > 1 and "/" in mem.member_name:
                suffix = "/" + mem.member_name.lstrip("/")
                narrowed = [e for e in matches if _normalize_relpath(str(e[0])).endswith(suffix)]
                if len(narrowed) == 1:
                    matches = narrowed
            # If multiple distinct sources produced byte-identical objects (e.g. empty stubs in
            # different library subdirectories), prefer the strictly closest path to the archive.
            if len(matches) > 1:
                arch_parts = arch_res.parent.parts

                def _common_prefix_len(obj_path: Path) -> int:
                    prefix_len = 0
                    for a, b in zip(arch_parts, obj_path.parent.parts):
                        if a != b:
                            break
                        prefix_len += 1
                    return prefix_len

                scored = [(_common_prefix_len(e[0]), e) for e in matches]
                best_score = max(s for s, _ in scored)
                best = [e for s, e in scored if s == best_score]
                if len(best) == 1:
                    matches = best

            if len(matches) != 1:
                row["issue"] = "ambiguous compile command" if matches else "no matching built object in database"
                units.append(row)
                continue

            _, src, cwd, argv = matches[0]
            src_path = Path(src)
            row.update(
                file=src,
                cwd=cwd,
                command=argv,
                source_size_bytes=src_path.stat().st_size if src_path.is_file() else mem.size_bytes,
            )
            if src_path.is_relative_to(source_res):
                row["unit"] = _normalize_relpath(str(src_path.relative_to(source_res)))
            elif src_path.is_relative_to(build_dir):
                row["unit"] = _normalize_relpath(str(Path("generated") / src_path.relative_to(build_dir)))
            else:
                row["issue"] = "source outside source and build trees"
            if src_path.suffix != ".c":
                row["issue"] = f"unsupported source language ({src_path.suffix})"
            units.append(row)

    build_meta: dict[str, Any] = {
        "source": str(source_res),
        "database": str(db_res),
        "archives": [str(p.resolve()) for p in archives],
    }
    if project:
        build_meta["project"] = project

    return {
        "build": build_meta,
        "units": units,
        "archive_sha256": archive_hashes,
    }


# ---------------------------------------------------------------------------
# 2. Deterministic directory-aware balanced N-way sharding
# ---------------------------------------------------------------------------


def unit_canonical_key(row: dict[str, Any]) -> str:
    """Return a guaranteed-unique canonical key for any inventory unit row."""
    if "canonical_key" in row and row["canonical_key"]:
        return str(row["canonical_key"])
    arch = row.get("archive_id") or Path(row.get("archive", "")).name
    member = row.get("member") or row.get("unit") or row.get("key", "")
    occ = int(row.get("occurrence_index", 0))
    if occ > 0:
        return f"{_normalize_relpath(arch)}::{_normalize_relpath(member)}#{occ}"
    return f"{_normalize_relpath(arch)}::{_normalize_relpath(member)}"


def unit_weight(row: dict[str, Any]) -> int:
    """Estimate translation/elaboration cost weight for a unit (in bytes, >= 1)."""
    for field in ("weight", "source_size_bytes", "object_size_bytes"):
        val = row.get(field)
        if isinstance(val, int) and val > 0:
            return val
    src = row.get("file")
    if src:
        p = Path(src)
        if p.is_file():
            return max(1, p.stat().st_size)
    return 4096


def unit_directory(row: dict[str, Any]) -> str:
    unit_rel = row.get("unit") or row.get("member") or unit_canonical_key(row)
    parent = str(Path(unit_rel).parent).replace("\\", "/")
    return "" if parent == "." else parent


def partition_units(
    units: list[dict[str, Any]],
    num_shards: int,
    dir_split_ratio: float = 0.2,
) -> tuple[list[list[dict[str, Any]]], dict[str, Any]]:
    """Deterministically partition `units` into `num_shards` balanced shards.

    Strategy:
      1. Ensure every unit has a unique deterministic canonical key (disambiguating any
         duplicate `archive_id::member` rows from legacy inventories with `#<idx>`).
      2. Group units by directory. Small directories (total weight <= dir_split_ratio * target)
         stay together as a single chunk for header/cache locality; larger directories are
         split into individual unit chunks so no single large folder skews a shard.
      3. Pack chunks via Longest-Processing-Time-First (LPT): sort chunks descending by
         weight (tie-broken by first canonical key) and assign each to the lightest shard.
      4. Sort units within each shard by canonical key.
    """
    if num_shards < 1:
        raise ValueError("num_shards must be >= 1")

    # Ensure canonical keys are unique even for legacy inventory.json files
    raw_keys = [unit_canonical_key(u) for u in units]
    key_counts = Counter(raw_keys)
    key_seen: Counter[str] = Counter()
    enriched: list[tuple[str, int, str, dict[str, Any]]] = []
    for u, rk in zip(units, raw_keys):
        if key_counts[rk] > 1 and "#" not in rk.split("::")[-1]:
            ck = f"{rk}#{key_seen[rk]}"
        else:
            ck = rk
        key_seen[rk] += 1
        row_copy = dict(u)
        row_copy.setdefault("canonical_key", ck)
        w = unit_weight(row_copy)
        d = unit_directory(row_copy)
        enriched.append((ck, w, d, row_copy))

    total_weight = sum(w for _, w, _, _ in enriched)
    target_weight = (total_weight / num_shards) if total_weight > 0 else 1.0
    max_group_weight = max(1.0, dir_split_ratio * target_weight)

    by_dir: dict[str, list[tuple[str, int, dict[str, Any]]]] = defaultdict(list)
    for ck, w, d, row in enriched:
        by_dir[d].append((ck, w, row))

    # Build chunks: (chunk_weight, tie_key, [rows])
    chunks: list[tuple[int, str, list[dict[str, Any]]]] = []
    for d, items in sorted(by_dir.items()):
        items.sort(key=lambda x: x[0])
        dir_weight = sum(w for _, w, _ in items)
        if len(items) == 1 or dir_weight <= max_group_weight:
            chunks.append((dir_weight, items[0][0], [r for _, _, r in items]))
        else:
            for ck, w, r in items:
                chunks.append((w, ck, [r]))

    # LPT deterministic bin packing
    chunks.sort(key=lambda c: (-c[0], c[1]))
    shard_bins: list[list[dict[str, Any]]] = [[] for _ in range(num_shards)]
    shard_weights: list[int] = [0 for _ in range(num_shards)]

    for cw, _, rows in chunks:
        # Choose lightest shard; break ties by smallest index
        best_idx = min(range(num_shards), key=lambda idx: (shard_weights[idx], idx))
        shard_bins[best_idx].extend(rows)
        shard_weights[best_idx] += cw

    for s in shard_bins:
        s.sort(key=lambda r: r["canonical_key"])

    non_empty_weights = [w for w in shard_weights if w > 0]
    mean_w = (total_weight / num_shards) if num_shards else 0.0
    max_w = max(shard_weights) if shard_weights else 0
    min_w = min(shard_weights) if shard_weights else 0
    skew = (max_w / mean_w) if mean_w > 0 else 1.0

    plan = {
        "num_shards": num_shards,
        "total_units": len(units),
        "total_weight_bytes": total_weight,
        "mean_shard_weight_bytes": round(mean_w, 1),
        "min_shard_weight_bytes": min_w,
        "max_shard_weight_bytes": max_w,
        "load_skew_ratio": round(skew, 4),
        "shards": [
            {
                "shard_index": i,
                "unit_count": len(shard_bins[i]),
                "weight_bytes": shard_weights[i],
                "directories": len({unit_directory(r) for r in shard_bins[i]}),
                "non_empty": bool(non_empty_weights and shard_weights[i] > 0),
            }
            for i in range(num_shards)
        ],
    }
    return shard_bins, plan


# ---------------------------------------------------------------------------
# 3. Content-addressed cache keys `(preprocessed_sha256, frontend_rev, dsl_hash)`
# ---------------------------------------------------------------------------


def compute_dsl_hash(root: Path = ROOT) -> str:
    """Compute a deterministic SHA-256 over the C99 AST, EmitC, DSL, and lean-toolchain."""
    files: set[Path] = set()
    for pat in DSL_HASH_GLOBS:
        if "*" in pat:
            files.update(p for p in root.glob(pat) if p.is_file())
        else:
            p = root / pat
            if p.is_file():
                files.add(p)
    if not files:
        raise FileNotFoundError(f"no C99 DSL files found under {root}")

    h = hashlib.sha256()
    for path in sorted(files, key=lambda p: str(p.relative_to(root))):
        rel = _normalize_relpath(str(path.relative_to(root)))
        h.update(rel.encode("utf-8"))
        h.update(b"\x00")
        h.update(sha256_file(path).encode("ascii"))
        h.update(b"\n")
    return h.hexdigest()


def extract_compiler_args(row: dict[str, Any]) -> tuple[str, list[str], str]:
    """Extract `(cc, flags, input_file)` from a compile command row (PR #8 compatible)."""
    cwd = Path(row["cwd"])
    argv = iter(row["command"])
    cc = next(argv)
    if Path(cc).name in {"ccache", "sccache"}:
        cc = next(argv)
    flags: list[str] = []
    inputs: list[str] = []
    target_file = Path(row["file"]).resolve()
    for arg in argv:
        if arg in {"-o", "-MF", "-MT", "-MQ", "-MJ", "-serialize-diagnostics", "--serialize-diagnostics"}:
            next(argv, None)
        elif arg in {"-c", "-MD", "-MMD", "-MP"} or arg.startswith(
            ("-MF", "-MT", "-MQ", "-MJ", "-Wp,-MD,", "-Wp,-MMD,")
        ):
            continue
        elif arg.startswith("-o") and arg.endswith(".o"):
            continue
        elif arg.startswith("@"):
            raise ValueError("expand compiler response files in the compilation database")
        elif not arg.startswith("-") and (cwd / arg).resolve() == target_file:
            inputs.append(arg)
        else:
            flags.append(arg)
    if len(inputs) != 1:
        raise ValueError(f"cannot identify exactly one C input in compile command for {row.get('file')}")
    return cc, flags, inputs[0]


def compute_preprocessed_sha256(
    row: dict[str, Any],
    mode: str = "preprocess",
    cc_override: str | None = None,
    timeout: int = 120,
) -> str:
    """Compute SHA-256 of the preprocessed C translation unit (`cc -E -P`).

    Using `-P` strips `#line` directives containing runner-specific checkout paths, making
    the hash stable across CI runners and worktrees.
    If `mode == "source"`, hashes raw source bytes + normalized compiler flags without
    invoking a compiler (useful for offline dry-runs or testing).
    """
    if mode == "source":
        src_path = Path(row["file"])
        h = hashlib.sha256()
        h.update(src_path.read_bytes())
        h.update(b"\x00")
        if "command" in row and "cwd" in row:
            _, flags, _ = extract_compiler_args(row)
            # Filter path-dependent -I/-isystem flags only by keeping canonical flag list
            h.update("\x00".join(flags).encode("utf-8"))
        return h.hexdigest()

    cc, flags, input_arg = extract_compiler_args(row)
    compiler = cc_override or cc
    # Remove flags that conflict with `-E -P` or turn unused codegen-flag warnings into errors
    pp_flags = [
        f
        for f in flags
        if f not in {"-S", "-emit-llvm", "-fsyntax-only", "-Werror"}
        and not f.startswith("-Werror=")
    ]
    cmd = [compiler, "-E", "-P", *pp_flags, input_arg]
    proc = subprocess.run(
        cmd,
        cwd=row["cwd"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        err_snip = proc.stderr.decode("utf-8", errors="replace").strip()[:300]
        raise RuntimeError(f"preprocessing failed ({proc.returncode}) for {row.get('file')}: {err_snip}")
    return sha256_bytes(proc.stdout)


def make_cache_key(
    preprocessed_sha256: str,
    frontend_rev: str,
    dsl_hash: str,
    engine: str = "frontend",
    dialect: str = "",
) -> str:
    """Compute canonical content-addressed cache key from `(preprocessed_sha256, frontend_rev, dsl_hash, dialect)`."""
    fields = ["oss-proof-tu-cache-v1", engine, preprocessed_sha256, frontend_rev, dsl_hash]
    if dialect:
        fields.append(dialect)
    payload = json.dumps(fields, separators=(",", ":")).encode("utf-8")
    return sha256_bytes(payload)


def cache_entry_paths(cache_dir: Path, cache_key: str) -> tuple[Path, Path]:
    bucket = cache_dir / cache_key[:2]
    return bucket / f"{cache_key}.json", bucket / f"{cache_key}.lean"


def cache_extra_dir(cache_dir: Path, cache_key: str) -> Path:
    return cache_dir / cache_key[:2] / f"{cache_key}.extra"


def cache_lookup(cache_dir: Path, cache_key: str) -> dict[str, Any] | None:
    meta_path, lean_path = cache_entry_paths(cache_dir, cache_key)
    if not (meta_path.is_file() and lean_path.is_file()):
        return None
    try:
        meta = read_json(meta_path)
    except (OSError, json.JSONDecodeError):
        return None
    if meta.get("cache_key") != cache_key:
        return None
    expected_lean_sha = meta.get("lean_sha256")
    if expected_lean_sha and sha256_file(lean_path) != expected_lean_sha:
        return None
    extra_manifest = meta.get("extra_files")
    if extra_manifest:
        extra_root = cache_extra_dir(cache_dir, cache_key)
        for relname, expected_sha in extra_manifest.items():
            extra_path = extra_root / relname
            if not extra_path.is_file() or (expected_sha and sha256_file(extra_path) != expected_sha):
                return None
    return meta


def cache_store_unit(
    cache_dir: Path,
    cache_key: str,
    lean_source_path: Path,
    metadata: dict[str, Any],
    extra_files: dict[str, Path] | None = None,
) -> Path:
    meta_path, lean_path = cache_entry_paths(cache_dir, cache_key)
    meta_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_lean = _tmp_path(lean_path)
    shutil.copyfile(lean_source_path, tmp_lean)
    tmp_lean.replace(lean_path)

    extra_manifest: dict[str, str] = {}
    if extra_files:
        extra_root = cache_extra_dir(cache_dir, cache_key)
        extra_root.mkdir(parents=True, exist_ok=True)
        for relname, src_path in sorted(extra_files.items()):
            safe_rel = Path(relname)
            if safe_rel.is_absolute() or ".." in safe_rel.parts:
                raise ValueError(f"unsafe extra cache filename: {relname!r}")
            dest_extra = extra_root / safe_rel
            dest_extra.parent.mkdir(parents=True, exist_ok=True)
            tmp_extra = _tmp_path(dest_extra)
            shutil.copyfile(src_path, tmp_extra)
            tmp_extra.replace(dest_extra)
            extra_manifest[relname] = sha256_file(dest_extra)

    full_meta: dict[str, Any] = {**metadata, "cache_key": cache_key, "lean_sha256": sha256_file(lean_path)}
    if extra_manifest:
        full_meta["extra_files"] = extra_manifest
    save_json(meta_path, full_meta)
    return meta_path


def cache_restore_unit(
    cache_dir: Path,
    cache_key: str,
    dest_lean_path: Path,
    extra_dest_dir: Path | None = None,
) -> dict[str, Any] | None:
    meta = cache_lookup(cache_dir, cache_key)
    if meta is None:
        return None
    _, lean_path = cache_entry_paths(cache_dir, cache_key)
    dest_lean_path.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(lean_path, dest_lean_path)
    extra_manifest = meta.get("extra_files")
    if extra_manifest and extra_dest_dir is not None:
        extra_root = cache_extra_dir(cache_dir, cache_key)
        extra_dest_dir.mkdir(parents=True, exist_ok=True)
        for relname in extra_manifest:
            dest_extra = extra_dest_dir / relname
            dest_extra.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(extra_root / relname, dest_extra)
    return meta


# ---------------------------------------------------------------------------
# CLI subcommands
# ---------------------------------------------------------------------------


def cmd_inventory(args: argparse.Namespace) -> int:
    if args.build:
        build = read_json(args.build)
        source = Path(build["source"])
        database = Path(build["database"])
        archives = [Path(p) for p in build["archives"]]
        project = build.get("project")
    else:
        if not (args.source and args.database and args.archive):
            raise SystemExit("supply --build or all of --source, --database, and --archive")
        source = args.source
        database = args.database
        archives = args.archive
        project = args.project

    snap_dir = (args.out.parent / "references") if args.extract_snapshots else None
    inv = build_disambiguated_inventory(
        archives=archives,
        database=database,
        source=source,
        snapshot_dir=snap_dir,
        project=project,
    )
    save_json(args.out, inv)
    matched = sum(1 for u in inv["units"] if "issue" not in u)
    print(
        f"Recorded {len(inv['units'])} archive members ({matched} matched to compile_commands.json) "
        f"across {len(archives)} archive(s) -> {args.out}"
    )
    return 0


def cmd_shard(args: argparse.Namespace) -> int:
    if args.inventory:
        inv = read_json(args.inventory)
    else:
        if not (args.source and args.database and args.archive):
            raise SystemExit("supply --inventory or all of --source, --database, and --archive")
        inv = build_disambiguated_inventory(
            archives=args.archive,
            database=args.database,
            source=args.source,
            project=args.project,
        )

    bins, plan = partition_units(inv["units"], args.shards, dir_split_ratio=args.dir_split_ratio)

    if args.shard_index is not None:
        if not (0 <= args.shard_index < args.shards):
            raise SystemExit(f"--shard-index must be in [0, {args.shards - 1}]")
        shard_inv = {
            **inv,
            "units": bins[args.shard_index],
            "shard": {
                "shards": args.shards,
                "shard_index": args.shard_index,
                "total_units": plan["total_units"],
                "shard_units": len(bins[args.shard_index]),
                "load_skew_ratio": plan["load_skew_ratio"],
            },
        }
        if args.out:
            save_json(args.out, shard_inv)
            print(
                f"Shard {args.shard_index}/{args.shards}: {len(bins[args.shard_index])}/{plan['total_units']} units "
                f"(skew={plan['load_skew_ratio']:.3f}x) -> {args.out}"
            )
        else:
            print(json.dumps(shard_inv, indent=2))
        return 0

    if args.out_dir:
        args.out_dir.mkdir(parents=True, exist_ok=True)
        for idx, rows in enumerate(bins):
            shard_inv = {
                **inv,
                "units": rows,
                "shard": {
                    "shards": args.shards,
                    "shard_index": idx,
                    "total_units": plan["total_units"],
                    "shard_units": len(rows),
                    "load_skew_ratio": plan["load_skew_ratio"],
                },
            }
            save_json(args.out_dir / f"shard_{idx:02d}_of_{args.shards:02d}.json", shard_inv)
        save_json(args.out_dir / "shard_plan.json", plan)
        print(
            f"Wrote {args.shards} shards ({plan['total_units']} units, "
            f"load skew={plan['load_skew_ratio']:.3f}x) -> {args.out_dir}"
        )
        return 0

    if args.github_matrix:
        matrix = [
            {"shard_index": s["shard_index"], "shards": args.shards, "units": s["unit_count"]}
            for s in plan["shards"]
            if s["unit_count"] > 0
        ]
        print(json.dumps({"include": matrix}))
        return 0

    print(json.dumps(plan, indent=2))
    return 0


def cmd_cache_key(args: argparse.Namespace) -> int:
    inv = read_json(args.inventory)
    dsl_hash = args.dsl_hash or compute_dsl_hash(ROOT)
    results: list[dict[str, Any]] = []
    hits = 0
    misses = 0
    skipped = 0

    for row in inv["units"]:
        ckey = unit_canonical_key(row)
        if "issue" in row or "file" not in row:
            skipped += 1
            results.append({"canonical_key": ckey, "status": "skipped", "issue": row.get("issue", "missing file")})
            continue
        pp_sha = compute_preprocessed_sha256(
            row,
            mode=args.hash_mode,
            cc_override=args.cc,
            timeout=args.timeout,
        )
        cache_key = make_cache_key(pp_sha, args.frontend_rev, dsl_hash, engine=args.engine)
        hit_meta = cache_lookup(args.cache_dir, cache_key) if args.cache_dir else None
        if hit_meta is not None:
            hits += 1
            status = "hit"
            if args.restore_dir:
                fname = Path(row["file"]).name + ".lean"
                dest = args.restore_dir / row.get("key", ckey.replace("/", "_")) / fname
                cache_restore_unit(args.cache_dir, cache_key, dest)
        else:
            misses += 1
            status = "miss"
        results.append(
            {
                "canonical_key": ckey,
                "unit": row.get("unit"),
                "preprocessed_sha256": pp_sha,
                "frontend_rev": args.frontend_rev,
                "dsl_hash": dsl_hash,
                "cache_key": cache_key,
                "status": status,
            }
        )

    summary = {
        "engine": args.engine,
        "frontend_rev": args.frontend_rev,
        "dsl_hash": dsl_hash,
        "total_units": len(inv["units"]),
        "hits": hits,
        "misses": misses,
        "skipped": skipped,
        "entries": results,
    }
    if args.out:
        save_json(args.out, summary)
        print(f"Cache check: {hits} hits, {misses} misses, {skipped} skipped -> {args.out}")
    else:
        print(json.dumps(summary, indent=2))
    return 0


C2LEAN_HASH_GLOBS = (
    "tools/Cargo.toml",
    "tools/Cargo.lock",
    "tools/src/main.rs",
    "tools/src/c2lean/**/*.rs",
)


def compute_c2lean_hash(root: Path = ROOT) -> str:
    """Compute a deterministic SHA-256 over the pure-std Rust `tools/src/c2lean/` sources."""
    files: set[Path] = set()
    for pat in C2LEAN_HASH_GLOBS:
        if "*" in pat:
            files.update(p for p in root.glob(pat) if p.is_file())
        else:
            p = root / pat
            if p.is_file():
                files.add(p)
    if not files:
        raise FileNotFoundError(f"no tools/src/c2lean files found under {root}")
    h = hashlib.sha256()
    for path in sorted(files, key=lambda p: str(p.relative_to(root))):
        rel = _normalize_relpath(str(path.relative_to(root)))
        h.update(rel.encode("utf-8"))
        h.update(b"\x00")
        h.update(sha256_file(path).encode("ascii"))
        h.update(b"\n")
    return h.hexdigest()


def compute_c2lean_pin(root: Path = ROOT, cfg: dict[str, Any] | None = None) -> str:
    """Compute a short deterministic pin hash over `tools/src/c2lean/` sources."""
    _ = cfg
    return compute_c2lean_hash(root)[:16]


def build_workflow_matrix(root: Path = ROOT) -> dict[str, Any]:
    """Generate deterministic GitHub Actions translation matrix & cache pins from `lakefile.toml`."""
    cfg = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    configs = cfg["translation"]
    upstreams = cfg.get("upstream", {})
    dsl_hash = compute_dsl_hash(root)
    c2lean_pin = compute_c2lean_pin(root, cfg=cfg)

    entries: list[dict[str, Any]] = []
    sharded_projects: list[dict[str, Any]] = []

    for project, spec in sorted(configs.items()):
        shard_count = int(spec.get("shards", 1))
        if shard_count < 1:
            raise ValueError(f"invalid shards={shard_count} for [translation.{project}]")
        full = bool(spec.get("require-complete", False))
        packages = list(spec.get("packages", []))
        minutes = int(spec.get("timeout-minutes", 120))

        up = upstreams.get(project, {})
        up_h = hashlib.sha256()
        up_h.update(str(up.get("commit", "")).encode("utf-8"))
        for helper in spec.get("bootstrap-checkouts", []):
            up_h.update(b"\x00")
            up_h.update(str(helper.get("directory", "")).encode("utf-8"))
            up_h.update(b"=")
            up_h.update(str(helper.get("commit", "")).encode("utf-8"))
        if up.get("patch"):
            patch_p = root / up["patch"]
            if patch_p.is_file():
                up_h.update(b"\x00patch=")
                up_h.update(sha256_file(patch_p).encode("ascii"))
        upstream_rev = up_h.hexdigest()[:12]

        if shard_count > 1:
            sharded_projects.append({"project": project, "shards": shard_count, "full": full})

        for shard_index in range(shard_count):
            if shard_count > 1:
                label = f"{project} (shard {shard_index}/{shard_count})"
                artifact_suffix = f"{project}-shard-{shard_index}"
                metrics_artifact = f"translation-shard-metrics-{project}-shard-{shard_index}"
            else:
                label = project
                artifact_suffix = project
                metrics_artifact = f"translation-metrics-{project}"
            entries.append(
                {
                    "project": project,
                    "shard_index": shard_index,
                    "shard_count": shard_count,
                    "label": label,
                    "artifact_suffix": artifact_suffix,
                    "metrics_artifact": metrics_artifact,
                    "full": full,
                    "packages": packages,
                    "minutes": minutes,
                    "upstream_rev": upstream_rev,
                }
            )

    # Schedule large sharded libraries first so they launch immediately at T=0.
    entries.sort(key=lambda e: (-e["shard_count"], e["project"], e["shard_index"]))
    sharded_projects.sort(key=lambda e: (-e["shards"], e["project"]))
    return {
        "projects": entries,
        "sharded_projects": sharded_projects,
        "c2lean_pin": c2lean_pin,
        "dsl_hash": dsl_hash,
    }


def cmd_dsl_hash(args: argparse.Namespace) -> int:
    root = args.root.resolve() if args.root else ROOT
    print(compute_dsl_hash(root))
    return 0


def cmd_workflow_matrix(args: argparse.Namespace) -> int:
    root = args.root.resolve() if args.root else ROOT
    matrix = build_workflow_matrix(root)
    if args.github_output:
        with args.github_output.open("a", encoding="utf-8") as stream:
            stream.write(f"projects={json.dumps(matrix['projects'])}\n")
            stream.write(f"sharded_projects={json.dumps(matrix['sharded_projects'])}\n")
            stream.write(f"c2lean_pin={matrix['c2lean_pin']}\n")
            stream.write(f"dsl_hash={matrix['dsl_hash']}\n")
    else:
        print(json.dumps(matrix, indent=2))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Deterministic translation sharding & caching helper")
    sub = parser.add_subparsers(dest="command", required=True)

    p_inv = sub.add_parser("inventory", help="Build canonical disambiguated archive inventory")
    p_inv.add_argument("--build", type=Path, help="build.json from translation_build.py")
    p_inv.add_argument("--source", type=Path)
    p_inv.add_argument("--database", type=Path, help="compile_commands.json")
    p_inv.add_argument("--archive", type=Path, action="append")
    p_inv.add_argument("--project", help="Logical project name")
    p_inv.add_argument("--extract-snapshots", action="store_true")
    p_inv.add_argument("--out", type=Path, required=True)

    p_sh = sub.add_parser("shard", help="Partition inventory into N balanced deterministic shards")
    p_sh.add_argument("--inventory", type=Path, help="Existing inventory.json")
    p_sh.add_argument("--source", type=Path)
    p_sh.add_argument("--database", type=Path)
    p_sh.add_argument("--archive", type=Path, action="append")
    p_sh.add_argument("--project")
    p_sh.add_argument("--shards", type=int, required=True, help="Total number of shards N")
    p_sh.add_argument("--shard-index", type=int, default=None, help="Emit only shard k (0 <= k < N)")
    p_sh.add_argument("--dir-split-ratio", type=float, default=0.2, help="Max directory group weight fraction of target")
    p_sh.add_argument("--out", type=Path, help="Output file for --shard-index")
    p_sh.add_argument("--out-dir", type=Path, help="Output directory for all shards + shard_plan.json")
    p_sh.add_argument("--github-matrix", action="store_true", help="Print GitHub Actions matrix JSON")

    p_ck = sub.add_parser("cache-key", help="Compute content-addressed cache keys and check/restore hits")
    p_ck.add_argument("--inventory", type=Path, required=True)
    p_ck.add_argument("--frontend-rev", required=True, help="Pinned frontend commit/tree revision")
    p_ck.add_argument("--dsl-hash", help="Override auto-computed C99 DSL hash")
    p_ck.add_argument("--engine", choices=["frontend", "proof"], default="frontend")
    p_ck.add_argument("--hash-mode", choices=["preprocess", "source"], default="preprocess")
    p_ck.add_argument("--cc", help="Override compiler binary for -E -P preprocessing")
    p_ck.add_argument("--timeout", type=int, default=120)
    p_ck.add_argument("--cache-dir", type=Path, help="Content-addressed cache directory")
    p_ck.add_argument("--restore-dir", type=Path, help="Restore cached .lean files here on hit")
    p_ck.add_argument("--out", type=Path)

    p_dh = sub.add_parser("dsl-hash", help="Print deterministic SHA-256 of C99 DSL/AST/EmitC + toolchain")
    p_dh.add_argument("--root", type=Path, help="Repository root (defaults to current repo)")

    p_wm = sub.add_parser("workflow-matrix", help="Emit GitHub Actions sharded translation matrix & cache pins")
    p_wm.add_argument("--root", type=Path, help="Repository root (defaults to current repo)")
    p_wm.add_argument("--github-output", type=Path, help="Append key=value lines to GITHUB_OUTPUT file")

    args = parser.parse_args(argv)
    if args.command == "inventory":
        return cmd_inventory(args)
    if args.command == "shard":
        return cmd_shard(args)
    if args.command == "cache-key":
        return cmd_cache_key(args)
    if args.command == "dsl-hash":
        return cmd_dsl_hash(args)
    if args.command == "workflow-matrix":
        return cmd_workflow_matrix(args)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
