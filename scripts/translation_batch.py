"""Translate the actual members of static archives from a Clang compilation database."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import fcntl
import glob
import html
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import threading
import tomllib

import shard_translation as st
from translation_build import verify_frontend
from translation_elf import difference

ROOT = Path(__file__).resolve().parents[1]

COVERAGE_COLUMNS = [
    "archive",
    "member",
    "source",
    "generated",
    "elaborated",
    "matched",
    "reference_sha256",
    "emitted_sha256",
    "reason",
    "archive_id",
    "canonical_key",
]


def read(path):
    return json.loads(Path(path).read_text())


def save(path, value):
    st.save_json(Path(path), value)


def sha(data):
    return st.sha256_bytes(data)


def commands(database):
    return st.load_compile_commands(Path(database))


def archive_ids(archives, source, build):
    """Stable archive paths even when a round uses a new checkout or build directory."""
    paths = [Path(p) for p in archives]
    mapping = st.archive_relpaths(paths, Path(source), Path(build))
    return {orig: mapping[p] for orig, p in zip(archives, paths)}


def _validate_shard_args(shard_index, shard_count):
    if shard_count < 1:
        raise ValueError("--shard-count must be >= 1")
    if not (0 <= shard_index < shard_count):
        raise ValueError(f"--shard-index must be in [0, {shard_count - 1}]")


def _slice_batch_for_shard(batch, shard_index, shard_count):
    """Apply deterministic N-way partitioning to a batch inventory dict."""
    _validate_shard_args(shard_index, shard_count)
    existing = batch.get("shard")
    if existing and existing.get("shard_count", 1) > 1:
        if shard_count > 1 and (
            existing.get("shard_index") != shard_index
            or existing.get("shard_count") != shard_count
        ):
            raise ValueError(
                f"inventory is already partitioned for shard {existing.get('shard_index')}/"
                f"{existing.get('shard_count')}, cannot run shard {shard_index}/{shard_count}"
            )
        return batch
    if shard_count == 1:
        return batch
    full_units = batch["units"]
    bins, plan = st.partition_units(full_units, num_shards=shard_count)
    shard_units = bins[shard_index]
    return {
        **batch,
        "units": shard_units,
        "shard": {
            "shard_index": shard_index,
            "shard_count": shard_count,
            "total_units": plan["total_units"],
            "shard_units": len(shard_units),
            "load_skew_ratio": plan["load_skew_ratio"],
            "archive_member_counts": dict(Counter(u["archive"] for u in full_units)),
        },
    }


def inventory(args):
    if args.build:
        if args.database or args.source or args.archive:
            raise ValueError("choose either --build or --source, --database and --archive")
        build = read(args.build)
    else:
        if not (args.database and args.source and args.archive):
            raise ValueError("supply --build or all of --source, --database and --archive")
        build = dict(source=str(args.source.resolve()), database=str(args.database.resolve()),
                     archives=[str(p.resolve()) for p in args.archive])
    archives = build["archives"]
    resolved_archives = [Path(p).resolve() for p in archives]
    if not archives or len(resolved_archives) != len(set(resolved_archives)):
        raise ValueError("expected distinct reference archives")

    shard_index = getattr(args, "shard_index", 0)
    shard_count = getattr(args, "shard_count", 1)
    _validate_shard_args(shard_index, shard_count)

    inv = st.build_disambiguated_inventory(
        archives=resolved_archives,
        database=Path(build["database"]),
        source=Path(build["source"]),
        snapshot_dir=args.out / "references",
        project=build.get("project"),
    )
    # Preserve all build.json metadata (commit, compiler, target, bootstrap_commits, ...)
    inv["build"] = {**build, **inv["build"]}
    return _slice_batch_for_shard(inv, shard_index, shard_count)


def compiler_args(row):
    return st.extract_compiler_args(row)


def member_obj_path(work, row):
    """Return a safe per-unit object output path inside `work`."""
    name = Path(row["member"]).name
    if not name or name in {".", ".."}:
        name = f"member_{row['key']}.o"
    return work / name


def reference_bytes(args, row):
    """Read the exact reference object bytes for a member (supporting duplicate basenames)."""
    if "snapshot" in row:
        return (args.out / row["snapshot"]).read_bytes()
    members = st.parse_ar_archive(Path(row["archive"]), include_data=True)
    occ = int(row.get("occurrence_index", 0))
    target_name = row["member"].replace("\\", "/").lstrip("./")
    for mem in members:
        if mem.member_name == target_name and mem.occurrence_index == occ:
            return mem.data
    return subprocess.check_output([args.ar, "p", row["archive"], row["member"]])


def invoke(cmd, cwd, log, timeout):
    with log.open("w") as stream:
        with subprocess.Popen(cmd, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT,
                              start_new_session=True) as proc:
            try:
                proc.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                # c2lean and Lake both start child processes. Bound the entire tool invocation.
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.wait()
                return "timeout"
    if not proc.returncode:
        return None
    lines = log.read_text(errors="replace").splitlines()
    for pattern in (r'(?:ValueError|NotImplementedError|RuntimeError): (.+)', r'(?:fatal )?error: (.+)'):
        for line in lines:
            match = re.search(pattern, line)
            if match:
                reason = match[1]
                warning = re.search(r" \[-W[^\]]+\]$", reason)
                if warning and len(reason) > 260:
                    return reason[:254 - len(warning[0])] + " ..." + warning[0]
                return reason[:260]
    return f"exit {proc.returncode}"


def namespace(batch, row):
    # Use a stable Lean namespace for every TU so multiple exported files can be
    # imported together. Keep the original C symbol names inside the TU.
    lib = Path(row["archive"]).name
    project = batch["build"].get("project", lib)
    key_parts = [project, lib, row["key"].split("-")[0], row["member"], row["unit"]]
    occ = int(row.get("occurrence_index", 0))
    if occ > 0:
        key_parts.append(occ)
    key = json.dumps(key_parts).encode()
    stem = re.sub(r"[^A-Za-z0-9]", "_", Path(row["unit"]).stem)
    return f"AutoTranslation.TU_{stem}_{sha(key)[:16]}"


def _rewrite_namespace(text, old_ns, new_ns):
    if not old_ns or old_ns == new_ns:
        return text
    pattern = re.compile(r"^(namespace|end) " + re.escape(old_ns) + r"$", re.M)
    return pattern.sub(lambda m: m[1] + " " + new_ns, text)


def effective_dialect(args, batch, pins):
    explicit = getattr(args, "dialect", None)
    if explicit:
        return explicit
    build = batch.get("build", {})
    target = build.get("target") or pins.get("clang-target", "")
    standard = pins.get("clang-standard", "")
    compiler = build.get("compiler", "")
    parts = [p for p in (target, standard, compiler) if p]
    return ":".join(parts) if parts else "default"


class CacheContext:
    """Thread-safe content-addressed cache context for `generate` and `emit`."""

    def __init__(self, cache_dir, frontend_rev, dsl_hash, dialect, hash_mode="preprocess"):
        self.cache_dir = Path(cache_dir).resolve()
        self.frontend_rev = frontend_rev
        self.dsl_hash = dsl_hash
        self.dialect = dialect
        self.hash_mode = hash_mode
        self._lock = threading.Lock()
        self.hits = 0
        self.misses = 0
        self.stores = 0
        self.errors = 0

    def record_hit(self):
        with self._lock:
            self.hits += 1

    def record_miss(self):
        with self._lock:
            self.misses += 1

    def record_store(self):
        with self._lock:
            self.stores += 1

    def record_error(self):
        with self._lock:
            self.errors += 1

    def snapshot(self, stage_name):
        with self._lock:
            return {
                "stage": stage_name,
                "cache_dir": str(self.cache_dir),
                "frontend_rev": self.frontend_rev,
                "dsl_hash": self.dsl_hash,
                "dialect": self.dialect,
                "hash_mode": self.hash_mode,
                "hits": self.hits,
                "misses": self.misses,
                "stores": self.stores,
                "errors": self.errors,
            }


def generate(args, batch, row, work, cache_ctx=None):
    if "issue" in row:
        return dict(generated=False, reason=row["issue"])
    cc, flags, original_input = compiler_args(row)
    model = work / (Path(row["file"]).name + ".lean")
    ns = namespace(batch, row)

    pp_sha = None
    ckey = None
    if cache_ctx is not None:
        try:
            pp_sha = st.compute_preprocessed_sha256(
                row, mode=cache_ctx.hash_mode, timeout=args.timeout
            )
        except RuntimeError:
            cache_ctx.record_error()
            pp_sha = None
        if pp_sha is not None:
            ckey = st.make_cache_key(
                pp_sha,
                cache_ctx.frontend_rev,
                cache_ctx.dsl_hash,
                engine="generate",
                dialect=cache_ctx.dialect,
            )
            meta = st.cache_restore_unit(cache_ctx.cache_dir, ckey, model, extra_dest_dir=work)
            if meta is not None and (work / "index.json").is_file():
                cached_ns = meta.get("namespace")
                if cached_ns and cached_ns != ns:
                    model.write_text(_rewrite_namespace(model.read_text(), cached_ns, ns))
                indexed = read(work / "index.json")
                cached_unit = meta.get("unit")
                if cached_unit and cached_unit != row["unit"]:
                    indexed = [
                        [row["unit"] if origin == cached_unit else origin, *rest]
                        for origin, *rest in indexed
                    ]
                    save(work / "index.json", indexed)
                cache_ctx.record_hit()
                return dict(
                    generated=True,
                    functions=len(indexed),
                    cached=True,
                    preprocessed_sha256=pp_sha,
                    cache_key=ckey,
                )
            cache_ctx.record_miss()

    cmd = [sys.executable, args.frontend / "scripts/c2lean.py", "--self-contained",
           "--project-headers", batch["build"]["source"], "--generated-headers",
           Path(batch["build"]["database"]).parent, "--function-index", work / "index.json",
           "--clang", cc, "--namespace", ns, "--tu", "sourceTU",
           "--c-name", row["unit"], "--out", model, original_input, "--", *flags]
    error = invoke(cmd, row["cwd"], work / "generate.log", args.timeout)
    if not error:
        indexed = read(work / "index.json")
        result = dict(generated=True, functions=len(indexed))
        if cache_ctx is not None and pp_sha is not None and ckey is not None:
            st.cache_store_unit(
                cache_ctx.cache_dir,
                ckey,
                model,
                {
                    "unit": row["unit"],
                    "namespace": ns,
                    "functions": len(indexed),
                    "preprocessed_sha256": pp_sha,
                    "frontend_rev": cache_ctx.frontend_rev,
                    "dsl_hash": cache_ctx.dsl_hash,
                    "dialect": cache_ctx.dialect,
                },
                extra_files={"index.json": work / "index.json"},
            )
            cache_ctx.record_store()
            result.update(cached=False, preprocessed_sha256=pp_sha, cache_key=ckey)
        return result
    return dict(generated=False, reason=error)


def proof_model(model):
    """Adapt frontend syntax to the supported statements and ABI directives of the proof DSL."""
    model = model.replace("#[unproved]\n", "")
    # Falling through an arm has no runtime effect. The proof DSL can express that as a
    # null statement. Recompilation still checks whether the C build requires the annotation.
    model = re.sub(r"(?m)^([ \t]*)__c_fallthrough;$", r"\1;", model)
    model = model.replace("c_link_alias C2L_EXTERN_HIDDEN := externHidden\n", "")
    # The translator uses externHidden only on external object declarations. Keep
    # extern in the model (the linker must not allocate a definition here).
    decl = re.compile(r"^c_global C2L_EXTERN_HIDDEN ([^;]+;)$", re.M)
    model = decl.sub(lambda m: 'c_pp "#pragma GCC visibility push(hidden)"\n'
                     + "c_global extern " + m[1] + '\nc_pp "#pragma GCC visibility pop"', model)
    return model


def restore_system_headers(source):
    """Move Clang-identified system declarations back into actual system headers."""
    begin = "/* c2lean:system-begin */"
    end = "/* c2lean:system-end */"
    content = source.read_text()
    if begin not in content:
        return
    # Consecutive declarations from the system headers can share a single include.
    content = re.sub(r"(?m)^" + re.escape(end) + r"\s+" + re.escape(begin) + r"$", "", content)
    sections = re.compile(r"^" + re.escape(begin) + r"\n(.*?)^" + re.escape(end) + r"$", re.M | re.S)
    number = 0

    def header(match):
        nonlocal number
        number += 1
        name = f"c2lean-system-{number}.h"
        (source.parent / name).write_text("#pragma clang system_header\n" + match[1])
        return f'#include "{name}"'
    result = sections.sub(header, content)
    if begin in result or end in result:
        raise ValueError("unbalanced system declaration markers")
    source.write_text(result)


def elaboration_reason(issue, runner, log):
    """Classify the first Lean diagnostic using the actual offending source token."""
    with log.open(errors="replace") as stream:
        match = next((m for line in stream
                      if (m := re.search(r"Emit\.lean:(\d+):(\d+): error: (.*)", line))), None)
    if not match or match[3] != issue:
        return issue
    source = runner.read_text().splitlines()
    index = int(match[1]) - 1
    if not 0 <= index < len(source):
        return issue
    line, col = source[index], int(match[2])
    # Lean's line numbers start at one and its columns at zero.
    token = re.match(r"[A-Za-z_]\w*", line[col:])
    if "registered C typedef name" in issue and token:
        return "unrecognized DSL type: " + token[0]
    if issue.startswith("unexpected token ':'") and re.search(r":\s*\d+\s*;", line[col:]):
        return "unsupported DSL syntax: bit-field width"
    if issue.startswith("unexpected token '{'"):
        if line[:col].endswith("__c_stmt_expr("):
            return "unsupported DSL syntax: statement expression"
        if re.search(r"(?<![\w)])\((?:struct |union )?[A-Za-z_][\w *]*\)\s*$", line[:col]):
            return "unsupported DSL syntax: compound literal"
    return issue


def emit(args, batch, row, work, cache_ctx=None, ensure_lean_built=None):
    parent = args.out / "units" / row["key"]
    generated = read(parent / "generate.json")
    if "reason" in generated:
        return dict(elaborated=False, reason=generated["reason"])
    filename = Path(row["file"]).name
    ns = namespace(batch, row)
    dest = work / filename
    model_dest = work / (filename + ".lean")

    # Clean stale generated headers before restore or fresh emit.
    for old_hdr in work.glob("*.h"):
        old_hdr.unlink(missing_ok=True)
    (work / "emitted.c").unlink(missing_ok=True)

    pp_sha = None
    ckey = None
    if cache_ctx is not None:
        pp_sha = generated.get("preprocessed_sha256")
        if pp_sha is None:
            try:
                pp_sha = st.compute_preprocessed_sha256(
                    row, mode=cache_ctx.hash_mode, timeout=args.timeout
                )
            except RuntimeError:
                cache_ctx.record_error()
                pp_sha = None
        if pp_sha is not None:
            ckey = st.make_cache_key(
                pp_sha,
                cache_ctx.frontend_rev,
                cache_ctx.dsl_hash,
                engine=args.engine,
                dialect=cache_ctx.dialect,
            )
            meta = st.cache_restore_unit(cache_ctx.cache_dir, ckey, model_dest, extra_dest_dir=work)
            restored_c = work / "emitted.c"
            if meta is not None and restored_c.is_file():
                if restored_c != dest:
                    restored_c.replace(dest)
                cached_ns = meta.get("namespace")
                if cached_ns and cached_ns != ns:
                    model_dest.write_text(_rewrite_namespace(model_dest.read_text(), cached_ns, ns))
                cache_ctx.record_hit()
                return dict(elaborated=True, cached=True, cache_key=ckey)
            cache_ctx.record_miss()

    if ensure_lean_built is not None:
        ensure_lean_built()

    model = (parent / (filename + ".lean")).read_text()
    # A batch generated by the first driver used an isolated namespace in each runner.
    # Rename only the module's namespace declarations before checking and exporting it.
    model = re.sub(r"^(namespace|end) Translation\.Unit$", lambda m: m[1] + " " + ns, model, flags=re.M)
    if "c_link_alias C2L_HIDDEN := hidden" in model or "c_link_alias C2L_EXTERN_HIDDEN := externHidden" in model:
        # An explicit visibility attribute came from this configuration's Clang AST.
        model = re.sub(r"^(c_tu_begin .*)$", lambda m: m[0] + '\nc_pp "#undef C99_HIDDEN"'
                       + '\nc_pp "#define C99_HIDDEN __attribute__((visibility(\\"hidden\\")))"',
                       model, count=1, flags=re.M)
    if args.engine == "proof":
        model = proof_model(model)
    model_dest.write_text(model)
    index = read(parent / "index.json")
    local = [name for origin, name, _, _ in index if origin == row["unit"]]
    runner = work / "Emit.lean"
    runner.write_text("import C99.EmitC\n" + model + f"""
#eval show IO Unit from do
  let dest : System.FilePath := {json.dumps(str(dest), ensure_ascii=False)}
  let localNames : List String := {json.dumps(local, ensure_ascii=False)}
  let tu := {ns}.sourceTU
  let items ← tu.items.mapM fun item => do
    if let C99.TopItem.fnDef fn := item then
      if fn.linkage == .staticInline && !localNames.contains fn.name then
        let header := fn.name ++ ".inline.h"
        IO.FS.writeFile (dest.parent.get! / header) (C99.EmitC.emitTopItem item ++ "\\n")
        return C99.TopItem.includeLocal header
    return item
  IO.FS.writeFile dest (C99.EmitC.emitTU {{ tu with items := items }})
  IO.FS.writeFile (dest.parent.get! / "names.txt")
    (String.intercalate "\\n" (tu.items.filterMap fun | .fnDef fn => some fn.name | _ => none))
""")
    project = ROOT if args.engine == "proof" else args.frontend
    issue = invoke(["lake", "env", "lean", "-j", "1", "-DwarningAsError=true", runner],
                   project, work / "emit.log", args.timeout)
    if not issue:
        restore_system_headers(dest)
    if issue:
        issue = elaboration_reason(issue, runner, work / "emit.log")
    if not issue:
        actual = (work / "names.txt").read_text().splitlines()
        expected = [r[1] for r in index]
        if len(set(actual)) != len(actual) or len(set(expected)) != len(expected) or set(expected) - set(actual):
            issue = "function-body inventory disagrees with Clang"
    result = dict(elaborated=not issue, **({"reason": issue} if issue else {}))
    if not issue and cache_ctx is not None and pp_sha is not None and ckey is not None:
        extra = {"emitted.c": dest}
        for hdr in sorted(work.glob("*.h")):
            extra[hdr.name] = hdr
        st.cache_store_unit(
            cache_ctx.cache_dir,
            ckey,
            model_dest,
            {
                "unit": row["unit"],
                "namespace": ns,
                "engine": args.engine,
                "preprocessed_sha256": pp_sha,
                "frontend_rev": cache_ctx.frontend_rev,
                "dsl_hash": cache_ctx.dsl_hash,
                "dialect": cache_ctx.dialect,
            },
            extra_files=extra,
        )
        cache_ctx.record_store()
        result.update(cached=False, cache_key=ckey)
    return result


def compare(args, batch, row, work):
    (work / "object-diff.json").unlink(missing_ok=True)
    emitted = read(work / "emit.json")
    if not emitted["elaborated"]:
        return dict(matched=False, reason=emitted["reason"])
    cc, flags, _ = compiler_args(row)
    dest = work / Path(row["file"]).name
    obj = member_obj_path(work, row)
    obj.unlink(missing_ok=True)
    cmd = [cc, *flags, "-Werror", "-c", dest, "-o", obj]
    error = invoke(cmd, row["cwd"], work / "compile.log", args.timeout)
    if error:
        return dict(matched=False, reason=error)
    produced = obj.read_bytes()
    reference = reference_bytes(args, row)
    digest = sha(produced)
    if sha(reference) != row["reference_sha256"]:
        raise RuntimeError(f"reference member changed during the batch: {row['member']}")
    if produced != reference:
        detail = difference(reference, produced)
        reason = "object bytes differ"
        if detail:
            save(work / "object-diff.json", detail)
            reason += " – " + detail["category"]
        return dict(matched=False, emitted_sha256=digest, reason=reason)
    return dict(matched=True, emitted_sha256=digest)


def _make_lean_builder(project):
    lock = threading.Lock()
    built = False

    def ensure():
        nonlocal built
        if built:
            return
        with lock:
            if built:
                return
            if not shutil.which("lake"):
                raise RuntimeError("lake is required for Lean elaboration")
            # Several roadmap projects can share one frontend/proof workspace. Serialize only
            # Lake's shared build graph; their reference builds and translation workers stay parallel.
            lock_dir = project / ".lake"
            lock_dir.mkdir(parents=True, exist_ok=True)
            with (lock_dir / "translation-emit-build.lock").open("w") as flock:
                fcntl.flock(flock, fcntl.LOCK_EX)
                subprocess.run(["lake", "build", "--wfail", "C99.DSL", "C99.EmitC"],
                               cwd=project, check=True)
            built = True

    return ensure


def stage(args, batch, name, function, cache_ctx=None):
    dest = args.out / ("units" if name == "generate" else args.engine)
    dest.mkdir(parents=True, exist_ok=True)
    if name in {"emit", "compare"}:
        for old in ["summary.json", "summary.md", "coverage.tsv"]:
            (dest / old).unlink(missing_ok=True)

    ensure_lean_built = None
    if name == "emit":
        project = ROOT if args.engine == "proof" else args.frontend
        ensure_lean_built = _make_lean_builder(project)
        if cache_ctx is None:
            ensure_lean_built()

    def process(row):
        work = dest / row["key"]
        work.mkdir(parents=True, exist_ok=True)
        artifact = work / (name + ".json")
        artifact.unlink(missing_ok=True)
        if name == "emit":
            (work / "compare.json").unlink(missing_ok=True)
        try:
            if name == "generate":
                result = function(args, batch, row, work, cache_ctx=cache_ctx)
            elif name == "emit":
                result = function(args, batch, row, work, cache_ctx=cache_ctx,
                                  ensure_lean_built=ensure_lean_built)
            else:
                result = function(args, batch, row, work)
        except ValueError as e:
            result = {dict(generate="generated", emit="elaborated", compare="matched")[name]: False,
                      "reason": str(e)}
        save(artifact, result)
        suffix = " (cached)" if result.get("cached") else ""
        print(f"{name}: {row['member']}: {result.get('reason', 'ok')}{suffix}", flush=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(process, batch["units"]))

    if cache_ctx is not None:
        stats = cache_ctx.snapshot(name if name == "generate" else f"emit:{args.engine}")
        save(dest / "cache-stats.json", stats)
        print(
            f"cache ({stats['stage']}): {stats['hits']} hits, {stats['misses']} misses, "
            f"{stats['stores']} stored",
            flush=True,
        )


def failure_group(reason):
    warning = re.search(r"\[-W(?:error,)?(-W[\w-]+)\]", reason)
    if warning:
        return warning[1]
    for prefix in ("unexpected token", "unexpected identifier", "unknown identifier",
                   "expected expected registered C typedef name", "use of undeclared identifier",
                   "call to undeclared function", "invalid application of", "unsupported source language",
                   "incompatible", "conflicting types for", "redefinition of", "unknown type name"):
        if reason.lower().startswith(prefix):
            return prefix
    return reason


def _sorted_failures(failures_counter):
    return sorted(failures_counter.items(), key=lambda item: (-item[1], item[0][0], item[0][1]))


def _write_summary_outputs(
    out_dir,
    summary_path,
    coverage_rows,
    archive_results,
    archive_counts,
    failures,
    engine,
    frontend_tree,
    project,
    shard_meta=None,
    enforce_thresholds=True,
):
    out_dir.mkdir(parents=True, exist_ok=True)
    with (out_dir / "coverage.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(COVERAGE_COLUMNS)
        writer.writerows(coverage_rows)

    def _is_true(val):
        return val is True or val == "True"

    totals = {
        "generated": sum(1 for row in coverage_rows if _is_true(row[3])),
        "elaborated": sum(1 for row in coverage_rows if _is_true(row[4])),
        "matched": sum(1 for row in coverage_rows if _is_true(row[5])),
    }
    presets = tomllib.loads((ROOT / "lakefile.toml").read_text())["translation"]
    expected_members = presets.get(project, {}).get("expected-members", {}).get(engine, [])
    matched_members = {f"{Path(r[0]).name}/{r[1]}" for r in coverage_rows if _is_true(r[5])}
    minimum = presets.get(project, {}).get("minimum-object-percent", 0) if engine == "frontend" else 0
    if enforce_thresholds:
        missing_expected = sorted(set(expected_members) - matched_members)
        below_minimum = totals["matched"] * 100 < minimum * len(coverage_rows)
    else:
        missing_expected = []
        below_minimum = False

    ordered_failures = _sorted_failures(failures)
    summary = dict(
        minimum_object_percent=minimum,
        missing_expected=missing_expected,
        engine=engine,
        frontend_tree=frontend_tree,
        total=len(coverage_rows),
        **totals,
        archives=archive_results,
        failures=[dict(stage=s, reason=r, count=n) for (s, r), n in ordered_failures],
    )
    if shard_meta is not None:
        summary["shard"] = shard_meta
    save(summary_path, summary)

    text = (f"**{engine}**: {totals['generated']}/{len(coverage_rows)} generated, "
            f"{totals['elaborated']} elaborated, {totals['matched']} byte-identical objects, "
            f"{sum(r['matched'] for r in archive_results.values())}/{len(archive_results)} byte-identical archives.")
    lines = [text, "", "| Archive | Matched objects | Complete archive |", "| --- | ---: | --- |"]
    for lib, (matched_n, total_n) in archive_counts.items():
        label = "yes" if archive_results[lib]["matched"] else "no"
        lines.append(f"| {html.escape(Path(lib).name)} | {matched_n}/{total_n} | {label} |")
    if ordered_failures:
        lines.extend(["", "| Stage | Most frequent diagnostics | Members |", "| --- | --- | ---: |"])
        for (stage_name, reason), n in ordered_failures[:10]:
            safe = html.escape(reason).replace("|", "&#124;")
            lines.append(f"| {stage_name} | {safe} | {n} |")
    if missing_expected:
        lines.append("\nPreviously matched members requiring review: " + ", ".join(missing_expected))
    if below_minimum:
        lines.append(f"\nObject coverage is below the registered {minimum}% threshold.")
    (out_dir / "summary.md").write_text("\n".join(lines) + "\n")
    print(text)

    if enforce_thresholds:
        if missing_expected:
            raise SystemExit("Previously matched members lost: " + ", ".join(missing_expected))
        if below_minimum:
            raise SystemExit(f"Object coverage below {minimum}%: {totals['matched']}/{len(coverage_rows)}")
    return summary, all(r["matched"] for r in archive_results.values())


def report(args, batch):
    base = args.out / args.engine
    shard_info = batch.get("shard")
    is_partial_shard = bool(shard_info and shard_info.get("shard_count", 1) > 1)
    results = []
    by_archive = defaultdict(list)
    failures = Counter()
    for unit in batch["units"]:
        work = base / unit["key"]
        gen = read(args.out / "units" / unit["key"] / "generate.json")
        elab = read(work / "emit.json")
        cmp = read(work / "compare.json")
        reason = cmp.get("reason", "")
        status = ("inventory" if "issue" in unit else "generate" if not gen["generated"] else
                  "elaborate" if not elab["elaborated"] else "compare")
        if reason:
            failures[status, failure_group(reason)] += 1
        results.append((
            unit["archive"],
            unit["member"],
            unit.get("unit", ""),
            gen["generated"],
            elab["elaborated"],
            cmp["matched"],
            unit.get("reference_sha256", ""),
            cmp.get("emitted_sha256", ""),
            reason,
            unit.get("archive_id", ""),
            st.unit_canonical_key(unit),
        ))
        by_archive[unit["archive"]].append((unit, cmp["matched"], work))

    archive_results = {}
    archive_counts = {}
    full_member_counts = (shard_info or {}).get("archive_member_counts", {})
    for i, (archive, rows) in enumerate(by_archive.items()):
        expected = batch["archive_sha256"][archive]
        if sha(Path(archive).read_bytes()) != expected:
            raise ValueError(f"reference archive changed during run: {archive}")
        result = {"members": len(rows), "reference_sha256": expected, "matched": False}
        can_check_archive = (not is_partial_shard) or (
            full_member_counts.get(archive) is not None and len(rows) == full_member_counts[archive]
        )
        if can_check_archive and all(ok for _, ok, _ in rows):
            directory = base / f"archive-{i}"
            directory.mkdir(exist_ok=True)
            dest = directory / Path(archive).name
            dest.unlink(missing_ok=True)
            subprocess.run(
                [args.ar, "qc", dest, *(member_obj_path(w, u) for u, _, w in rows)],
                check=True,
            )
            subprocess.run([args.ranlib, dest], check=True)
            result["emitted_sha256"] = sha(dest.read_bytes())
            result["matched"] = dest.read_bytes() == Path(archive).read_bytes()
        archive_results[archive] = result
        archive_counts[archive] = (sum(1 for _, ok, _ in rows if ok), len(rows))

    project = batch["build"].get("project")
    shard_meta = None
    if is_partial_shard:
        shard_meta = {
            **shard_info,
            "project": project,
            "unit_keys": [u["key"] for u in batch["units"]],
        }

    _, complete = _write_summary_outputs(
        out_dir=base,
        summary_path=base / "summary.json",
        coverage_rows=results,
        archive_results=archive_results,
        archive_counts=archive_counts,
        failures=failures,
        engine=args.engine,
        frontend_tree=batch["frontend_tree"],
        project=project,
        shard_meta=shard_meta,
        enforce_thresholds=not is_partial_shard,
    )

    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
        variants = Counter((u["archive"], u.get("unit")) for u in batch["units"])
        for unit in batch["units"]:
            work = base / unit["key"]
            if read(work / "compare.json")["matched"]:
                name = Path(unit["file"]).name + ".lean"
                group = unit["key"].split("-")[0] + "-" + Path(unit["archive"]).name
                root = args.export / group
                if variants[unit["archive"], unit["unit"]] > 1:
                    occ = int(unit.get("occurrence_index", 0))
                    variant_name = Path(unit["member"]).name + (f"#{occ}" if occ > 0 else "")
                    root = root / "variants" / variant_name
                target = root / "Code" / (unit["unit"] + ".lean")
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(work / name, target)
    return all(row[5] for row in results) if is_partial_shard else complete


def _resolve_shard_inputs(shard_dirs=None, shards_glob=None):
    paths = []
    for p in shard_dirs or []:
        paths.append(Path(p))
    if shards_glob:
        matched = sorted(glob.glob(str(shards_glob)))
        paths.extend(Path(m) for m in matched)
    dedup = []
    seen = set()
    for p in paths:
        res = p.resolve()
        if res not in seen:
            seen.add(res)
            dedup.append(res)
    return dedup


def _locate_shard_engine_files(path, engine):
    if path.is_file():
        return path, path.parent / "coverage.tsv", path.parent
    direct = path / "summary.json"
    if direct.is_file():
        return direct, path / "coverage.tsv", path
    nested = path / engine / "summary.json"
    if nested.is_file():
        return nested, path / engine / "coverage.tsv", path / engine
    return None, None, None


def merge_shards(
    shard_paths,
    engine,
    out,
    *,
    project=None,
    expected_shards=None,
    require_complete=False,
    ar="ar",
    ranlib="ranlib",
):
    """Merge per-shard `summary.json` + `coverage.tsv` into one canonical library summary."""
    if not shard_paths:
        raise ValueError("no shard metric paths provided to merge-shards")

    out = Path(out).resolve()
    if out.suffix == ".json":
        out_dir = out.parent
        summary_path = out
    else:
        out_dir = out / engine
        summary_path = out_dir / "summary.json"

    shards_loaded = []
    for p in shard_paths:
        s_path, c_path, eng_dir = _locate_shard_engine_files(Path(p), engine)
        if s_path is None or not c_path.is_file():
            raise ValueError(f"missing {engine} shard summary/coverage in {p}")
        s_data = read(s_path)
        with c_path.open() as stream:
            c_rows = list(csv.DictReader(stream, delimiter="\t"))
        shards_loaded.append((Path(p), eng_dir, s_data, c_rows))

    frontend_trees = {s["frontend_tree"] for _, _, s, _ in shards_loaded}
    if len(frontend_trees) != 1:
        raise ValueError(f"shards disagree on frontend_tree: {sorted(frontend_trees)}")
    frontend_tree = next(iter(frontend_trees))

    engines = {s["engine"] for _, _, s, _ in shards_loaded}
    if engines != {engine}:
        raise ValueError(f"expected engine {engine!r}, found {sorted(engines)}")

    shard_counts = set()
    total_units_expected = set()
    detected_projects = set()
    seen_indices = set()
    merged_entries = []
    archive_ref_sha = {}
    preverified_archives = {}

    for src_path, eng_dir, s_data, c_rows in shards_loaded:
        if len(c_rows) != s_data["total"]:
            raise ValueError(f"inconsistent row count in {src_path}: {len(c_rows)} != {s_data['total']}")
        s_meta = s_data.get("shard")
        if not s_meta:
            raise ValueError(f"missing shard metadata in {src_path}")
        s_count = int(s_meta["shard_count"])
        s_index = int(s_meta["shard_index"])
        shard_counts.add(s_count)
        if "total_units" in s_meta:
            total_units_expected.add(int(s_meta["total_units"]))
        if s_meta.get("project"):
            detected_projects.add(s_meta["project"])
        if s_index in seen_indices:
            raise ValueError(f"duplicate shard index {s_index}")
        seen_indices.add(s_index)

        for arch, a_info in s_data.get("archives", {}).items():
            ref = a_info.get("reference_sha256", "")
            if arch in archive_ref_sha and archive_ref_sha[arch] != ref:
                raise ValueError(f"shards disagree on reference_sha256 for archive {arch}")
            archive_ref_sha[arch] = ref
            if a_info.get("matched") and a_info.get("emitted_sha256"):
                preverified_archives[arch] = dict(a_info)

        unit_keys = s_meta.get("unit_keys")
        if unit_keys is not None and len(unit_keys) != len(c_rows):
            raise ValueError(f"unit_keys length mismatch in shard {s_index}")
        for idx, row in enumerate(c_rows):
            ukey = unit_keys[idx] if unit_keys is not None else f"{s_index:04d}-{idx:06d}"
            merged_entries.append((ukey, eng_dir, row))

    if len(shard_counts) != 1:
        raise ValueError(f"shards disagree on shard_count: {sorted(shard_counts)}")
    shard_count = next(iter(shard_counts))
    if expected_shards is not None and shard_count != expected_shards:
        raise ValueError(f"expected {expected_shards} shards, found shard_count={shard_count}")
    missing_shards = sorted(set(range(shard_count)) - seen_indices)
    if missing_shards:
        raise ValueError(f"missing shard(s) {missing_shards} of {shard_count}")

    if len(detected_projects) > 1:
        raise ValueError(f"shards disagree on project: {sorted(detected_projects)}")
    resolved_project = project or (next(iter(detected_projects)) if detected_projects else None)

    if len(total_units_expected) == 1:
        expected_total = next(iter(total_units_expected))
        if len(merged_entries) != expected_total:
            raise ValueError(
                f"merged unit count {len(merged_entries)} != expected total_units {expected_total}"
            )

    # Restore exact original inventory order via unit_key.
    merged_entries.sort(key=lambda item: item[0])

    # Verify canonical key disjointness across shards.
    canonical_keys = [
        (row.get("canonical_key") or "").strip()
        for _, _, row in merged_entries
        if (row.get("canonical_key") or "").strip()
    ]
    if canonical_keys and len(set(canonical_keys)) != len(canonical_keys):
        dups = [k for k, c in Counter(canonical_keys).items() if c > 1]
        raise ValueError(f"overlapping canonical keys across shards: {dups[:5]}")

    coverage_rows = []
    by_archive = defaultdict(list)
    failures = Counter()
    for ukey, eng_dir, row in merged_entries:
        reason = row.get("reason", "")
        source = row.get("source", "")
        gen_ok = row.get("generated") == "True"
        elab_ok = row.get("elaborated") == "True"
        match_ok = row.get("matched") == "True"
        status = (
            "inventory"
            if not source or not source.endswith(".c")
            else "generate"
            if not gen_ok
            else "elaborate"
            if not elab_ok
            else "compare"
        )
        if reason:
            failures[status, failure_group(reason)] += 1
        ckey = (row.get("canonical_key") or "").strip() or (
            f"{row.get('archive_id') or Path(row['archive']).name}::{row['member']}"
        )
        coverage_rows.append((
            row["archive"],
            row["member"],
            source,
            gen_ok,
            elab_ok,
            match_ok,
            row.get("reference_sha256", ""),
            row.get("emitted_sha256", ""),
            reason,
            row.get("archive_id", ""),
            ckey,
        ))
        by_archive[row["archive"]].append((ukey, eng_dir, row, match_ok))

    archive_results = {}
    archive_counts = {}
    out_dir.mkdir(parents=True, exist_ok=True)
    for i, (archive, entries) in enumerate(by_archive.items()):
        expected = archive_ref_sha[archive]
        result = {"members": len(entries), "reference_sha256": expected, "matched": False}
        all_ok = all(ok for _, _, _, ok in entries)
        if all_ok:
            if archive in preverified_archives and preverified_archives[archive]["members"] == len(entries):
                result["emitted_sha256"] = preverified_archives[archive]["emitted_sha256"]
                result["matched"] = bool(preverified_archives[archive]["matched"])
            else:
                obj_paths = [
                    member_obj_path(eng_dir / ukey, {"member": row["member"], "key": ukey})
                    for ukey, eng_dir, row, _ in entries
                ]
                arch_path = Path(archive)
                if arch_path.is_file() and all(p.is_file() for p in obj_paths):
                    if sha(arch_path.read_bytes()) != expected:
                        raise ValueError(f"reference archive changed during run: {archive}")
                    directory = out_dir / f"archive-{i}"
                    directory.mkdir(exist_ok=True)
                    dest = directory / arch_path.name
                    dest.unlink(missing_ok=True)
                    subprocess.run([ar, "qc", dest, *obj_paths], check=True)
                    subprocess.run([ranlib, dest], check=True)
                    result["emitted_sha256"] = sha(dest.read_bytes())
                    result["matched"] = dest.read_bytes() == arch_path.read_bytes()
        archive_results[archive] = result
        archive_counts[archive] = (sum(1 for _, _, _, ok in entries if ok), len(entries))

    summary, complete = _write_summary_outputs(
        out_dir=out_dir,
        summary_path=summary_path,
        coverage_rows=coverage_rows,
        archive_results=archive_results,
        archive_counts=archive_counts,
        failures=failures,
        engine=engine,
        frontend_tree=frontend_tree,
        project=resolved_project,
        shard_meta=None,
        enforce_thresholds=True,
    )
    if require_complete and not complete:
        raise SystemExit(1)
    return summary, complete


def creates_inventory(args):
    return args.phase in {"run", "inventory"} or (args.phase == "generate" and
            any((args.build, args.source, args.database, args.archive)))


def _make_cache_ctx(args, batch, pins):
    if not getattr(args, "cache_dir", None):
        return None
    dsl_hash = getattr(args, "dsl_hash", None) or st.compute_dsl_hash(ROOT)
    dialect = effective_dialect(args, batch, pins)
    return CacheContext(
        cache_dir=args.cache_dir,
        frontend_rev=batch["frontend_tree"],
        dsl_hash=dsl_hash,
        dialect=dialect,
        hash_mode=getattr(args, "cache_hash_mode", "preprocess"),
    )


def run_phases(args, tree, pins=None):
    pins = pins if pins is not None else tomllib.loads((ROOT / "lakefile.toml").read_text())["pins"]
    if creates_inventory(args):
        batch = inventory(args)
        batch["frontend_tree"] = tree
        save(args.out / "inventory.json", batch)
        if args.phase == "inventory":
            shard_note = ""
            if "shard" in batch:
                s = batch["shard"]
                shard_note = (
                    f" (shard {s['shard_index']}/{s['shard_count']}, "
                    f"total={s['total_units']}, skew={s['load_skew_ratio']:.3f}x)"
                )
            print(f"{len(batch['units'])} members across {len(batch['archive_sha256'])} reference archives{shard_note}")
            return
    else:
        batch = read(args.out / "inventory.json")
        if batch["frontend_tree"] != tree:
            raise ValueError("the frontend changed; start a fresh batch")
        batch = _slice_batch_for_shard(
            batch, getattr(args, "shard_index", 0), getattr(args, "shard_count", 1)
        )
    if args.phase in {"run", "generate"}:
        if (args.out / "units").exists():
            raise ValueError("this inventory already has a generation attempt; start a fresh batch")
        stage(args, batch, "generate", generate, cache_ctx=_make_cache_ctx(args, batch, pins))
    if args.phase in {"run", "emit"}:
        stage(args, batch, "emit", emit, cache_ctx=_make_cache_ctx(args, batch, pins))
    if args.phase in {"run", "compare"}:
        stage(args, batch, "compare", compare)
        complete = report(args, batch)
        if args.require_complete and not complete:
            raise SystemExit(1)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "phase",
        nargs="?",
        choices=["inventory", "run", "generate", "emit", "compare", "merge-shards"],
        help="batch phase to run (defaults to merge-shards when --merge-metrics is supplied)",
    )
    parser.add_argument("--build", type=Path, help="build.json from translation_build.py")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--database", type=Path)
    parser.add_argument("--archive", type=Path, action="append")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--frontend", type=Path, help="pinned c2lean checkout (not required for merge-shards)")
    parser.add_argument("--engine", choices=["frontend", "proof"], default="frontend")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=600, help="seconds per tool invocation")
    parser.add_argument("--ar", default="ar")
    parser.add_argument("--ranlib", default="ranlib")
    parser.add_argument("--export", type=Path, help="copy byte-matched Lean modules to a new directory")
    parser.add_argument("--require-complete", action="store_true", help="fail on incomplete archives")
    parser.add_argument("--shard-index", type=int, default=0, help="0-based shard index K (default 0)")
    parser.add_argument("--shard-count", type=int, default=1, help="total deterministic shard count N (default 1)")
    parser.add_argument("--cache-dir", type=Path, help="optional content-addressed translation cache directory")
    parser.add_argument("--cache-hash-mode", choices=["preprocess", "source"], default="preprocess",
                        help="how to hash C translation units for --cache-dir")
    parser.add_argument("--dialect", help="override dialect tag in content-addressed cache keys")
    parser.add_argument("--dsl-hash", help="override C99 DSL SHA-256 in content-addressed cache keys")
    parser.add_argument("--shard-dir", type=Path, action="append",
                        help="shard result directory or summary.json for merge-shards (repeatable)")
    parser.add_argument("--shards-glob", "--merge-metrics", dest="shards_glob",
                        help="glob pattern matching shard directories or summary.json files for merge-shards")
    parser.add_argument("--expected-shards", type=int, help="require exactly N shards in merge-shards")
    parser.add_argument("--project", help="override logical project name for merge-shards")
    parser.add_argument("--all-engines", action="store_true",
                        help="merge both frontend and proof engines (whichever exist) in merge-shards")
    args = parser.parse_args(argv)

    if args.phase is None:
        if args.shards_glob or args.shard_dir:
            args.phase = "merge-shards"
        else:
            parser.error("the following arguments are required: phase")

    if args.phase == "merge-shards":
        shard_paths = _resolve_shard_inputs(args.shard_dir, args.shards_glob)
        if not shard_paths:
            parser.error("supply --shard-dir or --shards-glob/--merge-metrics matching at least one shard")
        if args.all_engines:
            merged_any = False
            for eng in ("frontend", "proof"):
                present = [p for p in shard_paths if _locate_shard_engine_files(p, eng)[0] is not None]
                if not present:
                    continue
                if len(present) != len(shard_paths):
                    raise ValueError(
                        f"incomplete {eng} shard metrics: found {len(present)}/{len(shard_paths)} shards"
                    )
                merge_shards(
                    present,
                    eng,
                    args.out,
                    project=args.project,
                    expected_shards=args.expected_shards,
                    require_complete=(args.require_complete and eng == "frontend"),
                    ar=args.ar,
                    ranlib=args.ranlib,
                )
                merged_any = True
            if not merged_any:
                raise ValueError("no frontend or proof shard metrics found")
            return
        merge_shards(
            shard_paths,
            args.engine,
            args.out,
            project=args.project,
            expected_shards=args.expected_shards,
            require_complete=args.require_complete,
            ar=args.ar,
            ranlib=args.ranlib,
        )
        return

    if args.frontend is None:
        parser.error("--frontend is required")
    args.out, args.frontend = args.out.resolve(), args.frontend.resolve()
    if args.cache_dir is not None:
        args.cache_dir = args.cache_dir.resolve()
    if min(args.jobs, args.timeout) < 1:
        parser.error("--jobs and --timeout must be positive")
    try:
        _validate_shard_args(args.shard_index, args.shard_count)
    except ValueError as exc:
        parser.error(str(exc))
    if args.phase in {"run", "generate"} and not (args.frontend / "scripts/c2lean.py").is_file():
        parser.error("prepare the pinned frontend with scripts/translation_build.py frontend")
    if args.phase in {"run", "emit"} and args.cache_dir is None and not shutil.which("lake"):
        parser.error("lake is required for Lean elaboration")
    pinned = tomllib.loads((ROOT / "lakefile.toml").read_text())["pins"]
    tree = verify_frontend(args.frontend, pinned)
    if creates_inventory(args):
        args.out.mkdir(parents=True, exist_ok=False)
    elif not (args.out / "inventory.json").is_file():
        parser.error("record a reference inventory first or supply the configured build")
    with (args.out / ".batch.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            parser.error("another phase is writing this batch")
        run_phases(args, tree, pins=pinned)


if __name__ == "__main__":
    main()
