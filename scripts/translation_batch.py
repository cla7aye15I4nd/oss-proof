"""Translate the actual members of static archives from a Clang compilation database."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import fcntl
import hashlib
import html
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tomllib

from translation_build import verify_frontend
from translation_elf import difference

ROOT = Path(__file__).resolve().parents[1]


def read(path):
    return json.loads(path.read_text())


def save(path, value):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")
    tmp.replace(path)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def commands(database):
    result = defaultdict(list)
    for entry in read(database):
        cwd = Path(entry["directory"])
        src = (cwd / entry["file"]).resolve()
        argv = entry.get("arguments") or shlex.split(entry["command"])
        if "-c" not in argv:
            continue
        if "-o" in argv:
            output = argv[argv.index("-o") + 1]
        else:
            output = entry.get("output", src.with_suffix(".o").name)
            joined = next((a[2:] for a in argv if a.startswith("-o") and a.endswith(".o")), None)
            if joined:
                output = joined
        obj = (cwd / output).resolve()
        result[obj.name].append((obj, str(src), str(cwd), argv))
    return result


def archive_ids(archives, source, build):
    """Stable archive paths even when a round uses a new checkout or build directory."""
    roots = (("source", source.absolute()), ("build", build.absolute()))
    external = [Path(p).absolute() for p in archives
                if not any(Path(p).absolute().is_relative_to(root) for _, root in roots)]
    if external:
        roots += (("external", Path(os.path.commonpath([p.parent for p in external]))),)
    identifiers = {}
    for archive in archives:
        path = Path(archive).absolute()
        prefix, root = next((prefix, root) for prefix, root in roots if path.is_relative_to(root))
        identifiers[archive] = str(Path(prefix) / path.relative_to(root))
    if len(set(identifiers.values())) != len(archives):
        raise ValueError("two archives have the same logical path")
    return identifiers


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
    if not archives or len(archives) != len(set(archives)):
        raise ValueError("expected distinct reference archives")
    database = Path(build["database"])
    entries = commands(database)
    source = Path(build["source"])
    ids = archive_ids(archives, source, database.parent)
    units = []
    for lib, archive in enumerate(archives):
        members = subprocess.check_output([args.ar, "t", archive], text=True).splitlines()
        members = [m for m in members if not m.startswith("__.SYMDEF")]
        if not members:
            raise ValueError(f"empty archive: {archive}")
        counts = Counter(members)
        # Large libraries contain thousands of members. Extract a safe, flat archive
        # once, and retain the exact reference bytes for both printer runs.
        flat = all(Path(m).name == m and m not in {".", ".."} for m in members)
        snapshot = args.out / "references" / str(lib)
        if flat:
            snapshot.mkdir(parents=True)
            subprocess.run([args.ar, "x", Path(archive).resolve()], cwd=snapshot, check=True)
        for member in members:
            key = f"{lib:02d}-{len(units):05d}"
            row = dict(key=key, archive=archive, archive_id=ids[archive], member=member)
            units.append(row)
            if Path(member).name != member or member in {".", ".."} or counts[member] != 1:
                row["issue"] = "ambiguous or non-basename archive member"
                continue
            if flat:
                row["snapshot"] = str((snapshot / member).relative_to(args.out))
                reference = (snapshot / member).read_bytes()
            else:
                reference = subprocess.check_output([args.ar, "p", archive, member])
            row["reference_sha256"] = sha(reference)
            matches = [e for e in entries[member] if e[0].is_file() and e[0].read_bytes() == reference]
            if len(matches) != 1:
                row["issue"] = "ambiguous compile command" if matches else "no matching built object in database"
                continue
            _, src, cwd, argv = matches[0]
            row.update(file=src, cwd=cwd, command=argv)
            path = Path(src)
            if path.is_relative_to(source):
                row["unit"] = str(path.relative_to(source))
            elif path.is_relative_to(database.parent):
                row["unit"] = str(Path("generated") / path.relative_to(database.parent))
            else:
                row["issue"] = "source outside source and build trees"
            if path.suffix != ".c":
                row["issue"] = f"unsupported source language ({path.suffix})"
    return dict(build=build, units=units, archive_sha256={p: sha(Path(p).read_bytes()) for p in archives})


def compiler_args(row):
    cwd = Path(row["cwd"])
    argv = iter(row["command"])
    cc = next(argv)
    if Path(cc).name in {"ccache", "sccache"}:
        cc = next(argv)
    flags = []
    inputs = []
    for arg in argv:
        if arg in {"-o", "-MF", "-MT", "-MQ", "-MJ", "-serialize-diagnostics", "--serialize-diagnostics"}:
            next(argv)
        elif arg in {"-c", "-MD", "-MMD", "-MP"} or arg.startswith(("-MF", "-MT", "-MQ", "-MJ", "-Wp,-MD,", "-Wp,-MMD,")):
            continue
        elif arg.startswith("-o") and arg.endswith(".o"):
            continue
        elif arg.startswith("@"):
            raise ValueError("expand compiler response files in the compilation database")
        elif not arg.startswith("-") and (cwd / arg).resolve() == Path(row["file"]):
            inputs.append(arg)
        else:
            flags.append(arg)
    if len(inputs) != 1:
        raise ValueError("cannot identify exactly one C input in the compile command")
    return cc, flags, inputs[0]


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
    key = json.dumps([project, lib, row["key"].split("-")[0], row["member"], row["unit"]]).encode()
    stem = re.sub(r"[^A-Za-z0-9]", "_", Path(row["unit"]).stem)
    return f"AutoTranslation.TU_{stem}_{sha(key)[:16]}"


def generate(args, batch, row, work):
    if "issue" in row:
        return dict(generated=False, reason=row["issue"])
    cc, flags, original_input = compiler_args(row)
    model = work / (Path(row["file"]).name + ".lean")
    cmd = [sys.executable, args.frontend / "scripts/c2lean.py", "--self-contained",
           "--project-headers", batch["build"]["source"], "--generated-headers",
           Path(batch["build"]["database"]).parent, "--function-index", work / "index.json",
           "--clang", cc, "--namespace", namespace(batch, row), "--tu", "sourceTU",
           "--c-name", row["unit"], "--out", model, original_input, "--", *flags]
    error = invoke(cmd, row["cwd"], work / "generate.log", args.timeout)
    if not error:
        indexed = read(work / "index.json")
        return dict(generated=True, functions=len(indexed))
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


def emit(args, batch, row, work):
    parent = args.out / "units" / row["key"]
    generated = read(parent / "generate.json")
    if "reason" in generated:
        return dict(elaborated=False, reason=generated["reason"])
    filename = Path(row["file"]).name
    model = (parent / (filename + ".lean")).read_text()
    ns = namespace(batch, row)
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
    (work / (filename + ".lean")).write_text(model)
    index = read(parent / "index.json")
    local = [name for origin, name, _, _ in index if origin == row["unit"]]
    dest = work / filename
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
    return dict(elaborated=not issue, **({"reason": issue} if issue else {}))


def compare(args, batch, row, work):
    (work / "object-diff.json").unlink(missing_ok=True)
    emitted = read(work / "emit.json")
    if not emitted["elaborated"]:
        return dict(matched=False, reason=emitted["reason"])
    cc, flags, _ = compiler_args(row)
    dest = work / Path(row["file"]).name
    obj = work / row["member"]
    obj.unlink(missing_ok=True)
    cmd = [cc, *flags, "-Werror", "-c", dest, "-o", obj]
    error = invoke(cmd, row["cwd"], work / "compile.log", args.timeout)
    if error:
        return dict(matched=False, reason=error)
    produced = obj.read_bytes()
    reference = ((args.out / row["snapshot"]).read_bytes() if "snapshot" in row else
                 subprocess.check_output([args.ar, "p", row["archive"], row["member"]]))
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


def stage(args, batch, name, function):
    dest = args.out / ("units" if name == "generate" else args.engine)
    if name in {"emit", "compare"}:
        dest.mkdir(parents=True, exist_ok=True)
        for old in ["summary.json", "summary.md", "coverage.tsv"]:
            (dest / old).unlink(missing_ok=True)
    if name == "emit":
        project = ROOT if args.engine == "proof" else args.frontend
        # Several roadmap projects can share one frontend/proof workspace. Serialize only
        # Lake's shared build graph; their reference builds and translation workers stay parallel.
        lock_dir = project / ".lake"
        lock_dir.mkdir(parents=True, exist_ok=True)
        with (lock_dir / "translation-emit-build.lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            subprocess.run(["lake", "build", "--wfail", "C99.DSL", "C99.EmitC"],
                           cwd=project, check=True)

    def process(row):
        work = dest / row["key"]
        work.mkdir(parents=True, exist_ok=True)
        artifact = work / (name + ".json")
        artifact.unlink(missing_ok=True)
        if name == "emit":
            (work / "compare.json").unlink(missing_ok=True)
        try:
            result = function(args, batch, row, work)
        except ValueError as e:
            result = {dict(generate="generated", emit="elaborated", compare="matched")[name]: False,
                      "reason": str(e)}
        save(artifact, result)
        print(f"{name}: {row['member']}: {result.get('reason', 'ok')}", flush=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(process, batch["units"]))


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


def report(args, batch):
    base = args.out / args.engine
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
        results.append((unit["archive"], unit["member"], unit.get("unit", ""), gen["generated"],
                        elab["elaborated"], cmp["matched"], unit.get("reference_sha256", ""),
                        cmp.get("emitted_sha256", ""), reason, unit.get("archive_id", "")))
        by_archive[unit["archive"]].append((unit, cmp["matched"], work))
    with (base / "coverage.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["archive", "member", "source", "generated", "elaborated", "matched",
                         "reference_sha256", "emitted_sha256", "reason", "archive_id"])
        writer.writerows(results)
    archive_results = {}
    for i, (archive, rows) in enumerate(by_archive.items()):
        expected = batch["archive_sha256"][archive]
        if sha(Path(archive).read_bytes()) != expected:
            raise ValueError(f"reference archive changed during run: {archive}")
        result = {"members": len(rows), "reference_sha256": expected, "matched": False}
        if all(ok for _, ok, _ in rows):
            directory = base / f"archive-{i}"
            directory.mkdir(exist_ok=True)
            dest = directory / Path(archive).name
            dest.unlink(missing_ok=True)
            subprocess.run([args.ar, "qc", dest, *(w / u["member"] for u, _, w in rows)], check=True)
            subprocess.run([args.ranlib, dest], check=True)
            result["emitted_sha256"] = sha(dest.read_bytes())
            result["matched"] = dest.read_bytes() == Path(archive).read_bytes()
        archive_results[archive] = result
    totals = {key: sum(row[i] for row in results) for i, key in enumerate(("generated", "elaborated", "matched"), 3)}
    project = batch["build"].get("project")
    presets = tomllib.loads((ROOT / "lakefile.toml").read_text())["translation"]
    expected_members = presets.get(project, {}).get("expected-members", {}).get(args.engine, [])
    matched_members = {f"{Path(r[0]).name}/{r[1]}" for r in results if r[5]}
    missing_expected = sorted(set(expected_members) - matched_members)
    minimum = presets.get(project, {}).get("minimum-object-percent", 0) if args.engine == "frontend" else 0
    below_minimum = totals["matched"] * 100 < minimum * len(results)
    summary = dict(minimum_object_percent=minimum, missing_expected=missing_expected, engine=args.engine, frontend_tree=batch["frontend_tree"], total=len(results), **totals, archives=archive_results,
                   failures=[dict(stage=s, reason=r, count=n) for (s, r), n in failures.most_common()])
    save(base / "summary.json", summary)
    text = (f"**{args.engine}**: {totals['generated']}/{len(results)} generated, "
            f"{totals['elaborated']} elaborated, {totals['matched']} byte-identical objects, "
            f"{sum(r['matched'] for r in archive_results.values())}/{len(archive_results)} byte-identical archives.")
    lines = [text, "", "| Archive | Matched objects | Complete archive |", "| --- | ---: | --- |"]
    for lib, rows in by_archive.items():
        label = "yes" if archive_results[lib]["matched"] else "no"
        lines.append(f"| {html.escape(Path(lib).name)} | {sum(ok for _, ok, _ in rows)}/{len(rows)} | {label} |")
    if failures:
        lines.extend(["", "| Stage | Most frequent diagnostics | Members |", "| --- | --- | ---: |"])
        for (stage_name, reason), n in failures.most_common(10):
            safe = html.escape(reason).replace("|", "&#124;")
            lines.append(f"| {stage_name} | {safe} | {n} |")
    if missing_expected:
        lines.append("\nPreviously matched members requiring review: " + ", ".join(missing_expected))
    if below_minimum:
        lines.append(f"\nObject coverage is below the registered {minimum}% threshold.")
    (base / "summary.md").write_text("\n".join(lines) + "\n")
    print(text)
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
                    root = root / "variants" / unit["member"]
                target = root / "Code" / (unit["unit"] + ".lean")
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(work / name, target)
    if missing_expected:
        raise SystemExit("Previously matched members lost: " + ", ".join(missing_expected))
    if below_minimum:
        raise SystemExit(f"Object coverage below {minimum}%: {totals['matched']}/{len(results)}")
    return all(r["matched"] for r in archive_results.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=["inventory", "run", "generate", "emit", "compare"])
    parser.add_argument("--build", type=Path, help="build.json from translation_build.py")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--database", type=Path)
    parser.add_argument("--archive", type=Path, action="append")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--frontend", required=True, type=Path)
    parser.add_argument("--engine", choices=["frontend", "proof"], default="frontend")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=600, help="seconds per tool invocation")
    parser.add_argument("--ar", default="ar")
    parser.add_argument("--ranlib", default="ranlib")
    parser.add_argument("--export", type=Path, help="copy byte-matched Lean modules to a new directory")
    parser.add_argument("--require-complete", action="store_true", help="fail on incomplete archives")
    args = parser.parse_args()
    args.out, args.frontend = args.out.resolve(), args.frontend.resolve()
    if min(args.jobs, args.timeout) < 1:
        parser.error("--jobs and --timeout must be positive")
    if args.phase in {"run", "generate"} and not (args.frontend / "scripts/c2lean.py").is_file():
        parser.error("prepare the pinned frontend with scripts/translation_build.py frontend")
    if args.phase in {"run", "emit"} and not shutil.which("lake"):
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
        run_phases(args, tree)


def creates_inventory(args):
    return args.phase in {"run", "inventory"} or (args.phase == "generate" and
            any((args.build, args.source, args.database, args.archive)))


def run_phases(args, tree):
    if creates_inventory(args):
        batch = inventory(args)
        batch["frontend_tree"] = tree
        save(args.out / "inventory.json", batch)
        if args.phase == "inventory":
            print(f"{len(batch['units'])} members across {len(batch['archive_sha256'])} reference archives")
            return
    else:
        batch = read(args.out / "inventory.json")
        if batch["frontend_tree"] != tree:
            raise ValueError("the frontend changed; start a fresh batch")
    if args.phase in {"run", "generate"}:
        if (args.out / "units").exists():
            raise ValueError("this inventory already has a generation attempt; start a fresh batch")
        stage(args, batch, "generate", generate)
    if args.phase in {"run", "emit"}:
        stage(args, batch, "emit", emit)
    if args.phase in {"run", "compare"}:
        stage(args, batch, "compare", compare)
        complete = report(args, batch)
        if args.require_complete and not complete:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
