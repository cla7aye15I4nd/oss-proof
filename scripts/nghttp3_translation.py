"""Generate, elaborate, and compare the scalar nghttp3 translations in separate phases."""

import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys


def database(build, source):
    units = {}
    for entry in json.loads((build / "compile_commands.json").read_text()):
        path = Path(entry["file"])
        name = path.relative_to(source)
        argv = entry.get("arguments") or shlex.split(entry["command"])
        if name in units or argv.count(str(path)) != 1 or "-c" not in argv:
            raise ValueError(f"unexpected compile command for {name}")
        units[name] = (Path(entry["directory"]), argv)
    if not units:
        raise ValueError("empty CMake compile database")
    return units


def generate(source, build, frontend, out, jobs):
    def translate(item):
        unit, (cwd, command) = item
        path = source / unit
        flags = command[1:].copy()
        i = flags.index("-o")
        del flags[i:i + 2]
        flags.remove("-c")
        flags.remove(str(path))
        dest = out / "models" / (str(unit) + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        index = out / "index" / (str(unit) + ".json")
        index.parent.mkdir(parents=True, exist_ok=True)
        # Each module is elaborated independently, retaining the header definitions active in its TU.
        namespace = "Nghttp3." + unit.stem.removeprefix("nghttp3_").title().replace("_", "")
        subprocess.run([sys.executable, frontend / "scripts/c2lean.py", "--self-contained", "--project-headers", source,
                        "--function-index", index,
                        "--clang", command[0], "--namespace", namespace, "--tu", "sourceTU",
                        "--c-name", str(unit), "--out", dest, path, "--", *flags], cwd=cwd, check=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(translate, database(build, source).items()))


def emit(frontend, out, jobs):
    models = out / "models"
    paths = sorted(models.rglob("*.c.lean"))
    if not paths:
        raise ValueError("no Lean translation units")
    subprocess.run(["lake", "build", "--wfail", "C99.DSL", "C99.EmitC"], cwd=frontend, check=True)

    def elaborate(path):
        unit = path.relative_to(models).with_suffix("")
        runner = out / "runners" / path.relative_to(models)
        dest = out / "emitted" / unit
        runner.parent.mkdir(parents=True, exist_ok=True)
        dest.parent.mkdir(parents=True, exist_ok=True)
        text = path.read_text()
        namespace = re.search(r"^namespace (\S+)$", text, re.M)[1]
        declaration = re.search(r"^c_tu_begin (\S+)", text, re.M)[1]
        expected = json.loads((out / "index" / (str(unit) + ".json")).read_text())
        local_names = [name for origin, name, _, _ in expected if origin == str(unit)]
        names_file = runner.with_suffix(".functions")
        tu = f"{namespace}.{declaration}"
        # Preserve the header context of static inline definitions. Each include's contents
        # come from the very same Lean top-level item as the unit's operational model.
        runner.write_text("import C99.EmitC\n" + text + f"""
#eval show IO Unit from do
  let dest : System.FilePath := {json.dumps(str(dest), ensure_ascii=False)}
  let localNames : List String := {json.dumps(local_names, ensure_ascii=False)}
  let items ← {tu}.items.mapM fun item => do
    if let C99.TopItem.fnDef fn := item then
      if fn.linkage == .staticInline && !localNames.contains fn.name then
        let header := "{unit.name}." ++ fn.name ++ ".h"
        IO.FS.writeFile (dest.parent.get! / header) (C99.EmitC.emitTopItem item ++ "\\n")
        return C99.TopItem.includeLocal header
    return item
  IO.FS.writeFile dest (C99.EmitC.emitTU {{ {tu} with items := items }})
  IO.FS.writeFile {json.dumps(str(names_file), ensure_ascii=False)}
    (String.intercalate "\\n" ({tu}.items.filterMap fun | .fnDef fn => some fn.name | _ => none))
""")
        subprocess.run(["lake", "env", "lean", "-j", "1", "-DwarningAsError=true", runner],
                       cwd=frontend, check=True)
        model_names = names_file.read_text().splitlines()
        names = set(model_names)
        source_names = [name for _, name, _, _ in expected]
        if len(names) != len(model_names) or len(set(source_names)) != len(source_names):
            raise ValueError(f"duplicate definitions inside {unit}")
        missing = sorted(set(source_names) - names)
        if missing:
            raise ValueError(f"{unit} has missing Lean function bodies: {missing}")
        return [(unit, *row) for row in expected]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rows = [row for unit_rows in pool.map(elaborate, paths) for row in unit_rows]
    with (out / "functions.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["translation_unit", "definition_file", "function", "storage_class", "inline"])
        writer.writerows(rows)
    print(f"{len(rows)} translation-unit/function instances have Lean bodies")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compare(source, build, out, jobs):
    units = database(build, source)
    emitted = out / "emitted"
    if set(units) != {p.relative_to(emitted) for p in emitted.rglob("*.c")}:
        raise ValueError("emitted files differ from the complete static target")
    archive = build / "lib/libnghttp3.a"
    members = subprocess.check_output(["ar", "t", archive], text=True).splitlines()
    if sorted(members) != sorted(unit.name + ".o" for unit in units) or len(set(members)) != len(members):
        raise ValueError("reference archive differs from the compile database")

    def compile_unit(item):
        unit, (cwd, original) = item
        obj = out / "objects" / (str(unit) + ".o")
        obj.parent.mkdir(parents=True, exist_ok=True)
        command = original.copy()
        i = command.index("-o") + 1
        reference = cwd / command[i]
        command[i] = str(obj)
        command[command.index(str(source / unit))] = str(emitted / unit)
        command.append(f"-ffile-prefix-map={emitted}=/src")
        log = obj.with_suffix(".log")
        with log.open("w") as stream:
            result = subprocess.run(command, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT)
        diagnostics = log.read_text()
        if result.returncode:
            raise RuntimeError(f"compiling {unit} failed, see {log}")
        return unit, reference, obj, diagnostics.count("warning:")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rows = list(pool.map(compile_unit, units.items()))
    manifest = ["file\treference_sha256\temitted_sha256\tclang_warnings"]
    objects = {}
    for unit, reference, obj, warnings in rows:
        manifest.append(f"{unit}\t{digest(reference)}\t{digest(obj)}\t{warnings}")
        objects[obj.name] = obj
    produced = out / "libnghttp3.a"
    produced.unlink(missing_ok=True)
    subprocess.run(["ar", "qc", produced, *(objects[m] for m in members)], check=True)
    subprocess.run(["ranlib", produced], check=True)
    manifest.append(f"libnghttp3.a\t{digest(archive)}\t{digest(produced)}\t0")
    (out / "objects.tsv").write_text("\n".join(manifest) + "\n")
    if any(ref.read_bytes() != obj.read_bytes() for _, ref, obj, _ in rows) or archive.read_bytes() != produced.read_bytes():
        raise ValueError(f"object or archive mismatch, see {out / 'objects.tsv'}")
    print(f"{len(rows)}/{len(members)} objects and libnghttp3.a byte-identical. SHA-256 {digest(produced)}")
    warnings = sum(row[3] for row in rows)
    if warnings:
        raise ValueError(f"{warnings} Clang warnings, see the per-object diagnostics under {out / 'objects'}")
    print("Expanded C compiled without warnings.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="phase", required=True)
    for phase in ("generate", "emit", "compare"):
        p = sub.add_parser(phase)
        for name in (("source", "build") if phase != "emit" else ()):
            p.add_argument(name, type=Path)
        if phase != "compare":
            p.add_argument("frontend", type=Path)
        p.add_argument("out", type=Path)
        p.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    if args.phase == "generate":
        generate(args.source.resolve(), args.build.resolve(), args.frontend.resolve(), args.out.resolve(), args.jobs)
    elif args.phase == "emit":
        emit(args.frontend.resolve(), args.out.resolve(), args.jobs)
    else:
        compare(args.source.resolve(), args.build.resolve(), args.out.resolve(), args.jobs)


if __name__ == "__main__":
    main()
