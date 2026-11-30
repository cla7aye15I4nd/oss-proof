#!/usr/bin/env python3
"""Import or reproduce one configured upstream C unit, including object verification."""
import argparse
import fcntl
import hashlib
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import shutil
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SWEEP = runpy.run_path(str(ROOT / "scripts/translate-sweep.py"))
CODE = runpy.run_path(str(ROOT / "scripts/project-code.py"))
LAKE = os.environ.get("LAKE") or shutil.which("lake") or str(Path.home() / ".elan/bin/lake")


def git(src, *args, **kw):
    return subprocess.run(["git", "-C", src, *args], check=True, capture_output=True, **kw)


def pinned_tree(src, pin, patches, work):
    """Compare the index obtained from the exact pin and the ordered mbox patches."""
    env = dict(os.environ, GIT_INDEX_FILE=str(work / "pin.index"))
    git(src, "read-tree", pin, env=env)
    for i, patch in enumerate(p for p in patches if p != "-"):
        messages = work / f"series{i}"
        messages.mkdir()
        git(src, "mailsplit", "-o" + str(messages), str(ROOT / patch))
        for msg in sorted(messages.iterdir()):
            diff = work / "change.diff"
            git(src, "mailinfo", str(work / "message"), str(diff), input=msg.read_bytes())
            git(src, "apply", "--cached", "--whitespace=nowarn", str(diff), env=env)
    expected = git(src, "write-tree", env=env).stdout
    if git(src, "rev-parse", "HEAD^{tree}").stdout != expected:
        raise ValueError(f"{src} does not match the pin with its patches")
    git(src, "diff", "--quiet", "HEAD", "--")


# Column-zero braces delimit functions in c2lean's rendered DSL. A declaration can carry
# Lean contract clauses between its C signature and opening brace.
FUNCTION = re.compile(r"^(?P<attr>#\[(?:unproved|proved[^\]]*)\]\n)?"
                      r"(?P<sig>c_fn [^\n{]*?\b(?P<name>\w+)\([^\n{]*\))"
                      r"(?:[ \t]*|\n(?:(?!^c_fn ).)*?^)(?P<body>\{[^\n]*\n.*?^\})", re.M | re.S)


def region(text, ns):
    before, marker, rest = text.partition("namespace " + ns + "\n")
    if not marker:
        raise ValueError(f"missing translation namespace {ns}")
    content, end, after = rest.partition("\nend " + ns + "\n")
    if not end:
        raise ValueError(f"missing end of translation namespace {ns}")
    return before + marker, content, end + after


def decorate(raw, tu):
    def binding(m):
        return m[0] + f"\n\nabbrev «{m['name']}» := {tu}_fn_{m['name']}"
    matches = list(FUNCTION.finditer(raw))
    if len(matches) != len(re.findall(r"^c_fn ", raw, re.M)):
        raise ValueError("unrecognized generated function format")
    return FUNCTION.sub(binding, raw)


def canonical(identity, generated, ns, tu, old):
    fresh = identity + generated.replace("import C99.DSL\n", "import C99.DSL.Code\nimport C99.DSL\n", 1)
    first, new, last = region(fresh, ns)
    if old is None:
        return first + decorate(new, tu) + last
    prefix, current, suffix = region(old, ns)
    # Rebuild function bodies by C symbol. Keeping the existing declaration in place preserves
    # inline specifications, proof annotations and all adjacent Lean definitions verbatim.
    updated = {m["name"]: m for m in FUNCTION.finditer(new)}
    previous = list(FUNCTION.finditer(current))
    if len(previous) != len(re.findall(r"^c_fn ", current, re.M)):
        raise ValueError("unrecognized function syntax in canonical Code")
    def replace_body(m):
        fresh_fn = updated.get(m["name"])
        if fresh_fn is None or fresh_fn["sig"] != m["sig"]:
            raise ValueError(f"review the changed declaration of {m['name']} in {ns}")
        return m[0][:m.start("body") - m.start()] + fresh_fn["body"]
    candidate = FUNCTION.sub(replace_body, current)
    if set(updated) != {m["name"] for m in previous}:
        raise ValueError(f"function set changed in {ns}; reconcile its public entries")
    return prefix + candidate + suffix


def unit_stem(source, identity, directory):
    words = re.findall(r"[a-zA-Z0-9]+", source.stem)
    stem = "".join(word[:1].upper() + word[1:] for word in words)
    if not stem[:1].isalpha():
        stem = "Unit" + stem
    if (directory / (stem + ".lean")).exists():
        stem += "_" + hashlib.sha256(identity.encode()).hexdigest()[:10]
    return stem


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("group", choices=sorted(SWEEP["LIBS"]))
    ap.add_argument("source", help="source path relative to the pinned upstream repository")
    ap.add_argument("--module", help="short Lean module name for a new unit")
    ap.add_argument("--check", action="store_true", help="check the committed translation without writing")
    args = ap.parse_args()
    repo, globs, default_flags = SWEEP["LIBS"][args.group]
    project, = [p for p in CODE["PROJECTS"].iterdir() if p.is_dir() and p.name.lower() == repo]
    src = ROOT / "upstream" / repo
    source = src / args.source
    if Path(args.source).is_absolute() or ".." in Path(args.source).parts or not source.is_file():
        ap.error("expected a source in the pinned upstream tree")
    if not source.resolve().is_relative_to(src.resolve()):
        ap.error("source path escapes the upstream checkout")
    git(src, "ls-files", "--error-unmatch", "--", args.source)
    if str(source) not in SWEEP["lib_files"](str(src), globs):
        ap.error("file is outside this configured build group; prepare the build inputs or add its configuration")
    flags = SWEEP["FILE_FLAGS"].get((args.group, args.source), default_flags)
    identity = f"-- upstream-unit: {args.group} {args.source}\n"
    # Serialize updates to the shared aggregate file even from separate invocations.
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    with (build / (project.name + ".code.lock")).open("a") as lock, tempfile.TemporaryDirectory(dir=build) as temp:
        fcntl.flock(lock, fcntl.LOCK_EX)
        work = Path(temp)
        row = subprocess.check_output(["python3", "-IB", str(ROOT / "scripts/upstreams.py"), "pins"], cwd=ROOT, text=True)
        _, pin, _, *patches = next(x.split("\t") for x in row.splitlines() if x.startswith(repo+"\t"))
        pinned_tree(src, pin, patches, work)
        existing = [f for f in (project / "Code").rglob("*.lean") if f.read_text().startswith(identity)]
        if len(existing) > 1:
            ap.error("duplicate registered source")
        directory = CODE["code_directory"](project, args.source)
        default = unit_stem(source, identity, directory)
        name = args.module or (existing[0].stem if existing else default)
        if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", name):
            ap.error("invalid module name")
        target = directory / (name + ".lean")
        if (existing and existing != [target]) or (target.exists() and target not in existing):
            ap.error("conflicting module or source identity")
        if any(f.read_text().startswith(f"-- reviewed-unit: {args.group} {args.source}\n")
               for f in (project / "Code").rglob("*.lean")):
            ap.error("this unit already has a reviewed translation")
        if args.check and not existing:
            ap.error("no registered translation")
        ns = CODE["module_name"](target)
        old = target.read_text() if target.exists() else None
        tu = re.search(r"^c_tu_begin (\w+) ", old, re.M)[1] if old else "sourceTU"
        generated = work / (name + ".lean")
        subprocess.run([sys.executable, "-IB", str(ROOT / "scripts/c2lean.py"), str(source),
                        "--clang", os.environ.get("CLANG", "/usr/bin/clang"), "--namespace", ns,
                        "--tu", tu, "--c-name", source.name, "--out", str(generated), "--self-contained",
                        *SWEEP["GENERATOR_FLAGS"].get(args.group, []), "--",
                        *SWEEP["BASE"], *flags], cwd=src, check=True)
        c_out = str(work / source.name)
        ok, why = SWEEP["lean_check"](str(generated), ns, tu, c_out)
        if not ok:
            raise ValueError(why)
        ok, why = SWEEP["obj_check"](c_out, str(source), str(src), flags)
        if not ok:
            raise ValueError(why)
        raw = generated.read_text()
        text = canonical(identity, raw, ns, tu, old)
        if args.check and old != text:
            raise ValueError(f"{target}: upstream function bodies differ")
        if not CODE["refresh"](project, True):
            raise ValueError("refresh the project Code index first")
        if old is not None and text != old and git(ROOT, "status", "--porcelain", "--", str(target)).stdout:
            raise ValueError(f"local changes in {target}")
        index = project / "Code.lean"
        index_before = index.read_bytes()
        try:
            if old != text:
                target.parent.mkdir(parents=True, exist_ok=True)
                generated.write_text(text)
                os.replace(generated, target)
                CODE["refresh"](project)
            module = (project.name + ".Safety") if old != text else ns
            subprocess.run([LAKE, "build", "--wfail", "+" + module], cwd=ROOT, check=True)
            # Type-check the public Code against the complete regenerated AST, including globals,
            # types, linkage and declaration order. A mismatch leaves the reviewed file intact.
            audit_ns = "GeneratedUnitCheck"
            audit = generated.parent / "Compare.lean"
            pre, inner, end = region(raw, ns)
            audit.write_text("import " + ns + "\n" + pre.replace("namespace " + ns + "\n", "namespace " + audit_ns + "\n") +
                             inner + end.replace("\nend " + ns + "\n", "\nend " + audit_ns + "\n", 1) +
                             f"\nexample : {ns}.{tu} = {audit_ns}.{tu} := rfl\n")
            subprocess.run([LAKE, "env", "lean", str(audit)], cwd=ROOT, check=True)
        except BaseException:
            if old != text:
                if old is None:
                    target.unlink(missing_ok=True)
                else:
                    target.write_text(old)
                index.write_bytes(index_before)
            raise
        print(f"{project.name} {args.source}: Lean checked, object identical, {target.relative_to(ROOT)}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.CalledProcessError) as err:
        sys.exit(str(err) + ("\n" + err.stderr.decode(errors="replace") if getattr(err, "stderr", None) else ""))
