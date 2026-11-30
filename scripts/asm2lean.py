#!/usr/bin/env python3
"""Translate an x86-64 .S file to typed GAS statements and compare assembled objects."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
IDENT = r"[A-Za-z_.$][A-Za-z_.$0-9]*"


def register_names():
    rows = [("rax", "eax", "ax", "al"), ("rbx", "ebx", "bx", "bl"), ("rcx", "ecx", "cx", "cl"),
            ("rdx", "edx", "dx", "dl"), ("rsi", "esi", "si", "sil"), ("rdi", "edi", "di", "dil"),
            ("rbp", "ebp", "bp", "bpl"), ("rsp", "esp", "sp", "spl")]
    rows.extend((f"r{i}", f"r{i}d", f"r{i}w", f"r{i}b") for i in range(8, 16))
    return {name: (row[0], width) for row in rows for name, width in zip(row, ("qword", "dword", "word", "byte"))}


REGS = register_names()


def address_reg(name):
    base, width = REGS[name]
    if width != "qword":
        raise ValueError(f"unsupported address register {name}")
    return base


def integer(value):
    number = int(value, 0)
    return str(number) if number >= 0 else f"({number})"


def operand(raw):
    value = raw.strip()
    if value.startswith("%"):
        base, width = REGS[value[1:]]
        return f".reg .{base} .{width}"
    if value.startswith("$"):
        return ".immediate " + integer(value[1:])
    if re.fullmatch(IDENT, value):
        return ".label " + json.dumps(value)
    match = re.fullmatch(r"(-?(?:0x[0-9a-fA-F]+|\d+))?\((?:%(\w+))?(?:,%(\w+)(?:,([1248]))?)?\)", value)
    if not match:
        raise ValueError(f"unsupported x86 operand {value!r}")
    disp, base, index, scale = match.groups()
    if not base and not index:
        raise ValueError(f"empty address {value!r}")
    b = f"(some .{address_reg(base)})" if base else "none"
    factor = {None: "one", "1": "one", "2": "two", "4": "four", "8": "eight"}[scale]
    i = f"(some (.{address_reg(index)}, .{factor}))" if index else "none"
    return f".memory {integer(disp or '0')} {b} {i}"


def statement(line):
    if line == ".text":
        return ".text"
    if line.endswith(":") and re.fullmatch(IDENT, line[:-1]):
        return ".label " + json.dumps(line[:-1])
    parts = line.split(None, 1)
    op, args = parts[0], parts[1] if len(parts) == 2 else ""
    if op == ".globl" and re.fullmatch(IDENT, args):
        return ".global " + json.dumps(args)
    if op == ".p2align" and args.isdecimal():
        return ".p2align " + args
    if not re.fullmatch(r"[a-z][a-z0-9]*", op):
        raise ValueError(f"unsupported assembly statement {line!r}")
    # In LLVM's normalized AT&T syntax, only an addressing tuple contains nested commas.
    operands = [operand(x) for x in re.split(r",(?![^()]*\))", args)] if args else []
    return f".instr .{op} [{', '.join(operands)}]"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("--namespace", required=True)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--check", action="store_true")
    p.add_argument("--target", default="x86_64-unknown-linux-gnu")
    p.add_argument("flags", nargs="*")
    args = p.parse_intermixed_args()
    if not re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", args.namespace):
        p.error("invalid Lean namespace")
    clang = os.environ.get("CLANG", "clang")
    mc = os.environ.get("LLVM_MC", "llvm-mc")
    lake = os.environ.get("LAKE") or shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    flags = ["--target=" + args.target, *args.flags]
    source = args.source.resolve()
    preprocessed = subprocess.check_output([clang, *flags, "-E", "-P", "-x", "assembler-with-cpp", source])
    asm = subprocess.check_output([mc, "-triple", args.target, "-filetype=asm"], input=preprocessed).decode()
    lines = [line.split("#", 1)[0].strip() for line in asm.splitlines()]
    body = ",\n".join("  " + statement(line) for line in lines if line)
    tree = Path(subprocess.check_output(["git", "-C", source.parent, "rev-parse", "--show-toplevel"], text=True).strip())
    rel = source.relative_to(tree).as_posix()
    module = f"-- upstream-asm: {rel}\nimport X86_64.Gas\n\nnamespace {args.namespace}\n\ndef program : List X86_64.Gas.Statement := [\n{body}\n]\n\nend {args.namespace}\n"
    if args.check and (not args.out.exists() or args.out.read_text() != module):
        p.error(f"translation differs: {args.out}")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        emitted = work / source.with_suffix(".s").name
        driver = work / "Emit.lean"
        driver.write_text(module + f"\n#eval IO.FS.writeFile {json.dumps(str(emitted))} (X86_64.Gas.emit {args.namespace}.program)\n")
        subprocess.run([lake, "build", "--wfail", "+X86_64.Gas"], cwd=ROOT, check=True)
        subprocess.run([lake, "env", "lean", "-DwarningAsError=true", driver], cwd=ROOT, check=True)
        subprocess.run([clang, *flags, "-c", source, "-o", work / "reference.o"], check=True)
        subprocess.run([clang, *flags, "-c", emitted, "-o", work / "generated.o"], check=True)
        if (work / "reference.o").read_bytes() != (work / "generated.o").read_bytes():
            p.error(f"assembled object differs: {source}")
    if not args.check:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(module)
    print(f"{args.source}: {sum(bool(line) for line in lines)} assembly statements, object identical")


if __name__ == "__main__":
    main()
