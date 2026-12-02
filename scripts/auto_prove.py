#!/usr/bin/env python3
"""Automated Verifier v2: Three-pass step-indexed separation-logic verification pipeline.

Executes end-to-end automated memory-safety verification over C99 translation units
(`*.c.lean`) using `SepLogic.AutoSmall`, `SepLogic.AutoStruct`, `SepLogic.AutoWrap`,
and `SepLogic.AutoLoop` with zero trusted computing base (TCB) edits:

  - **Pass 1 (Deterministic Bottom-Up SCC Pipeline)**:
      1. Static AST triage + Tarjan strongly connected component (SCC) topological sort
         (`scripts/triage_functions.py`).
      2. Small-footprint `FnSpec` synthesis & deterministic proof generation across
         `CLASS_0_TRIVIAL`, `CLASS_1_ACCESSOR`, `CLASS_2_WRAPPER`, and
         `CLASS_3_SIMPLE_LOOP` (`scripts/gen_specs.py`).
      3. Batched per-translation-unit Lean 4 kernel verification (`-DwarningAsError=true`,
         bounded `--jobs`, zero `sorry` / zero `admit` / zero custom `axiom`).
      4. Automatic failure isolation: when a batched unit fails, every candidate function
         is isolated and checked individually so passing proofs are always preserved and
         every failing function yields its exact residual Lean goal.

  - **Pass 2 (Bounded Residual-Goal Repair Hook)**:
      For failed `CLASS_0..3` functions, extracts the exact Lean diagnostic / unsolved
      tactic goal and optionally invokes `--repair-cmd` with strict per-function bounds
      (`--max-repair-attempts 2`, `--repair-timeout 60`), re-verifying every repaired
      proof with Lean (`-DwarningAsError=true`) and rejecting `sorry` / `axiom`.

  - **Pass 3 (Structured Hard-Function Worklist)**:
      Writes `summary.json` and `HARD_WORKLIST.md` reporting per-tier auto-proved counts,
      compile times, and every unproved function ordered by bottom-up Tarjan SCC priority
      with its exact stuck Lean goal and source location.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass, field
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time
from typing import Callable

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import gen_specs as gs  # noqa: E402
import triage_functions as tf  # noqa: E402


AUTO_TIERS = (
    "CLASS_0_TRIVIAL",
    "CLASS_1_ACCESSOR",
    "CLASS_2_WRAPPER",
    "CLASS_3_SIMPLE_LOOP",
)

_ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")


@dataclass
class LeanCheckResult:
    ok: bool
    elapsed_sec: float
    returncode: int
    stdout: str
    stderr: str
    diagnostic: str
    soundness_violation: str | None = None


@dataclass
class FnProofOutcome:
    name: str
    tier: str
    file: str
    line: int
    scc_id: int
    call_depth: int
    is_static: bool
    existing_proof_status: str
    pattern: str
    tactic: str
    status: str  # "proved_pass1" | "repaired_pass2" | "failed_verify" | "template_only" | "hard_skipped" | "skipped_existing"
    compile_sec: float = 0.0
    repair_attempts: int = 0
    stuck_goal: str = ""
    reasons: list[str] = field(default_factory=list)
    lean_file: str = ""


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean string literals, `--` line comments, and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def check_soundness(src: str) -> str | None:
    """Return a violation description if `src` uses `sorry`, `admit`, or custom `axiom`."""
    cleaned = strip_lean_comments_and_strings(src)
    if re.search(r"\bsorry\b", cleaned):
        return "soundness violation: proof contains `sorry`"
    if re.search(r"\badmit\b", cleaned):
        return "soundness violation: proof contains `admit`"
    if re.search(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", cleaned):
        return "soundness violation: proof introduces a custom `axiom`"
    return None


def extract_lean_diagnostic(stdout: str, stderr: str, max_chars: int = 2400) -> str:
    """Extract a concise, ANSI-free Lean error / unsolved-goal diagnostic."""
    combined = "\n".join(part for part in (stdout, stderr) if part.strip())
    cleaned = _ANSI_RE.sub("", combined).strip()
    if not cleaned:
        return ""
    lines = cleaned.splitlines()
    # Prioritize lines starting from the first `error:` diagnostic
    start_idx = 0
    for idx, line in enumerate(lines):
        if "error:" in line:
            start_idx = idx
            break
    snippet = "\n".join(lines[start_idx:]).strip()
    if len(snippet) > max_chars:
        snippet = snippet[:max_chars].rstrip() + "\n... [truncated]"
    return snippet


def default_lean_checker(
    lean_file: Path,
    timeout_sec: int,
    lean_cmd: list[str] | None = None,
    cwd: Path = ROOT,
) -> LeanCheckResult:
    """Check a standalone `.lean` file with `lake env lean -DwarningAsError=true`."""
    t0 = time.perf_counter()
    try:
        src = lean_file.read_text(encoding="utf-8")
    except OSError as exc:
        return LeanCheckResult(
            ok=False,
            elapsed_sec=time.perf_counter() - t0,
            returncode=-1,
            stdout="",
            stderr=str(exc),
            diagnostic=f"I/O error reading {lean_file}: {exc}",
        )

    violation = check_soundness(src)
    if violation is not None:
        return LeanCheckResult(
            ok=False,
            elapsed_sec=time.perf_counter() - t0,
            returncode=2,
            stdout="",
            stderr=violation,
            diagnostic=violation,
            soundness_violation=violation,
        )

    cmd = list(lean_cmd) if lean_cmd is not None else ["lake", "env", "lean", "-DwarningAsError=true"]
    cmd.append(str(lean_file))
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
        elapsed = time.perf_counter() - t0
        diag = "" if proc.returncode == 0 else extract_lean_diagnostic(proc.stdout, proc.stderr)
        return LeanCheckResult(
            ok=(proc.returncode == 0),
            elapsed_sec=elapsed,
            returncode=proc.returncode,
            stdout=proc.stdout,
            stderr=proc.stderr,
            diagnostic=diag,
        )
    except subprocess.TimeoutExpired as exc:
        elapsed = time.perf_counter() - t0
        out = exc.stdout.decode("utf-8", errors="ignore") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode("utf-8", errors="ignore") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        diag = f"Lean verification timed out after {timeout_sec}s"
        extra = extract_lean_diagnostic(out, err, max_chars=800)
        if extra:
            diag += "\n" + extra
        return LeanCheckResult(
            ok=False,
            elapsed_sec=elapsed,
            returncode=124,
            stdout=out,
            stderr=err,
            diagnostic=diag,
        )


def _unit_stem(fpath: str) -> str:
    name = Path(fpath).name
    if name.endswith(".c.lean"):
        return name[:-7]
    if name.endswith(".lean"):
        return name[:-5]
    return name


def _render_isolated_fn_file(
    project: str,
    fn: tf.FnRecord,
    g: gs.GeneratedSpec,
    unit_stem: str,
    unit_specs: dict[str, gs.GeneratedSpec],
    *,
    engine: str = "seplogic",
) -> str:
    """Render a self-contained Lean file proving ONLY `fn` (including transitive intra-unit
    callee `FnSpec` definitions, without any other function's theorem)."""
    # Collect transitive intra-unit callee spec defs in bottom-up order
    needed_specs: list[gs.GeneratedSpec] = []
    seen: set[str] = set()

    def collect_deps(cur: gs.GeneratedSpec) -> None:
        for dep in cur.callee_deps:
            if dep in seen or dep not in unit_specs:
                continue
            seen.add(dep)
            collect_deps(unit_specs[dep])
            needed_specs.append(unit_specs[dep])

    collect_deps(g)

    extra_imports: list[str] = []
    for item in [*needed_specs, g]:
        for imp in item.extra_imports:
            if imp and imp != fn.lean_module and imp not in extra_imports:
                extra_imports.append(imp)

    logic_import = "import SepLogic.PCM" if engine == "pcm" else "import SepLogic"
    open_logic = "C99.Sem C99.Logic SepLogic.PCM" if engine == "pcm" else "C99.Sem C99.Logic"
    imports = [f"import {fn.lean_module}"] + [f"import {imp}" for imp in extra_imports] + [logic_import]
    ns_open = f" {fn.namespace}" if fn.namespace else ""
    ns_name = f"{project}.Proof.Auto.{gs.sanitize_ident(unit_stem)}.Iso_{gs.sanitize_ident(fn.name)}"

    lines: list[str] = [
        *imports,
        "",
        "/-!",
        f"# Isolated Step-Indexed Separation-Logic Verification for `{fn.name}` ({engine})",
        "-/",
        "",
        f"namespace {ns_name}",
        "",
        f"open C99 Machine {open_logic}{ns_open}",
        "",
    ]
    for dep_spec in needed_specs:
        lines.append(dep_spec.spec_code)
        lines.append("")
    lines.append(g.spec_code)
    lines.append("")
    if g.body_code:
        lines.append(g.body_code)
        lines.append("")
    if g.fnvalid_code:
        lines.append(g.fnvalid_code)
        lines.append("")
    lines.append(f"end {ns_name}")
    lines.append("")
    return "\n".join(lines)


def _run_repair_hook(
    repair_cmd: str,
    fn: tf.FnRecord,
    lean_file: Path,
    stuck_goal: str,
    attempt: int,
    repair_timeout: int,
    work_dir: Path,
) -> tuple[bool, str]:
    """Invoke external `--repair-cmd` for one bounded residual-goal repair attempt."""
    req_path = work_dir / f"{gs.sanitize_ident(fn.name)}_attempt{attempt}_request.json"
    payload = {
        "function": fn.name,
        "tier": fn.tier,
        "file": fn.file,
        "start_line": fn.start_line,
        "end_line": fn.end_line,
        "c_source": fn.body,
        "lean_file": str(lean_file),
        "attempt": attempt,
        "stuck_goal": stuck_goal,
    }
    req_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    formatted = repair_cmd
    for key, val in (
        ("{lean_file}", shlex.quote(str(lean_file))),
        ("{request_json}", shlex.quote(str(req_path))),
        ("{fn}", shlex.quote(fn.name)),
        ("{attempt}", str(attempt)),
    ):
        formatted = formatted.replace(key, val)

    env = os.environ.copy()
    env["AUTO_PROVE_FN"] = fn.name
    env["AUTO_PROVE_LEAN_FILE"] = str(lean_file)
    env["AUTO_PROVE_REQUEST_JSON"] = str(req_path)
    env["AUTO_PROVE_ATTEMPT"] = str(attempt)

    try:
        proc = subprocess.run(
            formatted,
            shell=True,
            cwd=str(ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=repair_timeout,
            check=False,
        )
        if proc.returncode != 0:
            msg = (proc.stderr or proc.stdout or "").strip()
            return False, f"repair hook exited with rc={proc.returncode}: {msg[:400]}"
        return True, ""
    except subprocess.TimeoutExpired:
        return False, f"repair hook timed out after {repair_timeout}s"


def render_hard_worklist_md(summary: dict) -> str:
    """Render `HARD_WORKLIST.md` with rigorous PL / formal verification terminology."""
    proj = summary["project"]
    total = summary["total_functions"]
    p1 = summary["proved_pass1"]
    p2 = summary["repaired_pass2"]
    proved_total = p1 + p2
    unproved_total = total - proved_total

    lines: list[str] = [
        f"# Automated Verifier v2 — Hard-Function & Residual-Goal Worklist (`{proj}`)",
        "",
        "## Executive Summary",
        "",
        f"- **Project**: `{proj}`",
        f"- **Total functions analyzed**: {total}",
        f"- **Kernel-verified (Pass 1 — deterministic symbolic execution & invariant synthesis)**: {p1}",
        f"- **Kernel-verified (Pass 2 — bounded residual-goal repair)**: {p2}",
        f"- **Total automatically verified (zero `sorry`, zero custom `axiom`, `-DwarningAsError=true`)**: "
        f"{proved_total}/{total} ({(100.0 * proved_total / total) if total else 0.0:.1f}%)",
        f"- **Remaining unproved functions**: {unproved_total}",
        f"- **Total elapsed wall time**: {summary['elapsed_sec']:.2f}s "
        f"(triage: {summary['triage_sec'] * 1000:.1f} ms, Lean verification: {summary['verify_sec']:.2f}s)",
        "",
        "## Verification Coverage by Tier",
        "",
        "| Tier | Total | Attempted | Pass 1 Proved | Pass 2 Repaired | Unproved | Compile Time (s) |",
        "|------|------:|----------:|--------------:|----------------:|---------:|-----------------:|",
    ]
    for tier in tf.TIER_ORDER:
        ts = summary["tiers"][tier]
        lines.append(
            f"| `{tier}` | {ts['total']} | {ts['attempted']} | {ts['proved_pass1']} | "
            f"{ts['repaired_pass2']} | {ts['unproved']} | {ts['compile_sec']:.2f} |"
        )

    verified = [f for f in summary["functions"] if f["status"] in ("proved_pass1", "repaired_pass2")]
    lines.extend(["", "## Kernel-Verified Functions", ""])
    if not verified:
        lines.append("_No functions were automatically verified in this run._")
    else:
        lines.append("| Function | Tier | Strategy / Tactic | Status | Compile (s) | Source |")
        lines.append("|----------|------|-------------------|--------|------------:|--------|")
        for vf in sorted(verified, key=lambda r: (r["scc_id"], r["name"])):
            src_loc = f"`{Path(vf['file']).name}:{vf['line']}`"
            lines.append(
                f"| `{vf['name']}` | `{vf['tier']}` | `{vf['pattern']}` (`{vf['tactic']}`) | "
                f"`{vf['status']}` | {vf['compile_sec']:.2f} | {src_loc} |"
            )

    unproved = [
        f
        for f in summary["functions"]
        if f["status"] not in ("proved_pass1", "repaired_pass2", "skipped_existing")
    ]
    lines.extend(["", "## Unproved Worklist (Bottom-Up Tarjan SCC Priority)", ""])
    if not unproved:
        lines.append("_All analyzed functions were kernel-verified with zero residual goals._")
    else:
        # Sort by SCC id ascending (leaves first), then tier (Class 0..3 residual goals before Class 4)
        tier_rank = {t: i for i, t in enumerate(tf.TIER_ORDER)}
        unproved_sorted = sorted(
            unproved,
            key=lambda r: (r["scc_id"], tier_rank.get(r["tier"], 9), r["call_depth"], r["name"]),
        )
        lines.append("| SCC | Function | Tier | Status | Source | Triage Reasons |")
        lines.append("|----:|----------|------|--------|--------|----------------|")
        for uf in unproved_sorted:
            src_loc = f"`{Path(uf['file']).name}:{uf['line']}`"
            reasons = "; ".join(uf["reasons"]) if uf["reasons"] else "—"
            lines.append(
                f"| {uf['scc_id']} | `{uf['name']}` | `{uf['tier']}` | `{uf['status']}` | {src_loc} | {reasons} |"
            )

        with_goals = [uf for uf in unproved_sorted if uf["stuck_goal"].strip()]
        if with_goals:
            lines.extend(["", "## Exact Residual Lean Goals / Diagnostics", ""])
            for uf in with_goals:
                lines.extend([
                    f"### `{uf['name']}` (`{uf['tier']}`, SCC #{uf['scc_id']}, `{Path(uf['file']).name}:{uf['line']}`)",
                    "",
                    f"- **Synthesized pattern**: `{uf['pattern']}` (`{uf['tactic']}`)",
                    f"- **Repair attempts**: {uf['repair_attempts']}",
                    "",
                    "```text",
                    uf["stuck_goal"].strip(),
                    "```",
                    "",
                ])

    return "\n".join(lines).rstrip() + "\n"


def run_pipeline(
    *,
    project: str | None = None,
    directory: Path | None = None,
    explicit_files: list[Path] | None = None,
    out_dir: Path,
    jobs: int = 2,
    timeout_sec: int = 120,
    only_unproved: bool = False,
    repair_cmd: str | None = None,
    max_repair_attempts: int = 2,
    repair_timeout: int = 60,
    lean_cmd: list[str] | None = None,
    checker_fn: Callable[[Path, int], LeanCheckResult] | None = None,
    engine: str = "seplogic",
) -> dict:
    """Execute the full three-pass Automated Verifier v2 pipeline and return `summary`."""
    wall_t0 = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)
    units_dir = out_dir / "units"
    iso_dir = out_dir / "isolated"
    verified_dir = out_dir / "verified"
    repair_dir = out_dir / "repair"
    units_dir.mkdir(parents=True, exist_ok=True)
    verified_dir.mkdir(parents=True, exist_ok=True)

    # ------------------------------------------------------------------
    # Pass 1a: Triage + bottom-up Tarjan SCC + project declaration scan
    # ------------------------------------------------------------------
    label, records, sccs, triage_sec = tf.analyze_project(project, directory, explicit_files=explicit_files)

    if explicit_files:
        # Determine declaration scan dir
        code_dir = explicit_files[0].resolve().parent
        for p in explicit_files[0].resolve().parents:
            if p.name == "Code":
                code_dir = p
                break
    else:
        _, code_dir, _, _, _ = tf.resolve_project_paths(project, directory)

    meta = gs.scan_project_decls(code_dir)
    all_fns = {r.name: r for r in records}

    # Synthesize candidate small-footprint FnSpec + proof in bottom-up SCC order
    known_specs: dict[str, gs.GeneratedSpec] = {}
    for comp in sccs:
        for name in comp:
            fn = all_fns[name]
            if fn.tier in AUTO_TIERS:
                known_specs[name] = gs.synthesize_fn_spec(
                    fn,
                    meta,
                    known_specs,
                    all_fns,
                    prefer_ret_canon=True,
                    engine=engine,
                )

    def check_file(path: Path) -> LeanCheckResult:
        if checker_fn is not None:
            return checker_fn(path, timeout_sec)
        return default_lean_checker(path, timeout_sec, lean_cmd=lean_cmd)

    # Initialize outcomes map
    outcomes: dict[str, FnProofOutcome] = {}
    provable_by_file: dict[str, list[tf.FnRecord]] = defaultdict(list)

    for comp in sccs:
        for name in comp:
            fn = all_fns[name]
            if only_unproved and fn.proof_status == "proved":
                outcomes[name] = FnProofOutcome(
                    name=fn.name,
                    tier=fn.tier,
                    file=fn.file,
                    line=fn.start_line,
                    scc_id=fn.scc_id,
                    call_depth=fn.call_depth,
                    is_static=fn.is_static,
                    existing_proof_status=fn.proof_status,
                    pattern="skipped",
                    tactic="",
                    status="skipped_existing",
                    reasons=list(fn.reasons),
                )
                continue

            if fn.tier == "CLASS_4_HARD":
                outcomes[name] = FnProofOutcome(
                    name=fn.name,
                    tier=fn.tier,
                    file=fn.file,
                    line=fn.start_line,
                    scc_id=fn.scc_id,
                    call_depth=fn.call_depth,
                    is_static=fn.is_static,
                    existing_proof_status=fn.proof_status,
                    pattern="hard_manual",
                    tactic="",
                    status="hard_skipped",
                    reasons=list(fn.reasons),
                )
                continue

            g = known_specs[name]
            if g.is_provable:
                provable_by_file[fn.file].append(fn)
            else:
                outcomes[name] = FnProofOutcome(
                    name=fn.name,
                    tier=fn.tier,
                    file=fn.file,
                    line=fn.start_line,
                    scc_id=fn.scc_id,
                    call_depth=fn.call_depth,
                    is_static=fn.is_static,
                    existing_proof_status=fn.proof_status,
                    pattern="template",
                    tactic="template",
                    status="template_only",
                    reasons=list(fn.reasons),
                )

    # ------------------------------------------------------------------
    # Pass 1b: Batched verification per translation unit + failure isolation
    # ------------------------------------------------------------------
    verify_t0 = time.perf_counter()

    def verify_unit(fpath: str, unit_fns: list[tf.FnRecord]) -> None:
        fns_ordered = sorted(unit_fns, key=lambda r: (r.scc_id, r.start_line))
        stem = _unit_stem(fpath)
        unit_specs = {f.name: known_specs[f.name] for f in fns_ordered}
        gen_list = [unit_specs[f.name] for f in fns_ordered]

        batch_path = units_dir / f"Auto_{gs.sanitize_ident(stem)}.lean"
        batch_code = gs.render_unit_file(
            project=label,
            lean_module=fns_ordered[0].lean_module,
            namespace=fns_ordered[0].namespace,
            unit_stem=stem,
            generated=gen_list,
            generator_label=f"scripts/auto_prove.py (Pass 1, {engine})",
            engine=engine,
        )
        batch_path.write_text(batch_code, encoding="utf-8")

        res = check_file(batch_path)
        if res.ok:
            # Entire batched translation unit passed kernel verification!
            v_path = verified_dir / batch_path.name
            v_path.write_text(batch_code, encoding="utf-8")
            per_fn_sec = res.elapsed_sec / max(1, len(fns_ordered))
            for fn in fns_ordered:
                g = unit_specs[fn.name]
                outcomes[fn.name] = FnProofOutcome(
                    name=fn.name,
                    tier=fn.tier,
                    file=fn.file,
                    line=fn.start_line,
                    scc_id=fn.scc_id,
                    call_depth=fn.call_depth,
                    is_static=fn.is_static,
                    existing_proof_status=fn.proof_status,
                    pattern=g.pattern,
                    tactic=g.tactic_name,
                    status="proved_pass1",
                    compile_sec=round(per_fn_sec, 4),
                    reasons=list(fn.reasons),
                    lean_file=str(v_path),
                )
            return

        # Batched unit failed -> cleanly isolate every function so passing functions are preserved!
        iso_dir.mkdir(parents=True, exist_ok=True)
        passing_specs: list[gs.GeneratedSpec] = []
        for fn in fns_ordered:
            g = unit_specs[fn.name]
            iso_path = iso_dir / f"Auto_{gs.sanitize_ident(stem)}__{gs.sanitize_ident(fn.name)}.lean"
            iso_code = _render_isolated_fn_file(label, fn, g, stem, unit_specs, engine=engine)
            iso_path.write_text(iso_code, encoding="utf-8")
            iso_res = check_file(iso_path)
            if iso_res.ok:
                passing_specs.append(g)
                outcomes[fn.name] = FnProofOutcome(
                    name=fn.name,
                    tier=fn.tier,
                    file=fn.file,
                    line=fn.start_line,
                    scc_id=fn.scc_id,
                    call_depth=fn.call_depth,
                    is_static=fn.is_static,
                    existing_proof_status=fn.proof_status,
                    pattern=g.pattern,
                    tactic=g.tactic_name,
                    status="proved_pass1",
                    compile_sec=round(iso_res.elapsed_sec, 4),
                    reasons=list(fn.reasons),
                    lean_file=str(iso_path),
                )
            else:
                outcomes[fn.name] = FnProofOutcome(
                    name=fn.name,
                    tier=fn.tier,
                    file=fn.file,
                    line=fn.start_line,
                    scc_id=fn.scc_id,
                    call_depth=fn.call_depth,
                    is_static=fn.is_static,
                    existing_proof_status=fn.proof_status,
                    pattern=g.pattern,
                    tactic=g.tactic_name,
                    status="failed_verify",
                    compile_sec=round(iso_res.elapsed_sec, 4),
                    stuck_goal=iso_res.diagnostic,
                    reasons=list(fn.reasons),
                    lean_file=str(iso_path),
                )

        # Re-assemble verified module with ONLY passing functions (retaining spec-only defs
        # for any intra-unit callees whose body theorems failed isolation)
        if passing_specs:
            retained_names = {s.fn_name for s in passing_specs}
            spec_only_deps: set[str] = set()

            def mark_deps(cur: gs.GeneratedSpec) -> None:
                for dep in cur.callee_deps:
                    if dep in unit_specs and dep not in retained_names and dep not in spec_only_deps:
                        spec_only_deps.add(dep)
                        mark_deps(unit_specs[dep])

            for ps in passing_specs:
                mark_deps(ps)

            kept_list: list[gs.GeneratedSpec] = []
            for fn in fns_ordered:
                if fn.name in retained_names:
                    kept_list.append(unit_specs[fn.name])
                elif fn.name in spec_only_deps:
                    dep_s = unit_specs[fn.name]
                    kept_list.append(
                        gs.GeneratedSpec(
                            fn_name=dep_s.fn_name,
                            tier=dep_s.tier,
                            pattern=dep_s.pattern,
                            is_provable=True,
                            uses_tags=dep_s.uses_tags,
                            spec_name=dep_s.spec_name,
                            body_thm="",
                            fnvalid_thm="",
                            tactic_name="",
                            spec_code=dep_s.spec_code,
                            body_code="",
                            fnvalid_code="",
                            extra_imports=list(dep_s.extra_imports),
                            callee_deps=list(dep_s.callee_deps),
                        )
                    )
            v_path = verified_dir / batch_path.name
            v_code = gs.render_unit_file(
                project=label,
                lean_module=fns_ordered[0].lean_module,
                namespace=fns_ordered[0].namespace,
                unit_stem=stem,
                generated=kept_list,
                generator_label=f"scripts/auto_prove.py (Pass 1 — isolated verified subset, {engine})",
                engine=engine,
            )
            v_path.write_text(v_code, encoding="utf-8")

    # Execute per-unit verification with bounded concurrency
    unit_items = sorted(provable_by_file.items())
    if jobs <= 1 or len(unit_items) <= 1:
        for fpath, ufns in unit_items:
            verify_unit(fpath, ufns)
    else:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = [pool.submit(verify_unit, fpath, ufns) for fpath, ufns in unit_items]
            for fut in as_completed(futs):
                fut.result()

    # ------------------------------------------------------------------
    # Pass 2: Bounded Residual-Goal Repair Hook for failed Class 0..3 fns
    # ------------------------------------------------------------------
    if repair_cmd and max_repair_attempts > 0:
        repair_dir.mkdir(parents=True, exist_ok=True)
        failed_fns = [
            outcomes[name]
            for comp in sccs
            for name in comp
            if name in outcomes and outcomes[name].status == "failed_verify"
        ]
        for out_rec in failed_fns:
            fn = all_fns[out_rec.name]
            cand_path = Path(out_rec.lean_file)
            if not cand_path.is_file():
                continue
            work_path = repair_dir / cand_path.name
            work_path.write_text(cand_path.read_text(encoding="utf-8"), encoding="utf-8")
            cur_goal = out_rec.stuck_goal

            for attempt in range(1, max_repair_attempts + 1):
                out_rec.repair_attempts = attempt
                hook_ok, hook_err = _run_repair_hook(
                    repair_cmd=repair_cmd,
                    fn=fn,
                    lean_file=work_path,
                    stuck_goal=cur_goal,
                    attempt=attempt,
                    repair_timeout=repair_timeout,
                    work_dir=repair_dir,
                )
                if not hook_ok:
                    cur_goal = f"{cur_goal}\n[Pass 2 attempt {attempt}] {hook_err}".strip()
                    out_rec.stuck_goal = cur_goal
                    continue

                recheck = check_file(work_path)
                out_rec.compile_sec = round(out_rec.compile_sec + recheck.elapsed_sec, 4)
                if recheck.ok:
                    v_iso = verified_dir / work_path.name
                    v_iso.write_text(work_path.read_text(encoding="utf-8"), encoding="utf-8")
                    out_rec.status = "repaired_pass2"
                    out_rec.stuck_goal = ""
                    out_rec.lean_file = str(v_iso)
                    break
                cur_goal = recheck.diagnostic or f"verification failed (rc={recheck.returncode})"
                out_rec.stuck_goal = cur_goal

    verify_sec = time.perf_counter() - verify_t0
    elapsed_sec = time.perf_counter() - wall_t0

    # ------------------------------------------------------------------
    # Pass 3: Structured Hard-Function Worklist & summary.json
    # ------------------------------------------------------------------
    ordered_outcomes = [outcomes[name] for comp in sccs for name in comp if name in outcomes]
    tiers_summary: dict[str, dict] = {}
    for tier in tf.TIER_ORDER:
        t_items = [o for o in ordered_outcomes if o.tier == tier]
        p1_cnt = sum(1 for o in t_items if o.status == "proved_pass1")
        p2_cnt = sum(1 for o in t_items if o.status == "repaired_pass2")
        attempted = sum(1 for o in t_items if o.status in ("proved_pass1", "repaired_pass2", "failed_verify"))
        unp_cnt = sum(1 for o in t_items if o.status not in ("proved_pass1", "repaired_pass2", "skipped_existing"))
        tiers_summary[tier] = {
            "total": len(t_items),
            "attempted": attempted,
            "proved_pass1": p1_cnt,
            "repaired_pass2": p2_cnt,
            "unproved": unp_cnt,
            "compile_sec": round(sum(o.compile_sec for o in t_items), 4),
        }

    summary = {
        "project": label,
        "elapsed_sec": round(elapsed_sec, 4),
        "triage_sec": round(triage_sec, 4),
        "verify_sec": round(verify_sec, 4),
        "total_functions": len(ordered_outcomes),
        "proved_pass1": sum(ts["proved_pass1"] for ts in tiers_summary.values()),
        "repaired_pass2": sum(ts["repaired_pass2"] for ts in tiers_summary.values()),
        "unproved": sum(ts["unproved"] for ts in tiers_summary.values()),
        "tiers": tiers_summary,
        "functions": [asdict(o) for o in ordered_outcomes],
    }

    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    (out_dir / "HARD_WORKLIST.md").write_text(render_hard_worklist_md(summary), encoding="utf-8")
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Automated Verifier v2: bottom-up SCC separation-logic proof driver"
    )
    parser.add_argument("--project", help="Project name under lean/projects/<Name>")
    parser.add_argument("--dir", type=Path, help="Explicit directory of *.c.lean files to verify")
    parser.add_argument("--files", nargs="+", type=Path, help="Explicit list of *.c.lean files to verify")
    parser.add_argument("--out", type=Path, required=True, help="Output directory for proofs, summary.json, HARD_WORKLIST.md")
    parser.add_argument("--jobs", type=int, default=2, help="Max concurrent Lean verification workers (default: 2)")
    parser.add_argument("--timeout-sec", type=int, default=120, help="Per-invocation Lean timeout in seconds (default: 120)")
    parser.add_argument(
        "--only-unproved",
        action="store_true",
        help="Skip functions that already have proofs under lean/projects/<Name>/Proof/",
    )
    parser.add_argument(
        "--repair-cmd",
        default=None,
        help="Optional Pass 2 shell command hook for bounded residual-goal repair "
             "(placeholders: {lean_file}, {request_json}, {fn}, {attempt})",
    )
    parser.add_argument(
        "--max-repair-attempts",
        type=int,
        default=2,
        help="Hard cap on Pass 2 repair attempts per failed function (default: 2)",
    )
    parser.add_argument(
        "--repair-timeout",
        type=int,
        default=60,
        help="Per-attempt timeout in seconds for --repair-cmd (default: 60)",
    )
    parser.add_argument(
        "--engine",
        choices=("seplogic", "pcm"),
        default="seplogic",
        help="Verification backend engine (default: seplogic)",
    )

    args = parser.parse_args(argv)
    if not args.project and not args.dir and not args.files:
        parser.error("supply --project <Name>, --dir <path>, or --files <f1.c.lean ...>")

    summary = run_pipeline(
        project=args.project,
        directory=args.dir,
        explicit_files=args.files,
        out_dir=args.out,
        jobs=max(1, args.jobs),
        timeout_sec=max(5, args.timeout_sec),
        only_unproved=args.only_unproved,
        repair_cmd=args.repair_cmd,
        max_repair_attempts=max(0, args.max_repair_attempts),
        repair_timeout=max(5, args.repair_timeout),
        engine=args.engine,
    )

    t = summary["tiers"]
    print(
        f"[{summary['project']}] verified {summary['proved_pass1'] + summary['repaired_pass2']}/"
        f"{summary['total_functions']} functions in {summary['elapsed_sec']:.2f}s "
        f"(C0={t['CLASS_0_TRIVIAL']['proved_pass1'] + t['CLASS_0_TRIVIAL']['repaired_pass2']}/{t['CLASS_0_TRIVIAL']['total']}, "
        f"C1={t['CLASS_1_ACCESSOR']['proved_pass1'] + t['CLASS_1_ACCESSOR']['repaired_pass2']}/{t['CLASS_1_ACCESSOR']['total']}, "
        f"C2={t['CLASS_2_WRAPPER']['proved_pass1'] + t['CLASS_2_WRAPPER']['repaired_pass2']}/{t['CLASS_2_WRAPPER']['total']}, "
        f"C3={t['CLASS_3_SIMPLE_LOOP']['proved_pass1'] + t['CLASS_3_SIMPLE_LOOP']['repaired_pass2']}/{t['CLASS_3_SIMPLE_LOOP']['total']}, "
        f"C4=0/{t['CLASS_4_HARD']['total']}) -> {args.out}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
