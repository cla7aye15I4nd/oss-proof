#!/usr/bin/env python3
"""Run bounded, complete translation roadmap rounds and aggregate each result."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]


def run_project(project, round_dir, frontend, jobs, timeout, python, cc):
    report_dir = round_dir / "runs" / project
    log = round_dir / "logs" / f"{project}.log"
    report_dir.parent.mkdir(parents=True, exist_ok=True)
    log.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["make", "translate", f"PROJECT={project}", f"REPORT_DIR={report_dir}",
           f"TRANSLATION_FRONTEND={frontend}", f"TRANSLATION_JOBS={jobs}",
           f"TRANSLATION_TIMEOUT={timeout}", f"PYTHON={python}", f"CC={cc}"]
    try:
        with log.open("w") as stream:
            result = subprocess.run(cmd, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT,
                                    check=False)
        success = result.returncode == 0
        error = None if success else f"make translate exited {result.returncode}"
    except OSError as exc:
        success, error = False, str(exc)
    metrics = round_dir / "metrics" / f"translation-metrics-{project}"
    for engine in ("frontend", "proof"):
        source = report_dir / "results" / engine
        if (source / "coverage.tsv").is_file() and (source / "summary.json").is_file():
            engine_metrics = metrics / engine
            engine_metrics.mkdir(parents=True, exist_ok=True)
            for name in ("coverage.tsv", "summary.json"):
                shutil.copy2(source / name, engine_metrics / name)
    return {"project": project, "success": success, "error": error,
            "log": str(log.relative_to(round_dir)), "report_dir": str(report_dir.relative_to(round_dir)),
            "metrics": str(metrics.relative_to(round_dir)) if metrics.exists() else None}


def main():
    cfg = tomllib.loads((ROOT / "lakefile.toml").read_text())
    projects = sorted(cfg["translation"])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / "build/translation-rounds")
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--workers", type=int, default=3, help="concurrent projects (at most the configured project count)")
    parser.add_argument("--jobs", type=int, default=1, help="translation units per project")
    parser.add_argument("--timeout", type=int, default=600, help="seconds per tool invocation")
    parser.add_argument("--previous", type=Path, help="metrics root for the first round")
    parser.add_argument("--cc", default=os.getenv("CC", "clang-18"))
    parser.add_argument("--python", default=sys.executable)
    args = parser.parse_args()
    if args.rounds < 1 or args.workers < 1 or args.jobs < 1 or args.timeout < 1:
        parser.error("rounds, workers, jobs and timeout must be positive")
    if args.workers > len(projects):
        parser.error(f"workers cannot exceed the {len(projects)} configured projects")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    existing = [out / f"round-{index:03d}" for index in range(1, args.rounds + 1)
                if (out / f"round-{index:03d}").exists()]
    if existing:
        parser.error("round output already exists: " + ", ".join(map(str, existing)))
    frontend = out / "frontend"
    # Prepare the pinned frontend once; all projects in all rounds share this verified tree.
    setup_log = out / "frontend.log"
    with setup_log.open("w") as stream:
        setup = subprocess.run([args.python, "scripts/translation_build.py", "frontend", str(frontend),
                                "--cc", args.cc], cwd=ROOT, stdout=stream,
                               stderr=subprocess.STDOUT, check=False)
    previous = args.previous.resolve() if args.previous else None
    any_failed = setup.returncode != 0
    for index in range(1, args.rounds + 1):
        round_dir = out / f"round-{index:03d}"
        round_dir.mkdir(parents=True)
        states = []
        if setup.returncode:
            states = [{"project": p, "success": False, "error": "frontend setup failed",
                       "log": "../frontend.log", "report_dir": None, "metrics": None} for p in projects]
        else:
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                futures = {pool.submit(run_project, p, round_dir, frontend, args.jobs,
                                        args.timeout, args.python, args.cc): p for p in projects}
                for future in as_completed(futures):
                    project = futures[future]
                    try:
                        states.append(future.result())
                    except Exception as exc:
                        states.append({"project": project, "success": False,
                                       "error": f"scheduler error: {exc}",
                                       "log": f"logs/{project}.log", "report_dir": f"runs/{project}",
                                       "metrics": None})
            states.sort(key=lambda row: row["project"])
        (round_dir / "projects.json").write_text(json.dumps(states, indent=2) + "\n")
        metrics_root = round_dir / "metrics"
        report_dir = round_dir / "coverage"
        sys.path.insert(0, str(ROOT / "scripts"))
        from translation_report import summarize
        summarize(metrics_root, report_dir, projects, previous)
        (round_dir / "status.json").write_text(json.dumps({
            "round": index, "projects": projects, "failed_projects": [r["project"] for r in states if not r["success"]],
            "previous_metrics": str(previous) if previous else None,
            "coverage_report": str((report_dir / "coverage.md").relative_to(round_dir)),
        }, indent=2) + "\n")
        any_failed |= any(not row["success"] for row in states)
        # The just-completed round becomes the comparison baseline for the next round.
        previous = metrics_root
    return 1 if any_failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
