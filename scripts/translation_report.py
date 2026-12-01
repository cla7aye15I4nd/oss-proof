"""Aggregate translation coverage and rank recurring diagnostics across real archive members."""
import argparse
from collections import defaultdict
import csv
import json
from pathlib import Path
import tomllib

from translation_batch import failure_group

ROOT = Path(__file__).resolve().parents[1]


def markdown(text):
    return str(text).replace("|", "&#124;").replace("\n", " ")


def summarize(root, out, projects):
    out.mkdir(parents=True, exist_ok=True)
    report = {}
    lines = ["# Roadmap translation coverage"]
    for engine in ("frontend", "proof"):
        projects_seen = {}
        groups = defaultdict(list)
        total = matched = c_total = c_matched = 0
        lines.extend(["", f"## {engine}", "", "| Project | All objects | C objects | Further matches to 90% (all / C) |",
                      "| --- | ---: | ---: | ---: |"])
        for project in projects:
            path = root / f"translation-metrics-{project}" / engine
            if not (path / "coverage.tsv").exists():
                projects_seen[project] = None
                lines.append(f"| {project} | inventory or run incomplete | — | — |")
                continue
            with (path / "coverage.tsv").open() as stream:
                rows = list(csv.DictReader(stream, delimiter="\t"))
            summary = json.loads((path / "summary.json").read_text())
            passing = [r for r in rows if r["matched"] == "True"]
            if len(rows) != summary["total"] or len(passing) != summary["matched"]:
                raise ValueError(f"inconsistent coverage: {project}/{engine}")
            c = [r for r in rows if r["source"].endswith(".c")]
            hits = sum(r["matched"] == "True" for r in c)
            needed = max(0, (9 * len(c) + 9) // 10 - hits)
            needed_all = max(0, (9 * len(rows) + 9) // 10 - len(passing))
            projects_seen[project] = dict(objects=len(rows), matched=len(passing), c_objects=len(c),
                                          c_matched=hits, needed_for_90_percent=needed_all, c_needed_for_90_percent=needed)
            total += len(rows)
            matched += len(passing)
            c_total += len(c)
            c_matched += hits
            lines.append(f"| {project} | {len(passing)}/{len(rows)} | {hits}/{len(c)} | {needed_all} / {needed} |")
            for r in rows:
                if r["matched"] == "True":
                    continue
                stage = ("inventory" if not r["source"] or not r["source"].endswith(".c") else
                         "generate" if r["generated"] != "True" else
                         "elaborate" if r["elaborated"] != "True" else "compare")
                groups[stage, failure_group(r["reason"])].append((project, r["member"]))
        lines.extend(["", f"Measured objects: {matched}/{total}. Measured C objects: {c_matched}/{c_total}.",
                      "", "| Stage | Diagnostic | Objects | Projects | Example |", "| --- | --- | ---: | ---: | --- |"])
        ranking = []
        for (stage, reason), instances in sorted(groups.items(), key=lambda item: (-len(item[1]), item[0])):
            names = sorted({pr for pr, _ in instances})
            ranking.append(dict(stage=stage, diagnostic=reason, members=len(instances), projects=names,
                                examples=[f"{pr}/{unit}" for pr, unit in instances[:5]]))
        for item in ranking[:15]:
            lines.append(f"| {item['stage']} | {markdown(item['diagnostic'])} | {item['members']} | "
                         f"{len(item['projects'])} | {markdown(item['examples'][0])} |")
        report[engine] = dict(projects=projects_seen, measured_objects=total, matched_objects=matched,
                              measured_c=c_total, matched_c=c_matched, diagnostics=ranking)
    (out / "coverage.md").write_text("\n".join(lines) + "\n")
    (out / "coverage.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("metrics", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    projects = sorted(tomllib.loads((ROOT / "lakefile.toml").read_text())["translation"])
    summarize(args.metrics, args.out, projects)
