"""Aggregate translation coverage and rank recurring diagnostics across real archive members."""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import tomllib

from translation_batch import failure_group

ROOT = Path(__file__).resolve().parents[1]


def markdown(text):
    return str(text).replace("|", "&#124;").replace("\n", " ")


def stable_members(rows, counterpart_rows=None):
    """Build stable archive/member IDs, rejecting identities that could collide."""
    paths_by_name = defaultdict(set)
    counterpart_ids_by_name = defaultdict(set)
    for row in rows:
        paths_by_name[Path(row["archive"]).name].add(row["archive"])
    for row in counterpart_rows or []:
        archive_id = row.get("archive_id", "").strip()
        if archive_id:
            counterpart_ids_by_name[Path(archive_id).name].add(archive_id)
    keys = []
    for row in rows:
        canonical = (row.get("canonical_key") or "").strip()
        if canonical:
            keys.append(f"id:{canonical}")
            continue
        archive_id = row.get("archive_id", "").strip()
        if archive_id:
            archive = f"id:{archive_id}"
        else:
            name = Path(row["archive"]).name
            if len(paths_by_name[name]) != 1:
                return None, f"duplicate archive basename: {name}"
            candidate_ids = counterpart_ids_by_name[name]
            if len(candidate_ids) > 1:
                return None, f"multiple archive_id values share basename: {name}"
            archive = f"id:{next(iter(candidate_ids))}" if candidate_ids else f"name:{name}"
        keys.append(f"{archive}::{row['member']}")
    duplicates = [key for key, count in Counter(keys).items() if count > 1]
    if duplicates:
        return None, "duplicate archive/member identity"
    return {
        key: {"matched": row["matched"] == "True", "reference_sha256": row["reference_sha256"]}
        for key, row in zip(keys, rows)
    }, None


def read_coverage(root, project, engine):
    path = root / f"translation-metrics-{project}" / engine / "coverage.tsv"
    if not path.exists():
        return None
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def summarize(root, out, projects, previous=None):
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
            rows = read_coverage(root, project, engine)
            if rows is None:
                projects_seen[project] = None
                lines.append(f"| {project} | inventory or run incomplete | — | — |")
                continue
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
            members, identity_error = stable_members(rows)
            projects_seen[project]["members"] = members
            projects_seen[project]["member_identity_error"] = identity_error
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
    if previous is not None:
        comparison = {}
        for engine in ("frontend", "proof"):
            per_project = {}
            for project, current in report[engine]["projects"].items():
                old_rows = read_coverage(previous, project, engine)
                if current is None or old_rows is None:
                    per_project[project] = {"status": "unmeasured"}
                    continue
                current_rows = read_coverage(root, project, engine)
                old, old_identity_error = stable_members(old_rows, current_rows)
                new = current["members"]
                if old_identity_error or current["member_identity_error"]:
                    per_project[project] = {
                        "status": "identity_ambiguous",
                        "reason": old_identity_error or current["member_identity_error"],
                        "matched_delta": current["matched"] - sum(row["matched"] == "True" for row in old_rows),
                    }
                    continue
                shared = old.keys() & new.keys()
                gained = sorted(key for key in shared if new[key]["matched"] and not old[key]["matched"])
                regressed = sorted(key for key in shared if old[key]["matched"] and not new[key]["matched"])
                same_bytes = [key for key in shared if old[key]["reference_sha256"] and
                              old[key]["reference_sha256"] == new[key]["reference_sha256"]]
                added = sorted(new.keys() - old.keys())
                removed = sorted(old.keys() - new.keys())
                per_project[project] = {
                    "status": "compared",
                    "matched_delta": current["matched"] - sum(row["matched"] for row in old.values()),
                    "shared_members": len(shared),
                    "same_reference_object_bytes": len(same_bytes),
                    "reference_bytes_comparable": bool(shared) and len(same_bytes) == len(shared),
                    "upstream_and_configuration_identical": "not recorded in coverage metrics",
                    "added_members": added,
                    "removed_members": removed,
                    "newly_matched": gained,
                    "regressed": regressed,
                }
            comparison[engine] = per_project
        report["comparison"] = comparison
        lines.extend(["", "## Change from previous metrics", "",
                      "Members use archive_id when present, otherwise a unique archive basename, plus member name; absolute build paths are ignored. Duplicate archive basenames or duplicate archive/member identities are marked identity_ambiguous. Matching names alone do not establish identical source or build configuration. Reference object SHA-256 equality is reported separately. Added or removed members are separate from match transitions; missing project coverage is unmeasured."])
        for engine in ("frontend", "proof"):
            lines.extend(["", f"### {engine}", "",
                          "| Project | Matched change | Newly matched | Regressed | Added | Removed | Status |",
                          "| --- | ---: | ---: | ---: | ---: | ---: | --- |"])
            for project, item in comparison[engine].items():
                if item["status"] != "compared":
                    lines.append(f"| {project} | — | — | — | — | — | {item['status']} |")
                    continue
                lines.append(f"| {project} | {item['matched_delta']:+d} | {len(item['newly_matched'])} | "
                             f"{len(item['regressed'])} | {len(item['added_members'])} | "
                             f"{len(item['removed_members'])} | compared |")
    (out / "coverage.md").write_text("\n".join(lines) + "\n")
    (out / "coverage.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("metrics", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--previous", type=Path, help="previous translation metrics directory")
    args = parser.parse_args()
    projects = sorted(tomllib.loads((ROOT / "lakefile.toml").read_text())["translation"])
    summarize(args.metrics, args.out, projects, args.previous)
