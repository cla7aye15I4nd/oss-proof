#!/usr/bin/env python3
"""Discover work from pinned trees and Lean; coordinate workers sharing a Git repository."""
import argparse
from collections import Counter
from contextlib import contextmanager
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import runpy
import secrets
import sqlite3
import subprocess
import sys
import shutil
import time
import tomllib

ROOT = Path(__file__).resolve().parents[1]
LAKE = os.environ.get("LAKE") or shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
SWEEP = runpy.run_path(str(ROOT / "scripts/translate-sweep.py"))
ORDER = ["brotli", "libidn2", "rtmpdump", "libpsl", "zlib", "zstd"]
KINDS = ["fetch", "translate", "configure", "contract", "prove", "link"]
LEASE_SECONDS = 4 * 60 * 60


def output(command, cwd=None):
    return subprocess.check_output(command, cwd=cwd or ROOT, text=True)


def show(value):
    print(json.dumps(value, ensure_ascii=False, indent=2))


@dataclass(frozen=True)
class Task:
    kind: str
    project: str
    pin: str
    source: str = ""
    group: str = ""
    symbol: str = ""
    module: str = ""

    @property
    def lane(self):
        # All functions and build configurations of one source share hand-edited files.
        return json.dumps([self.project, self.pin, self.source])

    def describe(self):
        d = asdict(self)
        if self.kind == "translate":
            d["run"] = ["python3", "-IB", "scripts/project-unit.py", self.group, self.source]
        elif self.kind == "fetch":
            d["run"] = ["make", "fetch", "REPO=" + self.project]
        elif self.kind in ("contract", "prove", "link"):
            proj, _, unit = self.module.split(".", 2)
            d["edit"] = (f"lean/projects/{proj}/Code/{unit.replace('.', '/')}.lean" if self.kind == "contract"
                         else f"lean/projects/{proj}/Proofs/{unit.rsplit('.', 1)[-1]}/")
            d["verify"] = ["make", "check-unit", "MODULE=" + proj + ".Safety"]
        else:
            d["inspect"] = ["git", "-C", "upstream/" + self.project, "show", self.pin + ":" + self.source]
            d["edit"] = ["scripts/translate-sweep.py", "scripts/translate-libs.json"]
            d["guide"] = "docs/ROADMAP.md"
        return d


class Inventory:
    def __init__(self):
        pins = output(["python3", "-IB", str(ROOT / "scripts/upstreams.py"), "pins"])
        self.pins = dict(row.split("\t")[:2] for row in pins.splitlines()[1:] if "\t" in row)
        self.units = [json.loads(s) for s in output([LAKE, "exe", "proof-examples", "inventory"]).splitlines() if s]
        self.registered = {(u["project"], u["group"], u["source"]): u for u in self.units}
        self.configured = {}
        self.trees = {}
        self.assembly_sources = {}
        self.pending_target_models = {}
        self.pending_units = set()
        self.tasks = []
        self.discover()

    def discover(self):
        for u in self.units:
            group, source = u["group"], u["source"]
            default_flags = SWEEP["LIBS"][group][2]
            flags = SWEEP["FILE_FLAGS"].get((group, source), default_flags)
            target = next((f.split("=", 1)[1] for f in reversed(flags) if f.startswith("--target=")),
                          "x86_64-unknown-linux-gnu")
            if target not in {"x86_64-unknown-linux-gnu", "x86_64-linux-gnu", "x86_64-pc-linux-gnu"}:
                self.pending_units.add((u["project"], group, source))
                self.pending_target_models.setdefault(u["project"], {}).setdefault(target, []).append(source)
                continue
            for symbol in u["functions"]:
                if symbol not in u["proved"]:
                    kind = "prove" if symbol in u["reviewed"] else "contract"
                    self.tasks.append(Task(kind, u["project"], self.pins[u["project"]], u["source"],
                                           u["group"], symbol, u["module"]))
            for symbol in u["assumed"]:
                if symbol not in u["functions"] or symbol in u["proved"]:
                    self.tasks.append(Task("link", u["project"], self.pins[u["project"]], u["source"],
                                           u["group"], symbol, u["module"]))
        for project, pin in self.pins.items():
            src = ROOT / "upstream" / project
            if not (src / ".git").exists():
                self.tasks.append(Task("fetch", project, pin))
                continue
            files = output(["git", "ls-tree", "-rz", "--name-only", pin], cwd=src).split("\0")
            self.trees[project] = set(files)
            self.assembly_sources[project] = sum(Path(f).suffix in (".S", ".s", ".asm") for f in files)
            groups = {}
            for group, (repo, globs, _) in SWEEP["LIBS"].items():
                if repo == project:
                    for f in SWEEP["lib_files"](str(src), globs):
                        rel = os.path.relpath(f, src)
                        groups.setdefault(rel, []).append(group)
            self.configured[project] = groups
            for path in files:
                suffix = Path(path).suffix
                if suffix != ".c":
                    continue
                if path not in groups:
                    self.tasks.append(Task("configure", project, pin, path))
                for group in groups.get(path, []):
                    if (project, group, path) not in self.registered:
                        self.tasks.append(Task("translate", project, pin, path, group))
        self.tasks.sort(key=lambda t: (KINDS.index(t.kind),
            ORDER.index(t.project) if t.project in ORDER else len(ORDER), t.project, t.source, t.group, t.symbol))

    def complete(self, t):
        if self.pins.get(t.project) != t.pin:
            return False
        if t.kind == "fetch":
            return t.project in self.trees
        if t.kind == "configure":
            return t.source in self.configured.get(t.project, {})
        u = self.registered.get((t.project, t.group, t.source))
        if t.kind == "translate":
            return u is not None
        if (t.project, t.group, t.source) in self.pending_units:
            return False
        if t.kind == "link":
            return bool(u and t.symbol not in u["assumed"])
        if t.kind in ("contract", "prove"):
            return bool(u and t.symbol in u["functions"] and t.symbol in
                        u["reviewed" if t.kind == "contract" else "proved"])
        raise ValueError(f"unsupported task kind: {t.kind}")


class LeaseRace(Exception):
    pass


REMOTE_REF = "refs/heads/oss-proof-agent-leases"


def remote_snapshot(remote):
    listing = output(["git", "ls-remote", remote, REMOTE_REF]).split()
    if not listing:
        return "", []
    old = listing[0]
    subprocess.run(["git", "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", remote, REMOTE_REF],
                   cwd=ROOT, check=True)
    return old, json.loads(output(["git", "show", old + ":leases.json"]))


def publish_snapshot(remote, old, rows):
    def git_input(args, data):
        return subprocess.check_output(["git", *args], cwd=ROOT, input=data, text=True).strip()
    blob = git_input(["hash-object", "-w", "--stdin"], json.dumps(rows) + "\n")
    tree = git_input(["mktree"], f"100644 blob {blob}\tleases.json\n")
    commit = git_input(["-c", "user.name=oss-proof queue", "-c", "user.email=queue@localhost",
                        "commit-tree", tree, *(["-p", old] if old else [])], "Update agent leases\n")
    push = subprocess.run(["git", "push", "--porcelain", "--force-with-lease=" + REMOTE_REF + ":" + old,
                           remote, commit + ":" + REMOTE_REF], cwd=ROOT, capture_output=True, text=True)
    if push.returncode:
        current = output(["git", "ls-remote", remote, REMOTE_REF]).split()
        if (current[0] if current else "") != old:
            raise LeaseRace("another worker updated the lease ledger")
        raise ValueError(push.stderr.strip() or push.stdout.strip())


@contextmanager
def leases():
    remote = os.environ.get("OSS_PROOF_WORK_REMOTE")
    if remote:
        if remote not in output(["git", "remote"]).splitlines():
            raise ValueError("OSS_PROOF_WORK_REMOTE must name a configured Git remote")
        old, snapshot = remote_snapshot(remote)
        database = ":memory:"
    else:
        shared = Path(output(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"]).strip())
        database = shared / "oss-proof-work.sqlite"
    con = sqlite3.connect(database, timeout=30)
    try:
        with con:
            con.execute("CREATE TABLE IF NOT EXISTS leases (lane TEXT PRIMARY KEY, token TEXT UNIQUE, "
                        "agent TEXT, expires INTEGER, task TEXT)")
            con.execute("BEGIN IMMEDIATE")
            if remote:
                con.executemany("INSERT INTO leases VALUES (?,?,?,?,?)", snapshot)
            con.execute("DELETE FROM leases WHERE expires <= ?", (int(time.time()),))
            before = con.total_changes
            yield con
            if remote and con.total_changes != before:
                rows = list(con.execute("SELECT * FROM leases ORDER BY lane"))
                publish_snapshot(remote, old, rows)
    finally:
        con.close()


def record(row):
    token, agent, expires, raw = row
    return {"token": token, "agent": agent, "expires_unix": expires, "task": Task(**json.loads(raw)).describe()}


def claim(con, tasks, agent):
    held = dict(con.execute("SELECT lane, agent FROM leases"))
    for t in tasks:
        if t.lane in held:
            continue
        token = secrets.token_hex(12)
        expires = int(time.time()) + LEASE_SECONDS
        raw = json.dumps(asdict(t))
        con.execute("INSERT INTO leases VALUES (?,?,?,?,?)", (t.lane, token, agent, expires, raw))
        return record((token, agent, expires, raw))
    return None


def ticket_task(con, token):
    row = con.execute("SELECT task FROM leases WHERE token=?", (token,)).fetchone()
    if not row:
        raise ValueError("unknown or expired lease")
    return Task(**json.loads(row[0]))


def integration_tip():
    remote = os.environ.get("OSS_PROOF_WORK_REMOTE")
    if not remote:
        return output(["git", "rev-parse", "refs/heads/main"]).strip()
    if remote not in output(["git", "remote"]).splitlines():
        raise ValueError("unknown lease remote")
    row = output(["git", "ls-remote", "--exit-code", remote, "refs/heads/main"]).split()
    return row[0]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    cmd = ap.add_subparsers(dest="action", required=True)
    for name in ("summary", "next", "claim", "work"):
        p = cmd.add_parser(name)
        p.add_argument("--project")
        p.add_argument("--kind", choices=KINDS if name != "work" else ["fetch", "translate"])
        if name in ("claim", "work"):
            p.add_argument("--agent", required=True)
    cmd.add_parser("leases")
    for name in ("renew", "release", "done"):
        cmd.add_parser(name).add_argument("token")
    args = ap.parse_args()
    if args.action in ("renew", "release", "done", "leases"):
        with leases() as con:
            if args.action == "leases":
                show([record(r) for r in con.execute("SELECT token,agent,expires,task FROM leases ORDER BY expires")])
                return
            task = ticket_task(con, args.token)
        if args.action == "done":
            if not Inventory().complete(task):
                ap.error("completion evidence is missing for this pin and task")
            if task.kind in ("translate", "contract", "prove", "link"):
                project, = [p for p in (ROOT / "lean/projects").iterdir() if p.name.lower() == task.project and p.is_dir()]
                if output(["git", "status", "--porcelain", "--", str(project)]).strip():
                    ap.error("commit the project's changes before closing this lease")
                if output(["git", "rev-parse", "HEAD"]).strip() != integration_tip():
                    ap.error("verify completion from the integrated main commit")
                subprocess.run(["make", "check-unit", "MODULE=" + project.name + ".Safety"], cwd=ROOT, check=True)
                if task.kind == "translate":
                    subprocess.run([sys.executable, "-IB", "scripts/project-unit.py", task.group,
                                    task.source, "--check"], cwd=ROOT, check=True)
        with leases() as con:
            ticket_task(con, args.token)
            if args.action == "renew":
                con.execute("UPDATE leases SET expires=? WHERE token=?", (int(time.time()) + LEASE_SECONDS, args.token))
            else:
                con.execute("DELETE FROM leases WHERE token=?", (args.token,))
        show({"action": args.action, "task": task.describe()})
        return
    inv = Inventory()
    if args.project and args.project not in inv.pins:
        ap.error("unknown project")
    tasks = [t for t in inv.tasks if (not args.project or args.project == t.project)
             and (not args.kind or args.kind == t.kind)]
    if args.action == "work":
        tasks = [t for t in tasks if t.kind in ("fetch", "translate")]
    if args.action == "summary":
        summary = {p: dict(Counter(t.kind for t in tasks if t.project == p),
                           assembly_sources=inv.assembly_sources.get(p))
                   for p in inv.pins if not args.project or p == args.project}
        for project, targets in inv.pending_target_models.items():
            if project in summary:
                summary[project]["pending_target_models"] = targets
        for descriptor in sorted((ROOT / "examples").glob("*/project.toml")):
            profile = tomllib.loads(descriptor.read_text())
            project = profile.get("source", {}).get("project")
            if project in summary:
                directory = str(descriptor.parent.relative_to(ROOT))
                summary[project].setdefault("independent_proofs", []).append({
                    "package": directory, "theorem": profile["proof"]["theorem"],
                    "verify": ["make", "check-project", "PROJECT=" + directory]})
        show(summary)
        return
    if args.action in ("claim", "work"):
        if subprocess.run(["git", "merge-base", "--is-ancestor", integration_tip(), "HEAD"], cwd=ROOT).returncode:
            raise ValueError("update this worktree with main before claiming work")
    with leases() as con:
        if args.action == "next":
            busy = {lane for lane, in con.execute("SELECT lane FROM leases")}
            t = next((t for t in tasks if t.lane not in busy), None)
            show(t.describe() if t else None)
            return
        ticket = claim(con, tasks, args.agent)
    show(ticket)
    sys.stdout.flush()
    if ticket and args.action == "work":
        subprocess.run(ticket["task"]["run"], cwd=ROOT, check=True)


if __name__ == "__main__":
    try:
        for attempt in range(6):
            try:
                main()
                break
            except LeaseRace as error:
                if attempt == 5:
                    raise ValueError(str(error)) from error
                time.sleep(0.1 * (attempt + 1))
    except (ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
