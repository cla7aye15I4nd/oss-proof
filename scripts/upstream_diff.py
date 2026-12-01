"""Check each moving upstream pin against the remote's advertised default branch."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
SHA = re.compile(r"[0-9a-f]{40}")


def git(*args, cwd=None, binary=False):
    return subprocess.run(
        ["git", *args], cwd=cwd, check=True, stdout=subprocess.PIPE, text=not binary,
        timeout=180, env={**os.environ, "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": "https"},
    ).stdout


def default_head(url):
    query = ("ls-remote", "--symref", "--exit-code", "--", url, "HEAD")
    try:
        refs = git(*query).splitlines()
    except subprocess.CalledProcessError as exc:
        if exc.returncode != 128:
            raise
        # Protocol v0 advertises HEAD in the initial response and avoids a second HTTP request.
        refs = git("-c", "protocol.version=0", *query).splitlines()
    branch = next((s.split("\t")[0].removeprefix("ref: refs/heads/")
                   for s in refs if s.startswith("ref: refs/heads/") and s.endswith("\tHEAD")), None)
    tip = next((s.split("\t")[0] for s in refs if s.endswith("\tHEAD") and SHA.fullmatch(s.split("\t")[0])), None)
    if not branch or not tip:
        raise ValueError("remote did not advertise a default branch and a commit")
    return branch, tip


def save_diff(out, url, pin, tip, files):
    with tempfile.TemporaryDirectory() as repo:
        git("init", "-q", cwd=repo)
        git("remote", "add", "upstream", url, cwd=repo)
        git("fetch", "--quiet", "--no-tags", "--filter=blob:none", "--depth=1", "upstream", pin, tip, cwd=repo)
        flags = ["diff", "--no-ext-diff", "--no-textconv", "--no-renames"]
        (out / "changed-files.txt").write_text(git(*flags, "--name-status", pin, tip, cwd=repo))
        if files:
            (out / "translated-files.patch").write_bytes(
                git("--literal-pathspecs", *flags, pin, tip, "--", *files, cwd=repo, binary=True))


def check(item, out):
    name, spec = item
    if not re.fullmatch(r"[A-Za-z0-9_-]+", name):
        raise ValueError(f"invalid project name {name!r}")
    pin = spec["commit"]
    if not SHA.fullmatch(pin):
        raise ValueError(f"{name} needs a full commit ID")
    policy = spec.get("revision-policy", "default-branch")
    if policy == "proved-pin":
        return name, "—", pin, "—", "proved pin"
    if policy != "default-branch":
        raise ValueError(f"{name} has unknown revision-policy {policy!r}")
    branch = tip = "—"
    try:
        branch, tip = default_head(spec["url"])
        if pin == tip:
            return name, branch, pin, tip, "current"
        if out:
            dest = out / name
            dest.mkdir(parents=True, exist_ok=True)
            save_diff(dest, spec["url"], pin, tip, spec.get("files", []))
        return name, branch, pin, tip, "different"
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        print(f"{name}: {exc}", flush=True)
        return name, branch, pin, tip, "check failed"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, default=ROOT / "lakefile.toml")
    parser.add_argument("--report", type=Path, help="save the summary and diffs in a fresh directory")
    args = parser.parse_args()
    config = tomllib.loads(args.config.read_text())
    projects = dict(config["upstream"])
    for name, recipe in config.get("translation", {}).items():
        for source in recipe.get("bootstrap-checkouts", []):
            if source.get("revision-policy") == "default-branch":
                # Imported source files can live in the bootstrap repository at the same paths.
                projects[f"{name}-bootstrap-{source['directory']}"] = {
                    "files": projects[name].get("files", []), **source,
                }
    if args.report:
        args.report.mkdir(parents=True, exist_ok=True)
        if any(args.report.iterdir()):
            parser.error("--report must be empty")
    with ThreadPoolExecutor(max_workers=4) as pool:
        rows = list(pool.map(lambda pair: check(pair, args.report), sorted(projects.items())))
    table = ["| Library or bootstrap source | Default branch | Pin | Remote HEAD | Result |",
             "| --- | --- | --- | --- | --- |"]
    for name, branch, pin, tip, status in rows:
        table.append(f"| {name} | `{branch}` | `{pin}` | `{tip}` | {status} |")
    summary = "\n".join(table) + "\n"
    print(summary, end="")
    if args.report:
        (args.report / "summary.md").write_text(summary)
    return int(any(row[-1] not in {"current", "proved pin"} for row in rows))


if __name__ == "__main__":
    raise SystemExit(main())
