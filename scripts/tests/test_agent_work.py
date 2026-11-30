import concurrent.futures
import importlib.util
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

path = Path(__file__).resolve().parents[1] / "agent-work.py"
spec = importlib.util.spec_from_file_location("agent_work", path)
work = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = work
spec.loader.exec_module(work)


class WorkQueueTests(unittest.TestCase):
    def test_parallel_workers_lease_whole_unit_and_recover_after_expiry(self):
        with tempfile.TemporaryDirectory() as folder:
            repo = Path(folder)
            subprocess.run(["git", "init", "--quiet", str(repo)], check=True)
            tasks = [work.Task("prove", "example", "pin", "one.c", symbol=s, module="Example.Code.One") for s in ("first", "second")]
            tasks.append(work.Task("contract", "example", "pin", "two.c", module="Example.Code.Two"))
            def claim(agent):
                with work.leases() as con:
                    return work.claim(con, tasks, agent)
            with patch.dict(os.environ, OSS_PROOF_WORK_REMOTE=""), patch.object(work, "ROOT", repo), concurrent.futures.ThreadPoolExecutor(2) as pool:
                tickets = list(pool.map(claim, ("agent-a", "agent-b")))
                self.assertEqual({t["task"]["source"] for t in tickets}, {"one.c", "two.c"})
                self.assertIsNone(claim("agent-c"))
                old = tickets[0]["token"]
                with work.leases() as con:
                    con.execute("UPDATE leases SET expires=0 WHERE token=?", (old,))
                self.assertNotEqual(claim("agent-c")["token"], old)
                with work.leases() as con, self.assertRaises(ValueError):
                    work.ticket_task(con, old)

    def test_independent_clones_share_claims_and_reject_stale_writes(self):
        with tempfile.TemporaryDirectory() as folder, patch.dict(os.environ, OSS_PROOF_WORK_REMOTE="origin"):
            root = Path(folder)
            remote = root / "remote.git"
            subprocess.run(["git", "init", "--bare", "--quiet", str(remote)], check=True)
            clones = [root / name for name in ("a", "b")]
            for repo in clones:
                subprocess.run(["git", "init", "--quiet", str(repo)], check=True)
                subprocess.run(["git", "remote", "add", "origin", str(remote)], cwd=repo, check=True)
            task = work.Task("translate", "example", "pin", "one.c", "cfg")
            with patch.object(work, "ROOT", clones[0]), work.leases() as con:
                first = work.claim(con, [task], "a")
            with patch.object(work, "ROOT", clones[1]):
                with work.leases() as con:
                    self.assertIsNone(work.claim(con, [task], "b"))
                    self.assertEqual(work.ticket_task(con, first["token"]), task)
                with self.assertRaises(work.LeaseRace):
                    work.publish_snapshot("origin", "", [])
                with work.leases() as con:
                    con.execute("DELETE FROM leases WHERE token=?", (first["token"],))
            with patch.object(work, "ROOT", clones[0]), work.leases() as con:
                self.assertIsNotNone(work.claim(con, [task], "a"))

    def test_evidence_requires_the_pinned_symbol_and_the_requested_stage(self):
        inv = work.Inventory.__new__(work.Inventory)
        inv.pins = {"example": "pin"}
        inv.pending_units = set()
        unit = {"functions": ["f"], "reviewed": ["f"], "proved": []}
        inv.registered = {("example", "cfg", "one.c"): unit}
        args = ("example", "pin", "one.c", "cfg", "f")
        self.assertTrue(inv.complete(work.Task("contract", *args)))
        self.assertFalse(inv.complete(work.Task("prove", *args)))
        unit["proved"] = ["f"]
        self.assertTrue(inv.complete(work.Task("prove", *args)))
        self.assertFalse(inv.complete(work.Task("prove", "example", "old", "one.c", "cfg", "f")))
        inv.pending_units.add(("example", "cfg", "one.c"))
        self.assertFalse(inv.complete(work.Task("prove", *args)))
        inv.pending_units.clear()
        unit["assumed"] = ["allocator"]
        link = work.Task("link", "example", "pin", "one.c", "cfg", "allocator")
        self.assertFalse(inv.complete(link))
        unit["assumed"] = []
        self.assertTrue(inv.complete(link))
        unit["functions"] = []
        self.assertFalse(inv.complete(work.Task("prove", *args)))


if __name__ == "__main__":
    unittest.main()
