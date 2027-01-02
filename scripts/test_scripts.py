#!/usr/bin/env python3
"""Tests of the coordination scripts, without network access: python3 scripts/test_scripts.py"""
import base64
import contextlib
import datetime as dt
import hashlib
import importlib.util
import io
import itertools
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import unittest
import zipfile
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
# As in CI, `gh` has no login here. So a test that asks GitHub by mistake fails everywhere.
for name in ("GH_TOKEN", "GITHUB_TOKEN"):
    os.environ.pop(name, None)
os.environ["GH_CONFIG_DIR"] = os.path.join(HERE, "no-login")


def load(name):
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), os.path.join(HERE, name + ".py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


claim, classify, compare, enqueue, extra, project_cache, queue_cache, stale, sync, tasks, work = map(
    load, ["claim", "classify-pr", "compare-tasks", "enqueue", "extra-cache",
           "project-cache", "queue-cache", "release-stale-claims", "sync-issues", "tasks", "work-items"])
gate, contributors = enqueue.gate, claim.contributors
check_sources = gate.check_sources
ci_deps = load("ci-deps")
light = load("light-build")
queue_compare = load("queue-compare")
review_queue = load("review-queue")
first = load("first-file")


# What a marker or a number in somebody's text can contain.
UNREADABLE = ['{"verdict": "approve", "rubrics": [1]}', '{"verdict": "approve", "rubrics": "green"}',
              '{"verdict": "block", "head": ["a"]}', '{"verdict": "block", "head": 7}', '{"verdict": }',
              '{"verdict": 7}',
              # How long a number and how deep a list may be depends on the version of Python.
              '{"verdict": ' + "9" * 5000 + "}",
              '{"verdict": ' + "[" * 30000 + "]" * 30000 + "}"]


def import_header(*names):
    # Lean 4.34.1 emits two implicit Init imports in an ordinary file.
    items = [{"module": m} for m in ("Init", "Init", *names)]
    return json.dumps({"imports": [{"errors": [], "result": {"imports": items}}]})


class BuildSample(unittest.TestCase):
    def test_import_budget(self):
        pick = load("sample-build").sample
        graph = {"A": ["Mathlib"], "B": ["A"], "C": ["B"], "D": ["C"], "E": []}
        sizes = {name: i * 100 for i, name in enumerate(graph)}
        for count in range(1, 6):
            names = pick(graph, sizes, count)
            self.assertEqual(len(set(names)), count)
            self.assertEqual(names, pick(dict(reversed(list(graph.items()))), sizes, count))
            for name in names:
                self.assertTrue(set(graph[name]).intersection(graph).issubset(names))

    def test_fresh_and_exact(self):
        measure = load("sample-build").measure
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(subprocess, "run") as build:
            old = os.getcwd()
            os.chdir(tmp)
            try:
                out = pathlib.Path(".lake/build/lib/lean/SectionConjecture")
                def compile_one(*args, **kwargs):
                    out.mkdir(parents=True)
                    (out / "A.olean").touch()
                build.side_effect = compile_one
                self.assertGreaterEqual(measure(["SectionConjecture.A"]), 0)
                with self.assertRaisesRegex(ValueError, "fresh"):
                    measure(["SectionConjecture.A"])
                build.assert_called_once_with(["lake", "build", "SectionConjecture.A"], check=True)
                shutil.rmtree(".lake")
                with self.assertRaisesRegex(ValueError, "extra"):
                    measure(["SectionConjecture.B"])
            finally:
                os.chdir(old)


class CleanBuild(unittest.TestCase):
    def setUp(self):
        self.clean = load("clean-build")
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(tmp.name)
        pathlib.Path(".lake").mkdir()
        env = mock.patch.dict(os.environ, GITHUB_STEP_SUMMARY="summary", GITHUB_OUTPUT="output",
                              GITHUB_RUN_ID="12", GITHUB_RUN_ATTEMPT="2", GITHUB_SHA="abc")
        env.start()
        self.addCleanup(env.stop)

    def test_jobs_of_a_whole_build(self):
        c = self.clean
        graph = {"A": ["Mathlib"], "B": [], "C": ["A"], "D": ["B"], "E": ["C", "D"], "F": ["E"]}
        seconds = dict.fromkeys("ABCD", 30) | {"E": 20, "F": 1}
        batches = c.plan(graph, seconds, budget=35)
        self.assertEqual(batches, c.plan(dict(reversed(list(graph.items()))), seconds, budget=35))
        self.assertEqual((batches["wave1-0"], batches["wave1-1"]), (["A", "C"], ["B", "D"]))
        # E needs both workers' checkpoints. What remains then is little, so the last job does it.
        self.assertEqual((batches["wave2-0"], batches["finish-0"]), ([], ["E", "F"]))
        with mock.patch.object(c, "prepare") as prepare, mock.patch.object(c, "monitored") as run, \
                mock.patch.object(c, "collect") as collect:
            c.execute(batches, set(), "wave2", "1", True)
            c.execute(batches, set(), "wave2", "1", False)
            run.assert_not_called()
            prepare.assert_not_called()
            self.assertFalse(pathlib.Path("output").exists())
            c.execute(batches, set(), "wave1", "1", False)
            prepare.assert_called_once_with({}, set())
            run.assert_called_once_with(["lake", "build", "+B", "+D"])
            traces = c.BUILD / "lib/lean"
            traces.mkdir(parents=True)
            for name in graph:
                (traces / f"{name}.trace").touch()
            c.execute(batches, set(), "finish", "0", False)
            prepare.assert_called_with({"wave1-0": ["A", "C"], "wave1-1": ["B", "D"]}, set())
            run.assert_called_with(["lake", "build"])
            collect.assert_called_with(["E", "F"])
        with self.assertRaises(c.graphlib.CycleError):
            c.plan({"A": ["B"], "B": ["A"]}, {})

    def test_imports_complete_before_use(self):
        graph = {"A": ["Mathlib"], "B": [], "C": ["A"], "D": ["B"],
                 "E": ["C", "D"], "F": ["D"], "G": ["E", "F"], "H": ["G"]}
        for budget, reused in itertools.product((1, 7, 20), (set(), {"A"}, {"A", "B", "D"})):
            batches = self.clean.plan(graph, {"G": 50}, reused, budget)
            done = set(reused)
            for wave in range(1, self.clean.WAVES + 1):
                current = set()
                for slot in range(self.clean.WORKERS):
                    batch = batches[f"wave{wave}-{slot}"]
                    for name in batch:
                        self.assertNotIn(name, done | current)
                        self.assertLessEqual(set(graph[name]) & graph.keys(), done | set(batch))
                        current.add(name)
                done.update(current)
            self.assertFalse(done & set(batches["finish-0"]))
            self.assertEqual(done | set(batches["finish-0"]), set(graph))

    def test_little_work_needs_one_job(self):
        c = self.clean
        graph = {"A": [], "B": ["A"], "C": ["A"], "D": ["C"]}
        batches = c.plan(graph, {}, {"A", "B"})
        self.assertEqual({k: names for k, names in batches.items() if names}, {"finish-0": ["C", "D"]})
        self.assertFalse(any(c.plan(graph, {}, set(graph)).values()))
        times = c.measured()
        self.assertTrue(times and all(name.startswith("SectionConjecture") and s >= 60 for name, s in times.items()))

    def test_unchanged_modules(self):
        c = self.clean
        graph = {"A": [], "B": ["A"], "C": [], "D": ["C"]}
        for name in c.OUTSIDE:
            self.assertTrue(pathlib.Path(HERE, "..", name).is_file(), name)
        graph.update({"SectionConjecture.α": [], "SectionConjecture.B": ["SectionConjecture.α"]})
        with mock.patch.object(c.cache, "git") as git:
            git.side_effect = ["", "A.lean\0SectionConjecture/α.lean\0Removed.lean\0", "lean-toolchain\n"]
            self.assertEqual(c.unchanged(graph, "abc"), {"C", "D"})
            self.assertEqual(git.call_args_list[0].args, ("diff", "--name-only", "abc", "--", *c.OUTSIDE))
            self.assertIn("-z", git.call_args.args)
            self.assertEqual(c.unchanged(graph, "abc"), set())

    def test_workflow(self):
        # Match the actual guards and output wiring. Keep the offline tests stdlib only.
        workflow = pathlib.Path(HERE, "../.github/workflows/clean-build.yml").read_text()
        header, body = workflow.split("\njobs:\n")
        self.assertEqual(re.findall(r"^  (\w+):", header.split("\non:\n")[1].split("\npermissions:")[0],
                                    re.MULTILINE), ["workflow_dispatch"])
        self.assertIn("\nconcurrency:\n  group: clean-build\n  cancel-in-progress: false\n", header)
        uploads = re.findall(r"uses: actions/upload-artifact@(\S+)", workflow)
        self.assertEqual(len(uploads), 2)
        for revision in uploads:
            self.assertRegex(revision, r"^[0-9a-f]{40}$")
        self.assertRegex(header, r"\n      publish:\n        description: .*\n        type: boolean\n        default: false\n")
        fields = re.split(r"^  ([\w-]+):\n", body, flags=re.MULTILINE)
        jobs = dict(zip(fields[1::2], fields[2::2]))
        self.assertIn("    if: github.repository == 'AnabLab/section-conjecture' && "
                      "github.ref == 'refs/heads/main'\n", jobs["plan"])
        self.assertIn("          PUBLISH: ${{ inputs.publish }}\n", jobs["plan"])
        self.assertIn("      base: ${{ steps.start.outputs.base }}\n", jobs["plan"])
        self.assertIn("      mode: ${{ steps.start.outputs.mode }}\n", jobs["plan"])

        def needs(job, expected, anchor=""):
            actual = re.search(r"^    needs: " + anchor + r"\[([^]]+)\]", jobs[job], re.MULTILINE)
            self.assertIsNotNone(actual, job)
            self.assertEqual([s.strip() for s in actual[1].split(",")], expected, job)

        prior = ["plan"]
        for wave in range(1, self.clean.WAVES + 1):
            slots = [f"wave{wave}-{n}" for n in range(self.clean.WORKERS)]
            needs(slots[0], prior, f"&before{wave} ")
            for job in slots[1:]:
                self.assertIn(f"    needs: *before{wave}\n", jobs[job])
            for job in slots:
                if wave == 1:
                    self.assertIn("    if: needs.plan.outputs.mode == 'waves'\n", jobs[job])
                else:
                    self.assertNotRegex(jobs[job], r"(?m)^    if:")
            prior += slots
        needs("finish", prior)
        needs("validate", prior + ["finish"])
        self.assertEqual(fields[1::2], prior + ["finish", "validate", "compare", "publish"])
        first = jobs["wave1-0"]
        self.assertIn("    outputs: &checkpoint\n      artifact: ${{ steps.save.outputs.artifact-id }}\n"
                      "      digest: ${{ steps.save.outputs.artifact-digest }}\n    steps: &steps\n", first)
        self.assertIn("        id: save\n        if: steps.build.outputs.saved == 'true'\n", first)
        self.assertIn(f"LEAN_NUM_THREADS: {self.clean.COMPILERS}\n", first)
        for job in prior[2:] + ["finish"]:
            self.assertIn("    outputs: *checkpoint\n    steps: *steps\n", jobs[job])
        for job in ("wave1-0", "validate"):
            self.assertIn("BASE: ${{ needs.plan.outputs.base }}\n", jobs[job])
            self.assertIn("CHECKPOINTS: ${{ toJSON(needs) }}\n", jobs[job])
        self.assertIn("    if: >-\n      !cancelled() && needs.plan.result == 'success' &&\n"
                      "      (needs.plan.outputs.mode == 'finish' || (needs.plan.outputs.mode == 'waves' && success()))\n",
                      jobs["finish"])
        self.assertIn('    if: "!cancelled() && needs.finish.result == \'success\'"\n', jobs["validate"])
        self.assertIn("      digest: ${{ steps.pack.outputs.digest }}\n", jobs["validate"])
        self.assertIn("      artifact: ${{ steps.upload.outputs.artifact-id }}\n", jobs["validate"])
        self.assertIn('    needs: validate\n    if: "!cancelled() && needs.validate.result == \'success\'"\n',
                      jobs["compare"])
        self.assertIn("DIGEST: ${{ needs.validate.outputs.digest }}\n", jobs["compare"])
        self.assertIn("artifact-ids: ${{ needs.validate.outputs.artifact || '0' }}\n", jobs["compare"])
        self.assertIn("      - run: python3 scripts/clean-lane.py compare\n", jobs["compare"])
        publish = jobs["publish"]
        needs("publish", ["validate", "compare"])
        self.assertIn("    if: >-\n      !cancelled() && needs.compare.result == 'success' &&\n"
                      "      inputs.publish\n", publish)
        self.assertIn("    env: *result\n", publish)
        self.assertIn("      - *download\n", publish)
        self.assertRegex(publish, r"uses: actions/attest@[0-9a-f]{40} ")
        self.assertNotIn(": write", workflow.split("\n  publish:\n")[0])
        self.assertEqual(re.findall(r"run: (.*)", publish),
                         [f"python3 scripts/clean-lane.py {step}" for step in ("parts", "list")])

    def test_failed_build_never_collected(self):
        c = self.clean
        with mock.patch.object(c, "queue_first"), mock.patch.object(subprocess, "Popen") as start, \
                mock.patch.object(c, "collect") as collect:
            child = start.return_value.__enter__.return_value
            child.wait.return_value = 1
            for wave in ("wave1", "finish"):
                with self.assertRaisesRegex(SystemExit, "lake failed"):
                    c.execute({wave + "-0": ["A"]}, set(), wave, "0", False)
            collect.assert_not_called()

    def test_recompiled_imports_never_collected(self):
        c = self.clean
        a = c.BUILD / "lib/lean/Project/A.trace"
        a.parent.mkdir(parents=True)
        a.touch()
        os.utime(a, (1, 1))
        batches = {"wave1-0": ["Project.A"], "wave2-1": ["B"], "finish-0": []}
        with mock.patch.object(c, "prepare"), mock.patch.object(c, "monitored") as run, \
                mock.patch.object(c.time, "time_ns", return_value=2_000_000_000), \
                mock.patch.object(c, "collect") as collect:
            c.execute(batches, set(), "wave2", "1", False)
            collect.assert_called_once_with(["B"])
            run.side_effect = lambda command: os.utime(a, (3, 3))
            for earlier, reused in (batches, set()), ({"wave2-1": ["B"]}, {"Project.A"}):
                with self.assertRaisesRegex(SystemExit, "Project.A"):
                    c.execute(earlier, reused, "wave2", "1", False)
            collect.assert_called_once()

    def test_queue_priority(self):
        c = self.clean
        old = "2020-01-01T00:00:00Z"
        job = {"status": "in_progress", "created_at": old}
        def api(path):
            if "/jobs?" in path:
                return {"total_count": 1, "jobs": [job]}
            self.assertIn("event=merge_group", path)
            runs = [] if "status=queued" in path else [{"id": 8, "created_at": old}]
            return {"total_count": len(runs), "workflow_runs": runs}

        with mock.patch.object(c, "api", api), mock.patch.object(subprocess, "Popen") as start, \
                mock.patch.dict(os.environ, GH_TOKEN="read"), mock.patch.object(os, "killpg") as stop:
            child = start.return_value.__enter__.return_value
            child.pid, child.poll.return_value = 77, None
            def waited(timeout):
                if timeout == 300:
                    job["status"] = "queued"
                    raise subprocess.TimeoutExpired("lake", timeout)
            child.wait.side_effect = waited
            with self.assertRaisesRegex(SystemExit, "waiting"):
                c.monitored(["lake", "build"])
            self.assertNotIn("GH_TOKEN", start.call_args.kwargs["env"])
            stop.assert_called_once_with(77, c.signal.SIGTERM)
            job["created_at"] = dt.datetime.now(dt.timezone.utc).isoformat()
            c.queue_first()

    def test_poll_budget_and_outage(self):
        c = self.clean
        runs = [{"id": i, "created_at": "2020-01-01T00:00:00Z"} for i in range(35)]
        with mock.patch.object(c, "api") as api, mock.patch.object(subprocess, "Popen") as start:
            api.side_effect = [{"total_count": 0, "workflow_runs": []},
                               {"total_count": 35, "workflow_runs": runs},
                               *[{"total_count": 0, "jobs": []}] * 5, subprocess.TimeoutExpired("gh", 30)]
            child = start.return_value.__enter__.return_value
            child.wait.side_effect = [subprocess.TimeoutExpired("lake", 300), 0]
            c.monitored(["lake", "build"])
            self.assertEqual(api.call_count, 8)
            self.assertEqual(child.wait.call_args_list, [mock.call(timeout=300)] * 2)

    def test_retry_artifact_requests(self):
        c = self.clean
        archive = pathlib.Path("part.zip")

        def download(path, out):
            if api.call_count == 1:
                out.write(b"partial")
                raise subprocess.TimeoutExpired("gh", 300)
            out.write(b"ok")

        with mock.patch.object(c, "api") as api, mock.patch.object(c.time, "sleep"):
            api.side_effect = [subprocess.CalledProcessError(1, "gh"), {"artifacts": []}]
            self.assertEqual(c.artifact_api("list"), {"artifacts": []})
            api.reset_mock()
            api.side_effect = download
            c.artifact_api("zip", archive)
            self.assertEqual(archive.read_bytes(), b"ok")
            api.reset_mock()
            api.side_effect = subprocess.TimeoutExpired("gh", 30)
            with self.assertRaises(subprocess.TimeoutExpired):
                c.artifact_api("list")
            self.assertEqual(api.call_count, 4)

    def archive(self, module, number, extra=None):
        c = self.clean
        path = pathlib.Path(f"{number}.zip")
        data = pathlib.Path("data")
        data.write_bytes(b"test")
        with zipfile.ZipFile(path, "w") as z:
            for name in sorted(c.paths([module])[1]):
                z.write(data, name)
            if extra:
                z.writestr(extra, b"other")
        return {"id": number, "size_in_bytes": path.stat().st_size, "expired": False,
                "digest": "sha256:" + c.cache.digest(path),
                "workflow_run": {"id": 12, "head_branch": "main", "head_sha": "abc"}}

    def test_resume_same_run(self):
        c = self.clean
        first = dict(self.archive("A", 1), name="wave1-0-1")
        other = dict(self.archive("B", 2), name="wave1-1-2")
        def result(asset):
            return {"result": "success", "outputs": {"artifact": str(asset["id"]), "digest": asset["digest"][7:]}}

        needs = {"wave1-0": result(first), "wave1-1": result(other)}
        os.environ["CHECKPOINTS"] = json.dumps(needs)
        assets = [first, other, dict(first, id=3, name="wave1-0-2"), dict(first, id=4, name="wave1-0-01")]
        for field, value in [("id", 13), ("head_branch", "topic"), ("head_sha", "def")]:
            bad = dict(first, workflow_run={**first["workflow_run"], field: value})
            with self.assertRaisesRegex(ValueError, "source"):
                c.checkpoint("wave1-0", result(first), {1: bad})
        for name in ("wave1-0-01", "wave1-1-1", "wave1-0-3"):
            with self.assertRaisesRegex(ValueError, "source"):
                c.checkpoint("wave1-0", result(first), {1: dict(first, name=name)})
        for bad in ({}, {"result": "success"}, dict(result(first), result="failure")):
            with self.assertRaisesRegex(ValueError, "outputs"):
                c.checkpoint("wave1-0", bad, {1: first})
        with self.assertRaisesRegex(ValueError, "expired"):
            c.checkpoint("wave1-0", result(first), {3: dict(first, id=3)})
        with self.assertRaisesRegex(ValueError, "digest"):
            c.checkpoint("wave1-0", result(first), {1: dict(first, digest="sha256:" + "b" * 64)})

        def api(path, out=None):
            if out is None:
                self.assertEqual(path, "runs/12/artifacts?per_page=100")
                return {"total_count": len(assets), "artifacts": assets}
            self.assertIn(path, ("artifacts/1/zip", "artifacts/2/zip"))
            out.write(pathlib.Path(path.split("/")[1] + ".zip").read_bytes())

        previous = {"wave1-0": ["A"], "wave1-1": ["B"]}
        with mock.patch.object(c, "api", api), mock.patch.object(c, "queue_first"):
            other["expired"] = True
            with self.assertRaisesRegex(ValueError, "expired"):
                c.prepare(previous, set())
            other["expired"] = False
            with self.assertRaisesRegex(ValueError, "checkpoint files"):
                c.prepare({"wave1-0": ["B"]}, set())
            with self.assertRaisesRegex(ValueError, "outputs"):
                c.prepare({"wave2-1": ["B"]}, set())
            self.assertFalse(c.BUILD.exists())
            c.prepare(previous, set())
            with self.assertRaisesRegex(ValueError, "empty"):
                c.prepare({}, set())
        for name in c.paths(["A", "B"])[1]:
            self.assertEqual((c.BUILD / name).read_bytes(), b"test")
        (c.BUILD / "ir/A.setup.json").touch()
        c.collect(["A"])
        files = {p.relative_to(c.STAGE).as_posix() for p in c.STAGE.rglob("*") if p.is_file()}
        self.assertEqual(files, c.paths(["A"])[1])
        c.collect([])
        self.assertEqual(pathlib.Path("output").read_text(), "saved=true\nsaved=false\n")

    def test_file_contract(self):
        c = self.clean
        link = zipfile.ZipInfo("lib/lean/A.ir")
        link.external_attr = 0o120777 << 16
        extra = zipfile.ZipInfo("../unexpected")
        extra.external_attr = 0o100644 << 16
        for member in [link, extra]:
            info = self.archive("A", 1, member)
            with self.assertRaises(ValueError):
                list(c.members("1.zip", info["digest"], ["A"]))
        with self.assertRaises(ValueError):
            c.validate({"lib/lean/A.olean": 10}, ["A"])
        with self.assertRaises(ValueError):
            c.validate(dict.fromkeys(c.paths(["A"])[1], c.GIB + 1), ["A"])
        with self.assertRaises(ValueError):
            modules = list("ABCDEFG")
            c.validate(dict.fromkeys(c.paths(modules)[1], c.GIB), modules)


class CleanLane(unittest.TestCase):
    """A commit B after A, where only the module `New` differs."""
    A, B = "a" * 40, "b" * 40
    OLD, NEW = "SectionConjecture.Old", "SectionConjecture.New"

    def setUp(self):
        self.lane = load("clean-lane")
        self.build, self.cache = self.lane.build, self.lane.cache
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(tmp.name)
        env = mock.patch.dict(os.environ, GITHUB_STEP_SUMMARY="summary", GITHUB_OUTPUT="output", GITHUB_SHA=self.B)
        env.start()
        self.addCleanup(env.stop)
        # Releases as folders.
        self.releases = {"project-builds": pathlib.Path("ordinary"), "clean-builds": pathlib.Path("clean")}
        for folder in self.releases.values():
            folder.mkdir()
        for name, new in [("api", lambda path: [{"tag_name": name} for name in self.releases]),
                          ("release_assets", self.assets),
                          ("fetch", lambda name, path: shutil.copy(self.releases[self.cache.RELEASE] / name, path))]:
            patch = mock.patch.object(self.cache, name, new)
            patch.start()
            self.addCleanup(patch.stop)

    def assets(self):
        return {p.name: {"size": p.stat().st_size, "digest": "sha256:" + self.cache.digest(p)}
                for p in self.releases[self.cache.RELEASE].iterdir()}

    def files(self, module, text, command="lean"):
        log = [{"level": "trace", "message": f".> LEAN_PATH=x {command} {module}"},
               {"level": "warning", "message": "declaration uses `sorry`"}]
        return {name: json.dumps({"depHash": text, "log": log}).encode() if name.endswith(".trace") else text.encode()
                for name in self.build.paths([module])[1]}

    def pack(self, commit, base, saved):
        """`base`: reused modules. `saved`: the files from the build jobs, by module."""
        def members(batches):
            for m in itertools.chain(*batches.values()):
                for name, data in saved[m].items():
                    yield name, len(data), io.BytesIO(data)
        shutil.rmtree("clean-result", ignore_errors=True)
        with mock.patch.object(self.build, "saved", members), contextlib.redirect_stdout(io.StringIO()):
            self.lane.pack(base, {"finish-0": sorted(saved)}, commit)
        return pathlib.Path("output").read_text().split("digest=")[-1].strip()

    def publish(self, commit, files, release):
        path = pathlib.Path("upload")
        with tarfile.open(path, "w") as tar:
            for name, data in files.items():
                info = tarfile.TarInfo("./" + name)
                info.size = len(data)
                tar.addfile(info, io.BytesIO(data))
        part = self.releases[release] / f"{commit}.tar.zst.part00"
        subprocess.run(["zstd", "-q", "-f", path, "-o", part], check=True)
        part.with_suffix(".parts").write_text(json.dumps([[part.stat().st_size, self.cache.digest(part)]]))

    def test_increment_reuses_only_verified_modules(self):
        digest = self.pack(self.A, set(), {m: self.files(m, "first") for m in (self.OLD, self.NEW)})
        listing, parts = self.lane.checked(self.A, digest)
        for p in (listing, *parts):
            shutil.copy(p, "clean")
        with mock.patch.dict(os.environ, BASE=f"{self.A} {digest}"):
            self.pack(self.B, {self.OLD}, {self.NEW: self.files(self.NEW, "second")})
            found = self.lane.digests(*sorted(pathlib.Path("clean-result").glob("*.part??")))
            expected = {**self.files(self.OLD, "first"), **self.files(self.NEW, "second")}
            self.assertEqual(found.keys(), expected.keys())
            for name, data in expected.items():
                if not name.endswith(".trace"):
                    self.assertEqual(found[name], self.lane.hashlib.sha256(data).hexdigest())
            # The same archive installs on a build runner.
            with contextlib.redirect_stdout(io.StringIO()):
                self.build.prepare({}, {self.OLD})
            installed = {p.relative_to(self.build.BUILD).as_posix() for p in self.build.BUILD.rglob("*") if p.is_file()}
            self.assertEqual(installed, self.files(self.OLD, "").keys())
            # A build job can't replace a reused module, and a base can't lack one.
            with self.assertRaisesRegex(ValueError, "distinct"):
                self.pack(self.B, {self.OLD}, {self.NEW: self.files(self.OLD, "other")})
            with self.assertRaisesRegex(ValueError, "missing"):
                self.pack(self.B, {self.OLD, "SectionConjecture.Third"}, {self.NEW: self.files(self.NEW, "second")})
        with mock.patch.dict(os.environ, BASE=f"{self.A} {'0' * 64}"), self.assertRaisesRegex(ValueError, "digest"):
            self.pack(self.B, {self.OLD}, {self.NEW: self.files(self.NEW, "second")})

    def test_release_on_a_later_page(self):
        (self.releases["clean-builds"] / "asset").touch()
        pages = [[{"tag_name": "other"}] * 100, [{"tag_name": "clean-builds"}]]
        with mock.patch.object(self.cache, "api", side_effect=pages) as api:
            self.assertIn("asset", self.lane.stored("clean-builds"))
            self.assertTrue(api.call_args.args[0].endswith("&page=2"))

    def test_start_from_signed_ancestor(self):
        lane = self.lane
        self.publish(self.A, {}, "clean-builds")
        self.publish("c" * 40, {}, "clean-builds")  # not an ancestor
        digest = self.cache.digest(f"clean/{self.A}.tar.zst.parts")
        with mock.patch.object(self.cache, "git", return_value=f"{self.B}\n{self.A}\n"), \
                mock.patch.object(lane.subprocess, "run") as run:
            self.assertEqual(lane.newest(), f"{self.A} {digest}")
            command = run.call_args.args[0]
            self.assertEqual(command[:3], ["gh", "attestation", "verify"])
            self.assertIn("--deny-self-hosted-runners", command)
            options = dict(zip(command[4::2], command[5::2]))
            self.assertEqual(options["--source-digest"], self.A)
            self.assertEqual(options["--source-ref"], "refs/heads/main")
            self.assertEqual(options["--signer-workflow"], f"{self.cache.REPO}/.github/workflows/clean-build.yml")
            self.assertTrue(run.call_args.kwargs["check"])
            run.side_effect = subprocess.CalledProcessError(1, "gh")
            with self.assertRaises(subprocess.CalledProcessError):
                lane.newest()
            del self.releases["clean-builds"]
            self.assertEqual(lane.newest(), "")

    def test_preflight(self):
        self.publish(self.A, {}, "project-builds")
        empty = self.build.plan({}, {})
        with mock.patch.object(self.build, "work", return_value=(set(), empty)) as work, \
                mock.patch.dict(os.environ, COLD="true", PUBLISH="true"), contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(SystemExit, "No ordinary archive"):
                self.lane.main("start")
            work.assert_not_called()
            os.environ["PUBLISH"] = "false"
            self.lane.main("start")
            self.assertIn("No ordinary archive", pathlib.Path("summary").read_text())
            work.assert_called_once_with("")
            self.publish(self.B, {}, "project-builds")
            os.environ["PUBLISH"] = "true"
            self.lane.main("start")
            self.assertEqual(work.call_count, 2)

    def test_modes(self):
        empty = self.build.plan({}, {})
        for base, changes, mode in [("x y", {}, "none"), ("x y", {"finish-0": ["A"]}, "finish"),
                                    ("", {"wave1-0": ["A"]}, "waves")]:
            pathlib.Path("output").unlink(missing_ok=True)
            with mock.patch.object(self.lane, "newest", return_value=base) as newest, \
                    mock.patch.object(self.build, "work", return_value=(set(), empty | changes)), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.lane.start(not base)
                self.assertEqual(newest.called, bool(base))
            self.assertEqual(pathlib.Path("output").read_text(), f"base={base}\nmode={mode}\n")
        with mock.patch.object(self.build, "work", return_value=(set(), empty | {"finish-0": ["A"] * 5000})):
            with self.assertRaisesRegex(SystemExit, "WAVES"):
                self.lane.start(True)

    def compare(self, ordinary):
        self.publish(self.B, ordinary, "project-builds")
        digest = self.pack(self.B, set(), {m: self.files(m, "x") for m in (self.OLD, self.NEW)})
        with contextlib.redirect_stdout(io.StringIO()):
            self.lane.compare(self.B, self.lane.checked(self.B, digest)[1], {self.OLD, self.NEW})

    def test_compare(self):
        same = self.files(self.OLD, "x", "/tmp/lean") | self.files(self.NEW, "x")
        stem = "lib/lean/SectionConjecture/"
        self.compare(same | {"modules.json": b"{}", stem + "Old.olean.tmp.12": b"", stem + "Gone.olean": b"y"})
        report = pathlib.Path("summary").read_text()
        self.assertIn("6 equal files, 2 equal traces, apart from the command line", report)
        self.assertIn(", 1 files of modules that the project no longer has", report)
        self.assertIn("`clean-builds` has no build of this commit", report)
        trace = json.loads(same[stem + "Old.trace"])
        trace["log"].append({"level": "trace", "message": ".> LEAN_PATH=another command"})
        with self.assertRaisesRegex(SystemExit, "1 files differ"):
            self.compare(same | {stem + "Old.trace": json.dumps(trace).encode()})
        trace["log"].pop()
        trace["log"][1]["message"] = "another warning"
        for name, data in [(stem + "Old.olean", b"z"), (stem + "Old.trace", json.dumps(trace).encode()),
                           (stem + "Old.ir", b"only there"), ("run.sh", b"only there"),
                           (stem + "Old.ilean", None)]:
            other = {k: v for k, v in (same | {name: data}).items() if v is not None}
            with self.assertRaisesRegex(SystemExit, "1 files differ"):
                self.compare(other)
            self.assertIn(f"project-builds: {name}", pathlib.Path("summary").read_text())

    def test_requires_ordinary_build(self):
        files = self.files(self.NEW, "x")
        self.publish(self.A, files, "project-builds")
        self.publish(self.B, files, "clean-builds")
        digest = self.pack(self.B, set(), {self.NEW: files})
        with self.assertRaisesRegex(SystemExit, "No ordinary build"):
            self.lane.compare(self.B, self.lane.checked(self.B, digest)[1], {self.NEW})

    def test_clean_comparison_has_no_leftovers(self):
        same = self.files(self.OLD, "x") | self.files(self.NEW, "x")
        self.publish(self.B, same | {"modules.json": b"{}"}, "clean-builds")
        with self.assertRaisesRegex(SystemExit, "1 files differ"):
            self.compare(same)

    def test_publish_list_last_and_once(self):
        digest = self.pack(self.B, set(), {self.NEW: self.files(self.NEW, "x")})
        listing, parts = self.lane.checked(self.B, digest)
        with mock.patch.object(self.lane.subprocess, "run") as run, mock.patch.object(self.cache, "prune") as prune, \
                contextlib.redirect_stdout(io.StringIO()):
            run.return_value.returncode = 0
            self.lane.publish(self.B, listing, parts)
            self.assertEqual(run.call_args.args[0][-1], str(parts[-1]))
            prune.assert_not_called()
            count = run.call_count
            remote = pathlib.Path("clean", parts[0].name)
            for data in (None, b"short", bytes(parts[0].stat().st_size)):
                if data is not None:
                    remote.write_bytes(data)
                with self.assertRaisesRegex(ValueError, "incomplete upload"):
                    self.lane.publish(self.B, listing, [])
            self.assertEqual(run.call_count, count)
            prune.assert_not_called()
            shutil.copyfile(parts[0], remote)
            # Uploading and deleting stay in the clean release, whichever one was read before.
            self.cache.RELEASE = "project-builds"
            prune.side_effect = lambda keep: self.assertEqual(self.cache.RELEASE, "clean-builds")
            self.lane.publish(self.B, listing, [])
            self.assertEqual(run.call_args.args[0][-1], str(listing))
            self.assertNotIn("--clobber", run.call_args.args[0])
            self.assertTrue(all(c.args[0][3] == "clean-builds" for c in run.call_args_list))
            prune.assert_called_once_with(self.lane.KEEP)
            run.reset_mock()
            shutil.copyfile(listing, pathlib.Path("clean", listing.name))
            self.lane.publish(self.B, listing, parts)
            run.assert_not_called()
        with self.assertRaisesRegex(ValueError, "list"):
            self.lane.checked(self.B, "0" * 64)
        pathlib.Path("clean-result/extra").touch()
        with self.assertRaisesRegex(ValueError, "parts"):
            self.lane.checked(self.B, digest)
        pathlib.Path("clean-result/extra").unlink()
        parts[0].write_bytes(parts[0].read_bytes()[::-1])
        with self.assertRaisesRegex(ValueError, "parts"):
            self.lane.checked(self.B, digest)

    def test_times(self):
        log = pathlib.Path("log")
        log.write_text("Z \u2714 [1/9] Built SectionConjecture.A (61s)\nZ \u26a0 [2/9] Built SectionConjecture.B (9.9s)\n"
                       "Z \u2714 [3/9] Built Mathlib.C (99s)\nZ \u2714 [4/9] Built SectionConjecture.D (120s)\n")
        self.assertEqual(self.lane.times([log]), ["120 SectionConjecture.D", "61 SectionConjecture.A"])


class FirstFile(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.file = pathlib.Path(tmp.name, "one file.lean").resolve()
        self.file.write_text("import Mathlib.Foo\n")
        self.calls = []
        self.output = import_header("Mathlib.Foo")
        self.fail = None
        launcher = mock.patch.object(first.subprocess, "run", self.command)
        launcher.start()
        self.addCleanup(launcher.stop)

    def command(self, args, **kwargs):
        self.assertEqual(kwargs["cwd"], first.ROOT)
        self.assertTrue(kwargs["check"])
        self.assertEqual(kwargs["env"]["MATHLIB_NO_CACHE_ON_UPDATE"], "1")
        self.calls.append(args)
        if self.fail and args[:len(self.fail)] == self.fail:
            raise subprocess.CalledProcessError(3, args)
        return subprocess.CompletedProcess(args, 0, self.output)

    def test_exact_roots(self):
        self.output = import_header("Mathlib.Foo", "Std", "Lean.Data", "Mathlib.Bar.Baz", "Mathlib.Foo")
        first.main(self.file)
        f = str(self.file)
        self.assertEqual(self.calls, [
            ("scripts/check-sources.sh", f),
            ("lean", "--deps-json", f),
            ("scripts/fetch-stacks.sh",),
            ("lake", "exe", "cache", "get", "Mathlib.Foo", "Mathlib.Bar.Baz"),
            ("scripts/patch-oai-deps.sh",),
            ("scripts/patch-compat.sh", "TauCeti", "Stacks"),
            ("lake", "env", "lean", *first.OPTIONS, f),
        ])

    def test_no_mathlib(self):
        for self.output in (import_header(), import_header("Lean", "Std.Data")):
            self.calls.clear()
            first.main(self.file)
            self.assertEqual(self.calls[-1], ("lean", *first.OPTIONS, str(self.file)))
            self.assertEqual(len(self.calls), 3)

    def test_no_fallback(self):
        for name in ("Mathlib", "Mathlib.*", "Mathlib.lean", "Mathlib.Hidden.+",
                     "Mathlib.«two words»", "OAI.Group", "SectionConjecture.Other",
                     "Mathlib/Y.lean", "-h", "Mathlib..Bar"):
            with self.subTest(name=name):
                self.output = import_header("Mathlib.Foo", name)
                self.calls.clear()
                with self.assertRaises(SystemExit):
                    first.main(self.file)
                self.assertEqual(len(self.calls), 2)

    def test_parse_errors(self):
        for self.output in ("not JSON", "{}", '{"imports":[]}', import_header(None),
                            '{"imports":[{"errors":["bad header"]}]}'):
            self.calls.clear()
            with self.assertRaises(SystemExit):
                first.main(self.file)
            self.assertEqual(len(self.calls), 2)

    def test_changed_while_checking(self):
        with mock.patch.object(pathlib.Path, "read_bytes", side_effect=[b"one", b"two"]), \
                self.assertRaisesRegex(SystemExit, "changed during the check"):
            first.main(self.file)

    def test_every_command_must_succeed(self):
        for self.fail in [("scripts/check-sources.sh",), ("lean", "--deps-json"),
                          ("scripts/fetch-stacks.sh",), ("lake", "exe"),
                          ("scripts/patch-oai-deps.sh",), ("scripts/patch-compat.sh",),
                          ("lake", "env")]:
            self.calls.clear()
            with self.assertRaises(subprocess.CalledProcessError):
                first.main(self.file)
            self.assertEqual(self.calls[-1][:len(self.fail)], self.fail)


class ElanInstaller(unittest.TestCase):
    def test_download_and_verify(self):
        import hashlib
        import tarfile

        with tempfile.TemporaryDirectory() as tmp:
            d = pathlib.Path(tmp)
            init = d / "elan-init"
            init.write_text('#!/bin/sh\necho "$@" > "$TEST_DIR/arguments"\n')
            init.chmod(0o755)
            with tarfile.open(d / "fixture", "w:gz") as archive:
                archive.add(init, arcname=init.name)
            sha = hashlib.sha256((d / "fixture").read_bytes()).hexdigest()
            install = pathlib.Path(HERE, "install-elan.sh").read_text()
            script = re.sub(r"hash=[0-9a-f]{64}", "hash=" + sha, install)
            curl = d / "curl"
            curl.write_text("""#!/usr/bin/env bash
echo fetch >> "$TEST_DIR/attempts"
[[ $MODE == offline ]] && exit 22
[[ $MODE == retry && $(wc -l < "$TEST_DIR/attempts") == 1 ]] && exit 22
while [[ $# -gt 0 && $1 != -o ]]; do shift; done
cp "$TEST_DIR/fixture" "$2"
""")
            curl.chmod(0o755)
            pause = d / "sleep"
            pause.write_text('#!/bin/sh\necho "$1" >> "$TEST_DIR/delays"\n')
            pause.chmod(0o755)
            for mode, expected in (("offline", 2), ("bad-hash", 1), ("retry", 2), ("ok", 1)):
                with self.subTest(mode=mode):
                    (d / "attempts").write_text("")
                    (d / "delays").write_text("")
                    (d / "arguments").unlink(missing_ok=True)
                    env = dict(os.environ, MODE=mode, TEST_DIR=tmp, PATH=tmp + ":" + os.environ["PATH"])
                    result = subprocess.run(["bash", "-c", install if mode == "bad-hash" else script],
                                            env=env, capture_output=True)
                    self.assertEqual(len((d / "attempts").read_text().splitlines()), expected, result.stderr)
                    self.assertEqual((d / "delays").read_text().splitlines(), ["10"] * (expected - 1))
                    success = mode in ("ok", "retry")
                    self.assertEqual(result.returncode == 0, success, result.stderr)
                    self.assertEqual((d / "arguments").exists(), success)
                    if success:
                        self.assertEqual((d / "arguments").read_text(), "-y --default-toolchain none\n")


    def test_windows_without_unzip(self):
        import hashlib

        with tempfile.TemporaryDirectory() as tmp:
            d = pathlib.Path(tmp)
            for tool in ("mktemp", "sha256sum", "mv", "rm", "chmod"):
                (d / tool).symlink_to(shutil.which(tool))
            for name, body in {
                "uname": 'if [ "$1" = -s ]; then echo MINGW64_NT; else echo x86_64; fi',
                "curl": 'while [ "$1" != -o ]; do shift; done; printf fixture > "$2"',
                "powershell": """test -f archive.zip || exit 1
echo "$@" > "$TEST_DIR/command"
printf '#!/bin/sh\\necho "$@" > "$TEST_DIR/arguments"\\n' > elan-init.exe
chmod +x elan-init.exe""",
            }.items():
                (d / name).write_text("#!/bin/sh\n" + body + "\n")
                (d / name).chmod(0o755)
            install = pathlib.Path(HERE, "install-elan.sh").read_text()
            script = re.sub(r"hash=[0-9a-f]{64}", "hash=" + hashlib.sha256(b"fixture").hexdigest(), install)
            subprocess.run([shutil.which("bash"), "-c", script], check=True, capture_output=True,
                           env=dict(os.environ, PATH=tmp, TEST_DIR=tmp))
            self.assertEqual((d / "command").read_text().strip(),
                             "-NoProfile -NonInteractive -Command Expand-Archive -Path archive.zip "
                             "-DestinationPath . -Force")
            self.assertEqual((d / "arguments").read_text(), "-y --default-toolchain none\n")


class MaintainerNotes(unittest.TestCase):
    NOW = dt.datetime(2026, 1, 1, 12, tzinfo=dt.timezone.utc)

    def setUp(self):
        self.m = load("maintainer-notes")
        self.calls, self.issues, self.fail = [], [], None

        def pull(number, sha="a", base="main", repo=5, user="eve"):
            return {"number": number, "user": user and {"login": user}, "base": {"ref": base},
                    "head": {"sha": sha * 40, "ref": "@all", "repo": repo and {"id": repo}}}

        def ready(number, draft=False, status=None):
            return {"number": number, "isDraft": draft, "headRefOid": "b" * 40, "author": None,
                    "commits": {"nodes": [{"commit": {"status": status}}]}}

        def held(sha, repo=5):
            return {"head_sha": sha * 40, "head_branch": "@all", "head_repository": repo and {"id": repo}}

        needs = {"context": {"state": "PENDING", "description": "needs a code owner's approval (x)"}}
        self.replies = {
            "actions/runs?status=action_required": [{"workflow_runs": [held("a"), held("a"), held("c"), held("a", None)]},
                                                    {"workflow_runs": [held("d")]}],
            # 7 and 8: one commit, two pull requests. 10: a newer commit than the held run. 12: from another fork.
            "pulls?state=open": [[pull(7), pull(8, user=None), pull(9, "e", "contributors")],
                                 [pull(10, "f"), pull(11, "d"), pull(12, repo=6), pull(13, repo=None)]],
            "graphql": [{"data": {"repository": {"pullRequests": {"nodes": [
                ready(20, status=needs), ready(21, draft=True, status=needs), ready(22),
                ready(23, status={"context": {"state": "PENDING", "description": None}})]}}}}],
            "actions/runs?event=merge_group": [{"workflow_runs": [
                {"id": i, "html_url": f"https://group{i}", "run_started_at": f"2026-01-01T0{i}:00:00Z"} for i in (8, 9)]}],
            "issues?state=all": [self.issues]}
        patcher = mock.patch.object(self.m, "gh", self.gh)
        patcher.start()
        self.addCleanup(patcher.stop)

    def gh(self, *args):
        for start, reply in self.replies.items():
            if start in args or any(a.startswith(f"repos/{self.m.REPO}/{start}") for a in args):
                return json.dumps(reply)
        self.calls.append(" ".join(args))
        if self.fail and self.fail in self.calls[-1]:
            raise subprocess.CalledProcessError(1, args)

    def test_list(self):
        found = self.m.waiting(self.NOW)
        self.assertEqual(sorted(found), sorted(["run-7-" + "a" * 40, "run-8-" + "a" * 40, "run-11-" + "d" * 40,
                                                "join-9-" + "e" * 40, "owner-20-" + "b" * 40, "slow-8"]))
        self.assertIn("/pull/8/checks", found["run-8-" + "a" * 40])
        self.assertNotIn("@all", self.m.body(found))  # a branch name could mention people

    def test_tell_once(self):
        found = self.m.waiting(self.NOW)
        self.m.update({})
        self.assertEqual(self.calls, [])  # no issue without a reason
        self.m.update(found)
        self.assertEqual([c.split(" -")[0] for c in self.calls],
                         [f"label create {self.m.LABEL}", f"api repos/{self.m.REPO}/issues"])
        issue = {"number": 3, "title": self.m.TITLE, "state": "open", "user": {"login": self.m.BOT}}
        self.issues += [dict(issue, number=1, user={"login": "eve"}, body=""), dict(issue, body=self.m.body(found))]
        self.calls.clear()
        self.m.update(found)
        self.assertEqual(self.calls, [])
        more = dict(found, new="one more")
        self.fail = "/comments"
        for _ in range(2):  # not delivered, so the list stays as it was and the next run tries again
            with self.assertRaises(subprocess.CalledProcessError):
                self.m.update(more)
        self.assertEqual([c.split(" -f ")[1:] for c in self.calls], [["body=- one more"]] * 2)
        self.fail = None
        self.calls.clear()
        self.m.update(more)
        self.assertEqual(len(self.calls), 2)
        self.assertTrue(all("/issues/3" in c for c in self.calls))
        self.assertIn("one more", self.calls[1])
        self.calls.clear()
        self.m.update({})
        self.assertEqual(len(self.calls), 1)
        self.assertIn("Nothing is waiting.", self.calls[0])

    def test_unknown_option(self):
        r = subprocess.run([sys.executable, os.path.join(HERE, "maintainer-notes.py"), "--dry"], capture_output=True,
                           env=dict(os.environ, PATH=""))
        self.assertEqual(r.returncode, 1)
        self.assertIn(b"--dry-run", r.stderr)


class CacheGet(unittest.TestCase):
    def test_unpack_legacy_dependency_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            scripts = root / "scripts"
            scripts.mkdir()
            shutil.copy(os.path.join(HERE, "cache-get.sh"), scripts)
            (scripts / "extra-cache.py").write_text("")  # nothing missing
            for name, body in {
                "cache-key.sh": "echo test",
                "fetch-stacks.sh": "exit 0",
                "patch-compat.sh": "exit 0",
                "curl": """case "$*" in
                    *-fsSIL*) echo 'etag: test' ;;
                    *part00*)
                        while [ "$#" -gt 0 ] && [ "$1" != -o ]; do shift; done
                        cp "$PWD/archive" "$2" ;;
                    *) exit 1 ;;
                esac""",
            }.items():
                path = scripts / name
                path.write_text("#!/bin/sh\n" + body + "\n")
                path.chmod(0o755)
            tree = root / "old"
            ir = pathlib.Path(".lake/packages/P/.lake/build/ir/P")
            (tree / ir).mkdir(parents=True)
            for suffix in (".setup.json", ".setup.json.hash", ".c", ".c.hash"):
                (tree / ir / ("M" + suffix)).write_text(suffix)
            subprocess.run(["tar", "--zstd", "-cf", root / "archive", "-C", tree, ".lake"], check=True)
            (root / ".lake").mkdir()
            env = dict(os.environ, PATH=f"{scripts}:{os.environ['PATH']}", GITHUB_ACTIONS="true",
                       CACHE_RETRY_SECONDS="0")
            env.pop("TAR_OPTIONS", None)
            subprocess.run([scripts / "cache-get.sh"], cwd=root, env=env, check=True, capture_output=True)
            self.assertFalse((root / ir / "M.setup.json").exists())
            for suffix in (".setup.json.hash", ".c", ".c.hash"):
                self.assertEqual((root / ir / ("M" + suffix)).read_text(), suffix)

    def test_modules_that_no_archive_has(self):
        # `extra-cache.py assets` then prints an empty line. lake build compiles the modules.
        for restored in (False, True):
            with self.subTest(restored=restored), tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp)
                scripts = root / "scripts"
                scripts.mkdir()
                shutil.copy(os.path.join(HERE, "cache-get.sh"), scripts)
                (scripts / "extra-cache.py").write_text(
                    "import sys\nprint('StacksFrontier.New' if sys.argv[1] == 'missing' else '')\n")
                for name, body in {
                    "cache-key.sh": "echo test",
                    "fetch-stacks.sh": "exit 0",
                    "patch-compat.sh": "exit 0",
                    "curl": """case "$*" in
                        *-fsSIL*) echo 'etag: test' ;;
                        *part00*|*extra-index.json*)
                            while [ "$#" -gt 0 ] && [ "$1" != -o ]; do shift; done
                            cp "$PWD/archive" "$2" ;;
                        *) exit 1 ;;
                    esac""",
                }.items():
                    (scripts / name).write_text("#!/bin/sh\n" + body + "\n")
                    (scripts / name).chmod(0o755)
                (root / "old").mkdir()
                subprocess.run(["tar", "--zstd", "-cf", root / "archive", "-C", root, "old"], check=True)
                (root / ".lake").mkdir()
                if restored:
                    (root / ".lake/deps-cache-key").write_text("test restored\n")
                env = dict(os.environ, PATH=f"{scripts}:{os.environ['PATH']}", GITHUB_ACTIONS="true",
                           CACHE_RETRY_SECONDS="0", CACHE_BUILD_AT_MOST="20")
                r = subprocess.run([scripts / "cache-get.sh"], cwd=root, env=env, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                self.assertEqual(r.returncode, 0, r.stdout)
                self.assertIn("lake build will build", r.stdout)
                self.assertNotIn("further modules", r.stdout)
                self.assertEqual("unpacked dependency cache" in r.stdout, not restored)

    def test_bad_arguments_do_not_fetch_everything(self):
        # Keep the full-cache scripts out of reach even if argument checking regresses.
        with tempfile.TemporaryDirectory() as tmp:
            script = shutil.copy(os.path.join(HERE, "cache-get.sh"), tmp)
            for args in (["--file"], ["--file", "one", "two"], ["--files"]):
                r = subprocess.run([script, *args], capture_output=True)
                self.assertEqual(r.returncode, 2)
                self.assertIn(b"Usage:", r.stderr)


class FakeIssues:
    """The part of `gh issue` and the events API that claim.py uses."""

    def __init__(self):
        self.issues, self.events, self.comments, self.blockers, self.prs = {}, {}, [], {}, []

    def add(self, n, file, *labels, holders=()):
        self.issues[n] = {"number": n, "body": f"**Where:** [{file}:12](https://x)\n",
                          "labels": {"task", *labels}, "assignees": list(holders)}
        self.events[n] = []

    def event(self, n, **kw):
        self.events[n].append({"id": sum(map(len, self.events.values())) + 1, **kw})

    def label(self, n, names):
        for l in names.split(","):
            if l not in self.issues[n]["labels"]:
                self.issues[n]["labels"].add(l)
                self.event(n, event="labeled", label={"name": l})

    def assign(self, n, login):
        # GitHub ignores the assignment of people without access who did not
        # comment on the issue: here, everybody but ann on issue 1
        if (n, login) == (1, "ann") and login not in self.issues[n]["assignees"]:
            self.issues[n]["assignees"].append(login)
            self.event(n, event="assigned", assignee={"login": login})

    def view(self, i):
        return {**i, "labels": [{"name": l} for l in i["labels"]],
                "assignees": [{"login": a} for a in i["assignees"]]}

    def gh(self, *a):
        if a[:2] == ("issue", "list"):
            return json.dumps([self.view(i) for i in self.issues.values()])
        if a[:2] == ("issue", "view"):
            return json.dumps(self.view(self.issues[int(a[2])]))
        if a[:2] == ("pr", "list"):
            return json.dumps([{"isDraft": d, "closingIssuesReferences": [{"number": n} for n in ns]}
                               for who, d, ns in self.prs if who == a[a.index("--author") + 1]])
        if a[:2] == ("label", "create"):
            return ""
        if a[:2] in (("api", "-X"),):
            n, login = int(a[3].split("/")[4]), a[5].split("=")[1]
            if a[2] == "POST":
                self.assign(n, login)
            elif login in self.issues[n]["assignees"]:
                self.issues[n]["assignees"].remove(login)
            return ""
        if a[0] == "api" and a[1].endswith("/dependencies/blocked_by"):
            return "".join(f"{b}\n" for b in self.blockers.get(int(a[1].split("/")[4]), []))
        if a[0] == "api":
            n = int(a[2].split("/")[4])
            return "\n".join(map(json.dumps, self.events[n]))
        if a[:2] == ("issue", "edit"):
            i, opts = self.issues[int(a[2])], dict(zip(a[5::2], a[6::2]))
            i["labels"] -= set(opts.get("--remove-label", "").split(","))
            if "--add-label" in opts:
                self.label(i["number"], opts["--add-label"])
            return ""
        raise AssertionError(a)


class Claim(unittest.TestCase):
    def setUp(self):
        self.f = FakeIssues()
        for n in (1, 2, 3):
            self.f.add(n, "SectionConjecture/A.lean", "available")
        self.f.add(4, "SectionConjecture/B.lean", "available")
        self.f.add(5, "SectionConjecture/A.lean", "reserved")
        self.f.add(6, "SectionConjecture/A.lean", "claimed", holders=["bob"])
        self.f.add(7, "SectionConjecture/A.lean", "available", "needs-decomposition")
        for p in (mock.patch.object(claim, "gh", self.f.gh),
                  mock.patch.object(contributors, "_cache", [dict.fromkeys(["ann", "bob"])])):
            p.start()
            self.addCleanup(p.stop)

    def say(self, n, login, body, during=None):
        return claim.respond(n, login, "NONE", body, sleep=lambda s: during and during())

    def held(self, login):
        return [n for n, i in self.f.issues.items() if login in claim.holders(self.f.view(i))]

    def test_long_numbers_and_answers(self):
        big = "9" * 5000
        self.assertEqual(claim.numbers(["#7", "8", "x", big, "#" + "0" * 5000 + "12", "#0"]), [7, 8, 9999999999, 12, 0])
        self.say(1, "ann", "/claim")
        self.assertEqual(self.say(1, "ann", f"/release #{big}"), "#9999999999: you don't hold it.")
        self.assertEqual(self.held("ann"), [1])
        self.assertIn("Claimed by bob: #2", self.say(2, "bob", f"/claim #{big}"))
        user = {"login": "app[bot]", "type": "Bot"}
        first = {"id": 5, "issue_url": "x/1", "html_url": "x", "author_association": "NONE", "body": "/release",
                 "user": {"login": "eve", "type": "User"}}
        other = dict(first, id=6, body=f"<!-- answers {big} -->", user=user)
        self.assertEqual([c["id"] for _, c in claim.waiting([first, other])], [5])
        self.assertEqual(claim.waiting([first, other, dict(other, id=7, body="<!-- answers 5 -->")]), [])
        asked = json.dumps(dict(first, body="/release " + "#1 " * 20000)) + "\n"
        real, posted = claim.gh, []
        with mock.patch.object(claim, "gh", lambda *a: asked if "--paginate" in a else
                               posted.append(a[-1]) if a[:2] == ("issue", "comment") else real(*a)), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(claim.main(), 0)
        self.assertLess(len(posted[0]), 65536)
        self.assertTrue(posted[0].endswith("<!-- answers 5 -->"))

    def test_waiting(self):
        def c(i, n, login, body, kind="issues", bot=False, assoc="NONE"):
            return {"id": i, "issue_url": f"x/issues/{n}", "html_url": f"x/{kind}/{n}#c", "body": body,
                    "author_association": assoc, "user": {"login": login, "type": "Bot" if bot else "User"}}
        comments = [
            c(10, 1, "ann", "/claim"), c(11, 1, "bot", "Claimed by ann: #1. ...", bot=True),  # an old answer
            c(12, 1, "bob", "/release #1"), c(13, 2, "bob", "/claim file\n\n_Written by x._"),
            c(14, 3, "ann", "/claim"), c(15, 9, "bot", "Not claimed. ...\n\n<!-- answers 14 -->", bot=True),
            c(16, 4, "ann", "/claim"), c(17, 4, "eve", "<!-- answers 16 -->"),  # not an answer
            c(18, 5, "ann", "/claim", kind="pull"), c(19, 5, "ann", "I /claim this"), c(20, 5, "ann", "/claims"),
            c(21, 6, "own", "/claim (for a worker)", assoc="MEMBER"), c(22, 6, "ann", None)]
        self.assertEqual([(n, x["id"]) for n, x in claim.waiting(reversed(comments))],
                         [(1, 12), (2, 13), (4, 16), (6, 21)])

    def test_single(self):
        self.assertIn("Claimed by ann: #1.", self.say(1, "Ann", "/claim\n"))
        self.assertEqual(self.held("ann"), [1])
        self.assertIn("claimed", self.f.issues[1]["labels"])
        self.assertNotIn("available", self.f.issues[1]["labels"])

    def test_file(self):
        self.say(1, "ann", "/claim file")
        self.assertEqual(self.held("ann"), [1, 2, 3])

    def test_list(self):
        text = self.say(1, "ann", "/claim #4, #5 #6 #99")
        self.assertEqual(self.held("ann"), [1, 4])
        for part in ("#5: on hold", "#6: already claimed by bob", "#99: not an open task"):
            self.assertIn(part, text)

    def test_blocked(self):
        self.f.add(8, "x", "work-item", "blocked")
        self.f.issues[8]["body"] = "Build the Tate module."
        self.f.blockers[8] = [1, 2]
        self.assertIn("#8: it waits for #1, #2 and", self.say(8, "ann", "/claim"))
        self.f.blockers[8] = []  # finished, but the labels are not updated yet
        self.assertIn("Claimed by ann: #8.", self.say(8, "ann", "/claim file"))
        self.assertEqual(self.f.issues[8]["labels"], {"task", "work-item", "claimed", "by:ann"})

    def test_limit(self):
        for n in range(100, 100 + claim.MAX_GOALS):
            self.f.add(n, "SectionConjecture/C.lean", "available")
        self.say(100, "ann", "/claim file")
        self.assertIn("Not claimed", self.say(1, "ann", "/claim"))
        self.assertEqual(len(self.held("ann")), claim.MAX_GOALS)
        # Goals in someone else's pull request or in a draft count, finished ones don't.
        self.f.prs = [("bob", False, [101]), ("ann", True, [102])]
        self.assertIn("Not claimed", self.say(1, "ann", "/claim"))
        self.f.prs.append(("ann", False, [103]))
        self.assertIn("Claimed by ann: #1.", self.say(1, "ann", "/claim"))
        self.assertIn("Not claimed", self.say(2, "ann", "/claim"))

    def test_race(self):
        # bob's assignment lands between the check and ours, so his is earlier
        real = self.f.gh

        def racing(*a):
            if a[:2] == ("issue", "edit") and "by:ann" in "".join(a):
                self.f.label(1, "claimed,by:bob")
            return real(*a)
        with mock.patch.object(claim, "gh", racing):
            text = self.say(1, "ann", "/claim")
        self.assertIn("bob claimed it at the same moment", text)
        self.assertEqual(claim.holders(self.f.view(self.f.issues[1])), ["bob"])
        self.assertIn("claimed", self.f.issues[1]["labels"])

    def test_race_won(self):
        text = self.say(1, "ann", "/claim", during=lambda: self.f.label(1, "by:bob"))
        self.assertIn("Claimed by ann: #1", text)
        self.assertIn(1, self.held("ann"))

    def test_untrusted_and_other_comments(self):
        self.assertIn("not on the trusted", self.say(1, "eve", "/claim"))
        self.assertEqual(self.held("eve"), [])
        self.assertIsNone(self.say(1, "ann", "/claims are odd"))
        self.assertIsNone(self.say(1, "ann", "I will /claim"))

    def test_release(self):
        self.say(1, "ann", "/claim file")
        self.assertIn("#1", self.say(1, "ann", "/release"))
        self.assertEqual(self.held("ann"), [2, 3])
        self.say(1, "ann", "/release all")
        self.assertEqual(self.held("ann"), [])
        self.assertIn("available", self.f.issues[3]["labels"])
        self.assertIn("don't hold", self.say(6, "ann", "/release"))
        self.assertEqual(self.held("bob"), [6])


class Compare(unittest.TestCase):
    old = {"a": ("1", "theorem", "x", None), "b": ("2", "theorem", "y", None)}

    def test_ok(self):
        self.assertEqual(compare.errors(self.old, {**self.old, "c": ("3", "theorem", "z", None)}), [])
        self.assertEqual(compare.errors(self.old, {"a": ("1", "theorem", "x", None)}, {"a", "b"}), [])

    def test_changed(self):
        self.assertEqual(len(compare.errors(self.old, {**self.old, "a": ("9", "theorem", "x", None)})), 1)
        self.assertEqual(len(compare.errors(self.old, {**self.old, "a": ("1", "theorem", "w", None)})), 1)
        self.assertEqual(len(compare.errors(self.old, {"a": self.old["a"]}, {"a"})), 1)
        self.assertEqual(len(compare.errors(self.old, {**self.old, "d": ("3", "definition", "z", None)})), 1)

    def test_allowed_and_old_format(self):
        self.assertEqual(compare.errors(self.old, {"b": self.old["b"]}, {"b"}, {"a"}), [])
        self.assertEqual(compare.errors({"a": ("1", "theorem", None, None)}, self.old), [])

    def test_stable_hash(self):
        old = {"a": ("1", "theorem", "x", "s")}
        for new, errors in ((("1", "theorem", "w", "s"), 0), (("9", "theorem", "w", "s"), 0),
                            (("1", "theorem", "w", "r"), 1), (("1", "theorem", "w", None), 1),
                            (("1", "theorem", "x", None), 0),
                            # a stable hash that was computed in another way doesn't count
                            (("1", "theorem", "x", "2:s"), 0), (("9", "theorem", "w", "2:s"), 1)):
            self.assertEqual(len(compare.errors(old, {"a": new})), errors, new)
        old = {"a": ("1", "theorem", "x", "2:s")}
        self.assertEqual(compare.errors(old, {"a": ("9", "theorem", "w", "2:s")}), [])
        self.assertEqual(len(compare.errors(old, {"a": ("1", "theorem", "x", "2:r")})), 1)

    def test_read(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "tasks.lock")
            with open(path, "w") as f:
                f.write("a 1 theorem x\nb 2 theorem y s\n")
            self.assertEqual(compare.read(path), {"a": ("1", "theorem", "x", None), "b": ("2", "theorem", "y", "s")})


class Classify(unittest.TestCase):
    A, B = "SectionConjecture/A.lean", "SectionConjecture/B.lean"
    base = {"t": ("SectionConjecture.A", "theorem", "1", None), "d": ("SectionConjecture.A", "definition", "2", None),
            "u": ("SectionConjecture.B", "theorem", "3", None)}
    owned = ["/SectionConjecture/Inputs/", "/scripts/", "/SectionConjecture/Statement.lean"]

    def why(self, files, pr, moved=(), goals=(), new_goals=()):
        return classify.reasons(files, set(moved), self.base, pr, set(goals), set(new_goals), self.owned)

    def test_proof_only(self):
        self.assertEqual(self.why([self.A], self.base, goals=["t"]), [])
        new = {**self.base, "l": ("SectionConjecture.A", "theorem", "7", None),
               "e": ("SectionConjecture.A", "definition", "8", None)}
        self.assertEqual(self.why([self.A, "SectionConjecture.lean", "blueprint/x-y.md"], new), [])

    def test_needs_review(self):
        for change in ({"d": ("SectionConjecture.A", "definition", "9", None)},
                       {"t": ("SectionConjecture.A", "theorem", "9", None)}):
            self.assertTrue(self.why([self.A], {**self.base, **change}), change)
        self.assertTrue(self.why([self.A], {k: v for k, v in self.base.items() if k != "t"}))
        lemma = {**self.base, "l": ("SectionConjecture.A", "theorem", "7", None)}
        self.assertTrue(self.why([self.A], lemma, new_goals=["l"]))

    def test_stable_hash(self):
        """A helper proof with another name is no change; the stable hash decides if both files have it."""
        d = lambda h, stable: {**self.base, "d": ("SectionConjecture.A", "definition", h, stable)}
        with mock.patch.object(self, "base", d("2", "s")):
            self.assertEqual(self.why([self.A], d("9", "s")), [])
            for pr in (d("2", "r"), d("9", None), d("9", "2:s")):
                self.assertTrue(self.why([self.A], pr))
            self.assertEqual(self.why([self.A], d("2", "2:r")), [])

    def test_read_decls(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "decls.lock")
            with open(path, "w") as f:
                f.write("M\ttheorem\t1\ta\nM\tdefinition\t2\tb\ts\n")
            self.assertEqual(classify.read_decls(path),
                             {"a": ("M", "theorem", "1", None), "b": ("M", "definition", "2", "s")})

    def test_files(self):
        for f in ("scripts/check.sh", "README.md", "SectionConjecture/Inputs/X.lean",
                  "SectionConjecture/Statement.lean", "SectionConjecture/../scripts/x.lean"):
            self.assertTrue(self.why([f], self.base), f)

    def test_main_moved(self):
        self.assertTrue(self.why([self.A], self.base, moved=[self.A]))
        moved = {**self.base, "u": ("SectionConjecture.B", "theorem", "new", None),
                 "v": ("SectionConjecture.B", "definition", "8", None)}
        self.assertEqual(self.why([self.A], moved, moved=[self.B]), [])


class ProjectModules(unittest.TestCase):
    def test_build_and_imports_use_same_targets(self):
        import project_modules as modules
        names = ["SectionConjecture.A", "SectionConjecture.B_2.X", "SectionConjecture.Γ"]
        with mock.patch.dict(os.environ, CHECK_MODULES=" ".join(names)), \
                mock.patch.object(modules.subprocess, "run") as run:
            modules.main("build")
            run.assert_called_once_with(["lake", "build", *names], check=True)
            with contextlib.redirect_stdout(io.StringIO()) as out:
                modules.main("imports")
            self.assertEqual(out.getvalue().splitlines(), ["import " + name for name in names])

    def test_invalid_target_lists(self):
        import project_modules as modules
        for value in ("", "Other.X", "SectionConjecture..X", "SectionConjecture.A-B",
                      "SectionConjecture.1", "SectionConjecture.A\nSectionConjecture.B",
                      "SectionConjecture.A SectionConjecture.*"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                modules.targets(value)

    def test_full_imports(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "SectionConjecture.lean").touch()
            folder = root / "SectionConjecture"
            folder.mkdir()
            (folder / "X.lean").touch()
            (folder / "A.lean").touch()
            command = [sys.executable, os.path.join(HERE, "project_modules.py"), "imports"]
            env = dict(os.environ, CHECK_MODULES="")
            self.assertEqual(subprocess.check_output(command, cwd=root, env=env, text=True),
                             "import SectionConjecture.A\nimport SectionConjecture.X\n")
            for name in ("X Y", "X.Y", "X\nY"):
                path = folder / (name + ".lean")
                path.touch()
                result = subprocess.run(command, cwd=root, env=env, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, b"")
                path.unlink()
            (folder / "Z.lean").symlink_to(folder / "A.lean")
            self.assertNotEqual(subprocess.run(command, cwd=root, env=env, capture_output=True).returncode, 0)


class LightBuild(unittest.TestCase):
    A = ("M", "SectionConjecture/A.lean")

    def test_refusal(self):
        owned = ["/SectionConjecture/Inputs/", "/SectionConjecture/Statement.lean"]
        for changes in ([self.A], [self.A, ("A", "SectionConjecture/X/New.lean"), ("M", "blueprint/x.md")]):
            self.assertIsNone(light.refusal(changes, owned), changes)
        for change in (("D", "SectionConjecture/B.lean"), ("M", "SectionConjecture.lean"), ("M", "lakefile.lean"),
                       ("M", "scripts/check.sh"), ("A", "SectionConjecture/Inputs/X.lean"),
                       ("M", "SectionConjecture/Statement.lean"), ("A", "SectionConjecture/a b.lean"),
                       ("T", "SectionConjecture/C.lean")):
            self.assertIsNotNone(light.refusal([self.A, change], owned), change)
        self.assertIsNotNone(light.refusal([("M", "blueprint/x.md")], owned))
        self.assertIsNotNone(light.refusal([], owned))

    def test_history(self):
        def ask(asked, *branches):
            runs = json.dumps({"workflow_runs": [{"head_branch": b} for b in branches]})
            with mock.patch.object(light.gate, "asked_for_review", lambda n: (asked, "ab")), \
                    mock.patch.object(light.gate, "gh", lambda *a: runs):
                return light.history("12")
        self.assertIsNone(ask("", "gh-readonly-queue/main/pr-123-ab", "gh-readonly-queue/main/pr-1-ab", None))
        self.assertIsNotNone(ask("", "gh-readonly-queue/main/pr-12-ab"))
        self.assertIsNotNone(ask("1"))

    def test_closure(self):
        graph = {"S.A": ["S.B", "Mathlib.X"], "S.B": ["S.C"], "S.C": [], "S.D": ["S.A"]}
        self.assertEqual(light.closure(graph, ["S.A"]), {"S.A", "S.B", "S.C"})

    def test_new_imports(self):
        a, b, c, d, e = ("SectionConjecture." + n for n in "ABCDE")
        graph = {a: ["Mathlib", "OAI.New"], b: [a], c: [b, d], d: [], e: [d]}
        with mock.patch.object(light, "load", return_value=project_cache), \
                mock.patch.object(project_cache.extra, "project", return_value=graph), \
                mock.patch.object(project_cache, "git", return_value="import Mathlib\n") as git:
            # C imports A through B. C also loads D, but D's other consumer E is unaffected.
            self.assertEqual(light.scope([self.A]), ([a, b, c], {a, b, c, d}))
            git.assert_called_once_with("show", "HEAD^1:SectionConjecture/A.lean")
            with mock.patch.object(light, "MAX_IMPORTERS", 2):
                self.assertEqual(light.scope([self.A])[0], [a, b, c])
            with mock.patch.object(light, "MAX_IMPORTERS", 1):
                with self.assertRaisesRegex(ValueError, "2 extra targets"):
                    light.scope([self.A])
            # New files have no previous header. Removing or reordering imports
            # and editing a proof all retain the original light scope.
            git.reset_mock()
            self.assertEqual(light.scope([("A", self.A[1])]), ([a], {a}))
            git.assert_not_called()
            git.return_value = "import OAI.New\nimport Mathlib\ntheorem test : True := by trivial\n"
            self.assertEqual(light.scope([self.A]), ([a], {a}))
            graph[a] = ["Mathlib"]
            self.assertEqual(light.scope([self.A]), ([a], {a}))
            graph[a] = ["Mathlib", d]
            self.assertEqual(light.scope([self.A]), ([a, b, c], {a, b, c, d}))

    def test_importer_plan(self):
        a, b, c = ("SectionConjecture." + n for n in "ABC")
        graph = {a: ["OAI.New"], b: [a], c: [b]}
        with mock.patch.object(light, "load", return_value=project_cache), \
                mock.patch.object(project_cache.extra, "project", return_value=graph), \
                mock.patch.object(project_cache, "git", return_value=""), \
                mock.patch.object(light, "changed", return_value=[self.A]), \
                mock.patch.object(light.classify, "owned_patterns", return_value=[]), \
                mock.patch.object(light, "history", return_value=None), \
                mock.patch.dict(os.environ, GITHUB_REF="refs/pull/1/merge"), \
                mock.patch.object(light, "restrict") as restrict, \
                mock.patch.object(light, "output") as output, mock.patch("builtins.print"):
            with mock.patch.object(light, "MAX_IMPORTERS", 1):
                light.plan("main", "part")
                output.assert_not_called()
                restrict.assert_not_called()
            light.plan("main", "part")
            output.assert_called_once_with("modules", " ".join([a, b, c]))
            restrict.assert_called_once_with("main", "part", {a, b, c})

    def test_restrict(self):
        with tempfile.TemporaryDirectory() as tmp:
            main, part = os.path.join(tmp, "main"), os.path.join(tmp, "part")
            os.mkdir(main)
            files = {"main.sha": "x\n", "decls.lock": "S.A\ttheorem\t1\ta\t2:1\nS.D\ttheorem\t2\td\t2:2\n",
                     "tasks.lock": "a 1 theorem 1 2:1\nd 2 theorem 2 2:2\n"}
            for name, text in files.items():
                with open(os.path.join(main, name), "w") as f:
                    f.write(text)
            light.restrict(main, part, {"S.A"})
            for name, text in files.items():
                with open(os.path.join(part, name)) as f:
                    self.assertEqual(f.read(), text if name == "main.sha" else text.splitlines(True)[0])

    def test_objections(self):
        base = {"a": ("S.A", "theorem", "1", None), "d": ("S.D", "theorem", "2", None)}
        pr = {"a": ("S.A", "theorem", "1", None), "new": ("S.A", "theorem", "3", None)}

        def ask(why, pr, **moved):
            return light.objections(why, base, pr, {"S.A"}, {"S.A", "S.B"}, **moved)
        self.assertEqual(ask([], pr), [])
        self.assertEqual(ask(["adds the open goal new"], pr), [])
        self.assertEqual(ask(["adds the open goal new", "changes theorem a"], pr), ["changes theorem a"])
        self.assertTrue(ask(["could not compare with main (x)"], pr))
        clash = {**pr, "d": ("S.A", "theorem", "9", None)}  # S.D has it too: both can't be imported
        self.assertTrue(ask([], clash))
        self.assertEqual(ask([], clash, moved={"S.D"}), [])  # main may have moved it here
        self.assertEqual(ask([], {**pr, "d": ("S.B", "theorem", "2", None)}), [])  # main has it twice


class MainBundle(unittest.TestCase):
    a, b, c = "a" * 40, "b" * 40, "c" * 40

    def setUp(self):
        self.m = load("main_bundle")
        self.body = "Initial description"
        self.files, self.contents, self.uploads = {}, {}, []
        self.pages, self.deletes = [], []
        self.exists, self.creates = True, 0
        self.stop = None
        self.m.gh = self.gh
        self.m.api = self.api

    def api(self, path):
        if path == "releases/tags/check-main":
            return {"id": 42, "body": self.body}
        page = int(path.split("=")[-1])
        self.assertEqual(path, f"releases/42/assets?per_page=100&page={page}")
        self.pages.append(page)
        return list(self.files.values())[100 * (page - 1):100 * page]

    def gh(self, *args):
        if args[0] == "api":
            self.assertEqual(args[1:3], ("--method", "DELETE"))
            asset_id = int(args[3].split("/")[-1])
            self.assertEqual(args[3], f"repos/{self.m.REPO}/releases/assets/{asset_id}")
            self.deletes.append(asset_id)
            if self.stop == asset_id:
                raise subprocess.CalledProcessError(1, args)
            name = next(n for n, v in self.files.items() if v["id"] == asset_id)
            del self.files[name]
            self.contents.pop(name, None)
            return
        self.assertEqual(args[0], "release")
        self.assertEqual(args[2], "check-main")
        self.assertEqual(args[3:5], ("--repo", self.m.REPO))
        action = args[1]
        if action == "create":
            self.assertIn("--prerelease", args)
            self.creates += 1
            self.exists = True
        elif not self.exists:
            raise subprocess.CalledProcessError(1, args)
        elif action == "view":
            return b'{"id":42}'
        elif action == "upload":
            filename, _, label = args[5].partition("#")
            path = pathlib.Path(filename)
            if self.stop == path.name:
                raise InterruptedError
            if path.name in self.files and "--clobber" not in args:
                raise subprocess.CalledProcessError(1, args)
            self.uploads.append(path.name)
            self.contents[path.name] = path.read_bytes()
            self.files[path.name] = {
                "label": label, "name": path.name, "digest": "sha256:" + self.m.digest(path.read_bytes()),
                "state": "uploaded", "created_at": "2026-12-25T01:00:00Z", "id": len(self.files)}
        elif action == "edit":
            if self.stop == action:
                raise InterruptedError
            self.body = args[-1]
        else:
            self.assertEqual(action, "download")
            if args[6] not in self.contents:
                raise subprocess.CalledProcessError(1, args)
            return self.contents[args[6]]

    def stage(self, sha):
        with tempfile.TemporaryDirectory() as tmp:
            d = pathlib.Path(tmp)
            (d / "sorries.json").write_text(json.dumps([sha]))
            (d / "tasks.lock").write_text(sha)
            (d / "decls.lock").write_text("lock " + sha)
            self.m.stage(d, sha)

    def test_out_of_order_and_cancelled_waiter(self):
        self.stage(self.a)
        self.m.promote([self.a])
        self.stage(self.c)
        self.stage(self.b)
        # Only the old job gets to promote, after the newer waiter is cancelled.
        self.assertEqual(self.m.promote([self.c, self.b, self.a])[0], self.c)
        self.assertEqual(self.m.current()["tasks.lock"].decode(), self.c)
        before = self.body
        self.assertEqual([sha for sha, _ in self.m.pointer(before)], [self.c, self.a])
        with self.assertRaises(ValueError):
            self.m.promote([self.b, self.a])
        self.assertEqual(self.body, before)
        self.assertEqual(self.uploads[-3:], ["check.tar.gz", "tasks.lock", "sorries.json"])

    def test_interrupted_publish_and_repair(self):
        self.stage(self.a)
        self.m.promote([self.a])
        self.stage(self.b)
        before = self.body
        self.stop = "edit"
        with self.assertRaises(InterruptedError):
            self.m.promote([self.b, self.a])
        self.assertEqual(self.body, before)
        self.assertEqual(self.m.current()["main.sha"].strip().decode(), self.a)
        self.stop = "tasks.lock"
        with self.assertRaises(InterruptedError):
            self.m.promote([self.b, self.a])
        self.assertEqual(self.m.current()["main.sha"].strip().decode(), self.b)
        self.stop = None
        self.uploads.clear()
        self.m.promote([self.b, self.a])
        self.assertEqual(self.uploads, ["tasks.lock", "sorries.json"])
        self.assertEqual(self.contents["tasks.lock"].decode(), self.b)
        self.body = "Manually edited"
        self.assertIsNone(self.m.current())
        self.m.promote([self.b, self.a])
        self.assertEqual(self.m.current()["main.sha"].strip().decode(), self.b)

    def test_read_one_revision(self):
        self.stage(self.a)
        self.stage(self.a)
        self.m.promote([self.a])
        self.stage(self.b)
        self.m.promote([self.b, self.a])
        self.contents[f"check-{self.b}.tar.gz"] = b"incomplete"
        previous = self.m.current()
        self.assertEqual(json.loads(previous["sorries.json"]), [self.a])
        self.assertEqual(previous["tasks.lock"].decode(), self.a)
        del self.contents[f"check-{self.a}.tar.gz"]
        with self.assertRaises(ValueError):
            self.m.current()

    def test_check_archive_even_with_matching_digest(self):
        self.stage(self.a)
        archive = self.contents[f"check-{self.a}.tar.gz"]
        with self.assertRaises(ValueError):
            self.m.unpack(archive, self.b)
        for extra in ("other", "tasks.lock"):
            data = io.BytesIO()
            with tarfile.open(fileobj=io.BytesIO(archive)) as source, tarfile.open(fileobj=data, mode="w:gz") as out:
                for member in source:
                    out.addfile(member, source.extractfile(member))
                out.addfile(tarfile.TarInfo(extra))
            self.contents[f"check-{self.a}.tar.gz"] = data.getvalue()
            with self.assertRaises(ValueError):
                self.m.download(self.a, self.m.digest(data.getvalue()))

    def test_no_update_on_missing_or_changed_asset(self):
        self.stage(self.a)
        self.m.promote([self.a])
        before = self.body
        item = self.files[f"check-{self.a}.tar.gz"]
        original = item["digest"]
        item["digest"] = "sha256:" + "0" * 64
        with self.assertRaises(ValueError):
            self.m.promote([self.a])
        self.assertEqual(self.body, before)
        item["digest"] = original
        self.stage(self.b)
        del self.contents[f"check-{self.b}.tar.gz"]
        with self.assertRaises(subprocess.CalledProcessError):
            self.m.promote([self.b, self.a])
        self.assertEqual(self.body, before)

    def test_create_and_resume_stage(self):
        self.exists = False
        self.stage(self.a)
        self.assertEqual(self.creates, 1)
        name = f"check-{self.b}.tar.gz"
        self.files[name] = {"name": name, "id": 321, "state": "starter", "label": None}
        self.assertNotIn(name, self.m.catalog()[1])
        self.stage(self.b)
        self.stage(self.b)
        self.assertEqual(self.creates, 1)
        self.assertEqual(self.deletes, [321])
        self.assertEqual(self.uploads, [f"check-{self.a}.tar.gz", name])
        self.assertEqual(self.files[name]["state"], "uploaded")
        with tempfile.TemporaryDirectory() as tmp:
            for member in ("tasks.lock", "decls.lock", "sorries.json"):
                pathlib.Path(tmp, member).write_text("[]")
            with self.assertRaisesRegex(ValueError, "Conflicting"):
                self.m.stage(pathlib.Path(tmp), self.b)
        self.assertEqual(self.deletes, [321])

    def test_resume_open_upload(self):
        name = f"check-{self.a}.tar.gz"
        self.files[name] = {"name": name, "id": 42, "state": "open", "label": None}
        self.assertNotIn(name, self.m.catalog()[1])
        self.stage(self.a)
        self.assertEqual(self.deletes, [42])
        self.assertEqual(self.files[name]["state"], "uploaded")

    def test_repair_description_by_asset_identity(self):
        self.stage(self.a)
        self.m.promote([self.a])
        good = self.body
        checksum = self.m.pointer(good)[0][1]
        for sha, value in [(self.c, checksum), (self.a, "0" * 64)]:
            self.body = self.m.description([(sha, value)])
            self.m.promote([self.a])
            self.assertEqual(self.body, good)
        # Keep the valid current entry and repair just the second one.
        self.stage(self.b)
        self.m.promote([self.b, self.a])
        good = self.body
        self.body = good.replace(checksum, "0" * 64)
        self.m.promote([self.b, self.a])
        self.assertEqual(self.body, good)
        # No label means the asset is from the older publication scheme.
        self.files[f"check-{self.a}.tar.gz"]["label"] = ""
        self.m.promote([self.b, self.a])
        self.assertEqual([s for s, _ in self.m.pointer(self.body)], [self.b])

    def test_pages_restore_sync_and_cleanup(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(tmp.name)

        def git(*args):
            return subprocess.check_output(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                                            "-c", "commit.gpgSign=false", *args], text=True).strip()

        git("init", "-q", "-b", "main")
        root = pathlib.Path("SectionConjecture.lean")
        leaf = pathlib.Path("SectionConjecture/Leaf.lean")
        script = pathlib.Path("scripts/sync-issues.py")
        leaf.parent.mkdir()
        script.parent.mkdir()
        for path in (root, leaf, script):
            path.write_text("original")
        git("add", ".")
        # Without --first-parent the newer side commit must come first, even on fast machines.
        with mock.patch.dict(os.environ, GIT_COMMITTER_DATE="2001-01-01T00:00:00Z"):
            git("commit", "-qm", "staged on main")
        main = git("rev-parse", "HEAD")
        git("checkout", "-qb", "topic")
        root.write_text("topic")
        leaf.write_text("topic")
        script.write_text("""import json, pathlib, sys
pathlib.Path("sync").write_text(json.dumps([
    sys.argv[2], json.loads(pathlib.Path(sys.argv[1]).read_bytes()),
    pathlib.Path("SectionConjecture.lean").read_text(),
    pathlib.Path("SectionConjecture/Leaf.lean").read_text()]))
""")
        with mock.patch.dict(os.environ, GIT_COMMITTER_DATE="2002-01-01T00:00:00Z"):
            git("commit", "-qam", "also staged, but on the side branch")
        side = git("rev-parse", "HEAD")
        git("checkout", "-q", "main")
        git("merge", "-q", "--no-ff", "-m", "unstaged merge", "topic")
        self.assertEqual(git("rev-list", "HEAD").split()[1:], [side, main])

        now = dt.datetime(2026, 12, 24, tzinfo=dt.timezone.utc)
        for i in reversed(range(100)):
            sha = f"{i:040x}"
            name = f"check-{sha}.tar.gz"
            self.files[name] = {"id": i, "name": name,
                                "state": "uploaded", "label": "",
                                "created_at": (now - dt.timedelta(minutes=i)).isoformat()}
        self.files["other"] = {"id": 500, "name": "other", "state": "uploaded"}
        self.stage(main)  # the selected asset is on page two
        self.stage(side)
        self.stop = 98

        def gh(*args):
            if args[0] == "api":
                self.assertTrue(pathlib.Path("sync").exists())
            return self.gh(*args)

        self.m.gh = gh
        errors = io.StringIO()
        with contextlib.redirect_stderr(errors):
            self.m.publish_main()
        self.assertEqual(self.pages, [1, 2])
        self.assertEqual(json.loads(pathlib.Path("sync").read_text()), [main, [main], "original", "original"])
        self.assertEqual(self.deletes, [98, 99])
        self.assertIn("::warning::", errors.getvalue())
        self.assertIn("other", self.files)
        self.assertEqual(self.m.pointer(self.body)[0][0], main)

    def test_retention_protects_both_pointers(self):
        for i in range(104):
            name = f"check-{i:040x}.tar.gz"
            self.files[name] = {"name": name, "id": i, "created_at": i}
        entries = [(f"{n:040x}", "0" * 64) for n in (3, 1)]
        self.assertEqual(list(self.m.expired(self.files, entries)), [2, 0])

    def test_gh_deadline(self):
        with mock.patch.object(subprocess, "check_output") as command:
            load("main_bundle").gh("api", "test")
        command.assert_called_once_with(["gh", "api", "test"], timeout=90)

    def test_dashboard_migration_and_unavailable_snapshots(self):
        dashboard = load("dashboard/build")
        self.stage(self.a)
        self.stage(self.b)
        self.m.promote([self.b, self.a])
        valid = self.body
        # A legacy archive with separate goals and no sorries.json.
        old = io.BytesIO()
        with tarfile.open(fileobj=old, mode="w:gz") as tar:
            for name, text in [("main.sha", self.c), ("decls.lock", "x\ttheorem\ta\tb\n")]:
                info = tarfile.TarInfo(name)
                info.size = len(text)
                tar.addfile(info, io.BytesIO(text.encode()))

        def gh(*args):
            if "--dir" not in args:
                return self.gh(*args)
            self.assertEqual(args[5:-2], ("--pattern", "sorries.json", "--pattern", "check.tar.gz"))
            pathlib.Path(args[-1], "check.tar.gz").write_bytes(old.getvalue())
            pathlib.Path(args[-1], "sorries.json").write_text('["goal"]')

        self.m.gh = gh
        with mock.patch.dict("sys.modules", main_bundle=self.m):
            self.assertEqual(dashboard.collect_release(1)["goals"], [self.b])
            self.contents.clear()
            for self.body in ("initial", valid):
                self.assertEqual(dashboard.collect_release(1),
                                 {"sha": self.c, "goals": ["goal"], "kinds": {"theorem": 1}})

    def test_dashboard_prefers_goals_inside_the_archive(self):
        dashboard = load("dashboard/build")
        self.stage(self.a)
        self.m.promote([self.a])
        self.stage(self.b)
        self.stop = "sorries.json"
        with self.assertRaises(InterruptedError):
            self.m.promote([self.b, self.a])
        self.assertEqual(json.loads(self.contents["sorries.json"]), [self.a])
        self.body = "pending"  # exercise the compatibility links

        def download(*args):
            for name in ("check.tar.gz", "sorries.json"):
                pathlib.Path(args[-1], name).write_bytes(self.contents[name])

        self.m.gh = download
        with mock.patch.dict("sys.modules", main_bundle=self.m):
            result = dashboard.collect_release(1)
        self.assertEqual(result["sha"], self.b)
        self.assertEqual(result["goals"], [self.b])

    def test_promotion_jobs_share_lock_and_retry(self):
        ci = pathlib.Path(HERE, "..", ".github/workflows/ci.yml").read_text()
        queue = ci.split("\n  promote-queue:\n")[1].split("\n  publish:\n")[0]
        full = ci.split("\n  promote-full:\n")[1].split("\n\n")[0]
        self.assertIn("concurrency: &promotion", queue)
        self.assertIn("concurrency: *promotion", full)
        for job in (queue, full):
            self.assertIn("    timeout-minutes: 15", job.splitlines())
        self.assertIn("needs: [publish, promote-queue]", full)
        self.assertIn("!cancelled() && (needs.publish.result == 'success' || needs.promote-queue.result == 'failure')",
                      " ".join(full.split()))


class MainState(unittest.TestCase):
    base, parent = "a" * 40, "b" * 40

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = tmp.name

        def script(name, body):
            path = os.path.join(self.tmp, name)
            with open(path, "w") as f:
                f.write("#!/usr/bin/env bash\nset -eu\n" + body)
            os.chmod(path, 0o755)

        script("git", f'[ "$1" = rev-parse ]\necho {self.base}\n')
        script("curl", """while [ "$1" != -o ]; do shift; done
echo "${3##*/}" >> calls
if [ -s statuses ]; then
    read -r code < statuses
    sed -i '1d' statuses
    echo "$code"
    echo partial > "$2"
    exit 22
fi
cp "public/${3##*/}" "$2"
""")
        script("sleep", 'echo "sleep $1" >> calls\n')
        script("gh", """echo "$*" >> calls
case "$1 $2" in
  'api repos/example/project/releases/tags/check-main') cat metadata ;;
  'release view') cd api; ls ;;
  'release download') cat "api/$7" ;;
  *) exit 1 ;;
esac
""")

    def archive(self, name, sha, location="public", omit=None, bundle=False):
        os.makedirs(os.path.join(self.tmp, location), exist_ok=True)
        data = {"main.sha": sha + "\n", "decls.lock": "A\ttheorem\t1\ta\t2:1\n", "tasks.lock": ""}
        if bundle:
            data["sorries.json"] = json.dumps([sha])
        data.pop(omit, None)
        for f, text in data.items():
            with open(os.path.join(self.tmp, f), "w") as out:
                out.write(text)
        subprocess.run(["tar", "-czf", f"{location}/{name}", *data], check=True, cwd=self.tmp)

    def fetch(self, event="pull_request", ok=True, token=""):
        env = {**os.environ, "PATH": self.tmp + ":" + os.environ["PATH"],
               "GITHUB_REPOSITORY": "example/project", "GITHUB_EVENT_NAME": event, "GH_TOKEN": token}
        r = subprocess.run([os.path.join(HERE, "main-state.sh"), "main"], cwd=self.tmp,
                           env=env, capture_output=True, text=True)
        self.assertEqual(r.returncode == 0, ok, r.stderr)
        if not ok:
            self.assertIn("::error::", r.stderr)
            self.assertFalse(os.path.exists(os.path.join(self.tmp, "main")))
            return
        with open(os.path.join(self.tmp, "main", "main.sha")) as f:
            return f.read().strip()

    def test_authenticated_group_prefers_verified_bundle(self):
        m, path = load("main_bundle"), pathlib.Path(self.tmp)
        entries = []
        self.archive("check.tar.gz", "c" * 40)
        for sha in [self.base, self.parent]:
            name = f"check-{sha}.tar.gz"
            self.archive(name, sha, "api", bundle=True)
            entries.append((sha, m.digest((path / "api" / name).read_bytes())))
        (path / "metadata").write_text(json.dumps({"body": m.description(entries)}))
        for sha in [self.base, self.parent]:
            self.assertEqual(self.fetch("merge_group", token="test"), sha)
            self.assertEqual(json.loads((path / "main/sorries.json").read_bytes()), [sha])
            (path / "api" / f"check-{sha}.tar.gz").write_bytes(b"bad digest")
        self.assertNotIn("check.tar.gz", (path / "calls").read_text())
        self.assertEqual(self.fetch("merge_group", token="test"), "c" * 40)
        self.assertFalse((path / "main/sorries.json").exists())
        self.assertEqual((path / "calls").read_text().splitlines()[-1], "check.tar.gz")

    def test_authenticated_group_falls_back_on_api_errors(self):
        path = pathlib.Path(self.tmp)
        self.archive("check.tar.gz", self.parent)
        for response in (None, "<html>error</html>", '{"body":"pending"}'):
            if response is not None:
                (path / "metadata").write_text(response)
            self.assertEqual(self.fetch("merge_group", token="test"), self.parent)
        calls = (path / "calls").read_text().splitlines()
        self.assertEqual(calls, ["api repos/example/project/releases/tags/check-main", "check.tar.gz"] * 3)
        self.archive("check.tar.gz", self.parent, omit="decls.lock")
        self.fetch("merge_group", ok=False, token="test")

    def test_public_urls_need_no_api(self):
        name = f"check-{self.base}.tar.gz"
        self.archive(name, self.base)
        self.archive("check.tar.gz", self.parent)
        self.assertEqual(self.fetch(), self.base)
        self.assertEqual(self.fetch("merge_group"), self.parent)
        with open(os.path.join(self.tmp, "calls")) as f:
            self.assertEqual(f.read().splitlines(), [name, "check.tar.gz"])

    def test_replacing_floating_archive(self):
        # The floating asset is briefly absent while gh release upload --clobber replaces it.
        self.archive("check.tar.gz", self.parent)
        path = pathlib.Path(self.tmp)
        (path / "statuses").write_text("404\n404\n")
        self.assertEqual(self.fetch("merge_group"), self.parent)
        self.assertEqual((path / "calls").read_text().splitlines(),
                         ["check.tar.gz", "sleep 2", "check.tar.gz", "sleep 4", "check.tar.gz"])

    def test_missing_floating_archive_stops(self):
        path = pathlib.Path(self.tmp)
        (path / "statuses").write_text("404\n" * 5)
        self.fetch("merge_group", ok=False)
        calls = (path / "calls").read_text().splitlines()
        self.assertEqual(calls[:-1], ["check.tar.gz", "sleep 2", "check.tar.gz", "sleep 4",
                                      "check.tar.gz", "sleep 8", "check.tar.gz"])
        self.assertTrue(calls[-1].startswith("release download "))

    def test_other_errors_and_versioned_assets_skip_wait(self):
        path = pathlib.Path(self.tmp)
        (path / "statuses").write_text("403\n404\n")
        self.archive("check.tar.gz", self.parent, "api")
        self.archive(f"check-{self.base}.tar.gz", self.base, "api")
        self.assertEqual(self.fetch("merge_group"), self.parent)
        self.assertEqual(self.fetch(), self.base)
        self.assertNotIn("sleep", (path / "calls").read_text())

    def test_exact_asset_listed(self):
        self.archive(f"check-{self.base}.tar.gz", self.base, "api")
        self.archive("check.tar.gz", "c" * 40, "api")
        self.assertEqual(self.fetch(), self.base)
        self.assertEqual(self.fetch("merge_group"), "c" * 40)

    def test_first_published_parent(self):
        # A shallow merge checkout like CI's. The state of a side branch and one beyond the
        # search limit must both be ignored, even if the merge lets Git see the older commit.
        os.remove(os.path.join(self.tmp, "git"))  # use real Git

        def git(*args, data=None):
            return subprocess.run(["git", *args], cwd=self.tmp, input=data, check=True,
                                  stdout=subprocess.PIPE, text=True).stdout.strip()

        def commit(branch, mark, parents=""):
            return (f"commit refs/heads/{branch}\nmark :{mark}\ncommitter Test <test@example.org> "
                    f"{mark} +0000\ndata 1\nx\n{parents}\n")

        git("init", "-q", "--bare", "-b", "main", "origin")
        git("-C", "origin", "config", "uploadpack.allowFilter", "true")
        history = "".join(commit("main", i) for i in range(1, 211))
        history += commit("side", 211, "from :200\n") + commit("main", 212, "from :210\nmerge :211\n")
        history += commit("topic", 213, "from :205\n") + commit("pull", 214, "from :212\nmerge :213\n")
        git("-C", "origin", "fast-import", "--quiet", data=history)
        git("init", "-q", "-b", "main")
        git("remote", "add", "origin", "file://" + self.tmp + "/origin")
        git("fetch", "-q", "--depth=2", "origin", "pull")
        git("checkout", "-q", "--detach", "FETCH_HEAD")
        refs = git("show-ref", "--head"), git("rev-parse", "FETCH_HEAD")

        def publish(rev, omit=None):
            sha = git("-C", "origin", "rev-parse", rev)
            for location in ("public", "api"):
                self.archive(f"check-{sha}.tar.gz", sha, location, omit)
            return sha

        publish("side")
        publish("main~205")
        self.fetch(ok=False)
        publish("main~190")
        nearest = publish("main~170")
        self.assertEqual(self.fetch(), nearest)
        publish("main~170", omit="tasks.lock")
        self.fetch(ok=False)
        with open(os.path.join(self.tmp, "calls")) as f:
            self.assertEqual([line.split()[1] for line in f if line.startswith("release ")], ["view"] * 3)
        self.assertEqual(git("rev-list", "--first-parent", "--count", "HEAD"), "2")
        self.assertEqual((git("show-ref", "--head"), git("rev-parse", "FETCH_HEAD")), refs)

    def test_unavailable(self):
        self.fetch(ok=False)
        self.fetch("merge_group", ok=False)
        # An unrelated new main is no substitute for the parent of a pull request.
        self.archive("check.tar.gz", "c" * 40, "api")
        self.fetch(ok=False)

    def test_bad_archive_never_leaves_a_partial_state(self):
        name = f"check-{self.base}.tar.gz"
        self.archive(name, self.base)
        self.fetch()
        for omit in ("decls.lock", "tasks.lock", "main.sha"):
            self.archive(name, self.base, omit=omit)
            self.fetch(ok=False)
        self.archive(name, self.parent)
        self.fetch(ok=False)
        self.archive("check.tar.gz", "bad")
        self.fetch("merge_group", ok=False)


class QueueCompare(unittest.TestCase):
    def test_changes(self):
        """A.lean gets a new instance. B.lean isn't touched, but its statement now uses it."""
        def state(folder, instance, b):
            os.mkdir(folder)
            with open(os.path.join(folder, "decls.lock"), "w") as f:
                f.write("SectionConjecture.A\tdefinition\t1\tg\t2:1\n" + instance
                        + f"SectionConjecture.B\ttheorem\t{b}\tb\t2:{b}\n")
            with open(os.path.join(folder, "tasks.lock"), "w") as f:
                f.write("t 1 theorem 1 2:1\n")
        with tempfile.TemporaryDirectory() as tmp:
            before, same, other = (os.path.join(tmp, d) for d in ("before", "same", "other"))
            new = "SectionConjecture.A\tdefinition\t9\tinst\t2:9\n"
            state(before, "", 5)
            state(same, new, 5)
            state(other, new, 6)

            def why(now):
                return queue_compare.changes(before, now, ["SectionConjecture/A.lean"], [])
            self.assertEqual(why(same), [])
            self.assertEqual(why(other), ["changes theorem b"])

    def test_elsewhere(self):
        """A.lean is touched. B.lean isn't, but `b` now uses an instance from A.lean."""
        def state(folder, a, b, more=""):
            os.mkdir(folder)
            with open(os.path.join(folder, "decls.lock"), "w") as f:
                f.write(f"SectionConjecture.A\tdefinition\t{a}\ta\t2:{a}\n"
                        f"SectionConjecture.B\ttheorem\t{b}\tb\t2:{b}\n" + more)
            open(os.path.join(folder, "tasks.lock"), "w").close()
        with tempfile.TemporaryDirectory() as tmp:
            def ask(name, *args):
                state(os.path.join(tmp, name), *args)
                return queue_compare.elsewhere(os.path.join(tmp, "before"), os.path.join(tmp, name),
                                               ["SectionConjecture/A.lean", "blueprint/x.md"])
            nothing = ask("before", 1, 1)
            self.assertEqual(nothing[0], [])
            self.assertEqual(ask("own", 2, 1, "SectionConjecture.A\ttheorem\t5\tnew\t2:5\n"), nothing)
            self.assertEqual(ask("b2", 1, 2)[0], ["changes theorem b"])
            self.assertEqual(ask("b2again", 3, 2)[1], ask("b2more", 1, 2)[1])
            self.assertNotEqual(ask("b3", 1, 3)[1], ask("b2last", 1, 2)[1])  # it says something else

    def test_objections(self):
        def ask(text, listed="", all_changes=(), other=(), fingerprint="0"):
            return queue_compare.objections(text, listed, list(all_changes), list(other), fingerprint)
        proof, bob = "no review needed: CI verified that it only adds proved results", "approved by bob"
        self.assertEqual(ask(proof), [])
        self.assertEqual(ask(proof, all_changes=["x"]), ["x"])
        self.assertEqual(ask(bob, all_changes=["changes theorem in A"]), [])  # in a file that bob saw
        # Whatever CI compiled when bob approved, bob knows about other files only from the comment.
        self.assertEqual(ask(bob, all_changes=["x", "y"], other=["y"]), ["y"])
        self.assertEqual(ask(bob, all_changes=["y"], other=["y"], fingerprint="1", listed="1"), [])
        # Another head was in the queue then, and its list was a different one.
        self.assertEqual(ask(bob, all_changes=["y"], other=["y"], fingerprint="1", listed="2"), ["y"])
        self.assertEqual(ask("no review needed: a maintainer's change without Lean files", other=["y"]), [])

    def test_review(self):
        """If GitHub doesn't answer a question of the gate, ask again, and don't blame anybody."""
        cached = contributors._github
        with mock.patch.object(queue_compare.gate, "gate", lambda n, head: ({}, "success", "approved by bob", "u")):
            self.assertEqual(queue_compare.review("1", "c"), "approved by bob")
        cached["write", "bob"] = False
        with mock.patch.object(queue_compare.gate, "gate", lambda n, head: ({}, "pending", "awaiting", "u")):
            self.assertRaises(RuntimeError, queue_compare.review, "1", "c")
        self.assertEqual(cached, {})

    def before(self, answers, published=None, wait=60, files=("decls.lock", "tasks.lock")):
        """`answers`: for each request, [(run ID, its status, whether it has results)]."""
        answers, artifacts = list(answers), {}

        def run(*a):
            if a[0] == "run":
                os.mkdir(a[-1])
                for f in files:
                    with open(os.path.join(a[-1], f), "w") as out:
                        out.write(a[2])
                return b""
            if m := re.search(r"/runs/(\d+)/artifacts", a[1]):
                return json.dumps({"artifacts": [{}] if artifacts[m[1]] else []}).encode()
            runs = answers.pop(0) if len(answers) > 1 else answers[0]
            artifacts.update({str(i): has for i, _, has in runs})
            return json.dumps({"workflow_runs": [{"id": i, "status": s} for i, s, _ in runs]}).encode()

        def publish(command, **_):
            with open(os.path.join(command[1], "main.sha"), "w") as f:
                f.write(f"{published}\n")
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(queue_compare, "run", run), \
                mock.patch.object(queue_compare.subprocess, "run", publish), \
                mock.patch.object(queue_compare.time, "sleep"), contextlib.redirect_stdout(io.StringIO()):
            main_dir, folder = os.path.join(tmp, "main"), os.path.join(tmp, "check")
            os.mkdir(main_dir)
            found = queue_compare.before("c", main_dir, folder, queue_compare.time.monotonic() + wait * 60)
            if found == main_dir:
                return "main"
            with open(os.path.join(found, "decls.lock")) as f:
                return f.read()

    def test_before(self):
        # Whether the entry before passes, or is still running, doesn't matter once it has results.
        self.assertEqual(self.before([[(1, "in_progress", False)], [(1, "in_progress", True)]]), "1")
        self.assertEqual(self.before([[(2, "completed", False), (1, "completed", True)]]), "1")
        self.assertEqual(self.before([[]], published="c"), "main")  # not from the merge queue
        for answers, args in (([[(1, "completed", False)]], {}),
                              ([[(1, "in_progress", False)]], {"wait": -1}),
                              ([[(1, "completed", True)]], {"files": ["decls.lock"]}),
                              ([[]], {"published": "older", "wait": -1})):
            with self.assertRaises(queue_compare.Unknown):
                self.before(answers, **args)

    def test_main(self):
        """Only a comparison may ask for a review."""
        def ask(text="no review needed: CI verified it", found=(), other=(), listed="", error=None):
            def before(*_):
                if error:
                    raise queue_compare.Unknown(error)
            with tempfile.TemporaryDirectory() as tmp:
                out = os.path.join(tmp, "out")
                with mock.patch.dict(os.environ, {"GITHUB_REF": "refs/heads/gh-readonly-queue/main/pr-7-ab",
                                                  "GITHUB_OUTPUT": out}), \
                        mock.patch.object(queue_compare, "review", lambda n, head: text), \
                        mock.patch.object(queue_compare.gate, "asked_for_review", lambda n: ("1", listed)), \
                        mock.patch.object(queue_compare, "before", before), \
                        mock.patch.object(queue_compare, "changes", lambda *_: list(found)), \
                        mock.patch.object(queue_compare, "elsewhere", lambda *_: (list(other), "f1")), \
                        mock.patch.object(queue_compare.classify, "git", lambda *_: ""), \
                        contextlib.redirect_stdout(io.StringIO()):
                    code = queue_compare.main("now", "main")
                if not os.path.exists(out):
                    return code, ""
                with open(out) as f:
                    return code, f.read()
        b, maintenance = ["changes theorem b"], "no review needed: a maintainer's change without Lean files"
        self.assertEqual(ask(), (0, ""))
        self.assertEqual(ask(found=b, other=b), (1, "changes=changes theorem b\nfingerprint=f1\n"))
        self.assertEqual(ask("approved by bob", b, b), (1, "changes=changes theorem b\nfingerprint=f1\n"))
        self.assertEqual(ask("approved by bob", b, b, listed="f1"), (0, ""))
        self.assertEqual(ask(error="no results"), (1, ""))
        self.assertEqual(ask("approved by bob", error="no results"), (1, ""))
        self.assertEqual(ask(maintenance, b, b), (0, ""))
        self.assertEqual(ask(maintenance, error="no results"), (0, ""))

    def test_review_arrives_while_waiting(self):
        result = "no review needed: CI verified it"

        def before(*_):
            nonlocal result
            result = "approved by bob"

        with (mock.patch.dict(os.environ, {"GITHUB_REF": "refs/heads/gh-readonly-queue/main/pr-7-ab"}),
              mock.patch.object(queue_compare, "before", before),
              mock.patch.object(queue_compare, "changes", return_value=["changes definition d"]),
              mock.patch.object(queue_compare, "elsewhere", return_value=([], "f1")),
              mock.patch.object(queue_compare, "review", lambda *_: result),
              mock.patch.object(queue_compare.gate, "asked_for_review", return_value=("", "")),
              mock.patch.object(queue_compare.classify, "git", return_value=""),
              contextlib.redirect_stdout(io.StringIO())):
            self.assertEqual(queue_compare.main("now", "main"), 0)

    def test_retry_whole_comparison(self):
        # If the token runs out reading comments, the old review may no longer count.
        rate = RuntimeError("gh: API rate limit exceeded for installation")
        quota = json.dumps({"remaining": 0, "reset": 1100})
        with (mock.patch.dict(os.environ, {"GITHUB_REF": "refs/heads/gh-readonly-queue/main/pr-7-ab"}),
              mock.patch.object(queue_compare, "before", return_value="base"),
              mock.patch.object(queue_compare, "changes", return_value=[]),
              mock.patch.object(queue_compare, "elsewhere", return_value=([], "")),
              mock.patch.object(queue_compare, "review", side_effect=[queue_compare.MAINTENANCE, rate]) as review,
              mock.patch.object(queue_compare.gate, "asked_for_review", side_effect=rate),
              mock.patch.object(queue_compare.gate, "gh", return_value=quota) as api,
              mock.patch.object(queue_compare.classify, "git", return_value=""),
              mock.patch.object(queue_compare.time, "time", return_value=1000),
              mock.patch.object(queue_compare.time, "sleep") as sleep,
              contextlib.redirect_stdout(io.StringIO())):
            self.assertEqual(queue_compare.main("now", "main"), 1)
            self.assertEqual(review.call_count, 2)
            api.assert_called_once_with("api", "rate_limit", "--jq", ".resources.core")
            sleep.assert_called_once_with(112)

    def test_quota_wait_counts_towards_deadline(self):
        rate = queue_compare.Unknown("gh: API rate limit exceeded for installation")
        with (mock.patch.dict(os.environ, {"GITHUB_REF": "refs/heads/gh-readonly-queue/main/pr-7-ab"}),
              mock.patch.object(queue_compare, "review", return_value="approved by bob"),
              mock.patch.object(queue_compare.gate, "asked_for_review", return_value=("1", "")),
              mock.patch.object(queue_compare.classify, "git", return_value="c"),
              mock.patch.object(queue_compare.gate, "gh", return_value='{"remaining": 0, "reset": 1100}'),
              mock.patch.object(queue_compare.time, "time", return_value=1000),
              mock.patch.object(queue_compare.time, "monotonic", side_effect=[0, 60 * queue_compare.WAIT + 1]),
              mock.patch.object(queue_compare.time, "sleep") as sleep,
              mock.patch.object(queue_compare, "api", side_effect=[rate, {"workflow_runs": []}]),
              contextlib.redirect_stdout(io.StringIO())):
            self.assertEqual(queue_compare.main("now", "main"), 1)
            sleep.assert_called_once_with(112)

    def test_patient(self):
        answers = [RuntimeError("x"), RuntimeError("x"), 5]

        def f():
            a = answers.pop(0)
            if isinstance(a, Exception):
                raise a
            return a
        with mock.patch.object(queue_compare.time, "sleep"):
            self.assertEqual(queue_compare.patient(f), 5)
            answers = [RuntimeError("x")] * 9
            self.assertRaises(queue_compare.Unknown, queue_compare.patient, f)


class QueueReview(unittest.TestCase):
    def test_retry_after_reset(self):
        rate = RuntimeError("gh: API rate limit exceeded for installation (HTTP 403)")
        quota = json.dumps({"remaining": 0, "reset": 1100})
        rejected = ({}, "failure", "changes requested", "url")
        with (mock.patch.object(gate, "gate", side_effect=[rate, rejected]) as check,
              mock.patch.object(gate, "gh", return_value=quota) as api,
              mock.patch.object(gate.time, "time", return_value=1000),
              mock.patch.object(gate.time, "sleep") as sleep,
              mock.patch.dict(contributors._github, {("write", "bob"): True}),
              mock.patch.dict(gate._change, {"head": "change"}),
              mock.patch.object(contributors, "_cache", [{"bob": None}]),
              contextlib.redirect_stdout(io.StringIO())):
            self.assertEqual(gate.main(["--check", "7"]), 1)
            self.assertEqual(check.call_args_list, [mock.call(7), mock.call(7)])
            api.assert_called_once_with("api", "rate_limit", "--jq", ".resources.core")
            sleep.assert_called_once_with(112)
            self.assertFalse(contributors._github or gate._change or contributors._cache)

    def test_limits_do_not_bypass_checks(self):
        err = "gh: API rate limit exceeded for installation (HTTP 403)"
        failure = subprocess.CompletedProcess([], 1, "", err)
        with mock.patch.object(gate.subprocess, "run", return_value=failure):
            self.assertRaises(RuntimeError, gate.gh, "api", "compare", check=False)
        for message, remaining, calls in [(err, 0, 2), (err, 40, 1), ("Forbidden", 0, 1)]:
            quota = json.dumps({"remaining": remaining, "reset": 1100})
            with (mock.patch.object(gate, "gate", side_effect=RuntimeError(message)) as check,
                  mock.patch.object(gate, "gh", return_value=quota),
                  mock.patch.object(gate.time, "time", return_value=1000),
                  mock.patch.object(gate.time, "sleep") as sleep,
                  contextlib.redirect_stdout(io.StringIO())):
                self.assertRaises(RuntimeError, gate.queue_check, 7)
                self.assertEqual(check.call_count, calls)
                self.assertEqual(sleep.call_count, calls - 1)


class Gate(unittest.TestCase):
    HEAD = "a" * 40

    def setUp(self):
        self.files, self.reviews, self.comments, self.runs = [], [], [], []
        self.author = "ann"

        def lines(path):
            part = path.split("?")[0].split("/")[-1]
            return {"reviews": self.reviews, "comments": self.comments,
                    "files": [{"filename": f} for f in self.files]}[part]

        def gh(*a, check=True):
            if "check-runs" in a[1]:
                return json.dumps({"check_runs": self.runs})
            return json.dumps({"number": 1, "head": {"sha": self.HEAD}, "user": {"login": self.author},
                               "html_url": "u", "state": "open"})
        self.roles = {"ann": "trusted", "bob": "trusted", "own": "maintainer"}
        for p in (mock.patch.object(gate, "lines", lines), mock.patch.object(gate, "gh", gh),
                  mock.patch.object(gate, "diff_of", return_value=None),
                  mock.patch.object(contributors, "role", lambda l, association=None: self.roles.get(l, "other")),
                  mock.patch.object(contributors, "code_owners", lambda: [("/scripts/", {"own"})]),
                  mock.patch.dict(gate._change, clear=True),
                  mock.patch.object(gate, "meta_code", lambda number, head: False)):
            p.start()
            self.addCleanup(p.stop)

    def state(self):
        return gate.gate(1)[1]

    def verdict(self, login, verdict, when="1", head=None, **more):
        body = json.dumps({"head": head or self.HEAD, "verdict": verdict, **more,
                           "rubrics": {k: "green" for k in gate.RUBRICS}})
        self.comments.append({"user": {"login": login}, "updated_at": when, "html_url": "c",
                              "body": f"x <!-- sc-review:v1 {body} -->"})

    def run_ok(self, conclusion="success", app="github-actions", i=1, when="0"):
        self.runs.append({"id": i, "conclusion": conclusion, "app": {"slug": app}, "html_url": "r",
                          "started_at": when})

    def test_one_comment_snapshot_per_check(self):
        self.verdict("bob", "approve")
        with mock.patch.object(gate, "comments_of", wraps=gate.comments_of) as comments:
            self.assertEqual(self.state(), "success")
            comments.assert_called_once_with(1)
            self.verdict("bob", "request_changes", "2")
            self.assertEqual(self.state(), "failure")
            self.assertEqual(comments.call_count, 2)

    def test_inapplicable_rubric(self):
        self.files = ["SectionConjecture/A.lean"]
        self.verdict("bob", "approve")
        msg = self.comments[0]
        original = msg["body"]
        for value, state in [("na", "success"), ("n/a", "success"), ("red", "pending"), ("", "pending")]:
            msg["body"] = original.replace('"green"', json.dumps(value), 1)
            self.assertEqual(self.state(), state)

    def test_independent_peers(self):
        self.files = ["SectionConjecture/A.lean"]
        with mock.patch.object(gate, "APPROVALS", 2):
            self.verdict("bob", "approve", reviewer="one")
            self.verdict("bob", "approve", "2", reviewer="two")
            self.assertEqual(gate.gate(1)[2], "awaiting 1 more independent review(s)")
            self.verdict("own", "approve", "3")
            self.assertEqual(self.state(), "success")

    def test_meta_code_needs_a_review(self):
        with mock.patch.object(gate, "proof_only", return_value="r"):
            self.assertEqual(self.state(), "success")
            with mock.patch.object(gate, "meta_code", lambda number, head: '"macro" in A.lean'):
                self.assertEqual(gate.gate(1)[1:3], (
                    "pending", 'awaiting a review: may run code while compiling ("macro" in A.lean)'))
                self.verdict("bob", "approve")
                self.assertEqual(self.state(), "success")

    def test_verdicts(self):
        self.files = ["SectionConjecture/A.lean"]
        self.assertEqual(self.state(), "pending")
        self.verdict("ann", "approve")
        self.verdict("eve", "approve")
        self.verdict("bob", "approve", head="b" * 40)
        self.assertEqual(self.state(), "pending")
        self.verdict("bob", "approve", "2")
        self.assertEqual(self.state(), "success")
        self.verdict("bob", "request_changes", "3")
        self.assertEqual(self.state(), "failure")

    def test_unreadable_verdict(self):
        self.files = ["SectionConjecture/A.lean"]
        self.verdict("bob", "approve")
        for login, notes in (("eve", 0), ("own", 1), (None, 0)):
            for text in UNREADABLE:
                self.comments[1:] = [{"user": login and {"login": login}, "updated_at": "2", "html_url": "the-comment",
                                      "body": f"<!-- sc-review:v1 {text} -->"}]
                with contextlib.redirect_stderr(io.StringIO()) as err:
                    self.assertEqual(self.state(), "success", (login, text[:50]))
                self.assertEqual(err.getvalue().count("\n"), notes)
                self.assertEqual(err.getvalue().count("the-comment: can't read this verdict"), notes)
                self.assertNotIn(text[:12], err.getvalue())
        # Another marker in the same comment counts, and only that of a trusted reviewer.
        self.verdict("own", "request_changes", "2")
        self.comments[1]["body"] += self.comments.pop()["body"]
        for login, state in (("eve", "success"), ("own", "failure")):
            self.comments[1]["user"] = {"login": login}
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(self.state(), state)

    def test_author_verdicts_are_ignored(self):
        self.files = ["SectionConjecture/A.lean"]
        self.author = "AdamTopaz"
        with mock.patch.object(contributors, "trusted", return_value=True):
            self.verdict("adamtopaz", "approve", reviewer="one", author="two")
            self.reviews.append({"state": "APPROVED", "commit_id": self.HEAD, "user": {"login": self.author},
                                 "submitted_at": "2", "html_url": "v"})
            self.assertEqual(self.state(), "pending")
            self.verdict("bob", "approve", "3")
            self.verdict("adamtopaz", "request_changes", "4", reviewer="three", author="two")
            self.verdict("adamtopaz", "block", "5", reviewer="four", author="two")
            self.assertEqual(gate.gate(1)[1:3], ("success", "approved by bob"))

    def test_agent_names_are_attribution_only(self):
        self.files = ["SectionConjecture/A.lean"]
        self.verdict("eve", "approve", reviewer="bob", author="ann")
        self.assertEqual(self.state(), "pending")
        self.verdict("bob", "approve", "2", reviewer="one", author="two")
        self.assertEqual(gate.gate(1)[1:3], ("success", "approved by bob"))
        self.verdict("bob", "request_changes", "3", reviewer="three", author="two")
        self.assertEqual(self.state(), "failure")

    def test_change(self):
        def diff(at, before, text, after=" theorem b", index="1..2"):
            return "\n".join([
                "diff --git a/A.lean b/A.lean", f"index {index}", "--- a/A.lean", "+++ b/A.lean",
                f"@@ -{at},3 +{at},4 @@{before}", before, "+import New", " ", " /-! doc -/",
                f"@@ -9{at},2 +9{at},3 @@ theorem a", " theorem a", f"+{text}", after])

        def change(text):
            return gate.change(text.split("\n"))
        old = change(diff(1, " import A", "  simp"))
        # A merge of main moves lines and adds other imports.
        self.assertEqual(old, change(diff(2, " import B", "  simp", index="3..4")))
        # The change itself, its surroundings and its imports count.
        self.assertNotEqual(old, change(diff(1, " import A", "  sorry")))
        self.assertNotEqual(old, change(diff(1, " import A", "  simp", " theorem c")))
        self.assertNotEqual(old, change(diff(1, " import A", "  simp").replace("import New", "import X")))
        self.assertNotEqual(old, change(diff(1, " import A", "  simp").replace("A.lean", "B.lean")))

    def test_change_of_a_binary_file(self):
        def change(blobs):
            return gate.change(["diff --git a/a.png b/a.png", f"index {blobs} 100644",
                                "Binary files a/a.png and b/a.png differ"])
        self.assertEqual(change("1..2"), change("1..2"))
        self.assertNotEqual(change("1..2"), change("1..3"))

    def test_no_verdict_without_the_comparison(self):
        """If GitHub doesn't answer, an objection to an earlier commit neither holds nor is out of date."""
        self.files = ["SectionConjecture/A.lean"]
        self.verdict("bob", "request_changes", head="b" * 40)
        self.verdict("own", "approve", "2")
        self.assertEqual(self.state(), "success")  # GitHub knows no such commit
        gate._change.clear()
        with mock.patch.object(gate, "diff_of", side_effect=RuntimeError("gh: Bad Gateway (HTTP 502)")):
            self.assertRaises(RuntimeError, self.state)
        with mock.patch.object(gate, "diff_of", return_value=["+x"]):  # nothing of the failure is remembered
            self.assertEqual(self.state(), "failure")

    def test_verdict_survives_merge_of_main(self):
        self.files = ["SectionConjecture/A.lean"]
        same, other = "b" * 40, "c" * 40
        changes = {self.HEAD: ["+x"], same: ["+x"], other: ["+y"]}
        with mock.patch.object(gate, "change_at", changes.get):
            self.verdict("bob", "approve", head=other)
            self.verdict("bob", "approve", head="d" * 40)  # GitHub doesn't know it
            self.assertEqual(self.state(), "pending")
            self.verdict("bob", "approve", "2", head=same)
            self.assertEqual(self.state(), "success")
            self.verdict("own", "request_changes", "3", head=other)  # the approval is out of date
            self.assertEqual(self.state(), "pending")
            self.verdict("bob", "approve", "4")
            self.assertEqual(self.state(), "success")
            self.comments.clear()
            self.verdict("bob", "request_changes", head=same)  # it still stands
            self.assertEqual(self.state(), "failure")

    def test_code_owner_approves_the_head(self):
        self.files, same = ["scripts/check.sh"], "b" * 40
        self.reviews.append({"state": "APPROVED", "commit_id": same, "user": {"login": "own"},
                             "submitted_at": "1", "html_url": "v"})
        with mock.patch.object(gate, "change_at", lambda commit: ["+x"]):
            self.assertEqual(self.state(), "pending")

    def test_proof_only(self):
        self.files = ["SectionConjecture/A.lean", "SectionConjecture.lean", "blueprint/a.md"]
        self.run_ok(app="other")
        self.assertEqual(self.state(), "pending")
        self.run_ok(i=2)
        self.assertEqual(self.state(), "success")
        self.verdict("bob", "request_changes")
        self.assertEqual(self.state(), "failure")
        self.comments.clear()
        self.run_ok("skipped", i=3)
        self.assertEqual(self.state(), "pending")
        self.run_ok(i=4)
        self.run_ok("cancelled", i=5)
        self.assertEqual(self.state(), "success")
        self.run_ok(None, i=6)
        self.assertEqual(self.state(), "pending")
        self.runs[:] = []
        self.run_ok("cancelled")
        self.assertEqual(self.state(), "pending")

    def asked(self, when, login="github-actions[bot]", fingerprint="ab1"):
        """The merge queue has found a change in another file."""
        self.comments.append({"user": {"login": login}, "created_at": when, "updated_at": when,
                              "html_url": "c", "body": f"x\n<!-- sc-needs-review:v1 {fingerprint} -->\n"})

    def test_preflight_marker(self):
        self.files = ["SectionConjecture/A.lean"]
        self.run_ok(when="0")
        marker = "preflight_" + self.HEAD
        with mock.patch.object(contributors, "maintainers", lambda: {"ann"}):
            self.asked("1", "eve", marker)
            self.asked("1", "ann", "deadbeef")  # only CI can vouch for untouched files
            self.assertEqual(gate.asked_for_review(1), ("", ""))
            self.asked("2", "ann", marker)
            self.assertEqual(gate.asked_for_review(1), ("2", marker))
            self.run_ok(i=2, when="3")
            self.assertEqual(self.state(), "pending")
            self.verdict("bob", "approve", "4")
            self.assertEqual(self.state(), "success")

    def test_the_queue_asks_for_a_review(self):
        self.files = ["SectionConjecture/A.lean"]
        self.run_ok(when="0")
        self.asked("1", login="eve")
        self.assertEqual(self.state(), "success")
        self.asked("1")
        self.assertEqual(gate.asked_for_review(1), ("1", "ab1"))
        self.assertEqual(self.state(), "pending")
        self.run_ok(i=2, when="2")  # a full build of a later version
        self.assertEqual(self.state(), "success")
        self.asked("3")  # which the merge queue doesn't confirm
        self.assertEqual(self.state(), "pending")
        self.verdict("bob", "approve", "4")
        self.assertEqual(self.state(), "success")

    def test_approvals_from_before_the_queue_asked(self):
        self.files = ["SectionConjecture/A.lean"]
        self.verdict("bob", "approve", "1")
        self.assertEqual(self.state(), "success")
        self.asked("2")
        self.assertEqual(self.state(), "pending")
        self.verdict("bob", "approve", "3")
        self.assertEqual(self.state(), "success")

    def test_proof_only_needs_trust_and_lean_files(self):
        self.run_ok()
        for f in ("README.md", ".github/workflows/ci.yml", "scripts/x.py", "SectionConjecture/x.py",
                  "blueprint/x.sh", "blueprint/../README.md"):
            self.files = ["SectionConjecture/A.lean", f]
            self.assertEqual(self.state(), "pending", f)
        self.files, self.author = ["SectionConjecture/A.lean"], "eve"
        self.assertEqual(self.state(), "pending")

    def test_code_owner(self):
        self.files = ["scripts/check.sh"]
        self.assertTrue(gate.gate(1)[2].startswith("awaiting a review"))  # review-queue.py offers it
        self.verdict("bob", "approve")
        self.assertTrue(gate.gate(1)[2].startswith("needs a code owner"))
        self.verdict("own", "approve")  # a comment is not a code owner's approval
        self.assertEqual(self.state(), "pending")
        self.reviews.append({"state": "APPROVED", "commit_id": self.HEAD, "user": {"login": "own"},
                             "submitted_at": "1", "html_url": "v"})
        self.assertEqual(self.state(), "success")
        self.roles["own"] = "trusted"  # without write access
        self.assertEqual(gate.gate(1)[1:3], ("pending", "needs a code owner's approval (scripts/check.sh)"))

    def test_upkeep(self):
        self.author, self.files = "own", ["scripts/check.sh", "README.md"]
        self.assertEqual(self.state(), "success")
        self.verdict("bob", "request_changes")
        self.assertEqual(self.state(), "failure")
        self.comments.clear()
        for author, file in (("own", "SectionConjecture/A.lean"), ("own", "lakefile.lean"), ("ann", "README.md")):
            self.author, self.files = author, ["PLAN.md", file]
            self.assertEqual(self.state(), "pending", (author, file))

    def test_selected(self):
        pulls = [{"number": 1, "head": {"sha": "a"}}, {"number": 2, "head": {"sha": "b"}}]
        with mock.patch.object(gate, "lines", lambda path: pulls):
            self.assertEqual(gate.selected([]), [1, 2])
            self.assertEqual(gate.selected(["--head", "b"]), [2])
            self.assertEqual(gate.selected(["--head", "c"]), [])
            self.assertEqual(gate.selected(["7", "9"]), [7, 9])

        def node(n, draft, status):
            return json.dumps({"number": n, "isDraft": draft,
                               "commits": {"nodes": [{"commit": {"status": status}}]}})
        out = "\n".join([node(1, False, None), node(2, True, None),
                         node(3, False, {"context": {"state": "SUCCESS"}}),
                         node(4, False, {"context": {"state": "FAILURE"}}),
                         node(5, False, {"context": None})])
        with mock.patch.object(gate, "gh", lambda *a: out):
            self.assertEqual(gate.selected(["--pending"]), [1, 4, 5])

    def test_changed(self):
        def node(n, draft=False, state=None, checks=(), reviews=(), dismissed=None):
            status = {"context": {"state": state, "createdAt": "2026-01-01T12:00:00Z"}} if state else None
            return json.dumps({"number": n, "isDraft": draft, "headRefOid": f"h{n}",
                "dismissals": {"nodes": [{"createdAt": dismissed}] if dismissed else []},
                "latestReviews": {"nodes": [{"state": s, "submittedAt": t, "commit": {"oid": h}}
                                            for s, t, h in reviews]},
                "commits": {"nodes": [{"commit": {"status": status, "statusCheckRollup": {"contexts": {
                    "nodes": [{}] + [{"name": c, "conclusion": r} for c, r in checks]}}}}]}})
        early, late = "2026-01-01T11:00:00Z", "2026-01-01T13:00:00Z"
        before = "2026-01-01T11:59:59Z"
        out = "\n".join([
            node(1), node(2, draft=True), node(3, state="PENDING"),
            node(4, state="PENDING", checks=[("proof-only", "SUCCESS")]),
            node(5, state="PENDING", checks=[("proof-only", "SKIPPED"), ("build", "SUCCESS")]),
            node(6, state="SUCCESS", checks=[("proof-only", "SUCCESS")]),
            node(7, state="SUCCESS"), node(8, state="PENDING"), node(9, state="PENDING"),
            node(10, state="PENDING", reviews=[("APPROVED", late, "h10")]),
            node(11, state="PENDING", reviews=[("APPROVED", early, "h11"), ("APPROVED", late, "old"),
                                               ("COMMENTED", late, "h11")]),
            # Verdicts from the second before the status, which a run posted that hadn't seen them.
            node(12, state="PENDING"), node(13, state="FAILURE"), node(14, state="SUCCESS"),
            node(15, state="SUCCESS"),
            node(16, state="PENDING", reviews=[("APPROVED", before, "h16")]),
            node(17, state="SUCCESS", reviews=[("DISMISSED", early, "h17")], dismissed=late),
            node(18, state="FAILURE", dismissed=late),
            node(19, state="SUCCESS", dismissed=early)])

        def comment(head, when, verdict="approve"):
            return {"updated_at": when,
                    "body": f'x <!-- sc-review:v1 {{"head":"{head}","verdict":"{verdict}"}} -->'}
        comments = [comment("h7", late), comment("h8", early), comment("old", late),
                    comment("h12", before), comment("h13", before, "request_changes"),
                    comment("h14", before), comment("h15", before, "request_changes"),
                    {"updated_at": late, "body": 'no verdict, "head":"h9"'}, {"updated_at": late, "body": None}]
        with mock.patch.object(gate, "gh", lambda *a: out), \
                mock.patch.object(gate, "lines", lambda path: comments), \
                mock.patch.object(gate.dt, "datetime", wraps=dt.datetime) as clock:
            clock.now.return_value = clock.fromisoformat("2026-01-01T13:01:00+00:00")
            self.assertEqual(gate.selected(["--changed"]), [1, 4, 7, 10, 12, 15, 16, 17, 18])


class MaintenanceEvents(unittest.TestCase):
    folder = pathlib.Path(HERE, "../.github/workflows")

    def test_signal(self):
        signal = (self.folder / "pull-request-events.yml").read_text()
        self.assertIn("name: Pull request events\n", signal)
        self.assertIn("  pull_request:\n    types: [opened, reopened, synchronize, ready_for_review]", signal)
        self.assertIn("  pull_request_review:\n    types: [submitted, dismissed]", signal)
        self.assertIn("\npermissions: {}\n", signal)
        self.assertEqual(signal.count("permissions:"), 1)
        for text in ("uses:", "secrets", "${{", "github.event", "pull_request_target"):
            self.assertNotIn(text, signal)
        self.assertEqual(signal.split("    steps:\n")[1].strip(), '- run: echo "Maintenance requested"')

    def test_wake_and_finish(self):
        maintenance = (self.folder / "maintenance.yml").read_text()
        self.assertIn("workflows: [CI, Review gate, Pull request events]", maintenance)
        self.assertIn("types: [requested, completed]", maintenance)
        self.assertIn("github.event.action == 'requested' && github.event.workflow_run.name == 'Pull request events'",
                      maintenance)
        self.assertIn("github.event.action == 'completed'", maintenance)
        self.assertIn("github.event.workflow_run.name != 'Pull request events'", maintenance)
        self.assertIn("ref: main", maintenance)
        self.assertIn("run: python3 scripts/maintainer-notes.py", maintenance)


class CancelStaleGroups(unittest.TestCase):
    cancel = load("cancel-stale-groups")

    def run_group(self, runs, refs, *, landed=(), dry=False):
        replies = [{"workflow_runs": runs}, {"workflow_runs": []}, refs, None]
        with mock.patch.object(self.cancel, "api", side_effect=replies) as api, \
                mock.patch.object(self.cancel, "mainline", return_value=landed) as history, \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(self.cancel.main(["--dry-run"] if dry else []), 0)
        return api, history

    def test_no_history_for_empty_or_live_queue(self):
        api, history = self.run_group([], [])
        self.assertEqual(api.call_count, 2)
        history.assert_not_called()
        branch = "gh-readonly-queue/main/pr-1"
        api, history = self.run_group([{"head_branch": branch}], [{"ref": "refs/heads/" + branch}])
        self.assertEqual(api.call_count, 3)
        history.assert_not_called()

    def test_keep_landed_and_cancel_only_missing(self):
        runs = [{"name": "CI", "id": n, "head_sha": str(n),
                 "head_branch": f"gh-readonly-queue/main/pr-{n}"} for n in (1, 2, 3)]
        refs = [{"ref": "refs/heads/" + runs[0]["head_branch"]}]
        api, history = self.run_group(runs, refs, landed=["2"])
        history.assert_called_once_with()
        self.assertEqual(api.call_count, 4)
        api.assert_called_with("actions/runs/3/cancel", "-X", "POST")
        api, _ = self.run_group(runs, refs, landed=["2"], dry=True)
        self.assertEqual(api.call_count, 3)


class Stale(unittest.TestCase):
    now = dt.datetime(2026, 1, 10, tzinfo=dt.timezone.utc)

    def pr(self, hours, body, draft=False, login="ann"):
        when = (self.now - dt.timedelta(hours=hours)).isoformat()
        return {"number": 1, "title": "t", "body": body, "isDraft": draft, "createdAt": when,
                "updatedAt": when, "author": {"login": login}, "headRepository": {"nameWithOwner": "ann/fork"},
                "headRefName": "task/a&b"}

    def lapsed(self, prs, claimed=1):
        return stale.stale(12, "ann", lambda: self.now - dt.timedelta(hours=claimed), prs, self.now)

    def test_stale(self):
        self.assertIsNone(self.lapsed([], claimed=23))
        self.assertTrue(self.lapsed([], claimed=25))
        self.assertTrue(self.lapsed([self.pr(1, "Closes #123, see a/b#12")], claimed=25))
        self.assertTrue(self.lapsed([self.pr(1, "Closes #12", login="bob")], claimed=25))
        self.assertIsNone(self.lapsed([self.pr(1, "Closes #12", draft=True)], claimed=99))
        self.assertTrue(self.lapsed([self.pr(49, "Closes #12", draft=True)], claimed=99))
        self.assertIsNone(self.lapsed([self.pr(49, "Closes #12")], claimed=99))

    def test_unclaimed(self):
        t = {1: {"holders": [], "labels": set()}, 2: {"holders": ["bob"], "labels": set()},
             3: {"holders": [], "labels": {"reserved"}}, 4: {"holders": [], "labels": set()}}
        prs = [self.pr(1, "Closes #1, closes #2, closes #3; about #4"), self.pr(1, "fixes #4", login="eve")]
        self.assertEqual(stale.unclaimed(prs, t, lambda l: l != "eve", self.now), [(1, "ann")])

    def test_grace_even_with_inactive_pr(self):
        for draft in (True, False):
            old = self.pr(200, "Closes #12", draft=draft)
            for hours in (1, 24):
                self.assertIsNone(self.lapsed([old], claimed=hours))
            self.assertTrue(self.lapsed([old], claimed=25))

    def test_ready_waiting_for_review(self):
        pr = self.pr(200, "Closes #12")
        pr["updatedAt"] = (self.now - dt.timedelta(days=7)).isoformat()
        with mock.patch.object(stale, "gh") as gh:
            self.assertIsNone(self.lapsed([pr], claimed=99))
            self.assertEqual(stale.unclaimed([pr], {12: {"holders": [], "labels": set()}}, bool, self.now),
                             [(12, "ann")])
            gh.assert_not_called()

    def old_draft(self):
        return dict(self.pr(72, "Closes #12", draft=True, login="AnN"), updatedAt=self.now.isoformat())

    def test_others_cannot_renew_or_reclaim(self):
        pr = self.old_draft()
        old, now = pr["createdAt"], pr["updatedAt"]
        pr.update(editor={"login": "bob"}, lastEditedAt=now)
        timeline = [{"event": "commented", "user": "ann", "created_at": old},
                    {"event": "commented", "user": "bob", "created_at": now},
                    {"event": "reopened", "actor": "bob", "created_at": now},
                    {"event": "convert_to_draft", "actor": "bob", "created_at": old},
                    {"event": "labeled", "actor": "ann", "created_at": now}]
        reviews = [dict(user="bob", state="COMMENTED", submitted_at=now),
                   dict(user="ann", state="COMMENTED", submitted_at=old)]
        push = dict(activity_type="push", ref="refs/heads/task/a&b", actor="ann", timestamp=now)
        pushes = [dict(push, actor="bob"), dict(push, ref="refs/heads/main"),
                  dict(push, timestamp=old), dict(push, activity_type="branch_deletion")]
        with mock.patch.object(stale, "events", side_effect=[timeline, reviews, pushes]) as events:
            self.assertTrue(self.lapsed([pr], claimed=99))
            self.assertEqual(stale.unclaimed([pr], {12: {"holders": [], "labels": set()}}, bool, self.now), [])
            self.assertEqual(events.call_count, 3)  # share the decision across both paths

    def test_maintainer_returns_to_draft(self):
        at = (self.now - dt.timedelta(hours=48)).isoformat()
        event = dict(event="convert_to_draft", actor="bob", created_at=at)
        with mock.patch.object(stale, "events", side_effect=[[event]]):
            self.assertIsNone(self.lapsed([self.old_draft()], claimed=99))

    def test_author_actions(self):
        at = (self.now - dt.timedelta(hours=48)).isoformat()
        for kind in ("commented", "reopened", "ready_for_review", "convert_to_draft", "head_ref_force_pushed"):
            row = dict(event=kind, actor="ANN", user="ann", created_at=at)
            with self.subTest(kind=kind), mock.patch.object(stale, "gh", return_value=json.dumps(row)) as gh:
                self.assertTrue(stale.active(self.old_draft(), self.now))
                gh.assert_called_once()
                self.assertIn("--paginate", gh.call_args.args)
        reply = dict(user="ANN", state="COMMENTED", submitted_at=at)
        with mock.patch.object(stale, "gh", side_effect=["", json.dumps(reply)]) as gh:
            self.assertTrue(stale.active(self.old_draft(), self.now))
            self.assertIn(f"repos/{stale.REPO}/pulls/1/reviews?per_page=100", gh.call_args.args)
        for kind in ("push", "force_push", "pr_merge", "merge_queue_merge"):
            row = dict(activity_type=kind, ref="refs/heads/task/a&b", actor="Ann", timestamp=at)
            with self.subTest(kind=kind), mock.patch.object(stale, "gh", side_effect=["", "", json.dumps(row)]) as gh:
                self.assertTrue(stale.active(self.old_draft(), self.now))
                self.assertIn("repos/ann/fork/activity?ref=refs%2Fheads%2Ftask%2Fa%26b&actor=ann&per_page=100",
                              gh.call_args.args)

    def test_description_edit(self):
        old = self.old_draft()
        recent = dict(old, editor={"login": "ann"}, lastEditedAt=old["updatedAt"])
        def page(pr):
            return {"data": {"repository": {"pullRequests": {"nodes": [pr]}}}}
        bot = dict(old, author={})  # the User fragment returns no fields for a Bot
        with mock.patch.object(stale, "gh", return_value=json.dumps([page(old), page(bot), page(recent)])) as gh:
            self.assertEqual(stale.open_prs(), [old, recent])
            self.assertIn("--paginate", gh.call_args.args)
            for field in ("lastEditedAt", "editor", "headRepository", "nameWithOwner", "author{... on User{login}}"):
                self.assertIn(field, stale.OPEN)
            self.assertTrue(stale.active(recent, self.now))
            gh.assert_called_once()
        with mock.patch.object(stale, "events", return_value=[]):
            self.assertFalse(stale.active(dict(old, editor={"login": "ann"}, lastEditedAt=old["createdAt"]), self.now))

    def test_deleted_fork(self):
        for who in ("ANN", "bob"):
            comment = dict(event="commented", user=who, created_at=self.now.isoformat())
            with mock.patch.object(stale, "events", side_effect=[[comment], []]) as events:
                pr = dict(self.old_draft(), headRepository=None)
                self.assertIs(stale.active(pr, self.now), who == "ANN")
                self.assertLessEqual(events.call_count, 2)

    def test_unknown_activity_neither_claims_nor_releases(self):
        tasks = {12: {"holders": [], "labels": set()}}
        for missing in (True, False):
            pr = self.old_draft()
            answers = ["", ""]
            if missing:
                del pr["headRepository"]
            else:
                answers.append(subprocess.CalledProcessError(1, "gh"))
            with mock.patch.object(stale, "gh", side_effect=answers) as gh:
                self.assertIsNone(self.lapsed([pr], claimed=99))
                self.assertEqual(stale.unclaimed([pr], tasks, bool, self.now), [])
                self.assertEqual(gh.call_count, len(answers))

    def test_no_reclaim_after_release(self):
        tasks = {12: {"holders": [], "labels": set()}}
        for draft, hours in ((True, 48), (False, 168)):
            with self.subTest(draft=draft):
                old = self.pr(hours + 1, "Closes #12", draft=draft)
                self.assertTrue(self.lapsed([old], claimed=99))
                self.assertEqual(stale.unclaimed([old], tasks, bool, self.now), [])
                fresh = dict(self.pr(hours, "Closes #12", draft=draft, login="bob"), number=2)
                self.assertIsNone(stale.stale(12, "bob", lambda: None, [fresh], self.now))
                self.assertEqual(stale.unclaimed([old, fresh], tasks, bool, self.now), [(12, "bob")])


class Sync(unittest.TestCase):
    def test_missing(self):
        closed = [("proved", "2026-01-02T00:00:00Z"), ("reopened", "2026-01-01T00:00:00Z")]
        self.assertEqual(sync.missing(dict.fromkeys(["new", "tracked", "proved", "reopened"]), {"tracked": 1},
                                      closed, "2026-01-01T12:00:00Z"), ["new", "reopened"])

    def test_labels(self):
        def labels(doc, kind="theorem", file="SectionConjecture/LogBound/A.lean"):
            return set(sync.labels({"doc": doc, "kind": kind, "file": file}))
        base = {"task", "area:logbound"}
        self.assertEqual(labels("Lemma 1."), base | {"available", "priority"})
        self.assertEqual(labels("x **Large, needs further\ndecomposition.**"),
                         base | {"available", "priority", "needs-decomposition"})
        self.assertEqual(labels("**Large, needs further decomposition.**", file="SectionConjecture/Phase2/B.lean"),
                         {"task", "area:phase-2", "available", "needs-decomposition"})
        self.assertEqual(labels("**Standard result.** Masser."), base | {"available", "priority", "standard-result"})
        self.assertEqual(labels("**Standard result.** Koenigsmann.", file="SectionConjecture/Phase2/B.lean"),
                         {"task", "area:phase-2", "available", "standard-result"})
        self.assertEqual(labels("", "definition"), base | {"reserved"})

    def test_phase2_outside_its_folder(self):
        s = "SectionConjecture."
        only = sync.phase2_only({
            s + "Statement": [s + "A", s + "Phase2.Done"], s + "A": [s + "B"], s + "B": ["Mathlib"],
            s + "Phase2.Done": [s + "B"], s + "Phase2.Open": [s + "A", s + "Standard.New"],
            s + "Standard.New": [s + "Standard.Deep"], s + "Standard.Deep": [], s + "Unused": []})
        self.assertEqual(only, {s + "Phase2.Open", s + "Standard.New", s + "Standard.Deep"})
        goal = {"doc": "Lemma.", "kind": "theorem", "file": "SectionConjecture/Standard/Deep.lean"}
        self.assertEqual(set(sync.labels(goal, only)), {"task", "area:phase-2", "available"})
        self.assertEqual(set(sync.labels(goal)), {"task", "area:foundations", "available", "priority"})

    def test_settled(self):
        a = "**Where:** [A.lean:3](https://github.com/o/r/blob/abc/A.lean#L3)\r\nx"
        b = "**Where:** [A.lean:9](https://github.com/o/r/blob/def/A.lean#L9)\nx"
        self.assertEqual(sync.settled(a), sync.settled(b))
        self.assertNotEqual(sync.settled(a), sync.settled(b + "y"))


class Enqueue(unittest.TestCase):
    def pr(self, build="2026-01-01T12:00:00Z", **kw):
        kw.setdefault("timelineItems", {"nodes": []}).setdefault("pageInfo", {"hasPreviousPage": False})
        kw.setdefault("headRefOid", f"{kw.get('number', 1):040x}")
        return {"number": 1, "isDraft": False, "mergeStateStatus": "CLEAN", "mergeQueueEntry": None,
                "author": {"login": "ann", "__typename": "User"},
                "commits": {"nodes": [{"commit": {"statusCheckRollup": {"contexts": {"nodes": [
                    {"context": "review", "state": "SUCCESS", "createdAt": build},
                    {"name": "build", "conclusion": "SUCCESS",
                         "completedAt": build}]}}}}]}, **kw}

    def test_skip(self):
        with mock.patch.object(contributors, "trusted", lambda l: l == "ann"):
            self.assertIsNone(enqueue.skip_reason(self.pr()))
            earlier = self.pr(timelineItems={"nodes": [{"createdAt": "2026-01-01T11:00:00Z"}]})
            self.assertIsNone(enqueue.skip_reason(earlier))
            removed = self.pr(timelineItems={"nodes": [{"createdAt": "2026-01-01T13:00:00Z"}]})
            self.assertTrue(enqueue.skip_reason(removed))
            self.assertIsNone(enqueue.skip_reason(removed, {1}))
            refused = {"createdAt": "2026-01-01T13:00:00Z", "reason": "invalid_merge_commit"}
            failed = {"createdAt": "2026-01-01T12:30:00Z", "reason": "failed_checks"}
            for events, skipped in (([refused], False), ([refused] * 3, False), ([failed, refused], True),
                                    ([refused, failed, refused], True), ([failed, refused, refused], True)):
                self.assertEqual(bool(enqueue.skip_reason(self.pr(timelineItems={"nodes": events}))), skipped)
            later = self.pr(build="2026-01-01T14:00:00Z", timelineItems={"nodes": [failed, refused]})
            self.assertFalse(enqueue.removals(later))
            for kw in ({"isDraft": True}, {"mergeStateStatus": "BLOCKED"},
                       {"mergeQueueEntry": {"position": 2}},
                       {"author": {"login": "eve", "__typename": "User"}}):
                self.assertTrue(enqueue.skip_reason(self.pr(**kw)), kw)

    def test_required_results(self):
        with mock.patch.object(contributors, "trusted", return_value=True):
            for state in ("UNSTABLE", "CLEAN"):
                pr = self.pr(mergeStateStatus=state)
                nodes = enqueue.checks(pr)
                nodes.append({"name": "optional", "conclusion": "FAILURE"})
                self.assertIsNone(enqueue.skip_reason(pr))
                nodes[0]["state"] = "PENDING"
                self.assertEqual(enqueue.skip_reason(pr), "waiting for review")
                nodes[0]["state"] = "SUCCESS"
                nodes[1]["conclusion"] = None
                self.assertEqual(enqueue.skip_reason(pr), "waiting for build")
                nodes[1]["conclusion"] = "FAILURE"
                self.assertEqual(enqueue.skip_reason(pr), "waiting for build")
                for others, reason in ((["CANCELLED"], None), (["CANCELLED", None], "waiting for build"),
                                       (["CANCELLED", "FAILURE"], "waiting for build")):
                    nodes[1]["conclusion"] = "SUCCESS"
                    nodes[2:] = [{"name": "build", "conclusion": c} for c in others]
                    self.assertEqual(enqueue.skip_reason(pr), reason)
                nodes[1]["conclusion"] = "CANCELLED"
                nodes[2:] = []
                self.assertEqual(enqueue.skip_reason(pr), "waiting for build")
                nodes[1]["conclusion"] = "SUCCESS"
                nodes.pop(0)
                self.assertEqual(enqueue.skip_reason(pr), "waiting for review")
                nodes.clear()
                self.assertEqual(enqueue.skip_reason(pr), "waiting for build")

    def test_unknown_arguments(self):
        for argv in (["--help"], ["12"], ["--dryrun"]):
            with mock.patch.object(enqueue, "pulls") as pulls, self.assertRaises(SystemExit):
                enqueue.main(argv)
            pulls.assert_not_called()

    def test_older_removals(self):
        def page(reason, before=None, at="12:30", count=1):
            return {"nodes": [{"createdAt": f"2026-01-01T{at}:00Z", "reason": reason}] * count,
                    "pageInfo": {"hasPreviousPage": bool(before), "startCursor": before}}

        def response(items, head="current"):
            return json.dumps({"data": {"node": {"headRefOid": head, "timelineItems": items}}})

        def pr():
            return self.pr(id="ID", headRefOid="current", timelineItems=page("invalid_merge_commit", "c", "13:00", 3))

        for reason in ("manual", "failed_checks", "invalid_merge_commit"):
            p = pr()
            with mock.patch.object(gate, "gh", return_value=response(page(reason))) as gh:
                enqueue.complete_history(p)
                self.assertEqual(enqueue.was_removed(p), reason != "invalid_merge_commit")
                self.assertEqual(gh.call_count, 1)
                self.assertIn("cursor=c", gh.call_args.args)
        for reason, at, blocked in (("failed_checks", "12:10", True), ("manual", "11:50", False)):
            p = pr()
            with mock.patch.object(gate, "gh", side_effect=[response(page("invalid_merge_commit", "b")),
                                                           response(page(reason, "a", at))]) as gh:
                enqueue.complete_history(p)
                self.assertEqual(enqueue.was_removed(p), blocked)
                self.assertEqual(gh.call_count, 2)  # stop at the blocker or the build cutoff
        for bad in (RuntimeError("offline"), json.dumps({"errors": [{}]}),
                    response(page("manual"), head="new"), response(page("invalid_merge_commit", "c"))):
            with (mock.patch.object(gate, "gh", side_effect=[bad]), mock.patch.object(enqueue, "pulls", return_value=[pr()]),
                  mock.patch.object(contributors, "trusted", return_value=True),
                  mock.patch.object(contributors, "role", return_value="trusted"),
                  mock.patch.object(enqueue, "Replay") as replay, self.assertRaises(RuntimeError)):
                enqueue.main([])
            replay.assert_not_called()

    def test_refusal_cooldown(self):
        events = [{"reason": "invalid_merge_commit", "createdAt": f"2026-01-01T12:{m:02}:00Z"} for m in range(1, 8)]
        last = dt.datetime(2026, 1, 1, 12, 7, tzinfo=dt.timezone.utc)
        for count in (2, 3, 7):
            p = self.pr(timelineItems={"nodes": events[-count:]})
            self.assertEqual(enqueue.cooldown(p, last + dt.timedelta(seconds=3599)), count >= 3)
            self.assertFalse(enqueue.cooldown(p, last + dt.timedelta(hours=1)))
        later = self.pr(build="2026-01-01T12:05:00Z", timelineItems={"nodes": events})
        self.assertFalse(enqueue.cooldown(later, last))

    def test_failed_admission_frees_the_slot_and_history(self):
        # 1 contains 2 and conflicts with 3. Without 1 there is room for both.
        prs = [self.pr(number=n, id=f"ID{n}", headRefOid=f"head{n}", title="", body="",
                       closingIssuesReferences={"nodes": []}) for n in (1, 2, 3)]
        trial = mock.Mock(main=())
        trial.landed.return_value = False
        trial.bases.return_value = 1
        trial.contains.side_effect = lambda outer, inner: (outer, inner) == (1, 2)

        def add(n):
            if n == 3 and 1 in trial.main:
                return False
            trial.main += (n,)
            return True

        trial.add.side_effect = add
        with (mock.patch.object(enqueue, "pulls", return_value=prs),
              mock.patch.object(enqueue, "QUEUE_LENGTH", 2),
              mock.patch.object(enqueue, "rank", side_effect=lambda pr, *_: pr["number"]),
              mock.patch.object(enqueue, "preflight", return_value=None),
              mock.patch.object(enqueue, "squashes", return_value=False),
              mock.patch.object(enqueue, "Replay", return_value=trial),
              mock.patch.object(contributors, "trusted", return_value=True),
              mock.patch.object(contributors, "role", return_value="trusted"),
              mock.patch.object(gate, "gh", side_effect=[RuntimeError("refused"), "", ""]) as gh,
              mock.patch("builtins.print")):
            self.assertEqual(enqueue.main([]), 1)
        self.assertEqual([c.args[-1] for c in gh.call_args_list], ["head=head1", "head=head2", "head=head3"])
        self.assertEqual(trial.main, (2, 3))


    def test_refused_stack_waits_then_retries(self):
        # 3 contains 2, which contains 1. Three refusals must not mark 2 as broken
        # and stop the whole stack after 1 lands.
        def run(numbers, reasons, cooling=False):
            prs = []
            for n in numbers:
                if n == 1:
                    prs.extend(self.queue("AWAITING_CHECKS"))
                    continue
                events = [{"createdAt": "2026-01-01T13:00:00Z", "reason": r} for r in reasons] if n == 2 else []
                prs.append(self.pr(number=n, id=f"ID{n}", headRefOid=f"head{n}", title="", body="",
                                   closingIssuesReferences={"nodes": []}, timelineItems={"nodes": events}))
            with (mock.patch.object(enqueue, "pulls", return_value=prs),
                  mock.patch.object(enqueue, "cooldown", side_effect=lambda p, now: cooling and p["number"] == 2),
                  mock.patch.object(contributors, "trusted", return_value=True),
                  mock.patch.object(contributors, "role", return_value="trusted"),
                  mock.patch.object(enqueue, "squashes", return_value=False),
                  mock.patch.object(enqueue, "Replay") as replay,
                  mock.patch.object(gate, "gh") as gh, mock.patch("builtins.print")):
                replay.return_value.head.side_effect = lambda n: f"head{n}"
                replay.return_value.git.return_value.stdout = ""
                replay.return_value.contains.side_effect = lambda outer, inner: outer > inner
                replay.return_value.landed.return_value = False
                replay.return_value.bases.return_value = 1
                replay.return_value.shares_unmerged.return_value = False
                self.assertEqual(enqueue.main([]), 0)
                return [call.args[-1] for call in gh.call_args_list]

        refused = ["invalid_merge_commit"] * 3
        self.assertEqual(run([1, 2], refused), [])
        self.assertEqual(run([2], refused), ["head=head2"])
        self.assertEqual(run([1, 2, 3], refused), [])
        self.assertEqual(run([2, 3], refused), ["head=head3"])
        self.assertEqual(run([2], refused, cooling=True), [])
        self.assertEqual(run([2, 3], refused, cooling=True), ["head=head3"])
        self.assertEqual(run([2, 3], ["failed_checks", *refused[:2]]), [])

    def test_change_request(self):
        def pr(state, at, queued=False, removed=()):
            nodes = [{"name": "build", "conclusion": "SUCCESS", "completedAt": "2026-01-01T12:00:00Z"},
                     {"context": "review", "state": state, "createdAt": at}]
            return self.pr(id="ID", mergeQueueEntry={"position": 1} if queued else None,
                           commits={"nodes": [{"commit": {"statusCheckRollup": {"contexts": {"nodes": nodes}}}}]},
                           timelineItems={"nodes": [{"createdAt": t, "reason": r} for t, r in removed]})
        out = ("2026-01-01T14:00:00Z", "manual")
        with mock.patch.object(contributors, "trusted", lambda l: True):
            self.assertIn("changes", enqueue.skip_reason(pr("FAILURE", "2026-01-01T13:00:00Z")))
            self.assertTrue(enqueue.skip_reason(pr("SUCCESS", "2026-01-01T13:00:00Z", removed=[out])))
            self.assertIsNone(enqueue.skip_reason(pr("SUCCESS", "2026-01-01T15:00:00Z", removed=[out])))
            failed = ("2026-01-01T14:00:00Z", "failed_checks")
            self.assertTrue(enqueue.skip_reason(pr("SUCCESS", "2026-01-01T15:00:00Z", removed=[failed])))
            for state, argv, calls in (("FAILURE", [], 1), ("FAILURE", ["--dry-run"], 0), ("SUCCESS", [], 0)):
                with mock.patch.object(enqueue, "pulls", lambda: [pr(state, "2026-01-01T13:00:00Z", True)]), \
                        mock.patch.object(gate, "gh") as gh, mock.patch("builtins.print"):
                    self.assertEqual(enqueue.main(argv), 0)
                    self.assertEqual(gh.call_count, calls, (state, argv))
                    self.assertTrue(all("dequeuePullRequest" in str(c) for c in gh.call_args_list))

    def queue(self, *states, base=None):
        """A queue of pull requests 1, 2, … with these states. `base`: {number: another base commit}."""
        prs = []
        for n, state in enumerate(states, 1):
            result = {"UNMERGEABLE": "FAILURE", "MERGEABLE": "SUCCESS"}.get(state, "PENDING")
            prs.append(self.pr(number=n, id=f"ID{n}", headRefOid=f"p{n}", mergeQueueEntry={
                "position": n, "state": state, "baseCommit": {"oid": (base or {}).get(n, f"c{n - 1}")},
                "headCommit": {"oid": f"c{n}", "statusCheckRollup": {"state": result}}}))
        return prs

    def test_culprit(self):
        def found(*states, **kw):
            prs = self.queue(*states, **kw)[::-1]
            with mock.patch.object(enqueue, "failed_file", return_value="Module.lean"), \
                    mock.patch.object(enqueue, "pulls", return_value=prs), mock.patch.object(subprocess, "run"), \
                    mock.patch.object(enqueue, "attributable", return_value=False):
                return (enqueue.culprit(prs) or {"number": None})["number"]
        ok, wait, bad = "MERGEABLE", "AWAITING_CHECKS", "UNMERGEABLE"
        self.assertEqual(found(wait, ok, bad, bad, wait), 3)
        self.assertIsNone(found(wait, ok, wait))
        self.assertIsNone(found(ok, wait, bad, bad))  # the one ahead may be to blame
        self.assertIsNone(found(bad, bad))  # GitHub takes out the first one itself
        self.assertIsNone(found(wait, bad, bad, base={2: "gone"}))  # tested behind one that has left
        self.assertIsNone(found(wait, wait, bad, base={2: "gone"}))
        conflict = self.queue(wait, bad)
        conflict[1]["mergeQueueEntry"]["headCommit"] = None
        self.assertIsNone(enqueue.culprit(conflict))
        self.assertIsNone(enqueue.culprit([self.pr()]))

    def test_queue_compiler_error(self):
        path = "SectionConjecture/Phase2/PAdicSection.lean"
        start = "##[group]Run scripts/queue-build.sh"
        error = f"error: {path}:471:30: failed to synthesize instance"
        def logged(*lines, code=1):
            lines += (f"##[error]Process completed with exit code {code}.",)
            return enqueue.compile_error("".join("2026-12-28T06:19:31Z " + s + "\n" for s in lines))
        self.assertIsNone(logged(start, error, ">> compilation failed", code=124))
        self.assertEqual(logged(start, error, ">> compilation failed"), path)
        self.assertEqual(logged(start, error, "error: build failed"), path)
        self.assertIsNone(logged(start, error, ">> not everything is built yet"))
        self.assertIsNone(logged(start, error, start, ">> compilation failed"))
        self.assertIsNone(logged(start, error.replace("failed to synthesize instance", "timeout"),
                                 ">> compilation failed"))
        self.assertIsNone(logged(start, "error: Lean exited with code 75", "error: build failed"))
        with mock.patch.object(gate, "gh", return_value=json.dumps({
                "workflow_runs": [{"head_sha": "c2", "conclusion": "cancelled"}]})):
            self.assertIsNone(enqueue.failed_file("c2"))

        run = json.dumps({"workflow_runs": [{"id": 1, "head_sha": "c2", "conclusion": "failure"}]})
        for name in ("Checks", "Build, one round"):
            job = json.dumps({"jobs": [{"id": 2, "head_sha": "c2", "name": "build", "conclusion": "failure",
                                        "steps": [{"name": name, "conclusion": "failure"}]}]})
            log = start + "\nZ " + error + "\nZ >> compilation failed\nZ ##[error]Process completed with exit code 1."
            with mock.patch.object(gate, "gh", side_effect=[run, job, log]):
                self.assertEqual(enqueue.failed_file("c2"), path if name == "Build, one round" else None)

    def test_queue_attribution(self):
        with tempfile.TemporaryDirectory() as folder:
            def git(*args):
                return subprocess.check_output(["git", "-C", folder, "-c", "user.name=test",
                    "-c", "user.email=test@example.org", *args], text=True).strip()
            def commit(path, body):
                pathlib.Path(folder, path).write_text(body)
                git("add", path)
                git("commit", "-qm", "step")
                return git("rev-parse", "HEAD")
            git("init", "-q")
            project = pathlib.Path(folder, "SectionConjecture")
            project.mkdir()
            (project / "A.lean").write_text("def a := 1\n")
            (project / "B.lean").write_text("import SectionConjecture.A\n")
            git("add", ".")
            file = "SectionConjecture/C.lean"
            start = commit(file, "import SectionConjecture.B\n")
            base = commit("SectionConjecture/D.lean", "def d := 2\n")
            git("checkout", "-q", "--detach", start)
            tip = commit("SectionConjecture/A.lean", "import Mathlib\n")
            git("checkout", "-q", "--detach", base)
            git("merge", "--no-ff", "-qm", "queue", tip)
            head = git("rev-parse", "HEAD")
            self.assertTrue(enqueue.attributable(folder, start, base, head, tip, file))
            self.assertFalse(enqueue.attributable(folder, start, base, head, tip, "SectionConjecture/D.lean"))
            self.assertFalse(enqueue.attributable(folder, start, base, head, start, file))
            # The opposite order inherits A's failure. A PR that touches another
            # import of C must not be blamed while A's build is still pending.
            git("checkout", "-q", "--detach", tip)
            other = commit("SectionConjecture/B.lean", "import SectionConjecture.A\n-- proof\n")
            git("checkout", "-q", "--detach", tip)
            git("merge", "--no-ff", "-qm", "queue", other)
            self.assertFalse(enqueue.attributable(folder, start, tip, git("rev-parse", "HEAD"), other, file))

            # The failed head can import a pending change through an edge
            # that did not exist in its base, even if the file itself is new.
            for path in ("SectionConjecture/New.lean", file):
                git("checkout", "-q", "--detach", start)
                added = commit(path, "import SectionConjecture.D\n")
                git("checkout", "-q", "--detach", base)
                git("merge", "--no-ff", "-qm", "queue", added)
                merged = git("rev-parse", "HEAD")
                self.assertFalse(enqueue.attributable(folder, start, base, merged, added, path))

    def test_attribution_recheck(self):
        prs = self.queue("AWAITING_CHECKS", "UNMERGEABLE", "UNMERGEABLE")
        with mock.patch.object(enqueue, "failed_file", return_value="SectionConjecture/C.lean"), \
                mock.patch.object(enqueue, "attributable", return_value=True), \
                mock.patch.object(subprocess, "run"), mock.patch.object(enqueue, "pulls", return_value=prs):
            self.assertEqual(enqueue.culprit(prs)["number"], 2)
            moved = self.queue("AWAITING_CHECKS", "UNMERGEABLE", "UNMERGEABLE")
            moved[1]["headRefOid"] = "updated"
            with mock.patch.object(enqueue, "pulls", return_value=moved):
                self.assertIsNone(enqueue.culprit(prs))
            with mock.patch.object(enqueue, "attributable", return_value=False):
                self.assertIsNone(enqueue.culprit(prs))

    @mock.patch.object(enqueue, "failed_file", lambda _: "Module.lean")
    def test_take_out_culprit(self):
        for argv, calls in (([], 3), (["--dry-run"], 0)):
            with mock.patch.object(enqueue, "pulls", lambda: self.queue("MERGEABLE", "UNMERGEABLE", "UNMERGEABLE")), \
                    mock.patch.object(gate, "gh", return_value="https://log\n") as gh, mock.patch("builtins.print"):
                self.assertEqual(enqueue.main(argv), 0)
            self.assertEqual(gh.call_count, calls)
            if calls:
                first, _, comment = (str(c) for c in gh.call_args_list)
                self.assertIn("dequeuePullRequest", first)
                self.assertIn("id=ID2", first)
                self.assertIn("issues/2/comments", comment)
                self.assertIn("([log](https://log))", comment)

    def test_rank(self):
        def pr(number, title, closes=(), build="2026-01-01T12:00:00Z"):
            return self.pr(number=number, title=title, body=None,
                           closingIssuesReferences={"nodes": [{"number": n} for n in closes]},
                           commits={"nodes": [{"commit": {"statusCheckRollup": {"contexts": {"nodes": [
                               {"name": "build", "conclusion": "SUCCESS", "completedAt": build},
                               {"context": "review", "state": "SUCCESS", "createdAt": "2026-01-01T09:00:00Z"},
                               {"context": "review", "state": "PENDING", "createdAt": "2026-01-01T19:00:00Z"}]}}}}]})
        labels = {5: {"priority"}, 6: {"area:phase-2"}}
        now = enqueue.datetime.datetime.fromisoformat("2026-01-01T17:00:00+00:00")
        prs = [pr(1, "Prove a (#6)"), pr(2, "Prove b (part of #5)", build="2026-01-01T13:00:00Z"),
               pr(3, "CI: less waiting"), pr(4, "Prove c (#5)", [6]), pr(7, "Prove d", [6], "2026-01-01T10:00:00Z")]
        order = sorted(prs, key=lambda p: enqueue.rank(p, labels, now))
        self.assertEqual([p["number"] for p in order], [7, 3, 2, 1, 4])  # 7 has waited for more than PATIENCE hours

    def test_logbound_priority(self):
        labels = {5: {"priority"}, 6: {"priority", "area:logbound"}, 7: {"area:phase-2"}}
        now = enqueue.datetime.datetime.fromisoformat("2026-01-01T17:00:00+00:00")

        def pr(number, title, build):
            return self.pr(number=number, title=title, body=None, closingIssuesReferences={"nodes": []},
                           build=f"2026-01-01T{build}Z")

        prs = [pr(1, "Phase 1 (#5)", "14:00:00"), pr(2, "Both #5 and #6", "16:00:00"),
               pr(3, "CI", "15:00:00"), pr(4, "Older (#5)", "13:59:59"),
               pr(5, "Phase 2 (#7)", "12:00:00"), pr(6, "Log bound (#6)", "16:00:00")]
        order = sorted(prs, key=lambda p: enqueue.rank(p, labels, now))
        self.assertEqual([p["number"] for p in order], [4, 3, 2, 6, 1, 5])

        # With one slot left, the top of the log bound stack goes before the older phase 1 change.
        replay = mock.Mock()
        replay.contains.side_effect = lambda outer, inner: (outer, inner) == (6, 2)
        replay.bases.return_value = 1
        ready = [p for p in order if p["number"] in (1, 2, 6)]
        self.assertEqual([p["number"] for p, why in enqueue.plan(ready, [], replay, 1) if not why], [6])

    def test_plan(self):
        def plan(ready, queued, room=9, inside=(), conflicts=(), several=(), broken=()):
            merged = []

            class Replay:
                contains = staticmethod(lambda outer, inner: (inner, outer) in inside)
                bases = staticmethod(lambda n: 1 + (n in several))
                add = staticmethod(lambda n: not any((m, n) in conflicts for m in merged) and not merged.append(n))
            waits = list(enqueue.plan([{"number": n} for n in ready], queued, Replay, room, broken))
            return [p["number"] for p, why in waits if not why], [p["number"] for p, why in waits if why]
        self.assertEqual(plan([3, 1, 2], [9]), ([3, 1, 2], []))
        self.assertEqual(plan([3, 1, 2], [9], room=2), ([3, 1], [2]))
        self.assertEqual(plan([3, 1, 2], [9], room=-4), ([], [3, 1, 2]))
        self.assertEqual(plan([1, 2, 3], [9], inside={(1, 3), (2, 9)}), ([3], [1, 2]))
        self.assertEqual(plan([1, 2, 3], [9], conflicts={(9, 1), (2, 3)}), ([2], [1, 3]))
        self.assertEqual(plan([1, 2], [9], several={1}), ([2], [1]))
        self.assertEqual(plan([1, 2], [9], inside={(9, 1)}), ([2], [1]))  # 1 contains 9, which is in the queue
        self.assertEqual(plan([1, 2], [9], inside={(8, 1)}, broken=[8]), ([2], [1]))  # 8 failed in the queue
        self.assertEqual(plan([8, 2], [9], broken=[8]), ([8, 2], []))
        self.assertEqual(plan([1, 2], [], inside={(1, 2), (8, 2)}, broken=[8]), ([1], [2]))

    def test_check_archive(self):
        pr = self.pr(headRefOid="head")
        enqueue.checks(pr).append({"name": "proof-only", "conclusion": "SUCCESS",
                                   "detailsUrl": f"https://github.com/{gate.REPO}/actions/runs/12/job/3"})
        raw = io.BytesIO()
        with zipfile.ZipFile(raw, "w") as z:
            z.writestr("decls.lock", "M\tdefinition\thash\td\t2:s\n")
        run = {"id": 12, "head_sha": "head"}
        item = {"id": 1, "name": "check", "expired": False, "size_in_bytes": 100, "workflow_run": run}
        with (mock.patch.object(gate, "gh", side_effect=lambda *_: json.dumps({"artifacts": [item]})),
              mock.patch.object(subprocess, "run", return_value=mock.Mock(stdout=raw.getvalue())) as download):
            self.assertEqual(enqueue.declarations(pr)["d"], ("M", "definition", "hash", "2:s"))
            run["head_sha"] = "older"
            self.assertRaises(ValueError, enqueue.declarations, pr)
            run.update(id=13, head_sha="head")
            self.assertRaises(ValueError, enqueue.declarations, pr)
            download.assert_called_once()

    def test_preflight(self):
        # CI saw a new file. It has since landed with a different definition.
        pr = self.pr(headRefOid="head")
        r = mock.Mock(main="after")
        r.head.return_value = "head"
        path = "SectionConjecture/M.lean"
        old = {"d": ("SectionConjecture.M", "definition", "hash", "2:one")}
        new = {"d": ("SectionConjecture.M", "definition", "hash", "2:two")}
        moved = {"before"}
        r.git.side_effect = lambda *args: mock.Mock(stdout=path if args[-4] in moved else "")
        with (mock.patch.object(enqueue, "published", return_value=("base", old)) as published,
              mock.patch.object(enqueue, "declarations", return_value=new) as decls,
              mock.patch.object(gate, "gate", return_value=({"head": {"sha": "head"}}, "success", "CI", "")) as live):
            with mock.patch.object(enqueue, "request_review") as request:
                self.assertIn("changes definition d", enqueue.preflight(pr, r, "before"))
                request.assert_not_called()
                self.assertIn("changes definition d", enqueue.preflight(pr, r, "before", publish=True))
                request.assert_called_once_with(pr, ["changes definition d"])
            live.return_value = ({"head": {"sha": "head"}}, "success", "approved by bob", "")
            self.assertIsNone(enqueue.preflight(pr, r, "before"))
            live.return_value = ({"head": {"sha": "other"}}, "success", "approved by bob", "")
            self.assertIsNotNone(enqueue.preflight(pr, r, "before"))
            decls.return_value = old
            self.assertIsNone(enqueue.preflight(pr, r, "before"))
            r.git.side_effect = lambda *args: mock.Mock(stdout="SectionConjecture/Other.lean" +
                                                        ("\n" + path if args[-4] == "before" else ""))
            decls.return_value = new
            live.return_value = ({"head": {"sha": "head"}}, "success", "CI", "")
            self.assertIn("changes definition d", enqueue.preflight(pr, r, "before"))
            r.git.side_effect = lambda *args: mock.Mock(stdout=path if args[-4] in moved else "")
            with mock.patch.object(enqueue, "request_review") as request:
                for version in ("head", "base"):
                    moved.add(version)
                    self.assertIsNone(enqueue.preflight(pr, r, "before", publish=True))
                    moved.remove(version)
                decls.return_value = {}  # incomplete module coverage is not evidence of a deletion
                self.assertIsNone(enqueue.preflight(pr, r, "before", publish=True))
                decls.side_effect = ValueError("no archive")
                self.assertIsNone(enqueue.preflight(pr, r, "before", publish=True))
                request.assert_not_called()
            published.reset_mock()
            self.assertIsNone(enqueue.preflight(pr, r, "new file only"))
            enqueue.checks(pr).append({"context": "review", "state": "SUCCESS", "description": "approved by bob"})
            self.assertIsNone(enqueue.preflight(pr, r, "before"))
            published.assert_not_called()

    def test_post_preflight_once_per_head(self):
        pr = self.pr(headRefOid="a" * 40)
        for login in ("ann", "github-actions[bot]"):
            comments = []

            def post(*args):
                comments.append({"user": {"login": login}, "created_at": "1", "body": args[-1][5:]})

            with (mock.patch.object(contributors, "maintainers", lambda: {"ann"}),
                  mock.patch.object(gate, "comments_of", return_value=comments),
                  mock.patch.object(gate, "gh", side_effect=post),
                  mock.patch.object(gate, "open_heads", return_value="heads"),
                  mock.patch.object(gate, "publish") as status):
                for letter in "aab":
                    pr["headRefOid"] = letter * 40
                    enqueue.request_review(pr, ["changes definition d"])
                    self.assertEqual(gate.asked_for_review(1)[1], "preflight_" + letter * 40)
                self.assertEqual(len(comments), 2)
                self.assertIn("changes definition d", comments[0]["body"])
                status.assert_called_with("b" * 40, "heads")

    def test_pulls(self):
        """The `review` status is asked for by its name, so the number of checks doesn't matter."""
        self.assertIn('status{context(name:"review")', enqueue.QUERY)
        builds, review = [{"name": "build", "conclusion": "SUCCESS"}] * 100, {"context": "review", "state": "SUCCESS"}
        page = [{"number": n, "commits": {"nodes": [{"commit": {"status": status, "statusCheckRollup": rollup}}]}} for n, status, rollup in (
            (1, {"context": review}, {"contexts": {"nodes": list(builds)}}), (2, {"context": None}, {"contexts": {"nodes": list(builds)}}),
            (3, None, None), (4, {"context": review}, None))]
        replies = [{"data": {"repository": {"pullRequests": {"nodes": nodes, "pageInfo": {"hasNextPage": more, "endCursor": "c"}}}}}
                   for nodes, more in ((page[:1], True), (page[1:], False))]
        with mock.patch.object(gate, "gh", side_effect=map(json.dumps, replies)) as gh:
            prs = list(enqueue.pulls())
        self.assertEqual([enqueue.checks(pr) for pr in prs], [[*builds, review], builds, [], [review]])
        self.assertIn("cursor=c", gh.call_args.args)

    def test_queue_credentials(self):
        pr = {"id": "id1", "headRefOid": "a" * 40}
        with mock.patch.dict(os.environ, {"GH_TOKEN": "job", "QUEUE_TOKEN": "app"}):
            def read_pulls():
                self.assertNotIn("QUEUE_TOKEN", os.environ)
                self.assertEqual(os.environ["GH_TOKEN"], "job")
                return []

            with mock.patch.object(enqueue, "pulls", side_effect=read_pulls), \
                    mock.patch.object(enqueue, "culprit", return_value=None):
                self.assertEqual(enqueue.main([]), 0)
            with mock.patch.object(gate, "gh") as call:
                enqueue.change_queue(pr, "app", add=True)
                self.assertEqual(call.call_args.kwargs["env"]["GH_TOKEN"], "app")
                self.assertIn("head=" + pr["headRefOid"], call.call_args.args)
                call.side_effect = RuntimeError()
                with self.assertRaises(RuntimeError):
                    enqueue.change_queue(pr, "app", add=False)
                self.assertIn("query=" + enqueue.DEQUEUE, call.call_args.args)
                self.assertEqual(os.environ["GH_TOKEN"], "job")
                self.assertNotIn("QUEUE_TOKEN", os.environ)

    def test_empty_queue_credential(self):
        with mock.patch.dict(os.environ, {"QUEUE_TOKEN": ""}), self.assertRaises(RuntimeError):
            enqueue.main([])

    def test_preflight_does_not_spend_a_slot(self):
        r = mock.Mock(main="main")
        r.contains.return_value = False
        r.bases.return_value = 1

        def add(number):
            r.main += f"+{number}"
            return True
        r.add.side_effect = add
        check = mock.Mock(side_effect=["needs review", None])
        first, second = self.pr(number=2), self.pr(number=3)
        self.assertEqual(list(enqueue.plan([first, second], [1], r, 1, screen=check)),
                         [(first, "waits: needs review"), (second, None)])
        self.assertEqual(r.main, "main+1+3")
        self.assertEqual([call.args[2] for call in check.call_args_list], ["main+1", "main+1"])

    def test_ask_for_merge(self):
        """Only one comment for each head commit."""
        comments = []

        def post(*args):
            comments.append({"body": args[-1].removeprefix("body=")})
        with mock.patch.object(gate, "lines", lambda path: comments), mock.patch.object(gate, "gh", post):
            for head in ("ab", "ab", "cd", "cd"):
                enqueue.ask_for_merge({"number": 1, "headRefOid": head})
        self.assertEqual([c["body"].splitlines()[-1] for c in comments],
                         ["<!-- sc-merge-main ab -->", "<!-- sc-merge-main cd -->"])

    def test_replay(self):
        def git(*args):
            return subprocess.run(["git", "-C", repo, "-c", "user.name=a", "-c", "user.email=a", *args], check=True,
                                  capture_output=True, text=True).stdout

        def commit(number, start, name, text):
            git("checkout", "-q", "--detach", start)
            with open(os.path.join(repo, name), "w") as f:
                f.write(text)
            git("add", name)
            git("commit", "-q", "-m", "x")
            git("update-ref", f"refs/pull/{number}/head", "HEAD")
        with tempfile.TemporaryDirectory() as folder:
            repo, scratch = os.path.join(folder, "repo"), os.path.join(folder, "scratch")
            os.mkdir(repo), os.mkdir(scratch)
            git("init", "-q", "-b", "main")
            git("commit", "-q", "--allow-empty", "-m", "start")
            commit(1, "main", "a", "one\n")
            commit(2, "refs/pull/1/head", "b", "two\n")
            commit(3, "main", "a", "three\n")
            commit(4, "refs/pull/1/head", "d", "four\n")
            real = subprocess.run

            def local(args, **kw):
                return real([repo if str(a).startswith("https://") else a for a in args], **kw)
            with mock.patch.object(enqueue.subprocess, "run", local):
                replay = enqueue.Replay(scratch, [1, 2, 3, 4])
                self.assertTrue(replay.contains(2, 1))
                self.assertFalse(replay.contains(1, 2))
                self.assertFalse(replay.contains(3, 1))
                # Like #2953 and #3032, 2 and 4 diverge after an unmerged commit.
                self.assertFalse(replay.contains(2, 4) or replay.contains(4, 2))
                self.assertTrue(replay.shares_unmerged(4, [3, 2]))
                self.assertFalse(replay.shares_unmerged(4, [3]))
                self.assertFalse(replay.shares_unmerged(4, []))
                ready = [{"number": 4}]
                start = replay.main
                why = list(enqueue.plan(ready, [2], replay, 1, refused={4}))[0][1]
                self.assertIn("shares unmerged commits", why)
                replay.main = start
                planned = list(enqueue.plan([{"number": 2}, *ready], [], replay, 2, refused={4}))
                self.assertIsNone(planned[0][1])
                self.assertIn("shares unmerged commits", planned[1][1])
                replay.main = start
                self.assertEqual([replay.add(n) for n in (1, 2, 3)], [True, True, False])
                self.assertFalse(replay.landed(1))
                replay.git("update-ref", "refs/heads/main", replay.main)  # 1 and 2 are merged
                self.assertEqual([replay.landed(n) for n in (1, 2, 3)], [True, True, False])
                self.assertFalse(replay.shares_unmerged(4, [2]))
                self.assertIsNone(list(enqueue.plan(ready, [], replay, 1, refused={4}))[0][1])

    def test_stack(self):
        """After #1, #2 changes the same line again. That conflicts only if #1 was squashed."""
        def git(*args):
            subprocess.run(["git", "-C", repo, "-c", "user.name=t", "-c", "user.email=t@t", *args], check=True)

        def commit(number, start, text):
            git("checkout", "-q", "--detach", start)
            with open(os.path.join(repo, "a"), "w") as f:
                f.write(text)
            git("add", "a")
            git("commit", "-q", "-m", "x")
            git("update-ref", f"refs/pull/{number}/head", "HEAD")
        with tempfile.TemporaryDirectory() as repo:
            git("init", "-q", "-b", "main")
            git("commit", "-q", "--allow-empty", "-m", "start")
            commit(1, "main", "one\n")
            commit(2, "refs/pull/1/head", "two\n")
            real = subprocess.run

            def local(args, **kw):
                return real([repo if str(a).startswith("https://") else a for a in args], **kw)
            for squash in (True, False):
                with tempfile.TemporaryDirectory() as scratch, mock.patch.object(enqueue.subprocess, "run", local):
                    replay = enqueue.Replay(scratch, [1, 2], squash)
                    self.assertEqual([replay.add(1), replay.add(2)], [True, not squash])

    def test_bases(self):
        """#2 contains #1 and merges a newer main. When #1 has landed, #2 has two merge bases."""
        def git(*args):
            subprocess.run(["git", "-C", repo, "-c", "user.name=t", "-c", "user.email=t@t", *args], check=True)

        def commit(name):
            with open(os.path.join(repo, name), "w") as f:
                f.write("x\n")
            git("add", name)
            git("commit", "-q", "-m", name)
        with tempfile.TemporaryDirectory() as repo:
            git("init", "-q", "-b", "main")
            commit("start")
            git("checkout", "-q", "-b", "one")
            commit("a")
            git("update-ref", "refs/pull/1/head", "HEAD")
            git("checkout", "-q", "main")
            commit("b")
            git("checkout", "-q", "-b", "two", "one")
            git("merge", "-q", "--no-edit", "main")
            git("update-ref", "refs/pull/2/head", "HEAD")
            real = subprocess.run

            def local(args, **kw):
                return real([repo if str(a).startswith("https://") else a for a in args], **kw)
            with tempfile.TemporaryDirectory() as scratch, mock.patch.object(enqueue.subprocess, "run", local):
                replay = enqueue.Replay(scratch, [1, 2])
                self.assertEqual([replay.bases(1), replay.bases(2)], [1, 1])
                self.assertTrue(replay.add(1))
                self.assertEqual([replay.bases(2), replay.bases(2, "refs/heads/main")], [2, 1])


class SharedCommit(unittest.TestCase):
    """Pull requests with the same head share the checks of that commit. The real scripts, with a small GitHub."""
    HEAD, OTHER = "a" * 40, "b" * 40
    APPROVALS = 1

    def setUp(self):
        self.pulls, self.statuses, self.queued, self.unreadable, self.runs = {}, {}, [], set(), []
        self.asked, self.writes, self.minute = [], [], 0
        test = self

        class Replay(enqueue.Replay):  # with its real `contains`
            def __init__(self, folder, numbers, squash=False):
                self.main = "main"

            def git(self, *args, ok=(0,)):
                return mock.Mock(returncode=1, stdout="")

            head = staticmethod(lambda n: test.pulls[n]["head"]["sha"])
            bases = staticmethod(lambda n, main=None: 1)
            landed = staticmethod(lambda n: False)
            add = staticmethod(lambda n: True)

        for p in (mock.patch.object(gate, "gh", self.gh), mock.patch.object(gate, "lines", self.lines),
                  mock.patch.object(gate, "open_pulls", self.open_pulls), mock.patch.object(gate, "APPROVALS", self.APPROVALS),
                  mock.patch.object(gate, "meta_code", lambda number, head: False),
                  mock.patch.object(enqueue, "pulls", self.queue_pulls), mock.patch.object(enqueue, "Replay", Replay),
                  mock.patch.object(enqueue, "squashes", lambda: False),
                  mock.patch.object(contributors, "role", lambda l, association=None: "other" if l == "eve" else "trusted"),
                  mock.patch.object(contributors, "code_owners", lambda: []),
                  mock.patch.object(gate, "diff_of", return_value=None),  # no two commits have the same change
                  mock.patch.dict(gate._change, clear=True), mock.patch("builtins.print"),
                  mock.patch.object(gate.dt, "datetime", wraps=dt.datetime)):
            p.start()
            self.addCleanup(p.stop)
        gate.dt.datetime.now.return_value = dt.datetime.fromisoformat("2026-01-01T13:00:00+00:00")

    def now(self):
        self.minute += 5  # more than the two minutes in `changed`
        return f"2026-01-01T{11 + self.minute // 60}:{self.minute % 60:02}:00Z"

    def add(self, *numbers, author="ann", base="main", head=None, draft=False):
        for n in numbers:
            self.pulls[n] = {"number": n, "state": "open", "user": {"login": author}, "base": {"ref": base}, "draft": draft,
                             "head": {"sha": head or self.HEAD}, "html_url": f"https://github.com/o/r/pull/{n}", "comments": [], "removals": []}

    def verdict(self, n, verdict="approve", by=None):
        for login in by or ["bob", "cat"][:self.APPROVALS]:
            body = json.dumps({"head": self.pulls[n]["head"]["sha"], "verdict": verdict, "rubrics": {k: "green" for k in gate.RUBRICS}})
            self.pulls[n]["comments"].append({
                "user": {"login": login}, "created_at": "", "updated_at": self.now(), "body": f"<!-- sc-review:v1 {body} -->",
                "html_url": f"https://github.com/o/r/pull/{n}#issuecomment-{self.minute}"})

    def gh(self, *a, check=True, env=None):
        fields = dict(x.split("=", 1) for x in a if "=" in x and not x.startswith("repos/"))
        if a[1] == "graphql":
            n = int(fields["id"])
            self.queued = [m for m in self.queued if m != n]
            if fields["query"] == enqueue.MUTATION:
                self.queued.append(n)
            else:
                self.pulls[n]["removals"].append({"createdAt": self.now(), "reason": "manual"})
            return ""
        path = (a[3] if a[1] == "-X" else a[1]).split("?")[0].split("/")[3:]
        if path[0] == "statuses":
            self.writes.append((path[1], fields["state"], gate.about(fields["target_url"])))
            self.statuses[path[1]] = {**fields, "createdAt": self.now()}
            return ""
        if path[0] == "pulls":
            self.asked.append(int(path[1]))
            if int(path[1]) in self.unreadable:
                raise RuntimeError("no answer")
            return json.dumps(self.pulls[int(path[1])])
        return json.dumps({"check_runs": self.runs} if path[-1] == "check-runs" else
                          {"statuses": [self.statuses[path[1]]] if path[1] in self.statuses else []})

    def lines(self, path):
        path, _, query = path.partition("?")
        path = path.split("/")[3:]
        if path == ["pulls"]:
            self.assertTrue({"state=open", "base=main"} <= set(query.split("&")))
            return self.main_pulls()
        if path == ["issues", "comments"]:
            return [c for pr in self.pulls.values() for c in pr["comments"]]
        return {"reviews": [], "files": [{"filename": "SectionConjecture/A.lean"}],
                "comments": self.pulls[int(path[1])]["comments"]}[path[2]]

    def main_pulls(self):
        return [p for n, p in sorted(self.pulls.items(), reverse=True) if p["state"] == "open" and p["base"]["ref"] == "main"]

    def open_pulls(self):
        for p in self.main_pulls():
            s = self.statuses.get(p["head"]["sha"])
            yield ({"number": p["number"], "isDraft": p["draft"], "headRefOid": p["head"]["sha"], "dismissals": {"nodes": []},
                    "latestReviews": {"nodes": []}}, {"statusCheckRollup": None},
                   s and {"state": s["state"].upper(), "createdAt": s["createdAt"], "targetUrl": s["target_url"]} or {})

    def queue_pulls(self):
        for p in self.main_pulls():
            n, s = p["number"], self.statuses.get(p["head"]["sha"])
            nodes = [{"name": "build", "conclusion": "SUCCESS", "completedAt": "2026-01-01T10:00:00Z"}] + ([
                {"context": "review", "state": s["state"].upper(), "createdAt": s["createdAt"], "description": s["description"],
                 "targetUrl": s["target_url"]}] if s else [])
            yield {"number": n, "id": str(n), "headRefOid": p["head"]["sha"], "title": "", "body": "", "isDraft": p["draft"],
                   "mergeStateStatus": "CLEAN", "author": {"login": p["user"]["login"], "__typename": "User"},
                   "mergeQueueEntry": {"position": self.queued.index(n) + 1, "state": "QUEUED"} if n in self.queued else None,
                   "closingIssuesReferences": {"nodes": []},
                   "timelineItems": {"nodes": list(p["removals"]), "pageInfo": {"hasPreviousPage": False}},
                   "commits": {"nodes": [{"commit": {"statusCheckRollup": {"contexts": {"nodes": nodes}}}}]}}

    def decide(self, *argv):
        """What a run of review-gate.py writes: (commit, state, the pull request that the link names)."""
        self.writes = []
        gate.main(list(argv))
        return self.writes

    def test_one_of_two_passes(self):
        for copy in (5, 30):
            for argv in ([], ["20", str(copy)], [str(copy), "20"], [str(copy)], ["--pending"], ["--changed"]):
                self.pulls, self.statuses = {}, {}
                self.add(20, copy)
                self.verdict(20)
                self.assertEqual(self.decide(*argv), [(self.HEAD, "success", 20)], (copy, argv))
                self.assertEqual(self.decide(*argv), [])

    def test_the_best_decision(self):
        self.add(20, 30)
        self.verdict(20, "request_changes")
        self.assertEqual(self.decide(), [(self.HEAD, "pending", 30)])
        self.verdict(30, "block")
        self.assertEqual(self.decide(), [(self.HEAD, "failure", 30)])  # of two equal ones, the one that is named
        self.statuses.clear()
        self.assertEqual(self.decide(), [(self.HEAD, "failure", 20)])  # and then the smallest number
        self.verdict(30)
        self.assertEqual(self.decide("20"), [(self.HEAD, "success", 30)])

    def test_the_passing_one_changes(self):
        def objection():
            self.verdict(20, "request_changes")
        for event in (objection, lambda: self.pulls[20].update(state="closed"),
                      lambda: self.pulls[20].update(head={"sha": self.OTHER}),
                      lambda: self.pulls[20].update(base={"ref": "dev"})):
            self.pulls, self.statuses = {}, {}
            self.add(20, 30)
            self.verdict(20)
            self.decide()
            self.assertEqual(self.decide("--changed"), [])
            event()
            self.assertIn((self.HEAD, "pending", 30), self.decide("--changed"))
            self.assertEqual(self.decide("--changed"), [])

    def test_the_status_keeps_its_age(self):
        """The queue goes by the age of a status. So it isn't written again only because of its link, as long
        as that one is open and has this head."""
        self.add(20, 30)
        self.add(8, head=self.OTHER)
        for n in (20, 30):
            self.verdict(n)
        self.decide()
        for link, writes in ((None, 0), ("", 0), ("https://github.com/o/r/actions/runs/1/job/2", 0),
                             ("https://github.com/o/r/pull/30", 0), ("https://github.com/o/r/pull/7", 1),
                             ("https://github.com/o/r/actions/runs/1/job/2?pr=8", 1)):
            for argv in ([], ["--changed"]):
                self.statuses[self.HEAD]["target_url"] = link
                self.assertEqual(self.decide(*argv), [(self.HEAD, "success", 20)] * writes, (link, argv))
                self.assertEqual(self.decide(*argv), [])

    def test_a_link_to_one_that_no_longer_passes(self):
        """The same text can now be about another pull request than the link names. The queue asks about both."""
        self.add(20, 30)
        self.verdict(30)
        self.decide()
        self.verdict(20)
        self.verdict(30, "request_changes")
        self.assertEqual(self.decide("--changed"), [])
        enqueue.main([])
        self.assertEqual(self.queued, [20])

    def test_other_branch_or_commit(self):
        self.add(20)
        self.add(7, base="dev")
        self.add(8, head=self.OTHER)
        self.verdict(7)
        self.verdict(8)
        self.assertEqual(self.decide("7"), [])
        self.assertEqual(self.decide("20"), [(self.HEAD, "pending", 20)])
        self.pulls[8]["state"] = "closed"
        self.assertEqual(self.decide("7", "8"), [])

    def test_moved_during_the_run(self):
        for news in ({"head": {"sha": self.OTHER}}, {"base": {"ref": "dev"}}, {"state": "closed"}):
            self.pulls, self.statuses, self.writes = {}, {}, []
            self.add(20, 30)
            heads = gate.open_heads()
            self.pulls[30].update(news)
            self.verdict(30)
            self.assertTrue(gate.publish(self.HEAD, heads))
            self.assertEqual(self.writes, [(self.HEAD, "pending", 20)])

    def test_moved_before_the_queue(self):
        self.add(20, draft=True)
        self.add(30)
        self.verdict(20)
        self.decide()
        seen = list(self.queue_pulls())
        self.pulls[30]["head"] = {"sha": self.OTHER}
        self.verdict(30)
        with mock.patch.object(enqueue, "pulls", lambda: seen):
            enqueue.main([])
        self.assertEqual(self.queued, [])

    def test_unreadable(self):
        """One that can't be read may be the one that passes. The status waits for the next run."""
        for copy in (5, 30):
            for link in (None, "https://github.com/o/r/actions/runs/1/job/2"):
                self.pulls, self.statuses, self.queued, self.unreadable = {}, {}, [], {copy}
                self.add(20, copy)
                self.verdict(20)
                self.assertEqual(gate.main([]), int(copy < 20))
                self.assertEqual(gate.about(self.statuses[self.HEAD]["target_url"]), 20)
                self.assertEqual(gate.main([]), 0)  # nobody asks about the other one
                enqueue.main([])
                self.statuses[self.HEAD]["target_url"] = link or self.statuses[self.HEAD]["target_url"]
                self.unreadable = {20}
                self.verdict(copy, "request_changes")
                self.assertEqual(self.decide("--changed"), [])
                self.assertEqual(gate.main([]), 1)
                enqueue.main([])
                self.assertEqual(self.queued, [20])
                self.unreadable = set()
                self.assertEqual(self.decide("--changed"), [])
        self.unreadable = {30}
        self.statuses[self.HEAD]["target_url"] = self.pulls[20]["html_url"]
        self.verdict(20, "request_changes")
        self.assertEqual(self.decide("--changed"), [(self.HEAD, "failure", 20)])
        self.assertEqual(gate.main([]), 1)
        self.unreadable = {20, 30}
        self.assertEqual(self.decide(), [])

    def test_unreadable_before_it_passes(self):
        for before in (False, True):
            self.pulls, self.statuses, self.unreadable = {}, {}, set()
            self.add(5, 20)
            if before:
                self.assertEqual(self.decide(), [(self.HEAD, "pending", 5)])
            self.verdict(20)
            self.verdict(5, "request_changes")
            self.unreadable = {20}
            self.assertEqual(self.decide("--changed"), [])
            self.unreadable = set()
            self.assertEqual(self.decide("--changed"), [(self.HEAD, "success", 20)])

    def test_unreadable_after_the_passing_one_has_gone(self):
        self.add(5, 20, 30)
        self.verdict(20)
        self.decide()
        self.pulls[20]["state"] = "closed"
        self.unreadable = {30}
        self.assertEqual(self.decide("--changed"), [(self.HEAD, "pending", 5)])

    def test_each_by_itself(self):
        self.add(20, 30)
        self.verdict(20)
        self.decide()
        self.assertEqual([gate.main(["--check", str(n)]) for n in (20, 30)], [0, 1])

    def test_queue(self):
        for copy in (5, 30):
            self.pulls, self.statuses, self.queued = {}, {}, []
            self.add(20, copy)
            self.verdict(20)
            self.decide()
            self.assertEqual(enqueue.main([]), 0)
            self.assertEqual(self.queued, [20])
            enqueue.main([])
            self.assertEqual(self.queued, [20])
        self.verdict(30)  # both pass, and the commit is already in the queue
        enqueue.main([])
        self.assertEqual(self.queued, [20])
        self.queued = []
        self.verdict(30)
        enqueue.main([])
        self.assertEqual(self.queued, [20])

    def test_none_ready_passes(self):
        self.add(20, draft=True)
        self.add(5, 30)
        self.verdict(20)
        self.assertEqual(self.decide(), [(self.HEAD, "success", 20)])
        enqueue.main([])
        self.assertEqual(self.queued, [])
        for n in (5, 30):
            self.pulls[n]["removals"] = [{"createdAt": "2026-01-01T12:59:00Z", "reason": "failed_checks"}]
        enqueue.main(["--retry", "5", "30"])
        self.assertEqual(self.queued, [])
        self.pulls[30]["removals"] = []
        # The status is still about a pull request that has another head now.
        self.pulls = {n: p for n, p in self.pulls.items() if n == 30}
        enqueue.main([])
        self.assertEqual(self.queued, [])
        self.unreadable = {30}
        self.assertEqual(enqueue.main([]), 0)
        self.assertEqual(self.queued, [])

    def test_objection_to_a_queued_one(self):
        self.add(5, 20)
        self.verdict(20)
        self.decide()
        enqueue.main([])
        self.verdict(20, "request_changes")
        self.assertEqual(self.decide("--changed"), [(self.HEAD, "pending", 5)])
        self.writes = []
        enqueue.main(["--dry-run"])
        self.assertEqual((self.queued, self.writes), ([20], []))
        enqueue.main([])
        self.assertEqual((self.queued, self.writes), ([], [(self.HEAD, "pending", 5)]))

    def test_objection_to_one_of_two_queued(self):
        self.add(20, 30)
        self.verdict(20)
        self.decide()
        self.verdict(30, "request_changes")
        self.queued = [20, 30]
        enqueue.main([])
        self.assertEqual(self.queued, [20])

    def test_objection_to_another(self):
        self.add(5, 20)
        self.verdict(20)
        self.decide()
        enqueue.main([])
        self.verdict(5, "request_changes")
        self.assertEqual(self.decide(), [])
        enqueue.main([])
        self.assertEqual(self.queued, [20])

    def test_settled_objection(self):
        """The queue script took it out. That counts only until the review succeeds again, whatever the status said."""
        for copy in ({"author": "eve"}, {}, {"draft": True}):
            for seen in (False, True):
                self.pulls, self.statuses, self.queued = {}, {}, []
                self.add(20)
                self.add(30, **copy)
                self.verdict(20)
                if copy != {"author": "eve"}:
                    self.verdict(30)
                self.decide()
                enqueue.main([])
                self.assertEqual(self.queued, [20])
                self.verdict(20, "request_changes")
                if seen:
                    self.decide("--changed")
                self.pulls[30]["draft"] = True
                enqueue.main([])
                self.assertEqual(self.queued, [])
                self.verdict(20)
                self.decide("--changed")
                enqueue.main([])
                self.assertEqual(self.queued, [20], (copy, seen))

    def test_many(self):
        """At most two decisions about each pull request in a round, and one status."""
        self.add(*range(1, 31))
        for passing in (None, 30):
            self.asked = []
            if passing:
                self.verdict(passing)
            self.assertEqual(len(self.decide()), 1)
            enqueue.main([])
            self.assertLessEqual(max(self.asked.count(n) for n in self.pulls), 2)
            self.assertEqual(self.queued, [passing] if passing else [])
        for queued in ([30], []):  # Once it passes, a run asks only about this one.
            self.asked, self.queued = [], queued
            self.assertEqual(self.decide(), [])
            enqueue.main([])
            self.assertEqual((self.asked, self.queued), ([30, 30], [30]))
        self.verdict(20)  # Another one passes too, but this one is in the queue already.
        for named in (20, 30):
            self.statuses[self.HEAD]["target_url"] = self.pulls[named]["html_url"]
            self.asked = []
            enqueue.main([])
            self.assertEqual((self.asked, self.queued), ([30], [30]))
        self.asked = []
        self.pulls[30]["draft"], self.queued = True, []
        enqueue.main([])
        self.assertEqual(self.asked, list(range(1, enqueue.SAME_COMMIT + 1)))
        self.assertEqual(self.queued, [])

    def test_trusted_authors_first(self):
        """Queued ones go first, then those by trusted authors, whichever one the status names."""
        self.add(*range(1, 16), author="eve")
        self.add(20, 30)
        self.verdict(30)
        self.decide()
        with mock.patch.object(contributors, "trusted", lambda login: True):  # everybody joins the queue
            for link, order in (("https://github.com/o/r/pull/5", [20, 30]), ("https://github.com/o/r/pull/30", [30]),
                                ("https://github.com/o/r/actions/runs/1", [20, 30])):
                for queued in ([], [7]):
                    self.statuses[self.HEAD]["target_url"] = link
                    self.asked, self.queued = [], queued
                    prs = list(self.queue_pulls())
                    enqueue.own_reviews(prs)
                    self.assertEqual(self.asked, queued + order, link)
                    self.assertEqual([pr["number"] for pr in prs if not enqueue.skip_reason(pr)], [30])
        # No request about the author of a queued one.
        with mock.patch.object(contributors, "role", side_effect=contributors.Unanswered):
            enqueue.own_reviews([pr for pr in self.queue_pulls() if pr["mergeQueueEntry"]])

    def test_no_request_for_other_commits(self):
        self.add(20)
        self.add(30, head=self.OTHER)
        self.add(5, 40, author="eve")  # don't join the queue by themselves
        for n in (20, 30):
            self.verdict(n)
        self.decide()
        self.assertEqual(sorted(self.asked), [5, 20, 30])  # 20 passes, so 40 doesn't matter
        self.asked = []
        enqueue.main([])
        self.assertEqual((self.asked, self.queued), ([20], [20, 30]))  # only 20 shares its head

    def test_link_of_proof_only(self):
        self.add(20, 30)
        self.pulls[20]["user"]["login"] = "eve"
        self.runs = [{"id": 1, "conclusion": "success", "app": {"slug": "github-actions"}, "started_at": "1",
                      "html_url": "https://github.com/o/r/actions/runs/1/job/2"}]
        self.assertEqual(self.decide(), [(self.HEAD, "success", 30)])
        self.assertEqual(self.statuses[self.HEAD]["target_url"], "https://github.com/o/r/actions/runs/1/job/2?pr=30")

    def test_own_reviews(self):
        """The queue script goes by the text of the status too, so the whole decision takes its place."""
        self.add(20, 30)
        self.verdict(20)
        self.decide()
        self.pulls[20]["draft"] = True
        self.runs = [{"id": 1, "conclusion": "success", "app": {"slug": "github-actions"}, "started_at": "1", "html_url": "job"}]
        reviews = []
        for own in (False, True):
            prs = list(self.queue_pulls())
            if own:
                enqueue.own_reviews(prs)
            reviews.append({pr["number"]: enqueue.checks(pr)[1] for pr in prs})
        before, after = reviews
        self.assertEqual(after[20], before[20])
        self.assertEqual(after[30], {**before[30], "targetUrl": "job?pr=30",
                                     "description": "no review needed: CI verified that it only adds proved results"})


class SharedCommitTwoApprovals(SharedCommit):
    APPROVALS = 2


class ExtraCache(unittest.TestCase):
    def test_imports(self):
        text = ("/- Copyright\nimport Not.This\n-/\nmodule\n\npublic import A.B -- why\n"
                "import all C\nimport «D-e».F\n\n/-! doc -/\nopen X\nimport Too.Late\n")
        self.assertEqual(extra.imports(text), ["A.B", "C", "D-e.F"])
        self.assertEqual(extra.imports("module\npublic import\n  StacksFrontier.A\nimport B\n"),
                         ["StacksFrontier.A", "B"])

    def test_stacks(self):
        # Two targets share one import. Fetch exactly the missing groups, and
        # leave the existing dependency cache and prefix groups alone.
        with tempfile.TemporaryDirectory() as tmp:
            packages = os.path.join(tmp, ".lake", "packages")
            package = os.path.join(packages, "Stacks")
            out = os.path.join(tmp, "out")
            os.makedirs(out)
            with open(os.path.join(tmp, "lake-manifest.json"), "w") as f:
                json.dump({"packages": [{"name": "Stacks"}]}, f)
            index = os.path.join(out, "extra-index.json")
            with open(index, "w") as f:
                json.dump({"groups": {"rest": ["extra-001-rest.tar.zst.part00"]},
                           "modules": {"rest": 1}}, f)
            open(os.path.join(out, "extra-001-rest.tar.zst.part00"), "w").close()
            a, b, c, unused = ("StacksFrontier." + m for m in "ABCD")
            for m in (a, b, c, unused):
                path = m.replace(".", "/")
                for prefix, ext in [("", ".lean"), (".lake/build/lib/lean", ".olean"),
                                    (".lake/build/lib/lean", ".trace"), (".lake/build/lib/lean", ".ilean"),
                                    (".lake/build/ir", ".c"), (".lake/build/ir", ".setup.json")]:
                    name = os.path.join(package, prefix, path + ext)
                    os.makedirs(os.path.dirname(name), exist_ok=True)
                    with open(name, "w") as f:
                        if not prefix and m in (a, b):
                            f.write(f"public import\n  {c}\n")
            with mock.patch.object(extra, "ROOT", tmp), mock.patch.object(extra, "PACKAGES", packages), \
                    mock.patch.object(extra, "project", lambda: {"S": [a]}):
                self.assertEqual(extra.files(include_stacks=False), [])
                self.assertEqual(len(extra.files()), 8)  # needed for CI
                extra.stacks(out, [a, b])
                with open(index) as f:
                    data = json.load(f)

                def fetch(*missing):
                    with mock.patch.object(extra, "missing", lambda: list(missing)):
                        return extra.assets(data)

                self.assertEqual(fetch("OAI.Unknown"), ["extra-001-rest.tar.zst.part00"])
                self.assertEqual(fetch(unused), [])
                self.assertEqual(len(fetch(a, b, c)), 3)
                self.assertEqual(len(fetch(a, c)), 2)
                self.assertEqual(set(fetch(a, c)) & set(fetch(b, c)), set(fetch(c)))
                contents = [f for asset in fetch(a, c) for f in extra.listing(os.path.join(out, asset))]
                self.assertEqual(sorted(map(extra.module_of, contents)), [a] * 4 + [c] * 4)
                # Publish {A, C} together, then add B, which needs only C.
                partial = os.path.join(tmp, "partial")
                os.makedirs(partial)
                with open(os.path.join(partial, "extra-index.json"), "w") as f:
                    json.dump({"groups": {}, "modules": {}}, f)
                extra.stacks(partial, [a])
                with open(os.path.join(partial, "extra-index.json")) as f:
                    old = json.load(f)
                # An already published module can be absent from the packer's checkout.
                a_olean = os.path.join(package, ".lake/build/lib/lean/StacksFrontier/A.olean")
                os.remove(a_olean)
                extra.stacks(partial, [a])
                with open(os.path.join(partial, "extra-index.json")) as f:
                    self.assertEqual(json.load(f), old)
                open(a_olean, "w").close()
                extra.stacks(partial, [a, b])
                with open(os.path.join(partial, "extra-index.json")) as f:
                    data = json.load(f)
                for key, entries in old.items():
                    for g, value in entries.items():
                        self.assertEqual(data[key][g], value)
                original = next(iter(old["groups"].values()))
                self.assertEqual(fetch(a, c), original)
                for wanted in [(b, c), (a,), (c,), (a, b, c)]:
                    files = [name for part in fetch(*wanted)
                             for name in extra.listing(os.path.join(partial, part))]
                    self.assertCountEqual(map(extra.module_of, files), list(wanted) * 4)
                # A missing part falls back to the intact group.
                part = next(p for parts in data["stacksParts"].values()
                            for p, ms in parts.items() if c in ms)
                with mock.patch.dict(data["groups"]):
                    del data["groups"][part]
                    self.assertEqual(fetch(c), original)
                # The old client ignores the partial groups.
                del data["stacksParts"]
                self.assertEqual(set(fetch(b, c)), set(fetch(a, b, c)))
                os.remove(os.path.join(package, ".lake/build/ir/StacksFrontier/D.c"))
                with self.assertRaisesRegex(SystemExit, "incomplete build outputs"):
                    extra.stacks(out, [unused])

    def test_module_of(self):
        base = ".lake/packages/OAI/lean/.lake/build/"
        for f in ("lib/lean/OAI/A/B.olean", "lib/lean/OAI/A/B.olean.hash", "ir/OAI/A/B.c"):
            self.assertEqual(extra.module_of(base + f), "OAI.A.B")
        self.assertEqual(extra.module_of(base + "bin/tool"), "")

    def test_no_setup_files(self):
        names = ["ir/OAI/A.c", "ir/OAI/A.setup.json", "lib/lean/OAI/A.olean"]
        with tempfile.TemporaryDirectory() as tmp:
            packages = os.path.join(tmp, ".lake", "packages")
            for n in names:
                path = os.path.join(packages, "OAI/lean/.lake/build", n)
                os.makedirs(os.path.dirname(path), exist_ok=True)
                open(path, "w").close()
            kept = [f".lake/packages/OAI/lean/.lake/build/{n}" for n in names if "setup" not in n]
            with mock.patch.object(extra, "ROOT", tmp), mock.patch.object(extra, "PACKAGES", packages), \
                    mock.patch.object(extra, "closure", lambda: {"OAI.A": True}):
                self.assertEqual(extra.files(), kept)
            archive = os.path.join(tmp, "a.tar.zst")
            subprocess.run(["tar", "--zstd", "-cf", archive, "-C", tmp, ".lake"], check=True)
            self.assertEqual(sorted(extra.listing(archive)), kept)

    def test_groups(self):
        mods = ([f"R.Big.X.M{i}" for i in range(250)] + [f"R.Big.Y.M{i}" for i in range(250)]
                + [f"R.Big.Z.M{i}" for i in range(5)] + ["R.Small.A", "S"])
        groups = extra.make_groups(mods)
        self.assertEqual(groups, {"rest", "R", "R.Big", "R.Big.X", "R.Big.Y"})
        named = groups - {"rest"}
        self.assertEqual([extra.group(m, named) for m in
                          ("R.Big.X.M1", "R.Big.Z.M1", "R.Small.A", "S", "R.BigX.M")],
                         ["R.Big.X", "R.Big", "R", "rest", "R"])

    def test_added_groups(self):
        old = ["R.A.X.One", "R.A.Y.One", "R.B"]
        new = [f"R.A.X.New{i}" for i in range(200)] + [f"R.C.Z.M{i}" for i in range(200)] + ["R.D"]
        groups = extra.added_groups(new, old, {"R", "R.A.Y"})
        # R.A.X would take R.A.X.One away from the group R that has it.
        self.assertEqual((groups["R.A.X.New1"], groups["R.C.Z.M1"], groups["R.D"]), ("R", "R.C", "R"))
        after = set(groups.values()) | {"R", "R.A.Y"}
        for m in old:
            self.assertEqual(extra.group(m, after), extra.group(m, {"R", "R.A.Y"}))


class CiDeps(unittest.TestCase):
    def test_current_patch_even_when_no_oleans_are_missing(self):
        with tempfile.TemporaryDirectory() as tmp:
            scripts = os.path.join(tmp, "scripts")
            packages = os.path.join(tmp, ".lake", "packages")
            package = os.path.join(packages, "TauCeti")
            left = os.path.join(packages, "left-out.txt")
            os.makedirs(scripts)
            shutil.copy(os.path.join(HERE, "patch-compat.sh"), scripts)
            subprocess.run(["git", "init", "-q", package], check=True)
            with open(os.path.join(scripts, "TauCeti-compat.patch"), "w") as patch:
                patch.write("--- a/A.lean\n+++ b/A.lean\n@@ -1 +1 @@\n-old\n+new\n")

            def restore(path, files):
                self.assertEqual((path, files), (package, ["A.lean"]))
                with open(os.path.join(package, "A.lean"), "w") as f:
                    f.write("old\n")

            with mock.patch.object(ci_deps, "HERE", scripts), \
                    mock.patch.object(ci_deps, "LEFT_OUT", left), \
                    mock.patch.object(ci_deps.extra, "PACKAGES", packages), \
                    mock.patch.object(ci_deps.extra, "source_dirs", return_value=[]), \
                    mock.patch.object(ci_deps.extra, "project", return_value={}), \
                    mock.patch.object(ci_deps, "restore", side_effect=restore) as fetch:
                restore(package, ["A.lean"])  # Ordinary packages cache.
                for packed in (False, True):
                    if packed:  # The packed cache left out a newly patched file.
                        os.remove(os.path.join(package, "A.lean"))
                        with open(left, "w") as f:
                            f.write("TauCeti\tA.lean\n")
                    for _ in range(2):
                        self.assertEqual(ci_deps.sources(), 0)
                        with open(os.path.join(package, "A.lean")) as f:
                            self.assertEqual(f.read(), "new\n")
                    self.assertEqual(fetch.call_count, int(packed))
                    # A conflicting cache hit only warns in patch-compat.sh. CI must fail.
                    with open(os.path.join(package, "A.lean"), "w") as f:
                        f.write("conflict\n")
                    run = ci_deps.run
                    with mock.patch.object(ci_deps, "run", lambda *args: run(*args, stderr=subprocess.PIPE)):
                        with self.assertRaises(subprocess.CalledProcessError) as error:
                            ci_deps.sources()
                        self.assertIn("--reverse", error.exception.cmd)

    def test_new_import_behind_two_cached_oleans(self):
        with tempfile.TemporaryDirectory() as tmp:
            scripts = os.path.join(tmp, "scripts")
            packages = os.path.join(tmp, ".lake", "packages")
            package = os.path.join(packages, "Stacks")
            src = os.path.join(package, "src")
            build = os.path.join(package, ".lake/build/lib/lean")
            left = os.path.join(packages, "left-out.txt")
            os.makedirs(scripts)
            shutil.copy(os.path.join(HERE, "patch-compat.sh"), scripts)
            subprocess.run(["git", "init", "-q", package], check=True)
            os.makedirs(src)
            os.makedirs(build)
            for file, text in (("Parent", "import A\n"), ("A", "import X\n")):
                with open(os.path.join(src, file + ".lean"), "w") as f:
                    f.write(text)
                open(os.path.join(build, file + ".olean"), "w").close()
            with open(os.path.join(scripts, "Stacks-compat.patch"), "w") as patch:
                patch.write("--- a/src/A.lean\n+++ b/src/A.lean\n@@ -1 +1,2 @@\n import X\n+import B\n")
            with open(left, "w") as f:
                f.write("Stacks\tsrc/B.lean\n")

            def restore(path, files):
                self.assertEqual((path, files), (package, ["src/B.lean"]))
                open(os.path.join(src, "B.lean"), "w").close()

            with (mock.patch.object(ci_deps, "HERE", scripts),
                  mock.patch.object(ci_deps, "LEFT_OUT", left),
                  mock.patch.object(ci_deps.extra, "PACKAGES", packages),
                  mock.patch.object(ci_deps.extra, "source_dirs", return_value=[(package, src)]),
                  mock.patch.object(ci_deps.extra, "project", return_value={"S": ["Parent"]}),
                  mock.patch.object(ci_deps, "restore", side_effect=restore)):
                self.assertEqual(ci_deps.sources(), 1)
                self.assertEqual(ci_deps.sources(), 0)

    def test_left_out_and_fetched_again(self):
        """The project imports P.A, which imports P.B. P.C and P.D are left out, until it imports P.C.
        P.E is left out until the project imports the patched file, which is there but not compiled."""
        def git(folder, *a):
            return subprocess.run(["git", "-C", folder, *a], check=True, capture_output=True, text=True).stdout
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()), \
                mock.patch.dict(os.environ, {"GIT_CONFIG_COUNT": "2", "GIT_CONFIG_KEY_0": "user.name",
                                             "GIT_CONFIG_VALUE_0": "t", "GIT_CONFIG_KEY_1": "user.email",
                                             "GIT_CONFIG_VALUE_1": "t"}):
            tmp = os.path.realpath(tmp)
            up, packages = os.path.join(tmp, "up"), os.path.join(tmp, "packages")
            files = {"src/P/A.lean": "import P.B\n", "src/P/B.lean": "", "src/P/C.lean": "import P.D\n",
                     "src/P/D.lean": "import P.A\n", "src/P/E.lean": "", "paper.pdf": "x", "lakefile.toml": 'srcDir = "src"\n',
                     "Patched.lean": "old\n"}
            for f, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(up, f)), exist_ok=True)
                with open(os.path.join(up, f), "w") as out:
                    out.write(text)
            git(tmp, "init", "-q", up)
            git(up, "config", "uploadpack.allowFilter", "true")
            git(up, "config", "uploadpack.allowAnySHA1InWant", "true")
            git(up, "add", "-A")
            git(up, "commit", "-qm", "1")
            package = os.path.join(packages, "p")
            git(tmp, "clone", "-q", f"file://{up}", package)
            with open(os.path.join(package, "Patched.lean"), "w") as out:
                out.write("import P.E\n")
            os.makedirs(os.path.join(package, ".lake/build/lib/lean/P"))
            outputs = [os.path.join(package, ".lake/build/lib/lean/P", f) for f in ("A.olean", "C.olean")]
            for f in outputs:
                open(f, "w").close()

            before = git(package, "status", "--porcelain", "-uno")
            needed = {os.path.join(package, "src/P", f) for f in ("A.lean", "B.lean")}
            gone = ci_deps.slim(package, needed, {outputs[0]})
            self.assertEqual(gone, ["src/P/C.lean", "src/P/D.lean", "src/P/E.lean"])
            self.assertEqual([os.path.exists(f) for f in outputs], [True, False])
            ci_deps.forget_contents(package)
            self.assertEqual(git(package, "status", "--porcelain", "-uno"), before)
            here = {f for f in files if os.path.exists(os.path.join(package, f))}
            self.assertEqual(here, {"src/P/A.lean", "src/P/B.lean", "lakefile.toml", "Patched.lean"})
            self.assertEqual(ci_deps.slim(package, needed, {outputs[0]}), gone)  # when main packs again
            left = os.path.join(packages, "left-out.txt")
            with open(left, "w") as out:
                out.writelines(f"p\t{f}\n" for f in gone)

            def sources(*imports):
                with mock.patch.object(ci_deps, "LEFT_OUT", left), \
                        mock.patch.object(ci_deps.extra, "PACKAGES", packages), \
                        mock.patch.object(ci_deps.extra, "source_dirs",
                                          lambda: [(package, package), (package, os.path.join(package, "src"))]), \
                        mock.patch.object(ci_deps.extra, "project", lambda: {"S": list(imports)}):
                    return ci_deps.sources()
            self.assertEqual(sources("P.A", "Mathlib.X"), 0)
            self.assertEqual(sources("P.A", "P.C"), 2)
            with open(os.path.join(package, "src/P/D.lean")) as f:
                self.assertEqual(f.read(), "import P.A\n")
            self.assertEqual(sources("P.C"), 0)
            self.assertEqual(sources("P.A", "Patched"), 1)
            self.assertTrue(os.path.exists(os.path.join(package, "src/P/E.lean")))
            self.assertEqual(sources("Patched"), 0)
            self.assertEqual(git(package, "status", "--porcelain", "-uno"), before)
            self.assertEqual(git(package, "ls-files", "-v", "paper.pdf"), "S paper.pdf\n")

    def test_shares(self):
        with tempfile.TemporaryDirectory() as tmp:
            for f in ("a/1", "a/2", "b/3", "c/d/4", "x/"):
                path = os.path.join(tmp, f)
                os.makedirs(os.path.dirname(path), exist_ok=True)
                if not f.endswith("/"):
                    with open(path, "w") as out:
                        out.write("x" * 9)
            os.symlink("a", os.path.join(tmp, "link"))
            lists = ci_deps.shares(tmp, 3)
            self.assertEqual(sorted(os.path.relpath(p, tmp) for l in lists for p in l),
                             ["a/1", "a/2", "b/3", "c/d/4", "link", "x"])
            self.assertEqual(len(lists), 3)
            self.assertTrue(any({os.path.join(tmp, "a/1"), os.path.join(tmp, "a/2")} <= set(l) for l in lists))

    def test_outdated(self):
        def asset(name, when):
            return {"name": name, "created_at": f"2026-12-{when}:00:00Z"}
        found = [asset("k.json", "24T10"), asset("k-2-00", "24T10"), asset("k-1-00", "24T09"),
                 asset("k-0-00", "23T10"), asset("old.json", "01T10"), asset("old-0-00", "01T10")]
        indexes = {"k.json": {"parts": [{"name": "k-2-00"}]}, "old.json": {"parts": [{"name": "old-0-00"}]}}

        def names(day):
            return [a["name"] for a in ci_deps.outdated(found, indexes, dt.datetime(2026, 12, day, 11, tzinfo=dt.timezone.utc))]
        self.assertEqual(names(24), ["k-0-00", "old.json", "old-0-00"])
        self.assertEqual(names(31), ["k-1-00", "k-0-00", "old.json", "old-0-00"])


class ProjectCache(unittest.TestCase):
    def test_prune_builds(self):
        old, new, legacy = (c * 40 + ".tar.zst" for c in "abc")
        names = [legacy, old + ".part00", old + ".part01", old + ".parts",
                 old + ".part001", new + ".part00", new + ".parts", "other.parts"]
        files = {n: {"id": i, "created_at": f"2026-12-01T00:00:0{i}Z"}
                 for i, n in reversed(list(enumerate(names)))}
        with mock.patch.object(project_cache, "release_assets", return_value=files), \
                mock.patch.object(subprocess, "run") as run:
            project_cache.prune(keep=1)
            self.assertEqual([c.args[0][-1].split("/")[-1] for c in run.call_args_list],
                             ["3", "2", "1"])
            run.reset_mock()
            run.side_effect = subprocess.CalledProcessError(1, "gh")
            with self.assertRaises(subprocess.CalledProcessError):
                project_cache.prune(keep=1)
            run.assert_called_once()
            self.assertTrue(run.call_args.args[0][-1].endswith("/3"))

    def test_prune_concurrent_delete(self):
        base = "a" * 40 + ".tar.zst"
        files = {base + ext: {"id": i, "created_at": "2026-12-01T00:00:00Z"}
                 for i, ext in enumerate([".parts", ".part00", ".part01"])}
        removed = subprocess.CalledProcessError(1, "gh", output="HTTP/2.0 404 Not Found\n")
        denied = subprocess.CalledProcessError(1, "gh", output="HTTP/1.1 403 Forbidden\n\n404")
        with mock.patch.object(project_cache, "release_assets", return_value=files), \
                mock.patch.object(subprocess, "run", side_effect=[removed, removed, None]) as run:
            project_cache.prune(keep=0)
            self.assertEqual([c.args[0][-1].split("/")[-1] for c in run.call_args_list],
                             ["0", "1", "2"])
            self.assertIn("--include", run.call_args.args[0])
            run.reset_mock()
            run.side_effect = denied
            with self.assertRaises(subprocess.CalledProcessError):
                project_cache.prune(keep=0)
            run.assert_called_once()

    def test_prune_retains_100_builds(self):
        start = dt.datetime(2026, 12, 1, tzinfo=dt.timezone.utc)
        files = {f"{i:040x}.tar.zst.parts": {
            "id": i, "created_at": (start + dt.timedelta(minutes=i)).isoformat()}
            for i in range(101)}
        with mock.patch.object(project_cache, "release_assets", return_value=files), \
                mock.patch.object(subprocess, "run") as run:
            project_cache.prune()
            run.assert_called_once()
            self.assertTrue(run.call_args.args[0][-1].endswith("/0"))

    def test_build_age(self):
        now = dt.datetime(2026, 12, 1, 12, tzinfo=dt.timezone.utc)
        stale = {"created_at": "2026-12-01T08:59:59Z"}
        fresh = {"created_at": "2026-12-01T09:00:00Z"}
        files = {"a" * 40 + ".tar.zst": stale, "b" * 40 + ".tar.zst.part00": fresh}
        with mock.patch.object(project_cache, "release_assets", return_value=files):
            with self.assertRaisesRegex(SystemExit, "three hours"):
                project_cache.check_age(now)
            files["b" * 40 + ".tar.zst.parts"] = fresh
            project_cache.check_age(now)
            files.clear()
            with self.assertRaisesRegex(SystemExit, "No published"):
                project_cache.check_age(now)

    @contextlib.contextmanager
    def stored_build(self, fail_part=None):
        release, uploads = {}, []
        run = subprocess.run

        def assets():
            return {name: {"size": len(data), "digest": "sha256:" + hashlib.sha256(data).hexdigest()}
                    for name, data in release.items()}

        def upload(args, **kw):
            if args[0] == "split":
                return run(args, **kw)
            self.assertEqual(args[:3], ["gh", "release", "upload"])
            paths = [pathlib.Path(arg) for arg in args[args.index("--clobber") + 1:]]
            uploads.append([p.name for p in paths])
            for p in paths:
                if p.name == fail_part:
                    result = subprocess.CompletedProcess(args, 1)
                    if kw.get("check"):
                        result.check_returncode()
                    return result
                release[p.name] = p.read_bytes()

        def fetch(name, path):
            pathlib.Path(path).write_bytes(release[name])

        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(project_cache, "fetch", fetch), \
                mock.patch.object(project_cache, "release_assets", assets), mock.patch.object(subprocess, "run", upload):
            archive = os.path.join(tmp, "project")
            pathlib.Path(archive).write_bytes(b"abcdefg")
            yield archive, release, uploads

    def test_failed_part_stops_publication(self):
        commit = "a" * 40
        base = commit + project_cache.SUFFIX
        with self.stored_build(fail_part=base + ".part01") as (archive, release, uploads):
            with self.assertRaises(subprocess.CalledProcessError):
                project_cache.publish(commit, archive, part_size="4")
            self.assertEqual(list(release), [base + ".part00"])
            self.assertEqual(len(uploads), 1)

    def test_manifest_format(self):
        sha = "a0" * 32
        row = [1, sha]
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp, "build.parts")
            for good in ([row], [row] * 100):
                path.write_text(json.dumps(good))
                self.assertEqual(project_cache.read_manifest(path), good)
            for bad in (None, {}, [], [row] * 101, [row, None], [[1]], [[1, sha, 1]],
                        [[True, sha]], [[1.5, sha]], [[0, sha]], [[-1, sha]],
                        [[1, None]], [[1, sha[:-1]]], [[1, sha + "0"]], [[1, "z" * 64]]):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    path.write_text(json.dumps(bad))
                    project_cache.read_manifest(path)

    def test_publish_again(self):
        commit = "a" * 40
        first, last, marker = [commit + ".tar.zst." + n for n in ("part00", "part01", "parts")]
        with self.stored_build() as (archive, release, uploads):
            def publish():
                uploads.clear()
                project_cache.publish(commit, archive, part_size="4")
                return uploads

            self.assertEqual(publish(), [[first, last], [marker]])
            with mock.patch.object(project_cache, "fetch", side_effect=subprocess.CalledProcessError(1, "curl")):
                with self.assertRaises(subprocess.CalledProcessError):
                    publish()
                self.assertFalse(uploads)
            del release[first]
            self.assertEqual(publish(), [[first]])
            del release[marker]
            self.assertEqual(publish(), [[marker]])
            release[last] = b"xyz"  # same length, different digest
            self.assertEqual(publish(), [[last]])
            pathlib.Path(archive).write_bytes(b"abcdefh")
            self.assertEqual(publish(), [])  # the old set is complete
            self.assertEqual(release[last], b"efg")
            release[marker] = b"[]"
            self.assertEqual(publish(), [[last], [marker]])
            self.assertEqual(publish(), [])

    def test_parts_round_trip(self):
        cache = project_cache
        commit = "a" * 40
        base = commit + cache.SUFFIX
        with self.stored_build() as (archive, release, uploads):
            cache.publish(commit, archive, part_size="4")
            self.assertEqual(list(release), [base + ".part00", base + ".part01", base + ".parts"])
            sizes = {name: len(data) for name, data in release.items()}
            cache.download(commit, sizes, archive)
            self.assertEqual(pathlib.Path(archive).read_bytes(), b"abcdefg")
            for bad in [b"", b"ef", b"ef!"]:
                release[base + ".part01"] = bad
                with self.assertRaises(ValueError):
                    cache.download(commit, sizes, archive)
            del sizes[base + ".part01"]
            with self.assertRaises(ValueError):
                cache.download(commit, sizes, archive)

    def test_parts_compatibility(self):
        cache = project_cache
        old, new, partial = ("a" * 40, "b" * 40, "c" * 40)
        sizes = {old + ".tar.zst": 3, new + ".tar.zst.parts": 42,
                 new + ".tar.zst.part00": 2, partial + ".tar.zst.part00": 3}
        history = [partial, new, "mine", old]
        self.assertEqual(list(cache.candidates(history, sizes)), [new, old])
        # The previous reader considered only names ending exactly in .tar.zst.
        legacy = {n.removesuffix(".tar.zst") for n in sizes if n.endswith(".tar.zst")}
        self.assertEqual([c for c in history if c in legacy], [old])
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(cache, "fetch") as fetch:
            cache.download(old, sizes, os.path.join(tmp, "archive"))
            self.assertEqual(fetch.call_args.args[0], old + ".tar.zst")

    def test_incomplete_build(self):
        cache = project_cache
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(cache, "assets", return_value={"new.tar.zst.parts": 7, "old.tar.zst": 7}), \
                mock.patch.object(cache, "git", return_value="new old") as git, \
                mock.patch.object(cache.extra, "project", return_value={}), \
                mock.patch.object(cache, "changed_modules", return_value=set()), \
                mock.patch.object(cache, "STAMP", os.path.join(tmp, "stamp")), \
                mock.patch.object(cache, "download", side_effect=[ValueError(), None]), \
                mock.patch.object(cache, "install", return_value=1) as install:
            cache.main()
            git.assert_called_with("rev-list", "--max-count=5000", "HEAD")
            install.assert_called_once()
            self.assertEqual(pathlib.Path(cache.STAMP).read_text(), "old\n")

    def test_asset_pages(self):
        cache = project_cache
        assets = [{"state": "uploaded", "name": f"a{i}", "size": i} for i in range(101)]
        assets.append({"state": "starter", "name": "partial", "size": 0})
        with mock.patch.object(cache, "api", side_effect=[{"id": 1}, assets[:100], assets[100:]]):
            self.assertEqual(cache.assets(), {f"a{i}": i for i in range(101)})

    def test_affected(self):
        imports = {"P.A": ["Mathlib"], "P.B": ["P.A"], "P.C": ["P.B"], "P.D": ["Mathlib"], "P": ["P.C", "P.D"]}
        self.assertEqual(project_cache.affected(imports, {"P.B"}), {"P.B", "P.C", "P"})
        self.assertEqual(project_cache.affected(imports, set()), set())

    def test_module_of(self):
        for f in ("./lib/lean/P/A.olean", "lib/lean/P/A.olean.hash", "ir/P/A.c"):
            self.assertEqual(project_cache.module_of(f), "P.A")
        self.assertEqual(project_cache.module_of("lib/lean/P.trace"), "P")

    def test_install(self):
        with tempfile.TemporaryDirectory() as tmp:
            def write(folder, text):
                for n in ("lib/lean/P/A.olean", "lib/lean/P/A.trace", "lib/lean/P/B.olean", "lib/lean/P/B.trace"):
                    path = os.path.join(tmp, folder, n)
                    os.makedirs(os.path.dirname(path), exist_ok=True)
                    with open(path, "w") as f:
                        f.write(text)
            write("theirs", "main")
            write(".lake/build", "mine")
            archive, build = os.path.join(tmp, "a.tar.zst"), os.path.join(tmp, ".lake", "build")
            subprocess.run(["tar", "--zstd", "-cf", archive, "-C", os.path.join(tmp, "theirs"), "."], check=True)
            with mock.patch.object(project_cache, "BUILD", build), \
                    mock.patch.object(project_cache, "STAMP", os.path.join(tmp, ".lake", "stamp")):
                self.assertEqual(project_cache.install(archive, {"P.B"}), 1)
                read = lambda n: open(os.path.join(build, "lib/lean/P", n)).read()
                self.assertEqual([read(n) for n in ("A.olean", "A.trace", "B.olean", "B.trace")],
                                 ["main", "main", "mine", "mine"])
                self.assertFalse(project_cache.present("c", {"P.B"}))
                with open(project_cache.STAMP, "w") as f:
                    f.write("c\nP.B\n")
                self.assertTrue(project_cache.present("c", {"P.B", "P.C"}))
                # Someone undid a change: main's build of that module is needed now.
                self.assertFalse(project_cache.present("c", set()))
                self.assertFalse(project_cache.present("d", {"P.B"}))
            self.assertEqual(sorted(os.listdir(os.path.join(tmp, ".lake"))), ["build", "stamp"])


class QueueCache(unittest.TestCase):
    IMPORTS = {"P.A": ["Mathlib"], "P.B": ["P.A"], "P.C": ["P.B"], "P.D": ["Mathlib"]}

    def test_order_output(self):
        # Every line becomes a build target, including an empty line.
        a, b = "SectionConjecture.A", "SectionConjecture.B"
        want = {a: "a", b: "b"}
        for have, expected in [(want, ""), ({a: "a"}, b + "\n")]:
            with mock.patch.object(queue_cache, "wanted", return_value=want), \
                    mock.patch.object(queue_cache, "load", return_value={"have": have}), \
                    mock.patch.object(queue_cache.project_cache.extra, "project", return_value={a: [], b: [a]}), \
                    contextlib.redirect_stdout(io.StringIO()) as out:
                queue_cache.order()
            self.assertEqual(out.getvalue(), expected)

    def test_hashes(self):
        old = queue_cache.hashes(self.IMPORTS, {"P.A": "a", "P.B": "b", "P.C": "c", "P.D": "d"}.get)
        new = queue_cache.hashes(self.IMPORTS, {"P.A": "a", "P.B": "x", "P.C": "c", "P.D": "d"}.get)
        self.assertEqual({m for m in old if old[m] != new[m]}, {"P.B", "P.C"})
        salted = queue_cache.hashes(self.IMPORTS, {"P.A": "a", "P.B": "b", "P.C": "c", "P.D": "d"}.get, "other pins")
        self.assertFalse(set(old.values()) & set(salted.values()))

    def test_candidates(self):
        def a(name, run, time, expired=False):
            return {"name": name, "workflow_run": {"id": run}, "created_at": time, "expired": expired}
        found = queue_cache.candidates(
            [a("queue-modules-1", 1, "10:00"), a("queue-modules-1b", 1, "10:05"), a("queue-modules-2", 2, "10:03"),
             a("queue-modules-3", 3, "10:09"), a("check", 2, "10:10"), a("queue-modules-4", 4, "10:11"),
             a("queue-modules-5", 5, "10:12", True), {**a("queue-modules-6", 6, "10:13"), "workflow_run": None}],
            {1, 2, 4, 5, 6}, "queue-modules-", 4)  # 3 isn't a run of the merge queue, and 4 is this run
        self.assertEqual([x["name"] for x in found], ["queue-modules-1b", "queue-modules-2"])

    def test_artifact_pages(self):
        def artifact(run, time):
            return {"name": f"queue-modules-{run}", "workflow_run": {"id": run},
                    "created_at": time, "expired": False}

        def find(pages):
            with mock.patch.object(queue_cache, "api", side_effect=[{"artifacts": p} for p in pages]) as api, \
                    mock.patch.object(queue_cache, "RUN", 1), mock.patch.object(queue_cache, "MOST", 2):
                found = queue_cache.recent_candidates({1, 2, 3, 4})
                self.assertEqual([c.args[0].split("&page=")[-1] for c in api.call_args_list],
                                 [str(i + 1) for i in range(len(pages))])
                return found

        a, b, c = artifact(2, "10:00"), artifact(3, "10:02"), artifact(4, "10:01")
        self.assertEqual(find([[a, b, c] + [a] * 97]), [b, c])
        self.assertEqual(find([[a]]), [a])
        # Duplicates, our own run, untrusted runs and expired entries do not fill the quota.
        page = [a] * 97 + [artifact(1, "10:09"), artifact(5, "10:08"), {**b, "expired": True}]
        newer = artifact(2, "10:03")
        self.assertEqual(find([page, [c, newer, b]]), [newer, b])

    def test_archive_names(self):
        import tarfile
        with tempfile.TemporaryDirectory() as tmp:
            build, output = pathlib.Path(tmp, "build"), pathlib.Path(tmp, "out")
            names = ["lib/lean/P/A.olean", "lib/lean/P/A.one two", "lib/lean/P/A.two\nlines"]
            for name in names:
                (build / name).parent.mkdir(parents=True, exist_ok=True)
                (build / name).write_text("fixture")
            with mock.patch.object(queue_cache, "BUILD", build), \
                    mock.patch.object(queue_cache, "wanted", return_value={}), \
                    mock.patch.object(queue_cache, "load", return_value={"new": {"P.A": "hash"}}), \
                    mock.patch.object(queue_cache, "save"):
                queue_cache.put(output)
            data = subprocess.check_output(["zstd", "-qdc", output / "modules.tar.zst"])
            with tarfile.open(fileobj=io.BytesIO(data)) as archive:
                self.assertEqual(sorted(archive.getnames()), sorted(names))

    def test_two_runs(self):
        """A run takes from another what it needs, and no more."""
        with tempfile.TemporaryDirectory() as tmp:
            def compiled(build, module, text, time):
                for n in ("lib/lean/%s.olean", "lib/lean/%s.trace", "lib/lean/%s.setup.json", "ir/%s.c"):
                    path = os.path.join(build, n % module.replace(".", "/"))
                    os.makedirs(os.path.dirname(path), exist_ok=True)
                    with open(path, "w") as f:
                        f.write(text)
                    os.utime(path, (time, time))

            def run(number, build, want):
                return (mock.patch.object(queue_cache, "RUN", number), mock.patch.object(queue_cache, "BUILD", build),
                        mock.patch.object(queue_cache.project_cache, "BUILD", build),
                        mock.patch.object(queue_cache, "wanted", lambda: want))
            main = {"P.A": "a", "P.B": "b", "P.C": "c", "P.D": "d"}
            first, second = os.path.join(tmp, "1", "build"), os.path.join(tmp, "2", "build")
            for build in (first, second):
                for m in main:
                    compiled(build, m, "main", 1)
                with open(os.path.join(build, "modules.json"), "w") as f:
                    json.dump({"run": 0, "have": main, "new": {}, "traces": {}}, f)
            # The first run changes B and C, and has compiled only B so far.
            want = {**main, "P.B": "b2", "P.C": "c2"}
            for p in run(1, first, want):
                p.start()
            queue_cache.save(queue_cache.load(want))
            compiled(first, "P.B", "first", 2)
            queue_cache.put(os.path.join(tmp, "out"))
            mock.patch.stopall()
            with open(os.path.join(tmp, "out", "modules.json")) as f:
                self.assertEqual(json.load(f), {"P.B": "b2"})
            shutil.make_archive(os.path.join(tmp, "a"), "zip", os.path.join(tmp, "out"))
            # The second run contains the first one and changes D.
            want = {**want, "P.D": "d2"}
            for p in run(2, second, want):
                p.start()
            state = queue_cache.load(want)
            with open(os.path.join(tmp, "a.zip"), "rb") as f:
                zipped = f.read()
            real = subprocess.run
            with mock.patch.object(queue_cache.subprocess, "run", side_effect=lambda c, **k: (
                    k["stdout"].write(zipped) if c[0] == "gh" else real(c, **k))):
                self.assertEqual(queue_cache.take({"id": 7}, want, state), {"P.B"})
            mock.patch.stopall()
            self.assertEqual(state["have"], {**main, "P.B": "b2"})
            self.assertEqual(state["new"], {"P.B": "b2"})

            def read(m, n="lib/lean/%s.olean"):
                with open(os.path.join(second, n % m.replace(".", "/"))) as f:
                    return f.read()
            self.assertEqual([read(m) for m in main], ["main", "first", "main", "main"])
            self.assertEqual(read("P.B", "ir/%s.c"), "first")
            self.assertEqual(read("P.B", "lib/lean/%s.setup.json"), "main")  # not shared


class ContributorLoop(unittest.TestCase):
    project = "https://github.com/AnabLab/section-conjecture.git"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", GIT_CONFIG_NOSYSTEM="1",
                        GIT_CONFIG_GLOBAL=os.devnull, AGENT_FLAGS="")
        self.checkout = self.root / "checkout"
        self.checkout.mkdir()
        (self.checkout / "scripts").mkdir()
        shutil.copy(pathlib.Path(HERE, "contributor-loop.sh"), self.checkout / "scripts")
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "author@example.org")
        self.git("config", "user.name", "Test")
        self.git("add", "scripts")
        self.git("commit", "-qm", "original")
        self.git("remote", "add", "origin", "https://github.com/contributor/section-conjecture")
        self.git("clone", "-q", ".", self.root / "project")
        self.git("config", f"url.{self.root / 'project'}.insteadOf", self.project)
        (self.root / "project/new").write_text("published")
        self.git("-C", "../project", "add", "new")
        self.git("-C", "../project", "-c", "user.email=test@example.org", "-c", "user.name=Test",
                 "commit", "-qm", "next")
        self.target = self.git("-C", "../project", "rev-parse", "HEAD")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.checkout, env=self.env, text=True).strip()

    def loop(self, active=True, reload_test=False):
        # Run main with a stub session, clock, work list and final re-exec.
        stub = """
source scripts/contributor-loop.sh
codex() {
    echo "agent $1 ${2%%Read AGENTS*}"
    if [[ -e .git/started ]]; then exit 0; fi
    touch .git/started
    if [[ $RELOAD_TEST == True ]]; then git commit -qm local --allow-empty; fi
}
idle() { [[ $ACTIVE == False ]]; }
sleep() { echo "wait $1"; if [[ ! -e .git/started ]]; then exit 0; fi; }
exec() {
    echo "reload $2"
    if [[ $RELOAD_TEST == True ]]; then main "$2"; fi
    exit 0
}
main codex
"""
        proc = subprocess.run(["bash", "-c", stub], cwd=self.checkout, text=True, timeout=10,
                              capture_output=True, env=dict(self.env, ACTIVE=str(active),
                                                            RELOAD_TEST=str(reload_test)))
        self.assertEqual(proc.returncode, 0, proc.stderr)
        (self.checkout / ".git/started").unlink(missing_ok=True)
        return proc.stdout

    def test_fork_and_fetch(self):
        start = self.git("rev-parse", "HEAD")
        self.git("update-ref", "refs/remotes/origin/main", start)
        self.git("remote", "add", "upstream", "git@github-work:AnabLab/section-conjecture.git/")
        self.git("config", "--unset", f"url.{self.root / 'project'}.insteadOf")
        self.assertEqual(self.loop().strip(), "wait 300")
        self.assertEqual(self.git("rev-parse", "HEAD"), start)
        self.git("config", f"url.{self.root / 'project'}.insteadOf", self.project)
        output = self.loop()
        self.assertIn("agent exec The loop already synced", output)
        self.assertIn("wait 60\nreload codex", output)
        self.assertEqual(self.git("rev-parse", "HEAD"), self.target)
        self.assertEqual(self.git("rev-parse", "origin/main"), start)
        self.assertEqual(self.git("rev-parse", "upstream/main"), self.target)

    def test_locked_fetch_starts_session(self):
        ref = self.checkout / ".git/refs/contributor-loop/main.lock"
        ref.parent.mkdir()
        ref.touch()
        self.assertIn("agent exec Could not switch", self.loop())

    def test_backup_survives_reload(self):
        output = self.loop(reload_test=True)
        branch = self.git("branch", "--list", "main-backup-*", "--format=%(refname:short)")
        self.assertEqual(len(branch.splitlines()), 1)
        self.assertIn(branch, output.split("reload codex")[1])
        self.git("switch", "-qC", "main", branch)
        self.assertIn(branch, self.loop())
        self.assertEqual(self.git("branch", "--list", "main-backup-*", "--format=%(refname:short)"), branch)

    def test_keep_local_history(self):
        self.git("branch", "backup")
        self.git("commit", "-qm", "local", "--allow-empty")
        main = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "--detach")
        self.git("commit", "-qm", "detached", "--allow-empty")
        detached = self.git("rev-parse", "HEAD")
        output = self.loop()
        for kind, sha in [("main", main), ("detached", detached)]:
            branch = self.git("branch", "--list", kind + "-backup-*", "--format=%(refname:short)")
            self.assertEqual(self.git("rev-parse", branch), sha)
            self.assertIn(branch, output)
        self.assertEqual(self.git("rev-parse", "main"), self.target)

    def test_obstruction_starts_repair_session(self):
        self.git("commit", "-qm", "local", "--allow-empty")
        obstruction = self.checkout / "new"
        obstruction.write_text("mine")
        output = self.loop()
        self.assertIn("agent exec Could not switch", output)
        self.assertNotIn("reload", output)
        self.assertEqual(obstruction.read_text(), "mine")
        self.assertEqual(len(self.git("branch", "--list", "main-backup-*").splitlines()), 1)
        obstruction.unlink()
        (self.checkout / ".git/index.lock").touch()
        self.assertIn("agent exec Could not switch", self.loop())

    def test_resume_and_pause(self):
        self.git("switch", "-qc", "task")
        with (self.checkout / "scripts/contributor-loop.sh").open("a") as f:
            f.write("# unfinished\n")
        output = self.loop(active=False)
        self.assertEqual(output.count("agent exec There are unfinished edits"), 2)
        self.assertEqual(output.count("wait 300"), 6)
        self.assertNotIn("reload", output)
        self.assertEqual(self.git("branch", "--show-current"), "task")
        self.assertIn("contributor-loop.sh", self.git("status", "--porcelain"))


class Contributors(unittest.TestCase):
    TEXT = "# About\n# this list\n# ID of Eve: 5\nbob\nEve\n"

    def setUp(self):
        self.ids, self.access, self.calls = {"eve": 5}, {}, []
        for p in (mock.patch.object(contributors, "_cache", []), mock.patch.object(contributors, "_github", {}),
                  mock.patch.object(contributors, "_failed", set()),
                  mock.patch.object(contributors, "gh", self.gh), mock.patch.object(contributors.time, "sleep"),
                  mock.patch.object(contributors, "maintainers", lambda: {"own"})):
            p.start()
            self.addCleanup(p.stop)

    def gh(self, *args, stdin=None):
        self.calls.append(args)
        path = args[1].split("/")
        if "contents" in path:
            return self.TEXT
        answer = self.ids.get(path[1]) if path[0] == "users" else self.access.get(path[-2], "read")
        if answer is None:
            raise RuntimeError("gh api: gh: Not Found (HTTP 404)")
        if isinstance(answer, Exception):
            raise answer
        return f"{answer}\n"

    def test_roles(self):
        self.access = {"own": "write", "writer": "write", "app[bot]": "write", "new": RuntimeError("Must have push access (HTTP 403)")}
        for login, role in (("Own", "maintainer"), ("BOB", "trusted"), ("eve", "trusted"), ("Writer", "trusted"),
                            ("mallory", "other"), ("app[bot]", "other"), ("new", "other")):
            self.assertEqual(contributors.role(login), role, login)
            self.assertEqual(contributors.trusted(login), role != "other")
        # With what GitHub says on a comment, nobody asks for the permission.
        self.calls.clear()
        for login, association, role in (("own", "NONE", "maintainer"), ("ann", "MEMBER", "trusted"),
                                         ("bob", "NONE", "trusted"), ("bob", "", "trusted"), ("writer", "", "other"),
                                         ("mallory", "CONTRIBUTOR", "other")):
            self.assertEqual(contributors.role(login, association), role, login)
        self.assertEqual(self.calls, [])
        # A code owner whose write access is gone.
        self.access["own"] = "read"
        contributors._github.clear()
        self.assertEqual([contributors.role("own"), contributors.role("own", "NONE")], ["other", "maintainer"])

    def test_unanswered_access(self):
        """Only GitHub's answer that somebody has no access counts, and it comes at once."""
        self.access = {"new": RuntimeError("gh: Must have push access to view collaborator permission. (HTTP 403)"),
                       "gone": None}
        self.assertEqual([contributors.can_write(l) for l in ("new", "gone")], [False, False])
        self.assertEqual(len(self.calls), 2)
        self.access["late"] = RuntimeError("gh: API rate limit exceeded for user ID 1. (HTTP 403)")
        with self.assertRaises(RuntimeError) as caught:
            contributors.role("late")
        self.assertNotIsInstance(caught.exception, contributors.Unanswered)  # it concerns everybody
        self.assertEqual(len([c for c in self.calls if "late" in c[1]]), 1)
        for error in ("You have exceeded a secondary rate limit. Please wait a few minutes. (HTTP 403)",
                      "You have triggered an abuse detection mechanism. (HTTP 403)", "Bad Gateway (HTTP 502)"):
            self.access["own"] = RuntimeError(f"gh: {error}")
            self.assertRaises(contributors.Unanswered, contributors.role, "own")
            self.assertNotIn(("write", "own"), contributors._github)
        self.access["own"] = "write"
        self.assertEqual(contributors.role("own"), "maintainer")

    def test_account_ids(self):
        self.assertEqual(contributors.role("bob"), "trusted")
        self.assertEqual(len(self.calls), 1)  # without a recorded ID, only the list
        for now, text in ((6, "reports 6"), (None, "reports no account")):
            self.ids["eve"] = now
            contributors._github.clear()
            with contextlib.redirect_stderr(io.StringIO()) as err:
                self.assertEqual([contributors.role(l) for l in ("Eve", "eve", "bob")], ["other", "other", "trusted"])
            self.assertEqual(err.getvalue().count(text), 1)
            answer = claim.respond(1, "Eve", "NONE", "/claim")
            self.assertIn(text, answer)
            self.assertNotIn("To be added", answer)

    def test_unanswered_account(self):
        """It holds up only this account, and nothing gets through."""
        self.ids["eve"] = RuntimeError("gh: Bad Gateway (HTTP 502)")
        for asked in (4, 1):  # the list and three attempts, then one more without waiting
            self.calls.clear()
            self.assertRaises(contributors.Unanswered, contributors.role, "eve")
            self.assertEqual(len(self.calls), asked)
        found = [enqueue.skip_reason(Enqueue().pr(author={"login": l, "__typename": "User"})) for l in ("Eve", "bob")]
        self.assertIn("can't check the account of eve now", found[0])
        self.assertIsNone(found[1])
        now = dt.datetime(2026, 1, 2, tzinfo=dt.timezone.utc)
        prs = [{"number": n, "body": body, "isDraft": False, "updatedAt": "2026-01-01T12:00:00Z", "author": {"login": l}}
               for n, l, body in ((1, "eve", "closes #7"), (2, "bob", "closes #7, closes #8"))]
        tasks = {n: {"holders": [], "labels": set()} for n in (7, 8)}
        with contextlib.redirect_stdout(io.StringIO()) as out:
            claimed = stale.unclaimed(prs, tasks, lambda l: contributors.trusted(l, ""), now)
        self.assertEqual(claimed, [(8, "bob")])
        prs[0]["body"] = f"closes #{'9' * 5000}, closes #7"
        prs[0]["author"] = {"login": "bob"}
        self.assertEqual(stale.unclaimed(prs, tasks, lambda l: True, now), [(7, "bob"), (8, "bob")])
        prs[0].update(body=f"closes #{'0' * 8}71", author={"login": "ann"})  # not #7
        self.assertEqual(stale.unclaimed(prs, tasks, lambda l: True, now), [(7, "bob"), (8, "bob")])
        self.assertIn("#7: can't check the account of eve now", out.getvalue())
        self.ids["eve"] = ""
        self.assertRaises(contributors.Unanswered, contributors.role, "eve")
        # That an account doesn't exist counts once GitHub has said so three times.
        self.ids["eve"] = None
        contributors._failed.clear()
        self.calls.clear()
        self.assertIsNone(contributors.account_id("eve"))
        self.assertEqual(len(self.calls), 3)

    def test_several_ids(self):
        text = self.TEXT + "# ID of eve: 6\n"
        contributors._cache.append(contributors.recorded(text))
        with contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual([contributors.role(l) for l in ("eve", "bob")], ["other", "trusted"])
        self.assertIn("with several account IDs", err.getvalue())
        self.assertIn("# ID of Eve: 5\n# ID of Eve: 6\n", contributors.with_added(text, {"ann": 1}))
        self.assertEqual(contributors.recorded(self.TEXT + "# ID of eve: 5\n"), {"bob": set(), "eve": {5}})

    def test_form_of_the_lines(self):
        """Only well-formed logins count. Mistakes are named, and stay for a maintainer to correct."""
        wrong = ["@ann", "two words", "#ID of bob: 2", "# ID of @bob: 2", "# ID of bob : 2", "# ID of bob: 2 (Bob)"]
        text = "\n".join(["# About", "# this list has IDs", *wrong, "app[bot]", " bob ", ""])
        self.assertEqual(contributors.recorded(text), {"app[bot]": set(), "bob": set()})
        with contextlib.redirect_stderr(io.StringIO()) as err:
            contributors.report_mistakes(text)
        self.assertEqual([l.split(": ", 1)[1] for l in err.getvalue().splitlines()], [ascii(l) for l in wrong])
        self.assertTrue(set(wrong) < set(contributors.with_added(text, {"zoe": 9}).split("\n")))

    def test_unreadable_list(self):
        good = mock.Mock(side_effect=[RuntimeError("network"), self.TEXT])
        with mock.patch.object(contributors, "gh", good):
            self.assertEqual(contributors.trusted_logins(), {"bob": set(), "eve": {5}})
        contributors._cache.clear()
        with mock.patch.object(contributors, "gh", side_effect=RuntimeError("network")):
            for login in ("bob", "mallory"):
                self.assertRaises(RuntimeError, contributors.role, login)

    def test_with_added(self):
        old = "# About\n# this list\nbob\nEve\n"
        self.assertEqual(contributors.with_added(old, dict.fromkeys(["Carl", "BOB", "ann"])),
                         "# About\n# this list\nann\nbob\nCarl\nEve\n")
        text = contributors.with_added(self.TEXT, {"Bob": 2, "ann": 1, "eve": 6})
        self.assertEqual(text, "# About\n# this list\n# ID of ann: 1\n# ID of bob: 2\n# ID of Eve: 5\nann\nbob\nEve\n")
        # Clones from before the IDs skip every line that starts with `#`.
        self.assertEqual(contributors.parse(text), ["ann", "bob", "Eve"])
        # The ID of a login that has left the list doesn't come back with it.
        self.assertEqual(contributors.with_added("# ID of ann: 1\nbob\n", {"ann": 7}), "# ID of ann: 7\nann\nbob\n")

    def test_print_ids(self):
        self.ids = {"bob": 2, "Eve": 6}
        with contextlib.redirect_stderr(io.StringIO()) as err:
            text = contributors.with_ids()
        self.assertEqual(text, "# About\n# this list\n# ID of bob: 2\n# ID of Eve: 5\nbob\nEve\n")
        self.assertIn("Please check Eve: GitHub reports 6", err.getvalue())
        self.assertFalse(any("-X" in c for c in self.calls))

    def test_add(self):
        def add(login, number):
            calls = []

            def gh(*args, stdin=None):
                calls.append(stdin and base64.b64decode(json.loads(stdin)["content"]).decode())
                if args[1].startswith("users/"):
                    return json.dumps({"login": login, "id": number, "name": None, "html_url": "u"})
                return json.dumps({"sha": "s", "content": base64.b64encode(self.TEXT.encode()).decode()})
            with mock.patch.object(contributors, "gh", gh), contextlib.redirect_stdout(io.StringIO()):
                contributors.add([login])
            return [c for c in calls if c]
        self.assertEqual(add("ann", 1), ["# About\n# this list\n# ID of ann: 1\n# ID of Eve: 5\nann\nbob\nEve\n"])
        self.assertEqual(add("bob", 2), ["# About\n# this list\n# ID of bob: 2\n# ID of Eve: 5\nbob\nEve\n"])
        self.assertEqual(add("Eve", 5), [])  # nothing new
        self.assertRaises(SystemExit, add, "Eve", 6)


class Policy(unittest.TestCase):
    def test_guides_say_the_same(self):
        with open(os.path.join(HERE, "..", "AGENTS.md")) as f:
            guide = f.read()
        for text in (f"up to {claim.MAX_GOALS} goals", f"after {claim.CLAIM_HOURS} hours",
                     f"for {stale.DRAFT_HOURS} hours", f"for {stale.READY_HOURS // 24} days"):
            self.assertIn(text, guide)
        self.assertGreaterEqual(gate.APPROVALS, 1)
        with open(os.path.join(HERE, "..", "REVIEWING.md")) as f:
            self.assertIn(f"skip it for {load('review-queue').HOLD // dt.timedelta(hours=1)} hours", f.read())

    def test_code_owners(self):
        """Every protected path has one or more owners. Each is a login: a team or an address is no account."""
        self.assertIn("/scripts/", [path for path, _ in contributors.code_owners()])
        for path, owners in contributors.code_owners():
            self.assertTrue(owners, path)
            for owner in owners:
                self.assertRegex(owner, r"\A[a-z0-9]+(-[a-z0-9]+)*\Z", path)

    def test_review_announcement(self):
        may_hold, owner = review_queue.may_hold, min(contributors.maintainers())
        with mock.patch.object(contributors, "_cache", [{"bob": None}]):
            for login, association, holds in (("Bob", "NONE", True), ("ann", "NONE", False), ("eve", "NONE", False),
                                              ("eve", "MEMBER", True), (owner, "NONE", True)):
                self.assertEqual(may_hold({"user": {"login": login}, "author_association": association}, "ann"), holds)
            self.assertFalse(may_hold({"user": {"login": "Bob"}, "author_association": "NONE"}, "bob"))  # the author


class Tasks(unittest.TestCase):
    def test_priority_first(self):
        def issue(n, file, *labels, assignees=()):
            return {"number": n, "title": f"T{n}", "body": f"**Where:** [{file}:{n}](https://x)\n",
                    "labels": [{"name": l} for l in labels], "assignees": list(assignees)}
        groups = tasks.groups_of([issue(1, "A"), issue(2, "A"), issue(3, "B", "priority"), issue(4, "B"),
                                  issue(5, "C", "priority", "reserved"), issue(6, "D", assignees=["x"])])
        self.assertEqual([(f, p, [n for _, n, _ in g]) for f, p, g in groups],
                         [("B", True, [3, 4]), ("A", False, [1, 2])])
        item = {**issue(7, "A", "work-item", "priority"), "body": "Build it."}
        self.assertEqual(tasks.groups_of([item])[0][0], "Definitions and statements to build")


class WorkItems(unittest.TestCase):
    def setUp(self):
        self.asked = []  # whose level

        def role(login, association=None):
            self.asked.append(login)
            if login == "dan":
                raise contributors.Unanswered("no answer")
            return "trusted" if login in ("ann", "queue[bot]") else "other"
        p = mock.patch.object(contributors, "role", role)
        p.start()
        self.addCleanup(p.stop)

    def item(self, n, *labels, waits=(), prs=()):
        """`prs`: (number, whether it is merged, why it left the merge queue the last time or "", its author)"""
        return {"number": n, "labels": {"nodes": [{"name": l} for l in ("task", "work-item", *labels)]},
                "blockedBy": {"nodes": [{"number": b, "state": s} for b, s in waits]},
                "closedByPullRequestsReferences": {"nodes": [
                    {"number": p, "merged": m, "timelineItems": {"nodes": [{"reason": r}] if r else []},
                     "author": who and {"login": who.removesuffix("[bot]"), "__typename": "Bot" if "[bot]" in who else "User"}}
                    for p, m, r, who in prs]}}

    def test_plan(self):
        done, changes = work.plan([
            self.item(1, "claimed", "by:ann", prs=[(20, True, "merged", "eve"), (21, False, "", "ann"), (23, True, "", "eve")]),
            self.item(2, "blocked", waits=[(1, "OPEN"), (9, "CLOSED")]),      # freed by 1
            self.item(3, "blocked", waits=[(2, "OPEN"), (1, "OPEN")]),        # still waits for 2
            self.item(4, "available", waits=[(2, "OPEN"), (3, "OPEN")]),      # released, or a new link
            self.item(5), self.item(6, "available", prs=[(22, False, "merged", "ann")]),
            self.item(7, "claimed", "by:bob", waits=[(2, "OPEN")])])
        self.assertEqual(done, {1: 20})
        self.assertEqual(changes, [(2, "available", "blocked", []), (4, "blocked", "available", [2, 3]),
                                   (5, "available", "blocked", [])])

    def test_merged_with_another_one(self):
        """GitHub marks a pull request as merged if its commits are on main."""
        for why in ("", "manual", "failed_checks"):
            for who, counts in (("ann", True), ("queue[bot]", True), ("queue", False), ("eve", False), (None, False)):
                self.assertEqual(work.plan([self.item(1, "available", prs=[(20, True, why, who)])]),
                                 ({1: 20} if counts else {}, []), (why, who))
        self.assertEqual(self.asked, ["ann", "queue[bot]", "queue", "eve", "ghost"] * 3)
        self.assertIn("timelineItems(last:1,itemTypes:[REMOVED_FROM_MERGE_QUEUE_EVENT])", work.QUERY)

    def test_unknown_level(self):
        """If GitHub doesn't say who somebody is, only the items of that account wait."""
        items = [self.item(n, "available", prs=[(20 + n, True, "", who)]) for n, who in ((1, "dan"), (2, "ann"))]
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(work.plan(items), ({2: 22}, []))
        self.assertEqual(out.getvalue(), "#21: no answer\n")

    def test_reserved(self):
        done, changes = work.plan([
            self.item(1, "reserved", prs=[(20, True, "merged", "eve")]),
            self.item(2, "reserved", "blocked", waits=[(1, "OPEN")]),
            self.item(3, "reserved", "available", waits=[(2, "OPEN")]),
            self.item(4, "reserved", "available"),
            self.item(5, "reserved"),
            self.item(6, "reserved", "claimed", "by:ann", waits=[(2, "OPEN")])])
        self.assertEqual(done, {1: 20})
        self.assertEqual(changes, [(2, None, "blocked", []), (3, "blocked", "available", [2]),
                                   (4, None, "available", [])])
        # Maintenance makes item 5 available once the maintainer removes its reservation.
        self.assertEqual(work.plan([self.item(5)]), ({}, [(5, "available", "blocked", [])]))

    def test_reserved_removes_stale_labels_only(self):
        item = self.item(1, "reserved", "available", "blocked")
        with mock.patch.object(work, "gh", side_effect=[json.dumps(item), ""]) as gh, \
                contextlib.redirect_stdout(io.StringIO()):
            work.main()
        self.assertEqual(gh.call_args, mock.call("issue", "edit", "1", "--repo", work.REPO,
                                                "--remove-label", "available,blocked"))

    def test_reserved_dashboard(self):
        dashboard = load("dashboard/build")
        now = "2026-12-26T00:00:00Z"
        item = {"state": "OPEN", "title": "Item", "createdAt": now, "holders": [],
                "waits": [], "labels": ["work-item", "reserved", "available"]}
        page = dashboard.render({"generated": now, "work_items": [
            dict(item, number=1), dict(item, number=2, waits=[1]),
            dict(item, number=3, holders=["ann"]), dict(item, number=4, labels=["work-item"])]})
        self.assertIn('aria-label="1 claimed, 1 available, 1 blocked, 1 reserved"', page)
        self.assertIn("</span>reserved</td>", page)
        self.assertIn("waits for ", page)
        fallback = dashboard.render({"generated": now, "tasks": [dict(item, number=1)]})
        self.assertIn('aria-label="0 claimed, 0 available, 0 blocked, 1 reserved"', fallback)



class OmittedVariables(unittest.TestCase):
    def test_dotted_names(self):
        tokens = load("omitted-vars").tokens
        # The packet P is omitted in #5949, but r.P is a field of the retained r.
        cover = tokens("Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)")
        self.assertEqual(cover & {"r", "P", "d", "Bᵣ", "ring"}, {"r", "Bᵣ"})
        self.assertIn("P", tokens("Fact P.d.Prime"))
        self.assertIn("P", tokens("Module.Free P (r.P.Cover Bᵣ.ring)"))

    def test_warnings(self):
        source = """namespace A
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] -- comment
section
variable {m : ℕ}
end

theorem lost (M : Rep k) : Finite M := by
  sorry

include p in
theorem kept (M : Rep k) : Finite M := by
  sorry
end A
"""
        with tempfile.TemporaryDirectory() as tmp:
            lean, sorries = os.path.join(tmp, "A.lean"), os.path.join(tmp, "sorries.json")
            open(lean, "w").write(source)
            goal = {"kind": "theorem", "file": lean}
            json.dump([{**goal, "name": "A.lost", "line": 8, "binders": ["k", "inst", "M"]},
                       {**goal, "name": "A.kept", "line": 12, "binders": ["p", "inst", "k", "inst", "inst", "M"]}],
                      open(sorries, "w"))
            main = os.path.join(tmp, "tasks.lock")
            open(main, "w").write("A.lost 1 theorem 2\n")
            run = lambda *a: subprocess.run(["python3", os.path.join(HERE, "omitted-vars.py"), sorries, *a],
                                            check=True, capture_output=True, text=True).stdout
            out, old = run(), run(main)
        # A goal that is on main already gets no warning, only a line in the log.
        self.assertIn("::warning", out)
        self.assertNotIn("::warning", old)
        self.assertIn("A.lost omits the section variables", old)
        self.assertIn("A.lost omits the section variables (p : ℕ), [Fact p.Prime], [Algebra ℚ_[p] k].", out)
        self.assertNotIn("A.kept", out)


class QueueBuild(unittest.TestCase):
    def run_round(self, part, codes, modules="P.B P.A", prefix=True, *, counts=None, fail="", retry=None, untimed=False):
        """Run a round with stand-ins. 'defer' and 'both' call the actual compiler wrapper."""
        with tempfile.TemporaryDirectory() as tmp:
            scripts = os.path.join(tmp, "scripts")
            os.mkdir(scripts)
            for file in ["queue-build.sh", "queue-lean.sh"]:
                shutil.copy(os.path.join(HERE, file), scripts)
            log, env = os.path.join(tmp, "log"), os.path.join(tmp, "env")
            with open(os.path.join(scripts, "queue-cache.py"), "w") as f:
                f.write(f"import sys\nopen({log!r}, 'a').write(sys.argv[1] + '\\n')\n"
                        f"if sys.argv[1] == 'order': print({modules!r}.replace(' ', '\\n'), end='')\n")
                if counts is not None:
                    build = pathlib.Path(tmp, ".lake", "build")
                    build.mkdir(parents=True)
                    f.write(f"""import json
n = {dict(zip(('get', 'put'), counts))!r}.get(sys.argv[1])
if n is not None:
    with open({str(build/'modules.json')!r}, 'w') as out:
        json.dump({{"new": {{str(i): "hash" for i in range(n)}}}}, out)
if sys.argv[1] == {fail!r}: sys.exit(1)
""")
            with open(os.path.join(tmp, "codes"), "w") as f:
                f.write("".join(f"{c}\n" for c in codes))

            def script(name, body):
                path = os.path.join(tmp, name)
                with open(path, "w") as f:
                    f.write("#!/usr/bin/env bash\n" + body)
                os.chmod(path, 0o755)
            os.mkdir(os.path.join(tmp, "bin"))
            script("lean", '''[ -z "${GH_TOKEN:-}${GITHUB_TOKEN:-}" ] || exit 63
[ "$1" = --print-prefix ] && [ "$PREFIX" = yes ] && echo "$TMPDIR"
''')
            script("bin/lean", '''[ -z "${GH_TOKEN:-}${GITHUB_TOKEN:-}" ] || exit 63
[ "$1" != bad ]
''')
            # Never let a test remove the workflow's upload directory.
            script("rm", '''[ "$1" = -rf ] && [ "$2" = /tmp/queue-modules ] && echo clear >> "$TMPDIR/log"
exit 0
''')
            script("timeout", '''if [ "$1" != -k ]; then shift; exec "$@"; fi
[ -z "${GH_TOKEN:-}${GITHUB_TOKEN:-}" ] || exit 63
echo "$(($3 > 5 ? ($3 + 5) / 10 * 10 : $3)) ${*:4}" >> "$TMPDIR/log"
c=$(head -n 1 "$TMPDIR/codes"); sed -i 1d "$TMPDIR/codes"
if [[ $c == defer || $c == both ]]; then
  tool="$LEAN_SYSROOT/bin/lean"
  [ "$LAKE_OVERRIDE_LEAN" = true ] && [ "$QUEUE_STOP" -gt "$EPOCHSECONDS" ] || exit 64
  "$tool" good -o a || exit 65
  QUEUE_STOP=0 "$tool" late -o b
  [ $? = 75 ] || exit 66
  if [[ $c == both ]]; then "$tool" bad -o c && exit 67; fi
  exit 1
fi
exit "$c"
''')
            r = subprocess.run(["bash", os.path.join(scripts, "queue-build.sh")], capture_output=True, text=True,
                               env={**os.environ, "PATH": tmp + ":" + os.environ["PATH"], "TMPDIR": tmp,
                                    "GH_TOKEN": "t", "GITHUB_TOKEN": "g", "PREFIX": "yes" if prefix else "no",
                                    "GITHUB_ENV": env, "PART": str(part),
                                    "QUEUE_RETRY_PART": "" if retry is None else str(retry),
                                    "QUEUE_UNTIMED": "true" if untimed else ""})
            def read(path):
                with open(path) as f:
                    return f.read().splitlines()
            self.round_output = r.stdout
            return read(log), r.returncode, read(env)

    def test_rounds(self):
        lake = lambda n, *m: " ".join([str(n), "lake build", *m])
        some = ("P.B", "P.A")
        for code in [124, "defer"]:
            self.assertEqual(self.run_round(0, [code]),
                             (["get", "order", lake(660, *some), "clear", "put"], 0, ["PART=1"]))
        self.assertEqual(self.run_round(2, [0, 0]),
                         (["get", "order", lake(1020, *some), lake(1020), "record", "clear", "put"],
                          0, ["PART=3", "BUILT=true"]))
        self.assertEqual(self.run_round(1, [0], "")[0], ["get", "order", lake(720), "record", "clear", "put"])
        # A real failure wins over a concurrent deferral. Untargeted builds can fail too.
        for code in [1, "both"]:
            self.assertEqual(self.run_round(1, [code]), (["get", "order", lake(720, *some)], 1, ["PART=2"]))
        self.assertEqual(self.run_round(1, [0, 1])[1:], (1, ["PART=2"]))
        self.assertEqual(self.run_round(1, [0, "defer"])[1:], (0, ["PART=2"]))
        # No wrapper available. Use the original timeout.
        self.assertEqual(self.run_round(0, [124], prefix=False)[0],
                         ["get", "order", lake(240, *some), "clear", "put"])
        self.assertEqual(self.run_round(10, [0]), (["get", lake(0), "record", "clear", "put"],
                                                   0, ["PART=11", "BUILT=true"]))
        for rc in [124, 137]:
            self.assertEqual(self.run_round(10, [rc])[1:], (rc, ["PART=11"]))

    def test_slow_module(self):
        for part in (0, 1):
            self.assertEqual(self.run_round(part, [124], counts=(92, 92))[2], [f"PART={part + 1}"])
            self.assertIn("added modules: 0 ", self.round_output)
        # The first ten-minute round qualifies, even with a large cumulative upload.
        for code, added in [(124, 0), ("defer", 1)]:
            log, rc, env = self.run_round(2, [code], counts=(92, 92 + added))
            self.assertEqual(log[-2:], ["clear", "put"])
            self.assertIn(f"added modules: {added} ", self.round_output)
            self.assertEqual((rc, env), (0, ["PART=3", "QUEUE_RETRY_PART=3"]))
        # The retry still imports and shares, with seven minutes to drain.
        self.assertEqual(self.run_round(3, [124], counts=(100, 101), retry=3),
                         (["get", "order", "4020 lake build P.B P.A", "clear", "put"], 0,
                          ["PART=4", "QUEUE_UNTIMED=true"]))
        self.assertEqual(self.run_round(4, [0], untimed=True),
                         (["get", "0 lake build", "record", "clear", "put"], 0,
                          ["PART=5", "BUILT=true"]))
        for rc in (1, 124, 137):
            self.assertEqual(self.run_round(4, [rc], untimed=True)[1:], (rc, ["PART=5"]))
        self.assertEqual(self.run_round(3, [0, 124], counts=(0, 1))[2],
                         ["PART=4", "QUEUE_RETRY_PART=4"])
        self.assertEqual(self.run_round(3, ["both"], counts=(0, 0))[1:], (1, ["PART=4"]))

    def test_round_progress(self):
        for code, counts, fail, added in [(124, (92, 94), "", "2"), (124, (92, 0), "", "unknown"),
                                          (137, (92, 92), "", "0"), (124, (92, 92), "get", "unknown"),
                                          (124, (92, 92), "put", "unknown")]:
            self.assertEqual(self.run_round(3, [code], counts=counts, fail=fail)[1:], (0, ["PART=4"]))
            self.assertIn(f"added modules: {added} ", self.round_output)
        self.assertEqual(self.run_round(3, [0, 0], counts=(92, 105))[2], ["PART=4", "BUILT=true"])
        self.assertIn("added modules: 13 ", self.round_output)
        # Productive retry, later stall and the final round with a stale retry marker.
        self.assertEqual(self.run_round(3, [124], counts=(0, 2), retry=3)[2], ["PART=4"])
        self.assertEqual(self.run_round(4, [124], counts=(0, 0), retry=3),
                         (["get", "order", "1140 lake build P.B P.A", "clear", "put"], 0, ["PART=5"]))
        self.assertEqual(self.run_round(9, [124], counts=(0, 0))[2], ["PART=10"])
        self.assertEqual(self.run_round(10, [0], retry=10)[0][1], "0 lake build")

    def test_depth_first(self):
        imports = {"A": ["B", "C"], "B": ["D", "E"], "C": ["D"], "D": [], "E": []}
        # Force the top target to the front, then follow imports in source order.
        with mock.patch.object(queue_cache.random.Random, "random", side_effect=[.99, 0, 0, 0, 0]):
            self.assertEqual(queue_cache.ordered(imports, set(imports), 1), ["D", "E", "B", "C", "A"])
        for seed in range(8):
            order = queue_cache.ordered(imports, set(imports), seed)
            for m, deps in imports.items():
                for d in deps:
                    self.assertLess(order.index(d), order.index(m))

    def test_the_workflow_has_all_rounds(self):
        with open(os.path.join(HERE, "queue-build.sh")) as f:
            timed = len(re.search(r"rounds=\(([\d ]+)\)", f.read())[1].split())
        with open(os.path.join(HERE, "..", ".github", "workflows", "ci.yml")) as f:
            self.assertEqual(len(re.findall(r"- [*&]queue-round\n", f.read())), timed + 1)

    def test_order(self):
        imports = {"P.A": ["Mathlib"], "P.B": ["P.A"], "P.C": ["P.B"], **{f"P.X{i}": ["P.A"] for i in range(20)}}
        orders = [queue_cache.ordered(imports, set(imports) - {"P.B"}, seed) for seed in range(8)]
        for o in orders:
            self.assertEqual(sorted(o), sorted(set(imports) - {"P.B"}))
        self.assertGreater(len({tuple(o) for o in orders}), 6)
        self.assertEqual(orders[3], queue_cache.ordered(dict(reversed(imports.items())), set(imports) - {"P.B"}, 3))
        chain = {f"P.M{i}": [f"P.M{i - 1}"] for i in range(5000)}  # deeper than Python may recurse
        self.assertLess(queue_cache.ordered(chain, set(chain), 1).index("P.M0"), 2500)


@contextlib.contextmanager
def answers(out=b"", error="", failures=9):
    """A `gh` that prints this, or fails with this error the first times. Nobody waits for the next attempt."""
    done = subprocess.CompletedProcess([], 0, out, b"")
    failed = [subprocess.CompletedProcess([], 1, b"", error.encode())] * (failures if error else 0)
    with mock.patch.object(subprocess, "run", side_effect=itertools.chain(failed, itertools.repeat(done))) as run, \
            mock.patch.object(gate.time, "sleep"):
        yield run


@contextlib.contextmanager
def time_limit(seconds):
    """An error if this takes longer. Python looks for signals while it searches for a pattern."""
    def stop(*args):
        raise TimeoutError
    old = signal.signal(signal.SIGALRM, stop)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)


class ReadGitHub(unittest.TestCase):
    ODD = "\x85 \u2028 \u2029"

    def test_diff(self):
        with answers(b"+a\r-- b\n+c\x0c\xc2\x85 \xe2\x80\xa8\r\n+\xff\n"):
            self.assertEqual(gate.diff_of("x"), ["+a\r-- b", "+c\x0c\x85 \u2028\r", "+\udcff"])
        with answers():
            self.assertEqual(gate.diff_of("x"), [])
        for error in ("Not Found (HTTP 404)", "Sorry, the diff exceeded the maximum number of lines (HTTP 406)"):
            with answers(error=f"gh: {error}") as run:
                self.assertIsNone(gate.diff_of("x"))
                self.assertEqual(run.call_count, 1)
        for error, attempts in (("Bad Gateway (HTTP 502)", 3), ("You have exceeded a secondary rate limit (HTTP 403)", 3),
                                ("reset", 3), ("API rate limit exceeded (HTTP 403)", 1)):
            with answers(error=f"gh: {error}") as run:
                self.assertRaises(RuntimeError, gate.diff_of, "x")
                self.assertEqual(run.call_count, attempts)
        with answers(b"+a\n", "gh: Bad Gateway (HTTP 502)", failures=2):
            self.assertEqual(gate.diff_of("x"), ["+a"])

    def test_change_sees_whole_lines(self):
        for c in "\r\x0b\x0c\x1c\x85\u2028":
            seen = []
            for text in (" import A", " import B"):
                diff = f"diff --git a/A.lean b/A.lean\n@@ -1 +1,2 @@\n theorem a\n+-- {c}{text}\n"
                with answers(diff.encode()):
                    seen.append(gate.change(gate.diff_of("x")))
            self.assertNotEqual(*seen, ascii(c))

    def test_one_json_value_per_line(self):
        """`gh --jq` prints characters such as U+0085 inside a value as they are."""
        def printed(value):
            return json.dumps({**value, "body": self.ODD}, ensure_ascii=False) + "\n"
        value = json.loads(printed({"id": 1}))
        out = printed({"id": 1}) * 2
        for module, read in ((gate, lambda: gate.lines("x")), (review_queue, lambda: review_queue.lines("x")),
                             (claim, lambda: claim.events_of(1))):
            with mock.patch.object(module, "gh", return_value=out):
                self.assertEqual(read(), [value] * 2, module.__name__)
        seen = []
        with mock.patch.object(claim, "gh", return_value=out), \
                mock.patch.object(claim, "waiting", side_effect=lambda comments: seen.extend(comments) or []):
            claim.main()
            self.assertEqual(seen, [value] * 2)
        with mock.patch.object(work, "gh", return_value=out), \
                mock.patch.object(work, "plan", return_value=({}, [])) as plan:
            work.main()
            plan.assert_called_once_with([value] * 2)
        with mock.patch.object(ci_deps, "run", side_effect=['{"id": 1}', out]):
            self.assertEqual(ci_deps.assets(), [value] * 2)
        commit = {"status": None}
        with mock.patch.object(gate, "gh", return_value=printed({"commits": {"nodes": [{"commit": commit}]}})):
            self.assertEqual([c for _, c, _ in gate.open_pulls()], [commit])


class ReviewQueue(unittest.TestCase):
    HEAD = "a" * 40

    def listed(self, *comments):
        """Is a pull request that waits for a review offered, with these comments [(login, text of the marker)]?"""
        def lines(path):
            if "/pulls?" in path:
                return [{"number": 1, "draft": False, "created_at": "1", "title": "t", "html_url": "u",
                         "user": {"login": "ann"}, "head": {"sha": self.HEAD}}]
            return [{"user": login and {"login": login}, "created_at": dt.datetime.now(dt.timezone.utc).isoformat(),
                     "body": f"<!-- sc-reviewing:v1 {text} -->"} for login, text in comments]

        def gh(*args):
            return "me\n" if args[1] == "user" else json.dumps(
                {"statuses": [], "check_runs": [{"name": "build", "conclusion": "success"}]})
        with mock.patch.object(review_queue, "lines", lines), mock.patch.object(review_queue, "gh", gh), \
                mock.patch.object(contributors, "trusted", lambda l, a=None: l == "bob"), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            review_queue.main()
        return bool(out.getvalue())

    def test_announcements(self):
        mine = json.dumps({"head": self.HEAD})
        self.assertTrue(self.listed())
        self.assertFalse(self.listed(("bob", mine)))
        self.assertTrue(self.listed(("eve", mine), (None, mine)))
        for text in UNREADABLE:
            self.assertTrue(self.listed(("eve", text), ("bob", text), ("me", text)), text[:50])
            self.assertFalse(self.listed(("eve", text), ("bob", text), ("bob", mine)), text[:50])

    def test_the_writer_comes_first(self):
        with mock.patch.object(review_queue, "heads", side_effect=AssertionError):
            self.assertTrue(self.listed(("eve", "{}")))


class ObserveCompilation(unittest.TestCase):
    complete = [b"ObserveCompilation imports 4 ms\n", b"ObserveCompilation inspection 1 ms\n",
                b"ObserveCompilation commands 9 ms\n", b"ObserveCompilation complete\n"]

    def test_selection(self):
        observer = load("observe-compilation")
        with tempfile.TemporaryDirectory() as tmp:
            paths = [pathlib.Path(tmp, name + ".lean") for name in "ABCDE"]
            for i, path in enumerate(paths):
                path.write_text("import SectionConjecture.Other\n" + ("local notation" if i < 3 else ""))
            paths += list(observer.FIXED_PATHS)
            chosen = observer.select(paths, "sample", 2)
            self.assertEqual(chosen, observer.select(reversed(paths), "sample", 2))
            self.assertEqual(chosen[:4], list(observer.FIXED_PATHS))
            self.assertEqual(len(chosen), 8)
            self.assertEqual(len(set(chosen)), 8)
            self.assertEqual(set(paths[3:5]), set(chosen[4:6]))
            self.assertTrue(set(chosen[6:]).issubset(paths[:3]))
            with self.assertRaises(ValueError):
                observer.select(paths[:-1], "sample", 2)
            with self.assertRaises(ValueError):
                observer.select(paths, "sample", 3)

    def test_notation(self):
        pattern = load("observe-compilation").NOTATION
        for word in ("notation", "infix", "infixl", "infixr", "prefix", "postfix"):
            for scope in ("local ", "scoped ", ""):
                self.assertRegex("import A\n  " + scope + word + ':55 "symbol"', pattern)
        self.assertNotRegex("-- local notation\ntheorem notation_lemma", pattern)

    def test_outcomes(self):
        observer = load("observe-compilation")
        end = self.complete
        review = [b"ObserveCompilation review option pp.all at line 9\n"]
        for code, log, expected in [(0, end, "passed"), (0, [], "inconclusive"), (0, review, "inconclusive"),
                                    (10, review, "review option pp.all at line 9"), (10, end, "inconclusive"),
                                    (1, end, "inconclusive"), (11, [], "parse error"), (12, [], "elaboration error"),
                                    (13, [], "import error"), (124, end, "timeout"), (137, end, "timeout or kill")]:
            self.assertEqual(observer.outcome(code, log, True), expected)
        for log in [end + review, review + end, *(end[:i] + end[i+1:] for i in range(len(end)))]:
            self.assertEqual(observer.outcome(0, log, True), "inconclusive", log)
        self.assertEqual(observer.outcome(1, end, False), "error")
        for observed in (True, False):
            for code in (137, -9):
                self.assertEqual(observer.outcome(code, end, observed), "timeout or kill")

    def test_measure(self):
        observer = load("observe-compilation")
        path = observer.FIXED_PATHS[0]
        output = io.StringIO()

        def run(args, stdout, stderr):
            self.assertEqual(stderr, subprocess.STDOUT)
            self.assertEqual(args[args.index("-f") + 1], "%e %M %U %S %F")
            pathlib.Path(args[args.index("-o") + 1]).write_text("12.34 5678 11.7 0.5 15\n")
            cmd = args[args.index("timeout"):]
            self.assertIn("-DElab.async=false", cmd)
            if "--run" in cmd:
                self.assertEqual(cmd[:5], ["timeout", "-k", "10", "6000", "lean"])
                self.assertEqual(cmd[-4:], ["--run", "scripts/ObserveCompilation.lean", "--survey", path])
                stdout.write(b"ObserveCompilation review syntax test at line 3\n")
                stdout.write(b"ObserveCompilation after an unlisted tactic at line 3\n")
                stdout.write(b"ObserveCompilation review syntax more at line 5\n")
                stdout.write(b"ObserveCompilation imports 200 ms\n")
                stdout.write(b"ObserveCompilation complete\nX.lean:5:2: error: example\n")
                return subprocess.CompletedProcess(args, 12)
            self.assertEqual(cmd[:5], ["timeout", "-k", "10", "1800", "lean"])
            self.assertEqual(cmd[-1], "Short.lean")
            return subprocess.CompletedProcess(args, 0)

        with mock.patch.object(observer.time, "monotonic", return_value=0), \
                mock.patch.object(subprocess, "run", side_effect=run) as invoke, contextlib.redirect_stdout(output):
            record = {}
            self.assertEqual(observer.measure(path, True, 8000, record), "elaboration error")
            self.assertEqual(record, dict(wall=12.34, rss=5678, user=11.7, system=0.5, faults=15,
                                          imports=200, reviews={"syntax test", "syntax more"}))
            self.assertEqual(observer.measure("Short.lean", False, 8000), "passed")
            self.assertEqual(observer.measure(path, True, 0), "out of time")
            self.assertEqual(invoke.call_count, 2)
        self.assertIn("12.34s 5678 KiB", output.getvalue())
        self.assertIn("  ObserveCompilation imports 200 ms", output.getvalue())
        self.assertIn("CPU 11.7s user 0.5s system, 15 major page faults", output.getvalue())
        self.assertIn("X.lean:5:2", output.getvalue())
        self.assertIn("  ObserveCompilation review syntax test at line 3", output.getvalue())
        self.assertIn("review syntax more at line 5 (after an unlisted tactic at line 3)", output.getvalue())

    def test_incomplete_time(self):
        observer = load("observe-compilation")
        for code, stats, expected in [(137, "0.00 4096 0.00 0.00 0", "timeout or kill"),
                                      (-9, "", "timeout or kill"), (0, None, "inconclusive"),
                                      (0, "", "inconclusive"), (0, "0.01 2", "inconclusive"),
                                      (11, "", "parse error")]:
            def run(args, stdout, stderr):
                if stats is not None:
                    pathlib.Path(args[args.index("-o") + 1]).write_text(stats)
                stdout.writelines(self.complete)
                return subprocess.CompletedProcess(args, code)

            output = io.StringIO()
            with self.subTest(code=code, stats=stats), contextlib.redirect_stdout(output), \
                    mock.patch.object(subprocess, "run", side_effect=run):
                self.assertEqual(observer.measure("A.lean", True, observer.time.monotonic() + 60), expected)
                self.assertIn("resource figures unavailable", output.getvalue())
                self.assertNotIn(" KiB", output.getvalue())

    def test_paired(self):
        observer = load("observe-compilation")
        with mock.patch.object(observer, "measure", side_effect=[
                "error", "passed", "passed", "passed", "passed", "timeout", "review option x at line 1",
                "passed", "passed", "inconclusive"]) as measure:
            counts = observer.compare("ABCDE", 900, 0)
        self.assertEqual(measure.call_args_list[:4], [
            mock.call("A", False, 900), mock.call("A", True, 900),
            mock.call("B", True, 900), mock.call("B", False, 900)])
        self.assertEqual(counts, {"ordinary error": 1, "passed": 1, "timeout": 1, "review": 1, "inconclusive": 1})

    def test_exact_build(self):
        observer = load("observe-compilation")
        with mock.patch.object(subprocess, "check_output", return_value="current\n"), \
                mock.patch.object(observer, "compare") as compare:
            for stamp in ["old\n", "current\nSectionConjecture.Unavailable\n"]:
                with mock.patch.object(pathlib.Path, "read_text", return_value=stamp):
                    with self.assertRaisesRegex(SystemExit, "complete ordinary build"):
                        observer.main(0)
            with mock.patch.object(pathlib.Path, "read_text", side_effect=FileNotFoundError):
                with self.assertRaisesRegex(SystemExit, "complete ordinary build"):
                    observer.main(0)
            compare.assert_not_called()

    def test_main_sample(self):
        import project_modules

        observer = load("observe-compilation")
        files = list(observer.FIXED_PATHS)
        files.extend(pathlib.Path("SectionConjecture", f"{kind}{i}.lean")
                     for kind in ("Notation", "Other") for i in range(23))

        def read(path):
            if path == pathlib.Path(".lake/project-cache"):
                return "current\n"
            return "local notation" if path.name.startswith("Notation") else ""

        output = io.StringIO()
        names = [".".join(p.with_suffix("").parts) for p in files]
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.dict(os.environ, GITHUB_STEP_SUMMARY=os.path.join(tmp, "summary")), \
                mock.patch.object(subprocess, "check_output", return_value="current\n"), \
                mock.patch.object(pathlib.Path, "read_text", read), contextlib.redirect_stdout(output), \
                mock.patch.object(project_modules, "all_modules", return_value=names), \
                mock.patch.object(observer, "measure", return_value="passed") as measure:
            for slot in (0, 1):
                observer.main(slot)
            self.assertEqual(output.getvalue().count("Summary {'passed': 25}"), 2)
            self.assertCountEqual([call.args[:2] for call in measure.call_args_list],
                                  [(f, observed) for f in files for observed in (True, False)])
            measure.side_effect = ["passed", "review syntax x at line 3"] + ["passed"] * 48
            observer.main(0)
            with open(os.environ["GITHUB_STEP_SUMMARY"]) as summary:
                self.assertIn("Review requested for 1 of 25 files (4.0%)", summary.read())
            for phase in ("parse", "elaboration", "import"):
                measure.side_effect = lambda path, observed, deadline: phase + " error" if observed else "passed"
                with self.assertRaisesRegex(SystemExit, f"Observed {phase} failed"):
                    observer.main(0)
            measure.side_effect = None
            measure.return_value = "timeout"
            with self.assertRaisesRegex(SystemExit, "Incomplete sample"):
                observer.main(1)
        self.assertIn("ordinary timeout", output.getvalue())

    def test_sample_workflow(self):
        workflow = pathlib.Path(HERE, "../.github/workflows/observe-compilation.yml").read_text()
        self.assertIn("on: workflow_dispatch\n", workflow)
        self.assertIn("github.ref == 'refs/heads/main'\n", workflow)
        self.assertIn("slot: [0, 1]", workflow)
        self.assertIn("max-parallel: 2", workflow)
        self.assertIn("--shallow-since=2026-12-27", workflow)
        self.assertIn('lake env python3 scripts/observe-history.py "${{ matrix.slot }}"', workflow)
        self.assertNotIn("github.token", workflow)
        self.assertNotIn("secrets.", workflow)
        self.assertNotIn(": write", workflow)


class ObserverHistory(unittest.TestCase):
    def setUp(self):
        self.history = load("observe-history")
        text = (self.history.ROOT / "observer-files.txt").read_text()
        self.builds, self.groups = self.history.read_list(text.splitlines())

    def test_list(self):
        self.assertEqual(len(self.builds), 3)
        self.assertEqual(len(self.groups), 31)
        self.assertEqual(sum(len(fs) for fs in self.groups.values()), 136)
        self.assertEqual(sum(len(fs) for (_, n, _), fs in self.groups.items() if n == "sample"), 50)
        with self.assertRaises(ValueError):
            self.history.read_list(["build a " + "1"*64 + " 2", "1 m SectionConjecture/../other.lean"])

    def test_main_history(self):
        h = self.history
        for build, merge in [("outside", "main"), ("main", "outside")]:
            with self.subTest(build=build, merge=merge), \
                    mock.patch.object(h.cache, "git", return_value="main\n") as git, \
                    self.assertRaisesRegex(ValueError, "first-parent history"):
                h.verify({build: None}, {(build, "1", merge): []})
            git.assert_called_once_with("rev-list", "--first-parent", "HEAD")

    def test_merge_inputs(self):
        h = self.history
        key = next(k for k in self.groups if k[0] != k[2] and k[1] != "sample")
        build, number, merge = key
        paths = {m: fs.copy() for (_, n, m), fs in self.groups.items() if n != "sample"}
        graph = {p: [] for files in self.groups.values() for p in h.project(files)}
        graph[next(iter(h.project(paths[merge])))] = ["SectionConjecture.Middle"]
        graph["SectionConjecture.Middle"] = ["SectionConjecture.Root"]
        numbers = {m: n for (_, n, m) in self.groups if n != "sample"}
        delta = set()

        def git(*args):
            if args[0] == "rev-list":
                return "\n".join([*self.builds, *paths])
            self.assertEqual(args[0], "show")
            return f"Subject (#{numbers[args[-1]]})"

        changed_build = None

        def diff(a, b):
            if a == changed_build and b == "HEAD":
                return {"lean-toolchain"}
            if a.endswith("^1"):
                return set(paths[b])
            return delta if a == merge else set()

        with mock.patch.object(h.cache, "git", side_effect=git), \
                mock.patch.object(h.cache.extra, "project", return_value=graph), \
                mock.patch.object(h, "changed", side_effect=diff):
            h.verify(self.builds, self.groups)
            for changed_build in self.builds:
                with self.subTest(build=changed_build), self.assertRaisesRegex(ValueError, "Dependency pins"):
                    h.verify(self.builds, self.groups)
            changed_build = None
            delta.add("SectionConjecture/Root.lean")
            with self.assertRaisesRegex(ValueError, "inputs differ"):
                h.verify(self.builds, self.groups)
            delta.clear()
            delta.add("lake-manifest.json")
            with self.assertRaisesRegex(ValueError, "inputs differ"):
                h.verify(self.builds, self.groups)
            delta.clear()
            self.groups[key].pop()
            with self.assertRaisesRegex(ValueError, "Wrong file list"):
                h.verify(self.builds, self.groups)

    def test_pinned_manifest_and_isolation(self):
        h = self.history
        build = next(iter(self.builds))
        pin = self.builds[build]

        def fetch(sha, parts, archive):
            self.assertEqual(sha, build)
            self.assertEqual(list(parts.values()), pin[1])
            pathlib.Path(archive + ".parts").write_bytes(b"other list")
            pathlib.Path(archive).touch()

        old = os.getcwd()
        with mock.patch.object(h.cache, "download", side_effect=fetch), mock.patch.object(subprocess, "run") as tar, \
                mock.patch.dict(os.environ, LEAN_PATH=".lake/packages/P/lib:.lake/build/lib/lean"):
            with self.assertRaisesRegex(ValueError, "manifest"):
                with h.snapshot(build, pin):
                    self.fail("must not use a different build")
            tar.assert_not_called()
            with mock.patch.object(h.cache, "digest", return_value=pin[0]):
                with h.snapshot(build, pin):
                    work = pathlib.Path.cwd()
                    self.assertEqual(os.environ["LEAN_PATH"].split(":"), [str(work / "lib/lean"),
                                     str(pathlib.Path(old, ".lake/packages/P/lib").resolve())])
                    self.assertEqual(pathlib.Path("scripts/ObserveCompilation.lean").read_bytes(),
                                     (h.ROOT / "ObserveCompilation.lean").read_bytes())
                self.assertFalse(work.exists())
            self.assertEqual(os.getcwd(), old)
            self.assertEqual(os.environ["LEAN_PATH"], ".lake/packages/P/lib:.lake/build/lib/lean")

    def test_reporting(self):
        h = self.history

        def entry(a, b):
            stats = dict(wall=1, rss=2, user=0.5, system=0, faults=0)
            return h.classify(a, b), {False: stats, True: stats.copy()}
        passed = entry("passed", "passed")
        review = entry("passed", "review option x at line 2")
        review[1][True]["reviews"] = {"option x", "syntax term"}
        for phase in ("parse", "import", "elaboration"):
            self.assertEqual(h.classify("passed", phase + " error"), "observer disagreed")
            self.assertEqual(h.classify("error", phase + " error"), "not measured")
        disagreed = entry("passed", "elaboration error")
        lost = entry("passed", "timeout or kill")
        lost[1][True] = {"reviews": {"syntax term"}}  # A partial log is no resource measurement.
        results = {"1": [passed, passed], "2": [passed, review, review], "3": [lost, review],
                   "4": [disagreed, lost], "5": [review]}
        text, counts = h.report(results, False)
        self.assertEqual(counts, {"passed": 1, "review": 2, "observer disagreed": 1, "not measured": 1})
        self.assertIn("1 of 5 merges", text)
        self.assertIn("Review requested for 2 of 5 merges (40.0%)", text)
        self.assertIn("2 × option x", text)
        self.assertIn("2 × syntax term", text)
        self.assertIn("| Observed | 8 | 8.0 |", text)
        self.assertIn("| 3 | 2 | not measured |", text)
        self.assertIn("| 4 | 2 | observer disagreed |", text)
        self.assertIn("**Observer disagreed** means ordinary Lean passed", text)
        self.assertIn("**Not measured** means the comparison was incomplete", text)

    def test_batches(self):
        h = self.history
        def measure(path, observed, deadline, stats):
            self.assertEqual(path.read_bytes(), b"merged source")
            stats.update(wall=2, rss=1000, user=1, system=0.5, faults=7)
            if observed:
                stats["inspection"] = 17
            return "passed"
        with tempfile.TemporaryDirectory() as tmp, contextlib.chdir(tmp), \
                mock.patch.object(h, "verify"), mock.patch.object(h, "snapshot", side_effect=lambda *a: contextlib.nullcontext()), \
                mock.patch.object(subprocess, "check_output", return_value=b"merged source") as show, \
                mock.patch.object(h.observer, "measure", side_effect=measure) as call, \
                mock.patch.dict(os.environ, GITHUB_STEP_SUMMARY="summary"), contextlib.redirect_stdout(io.StringIO()):
            for sample, size in [(True, 50), (False, 86)]:
                call.reset_mock()
                show.reset_mock()
                h.main(sample)
                expected = [m + ":" + f for (_, n, m), fs in self.groups.items() if (n == "sample") == sample for f in fs]
                self.assertEqual([c.args[0][-1] for c in show.call_args_list], expected)
                self.assertEqual(call.call_count, 2 * size)
                self.assertEqual([c.args[1] for c in call.call_args_list[:4]], [False, True, True, False])
            text = pathlib.Path("summary").read_text()
            self.assertIn("50 of 50 files", text)
            self.assertIn("30 of 30 merges", text)
            self.assertIn("inspection 0.85 s over 50 runs", text)
            self.assertIn("| Ordinary | 86 | 172.0 |", text)
            def disagree(path, observed, deadline, stats):
                if observed:
                    stats["reviews"] = {"syntax test"}
                    return "elaboration error"
                return "passed"
            call.side_effect = disagree
            with self.assertRaisesRegex(SystemExit, "earlier review lines for 50"):
                h.main(True)
            call.side_effect = [OSError("interrupt")]
            with self.assertRaisesRegex(OSError, "interrupt"):
                h.main(False)
            self.assertIn("not measured 30", pathlib.Path("summary").read_text())


class MetaCode(unittest.TestCase):
    """What the review gate finds in a diff, and what check-sources.sh rejects in a file."""
    HEAD = "diff --git a/A.lean b/A.lean\n--- a/A.lean\n+++ b/A.lean\n@@ -1 +1,3 @@\n"

    def found(self, diff):
        with answers(diff.encode()), mock.patch.dict(gate._meta, clear=True):
            return gate.meta_code(1, "h")

    def test_lines(self):
        head = self.HEAD
        self.assertFalse(self.found(head + "+theorem t : 1 = 1 := by simp\n+-- the integral prefix\n+local notation \"K\" => Nat\n"))
        for line in ["set_option autoImplicit false in macro \"x\" : term => `(0)", "#eval 1",
                     "  run_cmd pure ()", "import Lean", "@[extern \"f\"] opaque f : Nat",
                     "example : 2 < 3 := by native_decide", "open Lean.Elab in def x := 1"]:
            self.assertTrue(self.found(head + "+" + line + "\n"), line)
        text = "diff --git a/x.md b/x.md\n--- a/x.md\n+++ b/x.md\n@@ -1 +1,2 @@\n+macro\n"
        self.assertFalse(self.found(text + head + "-#eval 1\n+rfl\n"))
        self.assertFalse(self.found(head + "+rfl\n" + text))

    def check(self, gate, rejected, texts):
        for text in texts:
            self.assertEqual(bool(self.found(self.HEAD + "".join(f"+{l}\n" for l in text.split("\n")))), gate, text)
            self.assertEqual(bool(check_sources.findings(text + "\n")), rejected, text)

    def assert_rejected(self, *texts):
        self.check(True, True, texts)

    def assert_review(self, *texts):
        """It can be harmless, so it isn't rejected and only needs a review."""
        self.check(True, False, texts)

    def assert_plain(self, *texts):
        self.check(False, False, texts)

    def test_names_of_lean(self):
        self.assert_review(
            "import Lean", " import Lean", "public import Lean", "meta import Lean.Util",
            "public meta import all Lean", "import Mathlib import Lean", "/- a -/ import Lean", "import «Lean»",
            "import /- a -/ Lean", "import\nLean", "import all -- a\n  Lean", "open Lean",
            "open Lean Elab Command in", "open Nat Lean.Elab", "open scoped Lean", "open Nat\n\n\n\n\n  Lean Meta",
            "namespace Lean", "namespace\nLean.Elab", "open Lean (Expr)", "open _root_.Lean renaming Expr → E",
            "def f : Lean.Expr := .bvar 0", "variable (e : «Lean».Expr)",
            "def f : Mathlib.Meta.NormNum.NormNumExt where", "def f : Aesop.RuleTac := g",
            "def f := «Mathlib».«Tactic».g", "def f : IO Unit := g")
        self.assert_rejected(
            "def x : BaseIO Unit := pure ()", "def x : EIO Nat Unit := pure ()", "def f := IO.g", "def f := «IO».g",
            "open IO", "open Nat IO in", "open scoped IO", "open É\n  /- a -/ IO", "namespace IO", "export IO (g)")
        self.assert_plain(
            "import Mathlib.Tactic.Ring", "public import SectionConjecture.LeanStep",
            "theorem clean : True := trivial", "import LeanSearchClient.Basic", "import all Mathlib.Order",
            "open Nat Function in", "have := h.isIO_iff")

    def test_attributes(self):
        # A selection of those that Lean and Mathlib register.
        for name in ("term_elab x", "tactic x", "command_elab x", "macro x", "init", "init x", "builtin_init",
                     "builtin_term_elab x", "builtin_tactic x", "term_parser", "command_parser high",
                     "tactic_parser", "builtin_term_parser", "simproc", "simproc_decl", "sevalproc", "env_linter",
                     "tacticAnalysis x", "norm_num _ + _", "positivity _ * _", "delab app.x", "app_delab X",
                     "app_unexpander X", "category_parenthesizer x", "combinator_formatter x", "quot_precheck x",
                     "widget_module", "server_rpc_method", "command_code_action", "extern \"f\"", "implemented_by f",
                     "aesop safe (tactic := f)", "«term_elab» x",
                     "incremental", "csimp", "export f", "aesop safe", "unknown", "simp.x", "Simp"):
            only_review = name in ("incremental", "csimp", "export f", "aesop safe", "unknown", "simp.x", "Simp")
            (self.assert_review if only_review else self.assert_rejected)(
                f"@[{name}] def f := g", f"@[simp, {name}]", f"@[{name}, simp]", f"@[local {name}]",
                f"@[scoped {name}] def f := g", f"attribute [{name}] f", f"attribute [local {name}] f in",
                f"attribute [simp, scoped {name}] f", f"@[reassoc (attr := {name})]", f"@[simp] @[{name}] def f := g",
                f"@[to_additive (attr := simp, {name}) f]", f"@[simp,\n  {name}] def f := g", f"@[\n{name}] def f := g",
                f"attribute\n  [{name}] f", f"attribute [\n{name}] f", f"@[simp --]\n, {name}] def f := g",
                f"@[simps (a := '\"'), {name}, simps (a := '\"')]", f"@[deprecated \"\", {name}] def f",
                f"@[stacks 09HI \"]\", {name}] def f := g", f"@[to_additive «]», {name}] def f := g",
                f"@[simps (a := ')'), {name}] def f := g", f"@[simp ']', {name}] def f := g",
                f"@[/- a -/ {name}] def f := g", f"@[simp /- ] -/, {name}] def f := g")
        self.assert_plain(
            "@[simp]", "@[simp, reassoc (attr := simp)]", "@[simps! apply, ext]", "@[ext high] structure A where",
            "@[simp (high + 1)]", "attribute [local instance 1001] f", "attribute [-instance] f",
            "attribute [local simp ←] f in", "@[fun_prop, continuity]",
            "@[reassoc (attr := simp, grind =), local simp] theorem", "@[to_additive (attr := simp) f] theorem",
            "attribute[instance] f", "instance (priority := low) : A := B", "@[stacks 09HI] theorem",
            "@[to_additive f''] theorem", "@[simp] attribute [local instance] f in", "/-- The attribute `simp`. -/")

    def test_commands_and_options(self):
        self.assert_review("register_simp_attr f", "register_option a.b : Bool := {", "add_aesop_rules safe f",
                           "  simp (config\n    := f)", "  simp (discharger := f)", "binder_predicate x \" ~ \" y:term => f",
                           "  linarith (oracle := .fourierMotzkin)", "  linarith (config := {splitNe := true})",
                           "  linarith [f.oracle]")
        self.assert_rejected(
            "simproc_decl f (_ + _) := fun e => g", "dsimproc f (_) := g", "builtin_initialize f", "initialize",
            "declare_config_elab f G", "declare_syntax_cat x", "run_io f", "add_aesop_rules safe\n  tactic f",
            "  aesop (add safe tactic f)", "  aesop? (add norm f) (add\n    safe (tactic := f))",
            "example := by decide +native", "  decide +kernel +native; simp", "  decide (native := true)",
            "  decide (config := { native := true })", "  decide (config\n    := f)",
            "  linarith (discharger := f)", "#html f", "example := include_str \"f\"", "#eval! f", "  conv => run_conv f",
            "set_library_suggestions f", "example : A := by_elabq f", "  run_tacq g => f", "  decide +«native» +kernel",
            "  decide («native» := true)", "  decide (native /- a -/ := true)", "  linarith (config -- a\n    := c)",
            "  solve_by_elim (discharge := f)", "  apply_rules { proc := f } [g]", "set_option sat.solver \"f\" in",
            "  linarith (oracle := f)", "  nlinarith [g (a := b), h] (config := f)", "  linarith (config := { f with a := b })",
            "  linarith! only [g]\n    (preprocessors := f)", "  apply_assumption (config := { a := b, .. })",
            "set_option debug.skipKernelTC true in",
            "-- implemented_by", "set_option «sat».solver \"f\" in", "set_option sat /- a -/ .solver \"f\"", "decide +kernel (config := {native := g})",
            "example := Lean.ofReduceBool f", "example := Lean.reduceNat f", "simproc_pattern% f => g",
            "macro_rules | `(f) => g", "private unsafe def f := g", "  1macro x:term \" ~ \" y:term : term => f",
            "open A in elab (name := f) (priority := low + 1)\n  \"x\" y:term : term <= T =>\n  f",
            "open A in macro:50 /- a -/ x:term:51 -- => b\n  \"=>\" : term => f", "scoped[A] macro \"x\" : term => f",
            "open A in syntax (name := f) \"x\" term,* : tactic", "open A in syntax term \"~\" term : term",
            "def f := unsafeCast g", "open A in unsafe abbrev f := g", "open A in private unsafe\n  instance : A := B")
        self.assert_plain(
            "  have h := G.native", "  exact (A.digits l).config hw", "  decide +revert",
            "initialize_simps_projections A", "theorem macroscopic : f #s = 0",
            "theorem run_time (elaborate : A) : first_register_extension A", "-- a syntactic condition",
            "@[simp] theorem hQq : f = g", "  simp [foo2]", "-- We discharge the condition.",
            "  have eq : A.b = G.nat := by decide", "  aesop (add safe apply f)", "set_option maxHeartbeats 400000 in")

    def test_programs_network_and_files(self):
        self.assert_rejected(
            "#leansearch \"f.\"", "example : A := #leansearch \"f.\"", "  #statesearch", "example := by #search \"f.\"", "#search",
            "#loogle f, _ * _", "def f := 1#loogle g", "  exact #loogle \u22a2 g", "#clear_deprecations \"a\" \"b\" really",
            "  bv_decide", "  bv_decide? (timeout := 1)", "  bv_check \"f\"", "  simp; bv_decide +a", "def f := do idbg g",
            "set_option trace.profiler.serve true", "set_option trace.«profiler».«serve» true in",
            "set_option trace.profiler.output \"f\"", "set_option aesop.stats.file \"f\" in", "set_option aesop.«stats».file \"f\"")
        self.assert_plain("set_option trace.profiler true in", "theorem f : #s = g.search", "-- We search for #1.", "  bv_omega",
                          "set_option aesop.collectStats true in", "-- the stats of a file")
        for line in ("#search", "  bv_decide", "set_option trace.profiler.serve true", "set_option aesop.stats.file \"f\""):
            self.assertEqual(messages(line), {1: check_sources.STARTS})

    def test_where_words_begin(self):
        """Lean ends a number or a symbol where a letter comes that can't belong to it, and begins a new word."""
        for before in ("1", "0b1", "0xA", "1.5", "R\u02e3", "C\u1d52\u1d56", "\U0001d7da", "f \U0001d7d9", "\u2080", ")", "\""):
            self.assert_rejected(*(f"def x := {before}{command}" for command in (
                "run_cmd f", "macro \"a\" : term => f", "elab \"x\" : term => f", "elab_rules : term", "initialize f",
                "syntax \"x\" : term", "simproc f (_) := g", "attribute [init] f", "attribute\n  [init] f",
                "IO.f", "declare_config_elab f G", "unsafe def f", "eval% f")))
            self.assert_review(*(f"def x := {before}{command}" for command in ("Lean.f", "Mathlib.Tactic.f", "register_option f")))
        self.assert_rejected("run_cmd\U0001d7daf", "#evalf", "eval%f")
        self.assert_review("def f : \U0001d7daLean.Expr", "import\u00a0Lean", "Lean\u1d52\u1d56")

    def test_what_was_found(self):
        lines = "+rfl\n+  1run_cmd  f\n+macro\n"
        self.assertEqual(self.found(self.HEAD + lines), '"run_cmd" in A.lean')
        self.assertEqual(self.found(self.HEAD.replace("A.lean", "S/B/A.lean") + "+  (native  :=\ttrue)\n"), '"native :=" in S/B/A.lean')
        self.assertEqual(self.found(self.HEAD.replace("A.lean", "SectionConjecture/B/A.lean") + "+attribute  [init] f\n"),
                         '"attribute [" in B/A.lean')
        self.assertIsNone(self.found(self.HEAD + "+rfl\n"))

    def test_long_lines(self):
        """No pattern takes long for a line that almost matches, whoever writes it."""
        for start in ("", "-- @[", "attribute [", "@[simp (attr := ", "@[simp, "):
            for part in ("simp, ", "simp,  ", " ", "- ", "local ", "simp (attr := simp), ", "(attr := simp, ", "simp (", "@[simp, ",
                         "attribute ", "native ", "declare_", "_", "a", "simproc", "'", "\u00e9", "Mathlib.", "run_", "\u00ab"):
                line = start + part * (30000 // len(part))
                with self.subTest(line=line[:40]), time_limit(5):
                    gate.is_meta(line + " x]")
                    gate.is_meta(line)

    def test_text_that_looks_like_a_header(self):
        for line in ("++ b/x.md", "++ /dev/null", "a \r+++ b/x.md", "a \u2028diff --git a/x.md b/x.md"):
            self.assertTrue(self.found(f"{self.HEAD}+{line}\n+#eval 1\n"), ascii(line))
        for c in "\r\x0b\x0c\x1c\x85\u2028":
            self.assertTrue(self.found(f"{self.HEAD}+/- {c} -/ run_cmd pure ()\n"), ascii(c))

    def test_files(self):
        for path in ('"b/\\303\\251.lean"', "b/a b.lean"):  # git's spelling of unusual names
            tab = "\t" if " " in path else ""
            head = f"diff --git a/x {path}\nnew file mode 100644\n--- /dev/null\n+++ {path}{tab}\n@@ -0,0 +1 @@\n"
            self.assertTrue(self.found(head + "+#eval 1\n"), path)
            self.assertFalse(self.found(head + "+rfl\n"), path)
        # Lean files whose contents the diff doesn't show.
        for f, found in (("A.lean", "A.lean isn't shown"), ("a.png", None)):
            self.assertEqual(self.found(f"diff --git a/{f} b/{f}\nindex 1..2 100644\n"
                                        f"Binary files a/{f} and b/{f} differ\n"), found)
        for old, found in (("x.md", "A.lean isn't shown"), ("B.lean", None)):
            self.assertEqual(self.found(f"diff --git a/{old} b/A.lean\nsimilarity index 100%\nrename from {old}\n"
                                        "rename to A.lean\n"), found)

    def test_two_with_one_head(self):
        """The change of a pull request also depends on its base."""
        lines = {1: "+#eval 1", 2: "+rfl"}
        with mock.patch.object(gate, "diff_of", lambda path: (self.HEAD + lines[int(path[-1])]).split("\n")), \
                mock.patch.dict(gate._meta, clear=True):
            self.assertEqual([bool(gate.meta_code(n, "h")) for n in (1, 2, 1)], [True, False, True])

    def test_unreadable(self):
        with answers(error="gh: Sorry, the diff exceeded the maximum number of files (300). (HTTP 406)"), \
                mock.patch.dict(gate._meta, clear=True):
            self.assertTrue(gate.meta_code(1, "h"))
        self.assertTrue(self.found(""))  # there are changed files, so an empty diff can't be right


def messages(text):
    return {number: message for number, (message, what) in check_sources.findings(text).items()}


class CheckSources(unittest.TestCase):
    """More about check-sources.sh, for whole files. See also `MetaCode`."""

    def test_prose(self):
        for text in ("/-- The macro scale of `f`: a syntax tree. -/\ntheorem t : (fun x : A => x) = id := rfl\n",
                     "-- by the axiom of choice, and a macro \"small\" step\nmatch x with\n| .a => b\n",
                     "/-! An unsafe section: the uniform syntax bound, \"x\". It is native := fast. -/\n",
                     "/-- An attribute (see [A, tactic]), as `@[simp`, and an open set IOU -/\n",
                     "@[to_additive /-- The first, norm_num, positivity ] or\n  tactic -/]\ntheorem f := g\n",
                     "@[simp, deprecated \"norm_num, positivity\"\n  (since := \"a\")]\ntheorem f' := h' ∘ «a b»\n",
                     "attribute [-norm_num] f\n", "attribute [simp] [norm_num, positivity]\n", "theorem uninitialized (hg : g.native = f) : A\n",
                     "/-- The proof is\naxiom-clean, by the\n  axiom, or an\naxiom). See\nunsafe-free. -/\ntheorem f := g\n",
                     "-- the macro scale\nlocal notation3:50 a:51 \" ~ \" b:c => f a b\n", "macroscopic\nelaborate\nsyntaxes\n",
                     "-- the macro scale\nscoped notation:50 a \" ~ \" b:c => f a b\n", "-- a macro\n  | 0 =>.b\n  | (n : A) | n : A => c\n"):
            self.assertEqual(check_sources.findings(text), {}, text)

    def test_words(self):
        for word in ("implemented_by", "skipKernelTC", "addDecl", "addDeclWithoutChecking", "the_native_decide_x", "grind_propagator",
                     "run_elab", "run_meta", "run_tac", "by_elab", "builtin_initialize", "dsimproc_decl", "cbv_simproc",
                     *(f"#{c}" for c in ("eval", "exit", "guard", "reduce", "synth", "html", "widget", "sample", "test"))):
            self.assertTrue(check_sources.findings(f"-- a {word} b\n"), word)
        for line in ("axiom f : A", "private axiom f : A", "@[simp] unsafe f", "axiom\n  f : A", "axiom«f» : A",
                     "axiom/- a -/f : A", "axiom--\n  f : A", "set_option debug.a true", "set_option\n  debug.a true",
                     "  foo (native := true)", "@[extern \"f\"] opaque f : A", "@[simp /- extern -/]", "attribute [simps \"extern\"] f"):
            self.assertEqual(messages(line), {1: check_sources.BYPASS}, line)
        for line in ("elab", "local macro", "@[simp] scoped syntax", "@[simp \"tactic\"]", "attribute [simp /- init -/] f",
                     "  solve_by_elim (suspend := f)", "open A in macro (name := open.foo) \"x\" : term => f",
                     "open A in elab (name := a.end) \"x\" : term => f", "open A in macro (name := f.set_option) \"x\" : term => f",
                     "open A in macro (name := by.«a b») \"x\" : term => f"):
            self.assertEqual(messages(line), {1: check_sources.RUNS}, line)

    def test_names_of_attributes(self):
        for name in ("doElem_elab", "command_elab", "term_elab", "run_parser_attribute_hooks", "cpass", "frameproc", "sym_discharger",
                     "doElem_control_info", "grind_tactic", "try_tactic", "try_suggestion", "gcongr_forward", "doc_role",
                     "deferred_doc_check", "library_suggestions", "missing_docs_handler", "package_code_quality_check",
                     "expr_presenter", "prime_cert", "program_certificate", "inclusion_ext", "inclusion_op", "hypothesis_ext",
                     "hypothesis_op", "bareiss_ext", "polynomial_infer_base", "category_parser", "sym_simproc"):
            self.assertEqual(check_sources.findings(f"@[simp,\n  {name} f] def f := g"), {2: (check_sources.RUNS, name)})

    def test_lines(self):
        text = "theorem a := b\n\n@[simp, /- x /- ] -/ y -/\n  tactic f]\ndef g := h\n  1run_cmd x\r\naxiom c : d\n"
        self.assertEqual(check_sources.findings(text), {4: (check_sources.RUNS, "tactic"), 6: (check_sources.RUNS, "1run_cmd"),
                                                        7: (check_sources.BYPASS, "axiom")})
        for text, number, what in (
                ("@[simp, to_additive (attr := simp, /- ] -/\n  norm_num _ + _)] def f := g", 2, "norm_num"),
                ("@[simps (a := ']'),\n  local positivity _]", 2, "positivity"),
                ("@[deprecated r\"\\\", norm_num _, foo \"a\"]", 1, "norm_num"),
                ("@[foo #[a, b], -- ]\n  env_linter]", 2, "env_linter"),
                ("@[deprecated \"\\\"]\n\", simp\",\n  env_linter]", 3, "env_linter"),
                ("attribute -- a [b]\n  [local /-\n -/ \n    delab] f", 4, "delab"), ("attribute [simp, «norm_num»] f", 1, "norm_num"),
                ("@[simp /- extern -/] def f := g", 1, "extern"), ("@[simp] private unsafe\n  def f := g", 1, "unsafe"),
                ("  aesop (add norm f)\n    (add safe /- a -/ (\n    tactic f))", 1, "add norm f) (add safe ( tactic"),
                ("  linarith (config := {}) [f,\n    g] (preprocessors := h)", 2, "preprocessors :="),
                ("open A in\nopen B\n  «IO»", 2, "open B IO"), ("def f := «IO».g", 1, "IO."),
                ("open IO" + "A" * 80 + " IO", 1, "open IO" + "A" * 53), ("set_option /- a -/\n  debug.b true", 1, "set_option debug."),
                ("theorem f :=\n  g; elab \"x\" y:term : term => h", 2, "elab \"\" y:term : term =>")):
            self.assertEqual([(n, w) for n, (m, w) in check_sources.findings("\n" + text).items()], [(number + 1, what)], text)

    def test_long_files(self):
        for part in ("macro ", "macro a:b ", "syntax \"a\" ", "elab \"a\" : b <= c ", "linarith (a) ", "aesop (add a) ", "@[a] ", "\n",
                     "unsafe private ", "a := native ", "open IOU ", "1", "decide +a config ", "set_option debug ", "@[local] ",
                     "@[", "@[a, ", "attribute [a ", "linarith (", "aesop [a ", "export a IOU ", "macro /- ", "@[ /- "):
            with self.subTest(part=part), time_limit(5):
                check_sources.findings(part * (60000 // len(part)))
        self.assertEqual(set(messages("theorem a := b\n" + "@[ " * 20000).values()), {check_sources.UNREAD})
        self.assertEqual(set(messages("a macro /- " * 5000).values()), {check_sources.UNREAD})
        for text in ("@[" * 300, "  linarith [f (a := {b}), g]\n" * 20000):
            self.assertEqual(check_sources.findings(text), {})

    def test_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for name, text in (("scripts/check-sources.sh", None), ("scripts/check_sources.py", None),
                               ("SectionConjecture.lean", "import A\n"), ("SectionConjecture/B/A.lean", "theorem a := b\n"),
                               ("blueprint/a.md", "#eval\n"), ("SectionConjecture/notes.txt", "#eval\n")):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text or pathlib.Path(HERE, os.path.basename(name)).read_text())

            def run(*args):
                r = subprocess.run(["bash", str(root / "scripts/check-sources.sh"), *args], cwd="/", capture_output=True, text=True)
                self.assertNotIn("Traceback", r.stderr)
                self.notes = r.stderr
                return r.returncode, r.stdout
            subprocess.run(["git", "init", "-q", tmp], check=True)
            git = ["git", "-C", tmp]
            subprocess.run([*git, "add", "."], check=True)
            self.assertEqual(run(), (0, ""))
            file = root / "SectionConjecture/B/A.lean"
            file.write_bytes(b"theorem a := b\n  run_cmd \xff\n@[simp,\n  tactic f] def f := g\n")
            code, out = run()
            self.assertEqual(code, 1)
            self.assertEqual(out.split("\n"), ["SectionConjecture/B/A.lean:2: `run_cmd` in:   run_cmd \\udcff",
                                               "SectionConjecture/B/A.lean:4: `tactic` in:   tactic f] def f := g",
                                               f"::error::{check_sources.RUNS}", ""])
            self.assertEqual(run("SectionConjecture.lean"), (0, ""))
            self.assertEqual(run(str(root / "SectionConjecture/B")), (1, out.replace("SectionConjecture/B", f"{tmp}/SectionConjecture/B")))
            file.write_text("theorem a := b\n")
            # A link to nothing that git doesn't have, as some editors make them.
            (root / "SectionConjecture/B/.#A.lean").symlink_to("user@host.1")
            self.assertEqual(run(), (0, ""))
            self.assertEqual(self.notes, "left out, a link to nothing: SectionConjecture/B/.#A.lean\n")
            subprocess.run([*git, "add", "SectionConjecture/B/.#A.lean"], check=True)
            self.assertEqual(run(), (1, f"SectionConjecture/B/.#A.lean\n::error::{check_sources.MODE}\n"))
            subprocess.run([*git, "rm", "-qf", "SectionConjecture/B/.#A.lean"], check=True)
            subprocess.run([*git, "update-index", "--chmod=+x", "blueprint/a.md", "SectionConjecture/B/A.lean", "scripts/check_sources.py"],
                           check=True)
            (root / "SectionConjecture/C").symlink_to("../scripts")
            subprocess.run([*git, "add", "SectionConjecture/C"], check=True)
            self.assertEqual(run(), (1, f"SectionConjecture/B/A.lean\nSectionConjecture/C\nblueprint/a.md\n::error::{check_sources.MODE}\n"))
            self.assertEqual(run("SectionConjecture"), (0, ""))

            def assert_unread(name, *args):
                code, out = run(*args)
                self.assertEqual((code, out.count("\n")), (1, 1), out)
                self.assertTrue(out.startswith(f"::error::can't read {name}: "), out)
            assert_unread("SectionConjecture/D", "SectionConjecture/D")
            assert_unread("SectionConjecture/D.lean", "SectionConjecture", "SectionConjecture/D.lean")
            if os.geteuid():
                for path, mode, name in ((file, 0, file), (file.parent, 0, file.parent), (file.parent, 0o400, file)):
                    before = path.stat().st_mode
                    path.chmod(mode)
                    try:
                        assert_unread(name.relative_to(root))
                    finally:
                        path.chmod(before)
            (root / ".git/index").write_text("a")
            assert_unread("the file modes")
            self.assertEqual(run("SectionConjecture"), (0, ""))
            (root / ".git").rename(root / "git")
            self.assertEqual(run(), (0, ""))
            self.assertIn("file modes not checked: ", self.notes)
            (root / "SectionConjecture").rename(root / "D")
            assert_unread("SectionConjecture")


class ForeignText(unittest.TestCase):
    """Anybody can write a comment or the text of a pull request, up to 65536 characters."""

    def test_time(self):
        queue, stale, sync = load("review-queue"), load("release-stale-claims"), load("sync-issues")
        for name, pattern in (("sc-review", gate.MARK), ("sc-review", queue.VERDICT), ("sc-reviewing", queue.REVIEWING)):
            mark = f"<!-- {name}:v1 "
            for part in (mark, mark + "{", mark + "{} ", mark + "{}" + " " * 50, mark + "{" + "}" * 20, "} ", "<!-- "):
                text = part * (65536 // len(part))
                with self.subTest(text=text[:40]), time_limit(5):
                    for i in range(20):
                        self.assertEqual(contributors.marked(pattern, mark + "{" + text + " x-->"), [])
        for read, parts in ((claim.ANSWER.findall, ["<!-- answers 1"]), (claim.OLD_ANSWER.match, ["a", "#1"]),
                            (gate.NEEDS_REVIEW.search, ["<!-- sc-needs-review:v1 a -->  ", "<!-- sc-needs-review:v1 a"]),
                            (stale.CLOSES.findall, ["close ", "closes: ", "fixes #"]), (sync.MARK.search, ["<!-- task: "]),
                            (lambda text: stale.mentions({"title": "", "body": text}, 5), ["#5a", "/issues/5"])):
            for part in [*parts, " ", "a", "1"]:
                with self.subTest(part=part), time_limit(5):
                    for i in range(20):
                        read(parts[0] + part * (65536 // len(part)) + "x")

    def test_markers(self):
        def marks(text):
            return contributors.marked(gate.MARK, text)
        self.assertEqual(marks('a <!-- sc-review:v1 {"a": {}} --> b <!--sc-review:v1{"b":\n1}\n--> <!-- sc-review:v1 {} --'),
                         ['{"a": {}}', '{"b":\n1}'])
        self.assertEqual(marks("<!-- sc-review:v1 {a <!-- sc-review:v1 {b} --> c -->"), ["{a <!-- sc-review:v1 {b}"])
        self.assertEqual(marks("{} --> <!-- sc-review:v1 {"), [])
        self.assertEqual(marks(""), [])


if __name__ == "__main__":
    unittest.main()
