"""Local regression checks for source snapshots, invalidation and failure propagation."""
import argparse
import contextlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import lean_build


class BuildTest(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.root = Path(root.name)
        mock = patch.object(lean_build, "__file__", str(self.root / "scripts/lean_build.py"))
        mock.start()
        self.addCleanup(mock.stop)
        self.paths = {n: self.root / (n + ".lean") for n in ["A", "B", "C", "Leaf"]}
        for n, dep in zip(self.paths, ["Init", "A", "B", "Init"]):
            self.paths[n].write_text("import " + dep + "\n")

    def build(self, *, version="v1", reuse=True, fail=False, fresh_only=False):
        called = set()

        def compile_one(cmd, folder):
            self.assertEqual("-DwarningAsError=true" in cmd, not fresh_only)
            src = folder / cmd[-1]
            called.add(src.stem)
            for dep in lean_build.imports(src.read_text()):
                self.assertTrue((folder / (dep + ".olean")).is_file())
            if fail and src.stem == "B":
                return "compilation failed"
            cmd[-2].write_bytes(src.read_bytes())
            return ""

        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            parser = argparse.ArgumentParser()
            lean_build.options(parser, fresh_only=fresh_only)
            args = parser.parse_args(["-j", "2"] + (["--reuse"] if reuse and not fresh_only else []))
            kwargs = {"flags": ("-j2",)} if fresh_only else {}
            lean_build.compile_all(self.paths, Path(tmp), "lean", version, compile_one, args, **kwargs)
            for name, path in self.paths.items():
                self.assertEqual((Path(tmp) / (name + ".olean")).read_bytes(), path.read_bytes())
        return called

    def test_dependencies(self):
        self.assertEqual(self.build(), set(self.paths))
        self.assertEqual(self.build(), set())
        self.paths["B"].write_text("import A\n-- changed\n")
        self.assertEqual(self.build(), {"B", "C"})
        self.assertEqual(self.build(reuse=False), set(self.paths))
        self.assertEqual(self.build(version="v2"), set(self.paths))

    def test_corruption_and_failure(self):
        self.build()
        (self.root / "work/lean-cache/B").write_bytes(b"truncated")
        with self.assertRaisesRegex(SystemExit, "compilation failed"):
            self.build(fail=True)
        self.assertEqual(self.build(), {"B"})

    def test_fresh_only(self):
        self.build()
        self.assertEqual(self.build(fresh_only=True), set(self.paths))
        self.assertEqual(self.build(), set())
        parser = argparse.ArgumentParser()
        lean_build.options(parser, fresh_only=True)
        for option in ["--reuse", "--edit"]:
            with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                parser.parse_args([option])

    def test_invalid_graph(self):
        self.paths["A"].write_text("import C\n")
        with self.assertRaisesRegex(SystemExit, "imports in A"):
            self.build()


if __name__ == "__main__":
    unittest.main()
