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

    def build(self, *, version="v1", reuse=True, fail=False, fresh_only=False,
              flags=None, cache_group=""):
        called = set()

        def compile_one(cmd, folder):
            src = folder / cmd[-1]
            name = ".".join(src.relative_to(folder).with_suffix("").parts)
            if flags is None:
                self.assertEqual("-DwarningAsError=true" in cmd, not fresh_only)
            else:
                self.assertEqual(tuple(cmd[1:-3]), flags[name])
            called.add(name)
            for dep in lean_build.imports(src.read_text()):
                self.assertTrue((folder / (dep.replace(".", "/") + ".olean")).is_file())
            if fail and src.stem == "B":
                return "compilation failed"
            cmd[-2].write_bytes(src.read_bytes())
            return ""

        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            parser = argparse.ArgumentParser()
            lean_build.options(parser, fresh_only=fresh_only)
            args = parser.parse_args(["-j", "2"] + (["--reuse"] if reuse and not fresh_only else []))
            kwargs = {"flags": ("-j2",)} if fresh_only else {}
            if flags is not None:
                kwargs["flags"] = flags
            lean_build.compile_all(self.paths, Path(tmp), "lean", version, compile_one, args,
                                   cache_group=cache_group, **kwargs)
            for name, path in self.paths.items():
                self.assertEqual((Path(tmp) / (name.replace(".", "/") + ".olean")).read_bytes(), path.read_bytes())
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

    def test_nested_modules(self):
        self.paths["Left.A"] = self.root / "left.lean"
        self.paths["Right.A"] = self.root / "right.lean"
        self.paths["Left.A"].write_text("import B\n")
        self.paths["Right.A"].write_text("import C\n")
        self.paths["Both"] = self.root / "both.lean"
        self.paths["Both"].write_text("import Left.A -- use both\nimport Right.A\n")
        flags = {name: ("-j2",) for name in self.paths}
        self.assertEqual(self.build(flags=flags), set(self.paths))
        self.assertEqual(self.build(flags=flags), set())
        flags["Left.A"] = ("-j1", "-M", "1450")
        self.assertEqual(self.build(flags=flags), {"Left.A", "Both"})
        self.assertEqual(self.build(flags=flags, cache_group="fixed-target"), set(self.paths))
        self.assertEqual(self.build(flags=flags), set())
        self.paths["Left.A"].write_text("import Missing.A\n")
        with self.assertRaisesRegex(SystemExit, "imports in Left.A"):
            self.build(flags=flags)

    def test_import_format(self):
        for line in ["import A B", "public import A", " import A", "import A."]:
            with self.subTest(line=line), self.assertRaisesRegex(SystemExit, "Unsupported import"):
                lean_build.imports(line)

    def test_invalid_name(self):
        self.paths["../A"] = self.paths["A"]
        with self.assertRaisesRegex(SystemExit, "Invalid Lean module name"):
            self.build()

    def test_invalid_graph(self):
        self.paths["A"].write_text("import C\n")
        with self.assertRaisesRegex(SystemExit, "imports in A"):
            self.build()


if __name__ == "__main__":
    unittest.main()
