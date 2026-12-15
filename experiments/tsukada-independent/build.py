"""Serial source audit. Usage: python3 build.py CLONE ARCHIVE TOOLCHAIN EMPTY_DIR."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import subprocess as sp
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[2]
PIN = "c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0"
BASE = "2383660b3492d17202fb7bb29f25ed88eeb00b0e"
DIGEST = "a4fab24b3238a6d777e44f407b83247a0595a607baa7142dcf390007c9dad635"
REV = "5045d0056413266e57c625dcd7c365b10e377c52"


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def git(repo, *args):
    return sp.check_output(["git", "-C", repo, *args])


def digest(src):
    return sha256(b"".join(k.encode() + b" " + sha256(v).hexdigest().encode() +
                           b"\n" for k, v in sorted(src.items()))).hexdigest()


def verify(repo, archive):
    require(git(repo, "rev-parse", "HEAD").decode().strip() == PIN, "wrong revision")
    require(git(repo, "show", "HEAD:lean-toolchain").strip() ==
            b"leanprover/lean4:v4.34.1", "toolchain")
    meta = json.loads(git(ROOT, "show", BASE + ":research/scans/verified.json"))
    require((meta["revision"], meta["upstream_lean_sha256"]) == (PIN, DIGEST), "pin")
    files = {}
    for k in git(repo, "ls-tree", "-r", "--name-only", "HEAD").decode().splitlines():
        if k.endswith(".lean"):
            require(re.fullmatch(r"(?:\w+/)*\w+\.lean", k), k)
            files[k] = git(repo, "show", "HEAD:" + k)
            require(files[k] == (repo / k).read_bytes(), k)
    tar = {}
    with tarfile.open(archive) as f:
        for part in f:
            if part.name.endswith(".lean"):
                name = part.name.split("/", 1)[1]
                require(part.isfile() and name not in tar, part.name)
                tar[name] = f.extractfile(part).read()
    print("Git and archive", len(files), digest(files), flush=True)
    require(tar == files and len(files) == 175 and digest(files) == DIGEST, "source mismatch")
    return files


def main():
    repo, archive, tool, work = map(lambda p: Path(p).resolve(), sys.argv[1:])
    work.mkdir(exist_ok=False)
    files = verify(repo, archive)
    src, obj = work / "src", work / "obj"
    src.mkdir()
    obj.mkdir()
    env = dict(PATH=f"{tool}/bin:/usr/bin:/bin", LEAN_SYSROOT=str(tool),
               LEAN_PATH=str(obj), LEAN_NUM_THREADS="1", TMPDIR=str(work),
               HOME=str(work))
    lean = tool / "bin/lean"
    version = sp.check_output([lean, "--version"], env=env).decode()
    print(version, flush=True)
    require("version 4.34.1," in version and REV in version, version)
    plan = {}
    active = set()

    def add(mod, scope):
        if mod.split(".")[0] in {"Lean", "Init", "Std"}:
            return
        rel = mod.replace(".", "/") + ".lean"
        if scope == "scans" and not (ROOT / "research/scans" / rel).exists():
            scope = "formal" if mod in {"Search", "ScanJoin"} else "hom"
        require(mod not in active, "cycle " + mod)
        if mod in plan:
            require(plan[mod][0] == scope, "collision " + mod)
            return
        active.add(mod)
        if scope == "hom":
            body = files[rel]
        else:
            key = ("research/scans/" if scope == "scans" else "formal/") + rel
            body = git(ROOT, "show", BASE + ":" + key)
            require((ROOT / key).read_bytes() == body, key)
        for dep in re.findall(r"^import ([.\w]+)", body.decode(), re.M):
            add(dep, scope)
        active.remove(mod)
        plan[mod] = (scope, rel, body)

    for k in sorted(files):
        add(k[:-5].replace("/", "."), "hom")
    require(len(plan) == 175, "incomplete")
    add("ScanMachine", "scans")
    manifest = {scope + "/" + rel: body for scope, rel, body in plan.values()}
    print("combined", len(plan), digest(manifest), flush=True)
    (work / "plan").write_text("\n".join(manifest) + "\n")
    with (work / "compile.log").open("w") as out:
        for i, (name, (scope, rel, body)) in enumerate(plan.items(), 1):
            target = src / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(body)
            dest = (obj / rel).with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            opts = ["-Dlinter.deprecated=false"] if scope == "formal" else []
            print(i, name, file=out, flush=True)
            sp.run([lean, "-j1", "-M", "1600", *opts, "-o", dest, rel], cwd=src,
                   env=env, stdout=out, stderr=sp.STDOUT, check=True)
            require(dest.stat().st_size > 0, name)
            if i % 20 == 0 or i == len(plan):
                print(i, name, flush=True)
    require(all((src / rel).read_bytes() == body for _, rel, body in plan.values()), "drift")
    print("compile PASS")


if __name__ == "__main__":
    main()
