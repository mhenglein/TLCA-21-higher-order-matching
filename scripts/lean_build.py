"""Compile independent imports in parallel. Only explicitly requested local builds reuse objects."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import platform
import re
import tempfile


def options(parser, *, fresh_only=False):
    parser.add_argument("-j", "--jobs", type=int, default=min(4, os.cpu_count() or 1),
                        help="parallel Lean processes (default up to 4, each with two threads)")
    if fresh_only:
        parser.set_defaults(reuse=False, edit=False)
        return
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reuse", action="store_true",
                      help="reuse trusted local objects, still audit and replay")
    mode.add_argument("--edit", action="store_true",
                      help="incremental build and audit for edits, skip fresh replay and reports")


MODULE = r"\w+(?:\.\w+)*"


def imports(source):
    # These projects use one module per import. Do not silently drop a
    # dependency from the object key when an import line changes format.
    deps = []
    for line in re.findall(r"^[ \t]*(?:(?:public|meta|private|all)[ \t]+)*import\b.*$", source, re.M):
        match = re.fullmatch(r"import (" + MODULE + r")\s*(?:--.*)?", line)
        if not match:
            raise SystemExit("Unsupported import: " + line)
        if match[1] != "Init":
            deps.append(match[1])
    return deps


def compile_all(paths, folder, lean, version, run, args, *, flags=("-j2", "-DwarningAsError=true"),
                cache_group=""):
    """Use an isolated output directory even when reading a trusted local cache."""
    if args.jobs < 1:
        raise SystemExit("--jobs must be positive")
    cache = Path(__file__).resolve().parents[1] / "work" / "lean-cache" / cache_group
    reuse = args.reuse or args.edit
    if reuse:
        cache.mkdir(parents=True, exist_ok=True)
    platform_key = version, platform.system(), platform.machine()
    dependencies, keys, sources, options = {}, {}, {}, {}
    for name, path in paths.items():
        data = path.read_bytes()
        # Compile exactly the source snapshot used to derive the cache key.
        if not re.fullmatch(MODULE, name):
            raise SystemExit("Invalid Lean module name: " + name)
        rel = Path(*name.split(".")).with_suffix(".lean")
        sources[name] = rel
        (folder / rel).parent.mkdir(parents=True, exist_ok=True)
        (folder / rel).write_bytes(data)
        deps = imports(data.decode())
        if not set(deps) <= keys.keys():
            raise SystemExit("Missing or out-of-order imports in " + name)
        dependencies[name] = deps
        options[name] = flags[name] if isinstance(flags, dict) else flags
        tool = repr((*platform_key, options[name])).encode()
        key = sha256(tool + b"\0" + name.encode() + b"\0" + sha256(data).digest())
        for dep in deps:
            key.update(keys[dep])
        keys[name] = key.digest()

    def build(name):
        dest = folder / sources[name].with_suffix(".olean")
        entry = cache / name
        key = keys[name]
        if reuse and entry.is_file():
            record = entry.read_bytes()
            blob = record[32:]
            if record[:32] == sha256(key + blob).digest():
                dest.write_bytes(blob)
                return 1
        result = run([lean, *options[name], "-o", dest, str(sources[name])], folder)
        if result:
            raise SystemExit("Unexpected output from " + name + ": " + result)
        if reuse:
            blob = dest.read_bytes()
            with tempfile.NamedTemporaryFile(dir=cache, delete=False) as tmp:
                tmp.write(sha256(key + blob).digest())
                tmp.write(blob)
            os.replace(tmp.name, entry)
        return 0

    graph = TopologicalSorter(dependencies)
    graph.prepare()
    pending, reused, done = {}, 0, 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                pending[pool.submit(build, name)] = name
            for task in wait(pending, return_when=FIRST_COMPLETED).done:
                name = pending.pop(task)
                reused += task.result()
                graph.done(name)
                done += 1
                if done % 25 == 0 or done == len(paths):
                    print(f"{done}/{len(paths)} modules, {done-reused} compiled, {reused} reused",
                          flush=True)
