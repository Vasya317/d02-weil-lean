"""Rebuild D02 and replay its modules with this package's pinned Lean toolchain."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess


PILOT = Path(__file__).resolve().parent
BUILD = PILOT / ".build" / "d02"


def run(command, *, env=None, source=None):
    argv = [str(argument) for argument in command]
    result = subprocess.run(
        argv,
        cwd=PILOT,
        env=env,
        input=source,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
    )
    if result.returncode:
        raise RuntimeError(f"{subprocess.list2cmdline(argv)}\n"
                           f"{result.stdout}{result.stderr}")
    return result.stdout


def roots(git):
    manifest = json.loads((PILOT / "lake-manifest.json").read_bytes())
    packages = PILOT / manifest["packagesDir"]
    result = {}
    for package in manifest["packages"]:
        source = packages / package["name"]
        revision = run([git, "-C", source, "rev-parse", "HEAD"]).strip()
        if revision != package["rev"]:
            raise RuntimeError(f"{source}: expected {package['rev']}, found {revision}")
        result[source] = source / ".lake" / "build" / "lib" / "lean"
    # The dependency roots live inside this package. Match them before the outer root.
    result[PILOT] = BUILD
    return result


def artifact(source, directories):
    for root, output in directories.items():
        if source.is_relative_to(root):
            return output / source.relative_to(root).with_suffix(".olean"), root
    raise RuntimeError(f"source is outside the pinned roots: {source}")


def dependencies(targets, lean, env, directories, sysroot):
    graph = {}

    def visit(source):
        if source.is_relative_to(sysroot):
            return
        if source in graph:
            return
        output, root = artifact(source, directories)
        if root != PILOT and output.is_file():
            return
        imported = run([lean, "--src-deps", source], env=env)
        children = {Path(line).resolve() for line in imported.splitlines() if line}
        graph[source] = children
        for child in sorted(children):
            visit(child)

    for source in targets:
        visit(source)
    return {source: children & graph.keys() for source, children in graph.items()}


def build(graph, lean, env, directories, workers):
    def compile_source(source):
        output, root = artifact(source, directories)
        output.parent.mkdir(parents=True, exist_ok=True)
        flags = []
        if root == PILOT:
            flags = ["-DwarningAsError=true"]
        elif root.name == "mathlib":
            # Match the elaboration options in Mathlib's pinned lakefile.
            flags = ["-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]
        messages = run([lean, f"--root={root}", "--trust=0", "-j", "1",
                        *flags, "-o", output, source], env=env)
        if messages.strip():
            print(messages.rstrip(), flush=True)
        print(f"Compiled {source.relative_to(root)}", flush=True)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        while graph:
            ready = sorted(source for source, imports in graph.items() if not imports)
            if not ready:
                raise RuntimeError("Lean module dependency cycle")
            list(pool.map(compile_source, ready))
            for source in ready:
                graph.pop(source)
            for imports in graph.values():
                imports.difference_update(ready)


def replay(module, lean, env):
    source = f"""import LeanChecker
import {module}

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{module}
    | throwError "cannot locate module {module}"
  for (name, info) in env.constants.toList do
    if env.getModuleIdxFor? name == some idx then
      if let .axiomInfo _ := info then
        throwError "unexpected axiom {{name}}"
      for axiomName in ← Lean.collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
          throwError "{{name}} uses unexpected axiom {{axiomName}}"

#eval do
  Lean.initSearchPath (← Lean.findSysroot)
  replayFromImports `{module}
  IO.println "Kernel replay PASS {module}"
"""
    print(run([lean, "--stdin", "--trust=0", "-j", "1"], env=env, source=source).strip(),
          flush=True)


def check_example(source, lean, env):
    run([lean, f"--root={PILOT}", "--trust=0", "-DwarningAsError=true", "-j", "1", source], env=env)
    print(f"Example PASS {source.relative_to(PILOT)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    version = (PILOT / "lean-toolchain").read_text(encoding="utf-8").strip().rsplit(":v", 1)[1]
    parser.add_argument("--lean-bin", type=Path,
                        help="Directory containing the pinned Lean binary (default: lean on PATH)")
    parser.add_argument("--git", default="git")
    parser.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1))
    parser.add_argument("--dependency", action="append", default=[],
                        help="Build this pinned dependency module instead of building D02")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    executable = "lean.exe" if os.name == "nt" else "lean"
    lean = args.lean_bin.resolve() / executable if args.lean_bin else executable
    if run([lean, "--short-version"]).strip() != version:
        raise RuntimeError(f"{lean} does not match the pinned Lean version {version}")
    sysroot = Path(run([lean, "--print-prefix"]).strip()).resolve()
    directories = roots(args.git)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, directories.values())),
               LEAN_SRC_PATH=os.pathsep.join(map(str, directories)))
    if args.lean_bin:
        env["PATH"] = os.pathsep.join([str(args.lean_bin.resolve()), env.get("PATH", "")])
    targets = [PILOT / "D02Weil.lean", *sorted((PILOT / "D02Weil").glob("*.lean"))]
    if args.dependency:
        targets = []
        for module in args.dependency:
            if not re.fullmatch(r"[A-Za-z_][\w]*(?:\.[A-Za-z_][\w]*)*", module):
                parser.error(f"expected a Lean module name, got {module!r}")
            relative = Path(*module.split(".")).with_suffix(".lean")
            candidates = [root / relative for root in directories if (root / relative).is_file()]
            if len(candidates) != 1:
                raise RuntimeError(f"module does not have one pinned source: {module}")
            targets.append(candidates[0])
    graph = dependencies(targets, lean, env, directories, sysroot)
    build(graph, lean, env, directories, args.jobs)
    if not args.dependency:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            examples = [pool.submit(check_example, source, lean, env)
                        for source in sorted((PILOT / "examples").glob("*.lean"))]
            names = (".".join(source.relative_to(PILOT).with_suffix("").parts) for source in targets)
            list(pool.map(lambda module: replay(module, lean, env), names))
            for example in examples:
                example.result()


if __name__ == "__main__":
    main()
