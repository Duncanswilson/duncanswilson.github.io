#!/usr/bin/env python3
"""Compile all local Lean modules, respecting their local import dependencies."""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parent
WRAPPER = ROOT / "lean-local.sh"
CACHE = ROOT / ".local-build"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def without_comments(text: str) -> str:
    """Remove nested Lean comments while preserving lines and string literals."""
    out: list[str] = []
    i, depth = 0, 0
    quoted = False
    while i < len(text):
        pair = text[i : i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < len(text):
                out.append(text[i + 1])
                i += 2
                continue
            if text[i] == '"':
                quoted = False
            i += 1
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            out.append(" " * (end - i))
            i = end
        else:
            quoted = text[i] == '"'
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out)


def imports(source: str) -> list[str]:
    result: list[str] = []
    # This project uses ordinary one-line Lean import declarations. Multiple
    # module names per declaration and public/meta imports are supported.
    for match in re.finditer(
        r"(?m)^\s*(?:(?:public|meta)\s+)*import[ \t]+([^\n]+)",
        without_comments(source),
    ):
        result.extend(match.group(1).split())
    return result


def discover() -> tuple[dict[str, Path], dict[str, list[str]], dict[str, str]]:
    modules: dict[str, Path] = {}
    hashes: dict[str, str] = {}
    for directory, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if not d.startswith("."))
        for filename in sorted(files):
            if not filename.endswith(".lean"):
                continue
            path = Path(directory) / filename
            module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            modules[module] = path
            hashes[module] = digest(path.read_bytes())
    if not modules:
        raise ValueError("no local .lean modules found")
    casefolded = {name.casefold(): name for name in modules}
    if len(casefolded) != len(modules):
        raise ValueError("module filenames differ only by letter case")
    namespaces = {name.split(".")[0] for name in modules}
    deps: dict[str, list[str]] = {}
    for name, path in modules.items():
        deps[name] = []
        for imported in imports(path.read_text(encoding="utf-8")):
            if imported in modules:
                deps[name].append(imported)
            elif imported.casefold() in casefolded:
                raise ValueError(
                    f"{name}: import {imported} has incorrect filename case; "
                    f"actual module is {casefolded[imported.casefold()]}"
                )
            elif imported.split(".")[0] in namespaces:
                raise ValueError(f"{name}: local import {imported} has no source file")
        deps[name] = sorted(set(deps[name]))
    return modules, deps, hashes


def topological_order(deps: dict[str, list[str]]) -> list[str]:
    pending = {name: len(children) for name, children in deps.items()}
    dependants: dict[str, list[str]] = {name: [] for name in deps}
    for name, children in deps.items():
        for child in children:
            dependants[child].append(name)
    ready = [name for name, count in pending.items() if count == 0]
    heapq.heapify(ready)
    ordered: list[str] = []
    while ready:
        name = heapq.heappop(ready)
        ordered.append(name)
        for parent in sorted(dependants[name]):
            pending[parent] -= 1
            if pending[parent] == 0:
                heapq.heappush(ready, parent)
    if len(ordered) != len(deps):
        raise ValueError("local import cycle involving: " + ", ".join(
            name for name, count in sorted(pending.items()) if count
        ))
    return ordered


def atomic_json(path: Path, value: object) -> None:
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--all", action="store_true", help="recompile every local source")
    mode.add_argument("--incremental", action="store_true", help="reuse verified unchanged outputs (default)")
    parser.add_argument("--plan", action="store_true", help="list dependency order without compiling or writing files")
    parser.add_argument("--log", type=Path, help="aggregate validation log (default: .local-build/latest.log)")
    args = parser.parse_args()
    try:
        modules, deps, source_hashes = discover()
        order = topological_order(deps)
    except (OSError, UnicodeError, ValueError) as exc:
        parser.error(str(exc))
    if args.plan:
        for index, name in enumerate(order, 1):
            print(f"{index:02d} {name}" + (" <- " + ", ".join(deps[name]) if deps[name] else ""))
        print(f"{len(order)} local modules; no compiler invoked.")
        return 0

    CACHE.mkdir(exist_ok=True)
    with (CACHE / "build.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            parser.error("another local helper build is already running")
        logs = CACHE / "logs"
        logs.mkdir(exist_ok=True)
        state_path = CACHE / "state.json"
        try:
            state = json.loads(state_path.read_text())
        except (OSError, ValueError):
            state = {}
        version = subprocess.run([str(WRAPPER), "--version"], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if version.returncode:
            print(version.stdout, file=sys.stderr)
            return version.returncode
        environment = {
            "compiler": version.stdout.strip(),
            "wrapper": digest(WRAPPER.read_bytes()),
            "helper": digest(Path(__file__).read_bytes()),
            "overrides": {key: os.environ.get(key, "") for key in
                          ["SSE_LEAN_BIN", "SSE_MATHLIB_PROJECT", "LEAN_PATH"]},
            "pins": {name: digest((ROOT / name).read_bytes()) for name in
                     ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]},
        }
        base = digest(json.dumps(environment, sort_keys=True).encode())
        signatures: dict[str, str] = {}
        for name in order:
            signatures[name] = digest(json.dumps(
                [base, source_hashes[name], [(d, signatures[d]) for d in deps[name]]]
            ).encode())
        log_path = (args.log or CACHE / "latest.log").resolve()
        log_path.parent.mkdir(parents=True, exist_ok=True)
        started = time.monotonic()
        built = skipped = 0
        with log_path.open("w", encoding="utf-8") as aggregate:
            def report(message: str) -> None:
                print(message, flush=True)
                aggregate.write(message + "\n")
                aggregate.flush()

            report(f"Lean validation: {len(order)} local modules, sequential, "
                   + ("full rebuild" if args.all else "incremental"))
            report(version.stdout.strip())
            for index, name in enumerate(order, 1):
                source = modules[name]
                output = source.with_suffix(".olean")
                cached = state.get(name, {})
                reusable = (
                    not args.all and cached.get("signature") == signatures[name]
                    and output.exists() and cached.get("output_sha256") == digest(output.read_bytes())
                )
                if reusable:
                    skipped += 1
                    report(f"[{index:02d}/{len(order)}] CACHED {name}")
                    continue
                state.pop(name, None)
                atomic_json(state_path, state)
                report(f"[{index:02d}/{len(order)}] CHECK {name}")
                module_log = logs / (name + ".log")
                fd, temporary_name = tempfile.mkstemp(prefix=".build-", suffix=".olean", dir=source.parent)
                os.close(fd)
                temporary = Path(temporary_name)
                try:
                    with module_log.open("w", encoding="utf-8") as details:
                        process = subprocess.run(
                            [str(WRAPPER), "-o", str(temporary.relative_to(ROOT)), str(source.relative_to(ROOT))],
                            cwd=ROOT, text=True, stdout=details, stderr=subprocess.STDOUT,
                        )
                    diagnostics = module_log.read_text(encoding="utf-8")
                    if diagnostics:
                        aggregate.write(diagnostics)
                        if not diagnostics.endswith("\n"):
                            aggregate.write("\n")
                        aggregate.flush()
                    if process.returncode:
                        if diagnostics:
                            print(diagnostics, end="" if diagnostics.endswith("\n") else "\n", flush=True)
                        report(f"FAILED {name}; compiler exit {process.returncode}; details: {module_log}")
                        return process.returncode if process.returncode > 0 else 1
                    if digest(source.read_bytes()) != source_hashes[name]:
                        report(f"FAILED {name}: source changed during compilation; run again after editing finishes.")
                        return 1
                    temporary.replace(output)
                    state[name] = {"signature": signatures[name], "output_sha256": digest(output.read_bytes())}
                    atomic_json(state_path, state)
                    built += 1
                    report(f"[{index:02d}/{len(order)}] PASS {name}")
                finally:
                    temporary.unlink(missing_ok=True)
            changed = [name for name in order if digest(modules[name].read_bytes()) != source_hashes[name]]
            if changed:
                report("FAILED: sources changed during the build: " + ", ".join(changed))
                return 1
            report(f"PASS: all {len(order)} modules validated; {built} compiled, {skipped} cached; "
                   f"{time.monotonic() - started:.1f}s.")
            report(f"Validation log: {log_path}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except KeyboardInterrupt:
        print("Build interrupted; completed module results remain available.", file=sys.stderr)
        raise SystemExit(130)
