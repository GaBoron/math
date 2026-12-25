"""Discover changed research topics and execute their declared checks."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
RESERVED = {"docs", "test"}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT).decode("utf-8")


def topics():
    files = git("ls-files", "-z").split("\0")
    projects = {
        name.split("/")[0] for name in files
        if name.count("/") == 1
        and name.rsplit("/", 1)[1] in {"README.md", "verify.json"}
        and name.split("/")[0] not in RESERVED
        and not name.startswith(".")
    }
    return sorted(projects)


def contained(base, relative):
    target = (base / relative).resolve()
    if not target.is_relative_to(base) or not target.is_dir():
        raise ValueError(f"Invalid working directory: {relative}")
    return target


def config(project):
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", project):
        raise ValueError(f"Invalid topic name: {project}")
    path = contained(ROOT, project)
    manifest = path / "verify.json"
    data = json.loads(manifest.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or set(data) - {"lean", "steps"}:
        raise ValueError(f"Invalid configuration: {manifest}")
    lean = data.get("lean")
    if lean is not None:
        if not isinstance(lean, str):
            raise ValueError(f"Invalid Lean directory: {manifest}")
        lean_path = contained(path, lean)
        if not (lean_path / "lean-toolchain").is_file():
            raise ValueError(f"Missing lean-toolchain: {lean_path}")
    steps = data.get("steps")
    if not isinstance(steps, list) or not steps:
        raise ValueError(f"No verification steps: {manifest}")
    for step in steps:
        if not isinstance(step, dict) or set(step) - {
            "name", "cwd", "command", "expected_lines"
        }:
            raise ValueError(f"Invalid verification step: {manifest}")
        if not isinstance(step.get("name"), str) or not step["name"]:
            raise ValueError(f"Missing step name: {manifest}")
        cwd = step.get("cwd", ".")
        if not isinstance(cwd, str):
            raise ValueError(f"Invalid working directory: {manifest}")
        contained(path, cwd)
        command = step.get("command")
        if not isinstance(command, list) or not command or not all(
            isinstance(arg, str) and arg for arg in command
        ):
            raise ValueError(f"Invalid command: {manifest}")
        expected = step.get("expected_lines", [])
        if not isinstance(expected, list) or not all(
            isinstance(line, str) and line for line in expected
        ):
            raise ValueError(f"Invalid expected lines: {manifest}")
    return path, data


def select(base):
    projects = topics()
    # Missing/unavailable base (manual runs, first pushes, rewritten history)
    # must not produce a false green check.
    if not base or not re.fullmatch(r"[0-9a-f]{40}", base) or set(base) == {"0"}:
        return projects
    try:
        changed = git("diff", "--name-only", "-z", "--no-renames",
                      base, "HEAD", "--").split("\0")
    except subprocess.CalledProcessError:
        return projects
    if any(name.startswith(".github/") for name in changed):
        return projects
    touched = {name.split("/", 1)[0] for name in changed if name}
    return [name for name in projects if name in touched]


def matrix(base):
    result = []
    for project in select(base):
        _, data = config(project)
        lean = data.get("lean")
        result.append({"project": project, "lean": f"{project}/{lean}" if lean else ""})
    return result


def run(project):
    path, data = config(project)
    for step in data["steps"]:
        print(f"\n== {project}: {step['name']} ==", flush=True)
        cwd = contained(path, step.get("cwd", "."))
        expected = step.get("expected_lines", [])
        command = step["command"].copy()
        if command[0] in {"python", "python3"}:
            command[0] = sys.executable
        if expected:
            result = subprocess.run(command, cwd=cwd, check=False,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    text=True, encoding="utf-8", errors="replace")
            print(result.stdout, end="")
            result.check_returncode()
            missing = set(expected) - set(result.stdout.splitlines())
            if missing:
                raise RuntimeError(f"Missing expected verification output: {sorted(missing)}")
        else:
            subprocess.run(command, cwd=cwd, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    discover = sub.add_parser("select")
    discover.add_argument("--base", default="")
    execute = sub.add_parser("run")
    execute.add_argument("project")
    args = parser.parse_args()
    if args.mode == "run":
        run(args.project)
    else:
        selected = matrix(args.base)
        payload = json.dumps({"include": selected}, separators=(",", ":"))
        print(payload)
        if output := os.environ.get("GITHUB_OUTPUT"):
            with open(output, "a", encoding="utf-8") as file:
                file.write(f"matrix={payload}\n")
                file.write(f"has_projects={str(bool(selected)).lower()}\n")


if __name__ == "__main__":
    main()
