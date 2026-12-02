"""Check local Lean sources and the transcript of `lake env lean Audit.lean`."""

import os
from pathlib import Path
import re
import sys


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PRINT_COMMAND = re.compile(r"#print\s+axioms\s+([\w.]+)")
PRINT_RESULT = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])"
)


def check_local_sources(project):
    def fail_on_walk_error(error):
        raise error

    for directory, children, files in os.walk(project, onerror=fail_on_walk_error):
        if ".lake" in children:
            children.remove(".lake")
        for filename in files:
            if filename.endswith(".lean"):
                path = Path(directory, filename)
                for number, line in enumerate(path.read_text().splitlines(), start=1):
                    placeholder = re.search(r"\b(sorry|admit)\b", line)
                    if placeholder:
                        sys.exit(f"{path}:{number}: unfinished proof marker {placeholder[0]}")


def check_transcript(audit, transcript):
    names = []
    for line in audit.read_text().splitlines():
        command = line.partition("--")[0].strip()
        if command.startswith("#print"):
            match = PRINT_COMMAND.fullmatch(command)
            if not match:
                sys.exit(f"Unrecognized audit command in {audit}: {command}")
            names.append(match[1])
    if not names or len(set(names)) != len(names):
        sys.exit(f"{audit} must list a nonempty set of distinct declarations")

    lines = [line for line in transcript.read_text().splitlines() if line.strip()]
    if len(names) != len(lines):
        sys.exit(f"Expected {len(names)} audit records, received {len(lines)}")
    for name, line in zip(names, lines):
        result = PRINT_RESULT.fullmatch(line)
        if not result or result[1] != name:
            sys.exit(f"Expected an axiom report for {name}, received {line!r}")
        if result[2] is not None:
            axioms = {item.strip() for item in result[2].split(",")}
            if unexpected := axioms - ALLOWED_AXIOMS:
                sys.exit(f"{name} depends on unexpected axioms: {sorted(unexpected)}")
    print(f"Verified the axiom reports of all {len(names)} audited declarations.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 .github/check_lean_audit.py LEAN_TRANSCRIPT")
    project = Path(__file__).resolve().parents[1] / "lean"
    check_local_sources(project)
    check_transcript(project / "Audit.lean", Path(sys.argv[1]))
