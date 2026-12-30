"""Replay a single-file Lean certificate in an environment with Mathlib."""
import os, re, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory

lean = os.environ.get("LEAN_BIN", "lean")
src, = Path(".").glob("*.lean")
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version)
if "4.36.0" not in version:
    sys.exit("Use Lean 4.36.0")
data = src.read_text()
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", data):
    sys.exit("Unexpected proof shortcut")
log = subprocess.check_output([lean, "-j2", str(src)], text=True, stderr=subprocess.STDOUT)
expected = Path("axioms.txt").read_text()
if log != expected or not log.strip() or any(
    not re.fullmatch(r"'[^']+' depends on axioms: \[propext, (?:Classical.choice, )?Quot.sound\]", l)
    for l in log.splitlines()
):
    sys.exit("Unexpected diagnostics or dependencies\n" + log)
print(len(log.splitlines()), "axiom checks passed")
with TemporaryDirectory() as work:
    bad = Path(work) / "Invalid.lean"
    bad.write_text(data.replace("8*f ≤ 2*h*k", "1*f ≤ 2*h*k", 1))
    if bad.read_text() == data:
        sys.exit("Mutation missing")
    result = subprocess.run([lean, "-j2", str(bad)], text=True, capture_output=True)
    if not result.returncode or "error" not in result.stdout + result.stderr:
        sys.exit("Expected a Lean error for weakened hypothesis")
print("Weakened hypothesis rejected by this proof")

subprocess.run([sys.executable, "-B", "counts.py"], check=True)
