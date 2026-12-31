"""Replay the proof from sources in a fresh directory, including negative tests."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
lean = os.environ.get("LEAN_BIN", "lean")
version = sp.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
if "4.36.0" not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    raise SystemExit("use Lean 4.36.0 at the pinned revision")
shared = {
    "Pressure": ("pressure", "50dbec09be46b02d0ccdac1675cc69761ff449398b5b79d7551e4f95e31199d5"),
    "Spreading": ("spreading", "6e9198417c4e5ad581a778b8730eff8fdb6a3ca4bca3cfbabdf1ee45bbc1e65d"),
}
local = ["Triangle","Contact","Cluster","Reader","ThreeFamilies","FourRows","TraceBounds","GeneralCharge","SpreadRows","LiveCuts","TriplePrice","FourCuts","SpreadBridge","LiveMinimum","ContactBridge","Optimal","Partners","FiveCost","SplitVetos","LiveGain","UniversalGain","CommonBridge","Simultaneous","PairPayment","PairBranch","PairCluster","MinimumPair","PairAll"]
modules = list(shared) + local
if len(set(modules)) != len(modules):
    raise SystemExit('duplicate module in audit order')
reports = []
shortcuts = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b")
allowed = re.compile(r"'[^']+' depends on axioms: \[propext, (?:Classical.choice, )?Quot.sound\]")
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
with TemporaryDirectory() as temp:
    root = Path(temp)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp] + paths))
    def run(name, bad=False):
        proc = sp.run([lean, "-j2", "-DwarningAsError=true", "-o", name + ".olean",
                       name + ".lean"], cwd=root, env=env, text=True,
                      stdout=sp.PIPE, stderr=sp.STDOUT)
        if bad:
            if not proc.returncode or "error" not in proc.stdout or "omega" not in proc.stdout.lower():
                raise SystemExit("mutation accepted or rejected for an unexpected reason\n"+proc.stdout)
            print("Rejected", name, flush=True)
            return
        if proc.returncode:
            raise SystemExit(proc.stdout)
        lines = proc.stdout.splitlines()
        if not lines or not all(allowed.fullmatch(line) for line in lines):
            raise SystemExit("unexpected output\n" + proc.stdout)
        if name == "Pressure":
            expected = (here.parent / "pressure" / "axioms.txt").read_text().splitlines()
        elif name == "Spreading":
            report = here.parent / "spreading" / "axioms.txt"
            expected = [s for s in report.read_text().splitlines() if s.startswith(("'"+name+".", "'_private."+name+"."))]
        else:
            reports.extend(lines)
            expected = lines
        if lines != expected:
            raise SystemExit("axiom reports changed\n" + proc.stdout)
        print(name, len(lines), "standard-axiom reports", flush=True)

    for name in modules:
        src = (here.parent / shared[name][0] if name in shared else here) / (name + ".lean")
        if name in shared and hashlib.sha256(src.read_bytes()).hexdigest() != shared[name][1]:
            raise SystemExit("unexpected dependency " + name)
        if shortcuts.search(src.read_text()):
            raise SystemExit("unexpected shortcut in " + name)
        shutil.copyfile(src, root / src.name)
        run(name)
    if reports != (here / "axioms.txt").read_text().splitlines():
        raise SystemExit("local axiom reports changed")
    for name in local:
        sp.run(["leanchecker", "-v", name], cwd=root, env=env, check=True)
    for target, label, old, new in [
        ("Contact", "OneExtraDistinct", "k < 180*(reached R (vivos H P)).card",
         "k < 179*(reached R (vivos H P)).card"),
        ("Cluster", "SmallerVeto", "(7*k+9)/10", "(699*k+999)/1000"),
        ("LiveCuts", "LargerSupport", "3*m+1 ≤ (side K Z).card", "3*m+2 ≤ (side K Z).card"),
        ("ContactBridge", "StrongerExterior", "5*T < 6*w + 9*a", "5*T < 6*w + 8*a"),
        ("Simultaneous", "EarlierGain", "r/4+2 ≤ q", "r/4+1 ≤ q"),
        ("PairAll", "MoreResistance", "k/36 ≤ r ∧", "k/35 ≤ r ∧"),
        ("Partners", "LargerTrace", "T + m < 2*X.card", "T + m + 1 < 2*X.card"),
    ]:
        data = (root / (target+".lean")).read_text()
        if data.count(old) != (2 if label == "SmallerVeto" else 1):
            raise SystemExit("missing or ambiguous mutation " + label)
        (root / (label+".lean")).write_text(data.replace(old,new))
        run(label, True)
print("All checks passed.")
