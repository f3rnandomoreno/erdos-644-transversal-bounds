"""Compile the listed sources in an isolated directory and check each report."""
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
    "Pressure": [
        "pressure",
        "50dbec09be46b02d0ccdac1675cc69761ff449398b5b79d7551e4f95e31199d5"
    ]
}
local = [
    "TripleCharge",
    "StarBlock",
    "ThreeStars",
    "StarStart",
    "StarCapacity",
    "PrescribedStar",
    "Moves",
    "FlexBudget",
    "FlexMove",
    "BalancedStart",
    "FlexRoutes",
    "SharpCore",
    "SharpPair",
    "GeneralCenter",
    "SharpSlope",
    "AnchorCost",
    "SmallMinimum",
    "WeightPick",
    "WeightProfile",
    "WeightExterior",
    "WeightVeto",
    "WeightParameters",
    "WeightRound",
    "WeightFinite",
    "WeightLimit",
    "WeightBridge",
    "WeightSequence",
    "WeightSharpen",
    "WeightTangent",
    "RankSharp",
    "ChordOrder",
    "ChordSlope",
    "ChordMass",
    "ChordParameters",
    "ChordReply",
    "ChordCenter",
    "ChordBound",
    "ChordModulus",
    "ChordLimit",
    "ChordComparison",
    "RankFamily",
    "ShiftedChoice",
    "ShiftedPrice",
    "TwinPrice"
]
modules = list(shared) + local
if len(set(modules)) != len(modules):
    raise SystemExit("duplicate module in audit order")
shortcuts = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b")
allowed = re.compile(r"'[^']+' depends on axioms: \[propext, (?:Classical.choice, )?Quot.sound\]")
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
reports = []
with TemporaryDirectory() as temp:
    root = Path(temp)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp] + paths))
    def run(name, bad=False):
        proc = sp.run([lean, "-j2", "-DwarningAsError=true", "-o", name + ".olean",
                       name + ".lean"], cwd=root, env=env, text=True,
                      stdout=sp.PIPE, stderr=sp.STDOUT)
        if bad:
            if not proc.returncode or "error" not in proc.stdout or ("linarith" if name == "BadGain" else "omega") not in proc.stdout.lower():
                raise SystemExit("unexpected mutation result for " + name + "\n" + proc.stdout)
            print("Rejected", name, flush=True)
            return
        if proc.returncode:
            raise SystemExit(proc.stdout)
        lines = proc.stdout.splitlines()
        if (not lines and name not in ("Moves", "FiveModel")) or not all(allowed.fullmatch(line) for line in lines):
            raise SystemExit("unexpected output from " + name + "\n" + proc.stdout)
        reports.extend(lines)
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
        raise SystemExit("axiom reports changed")
    for name in local:
        sp.run(["leanchecker", "-v", name], cwd=root, env=env, check=True)
    for target, label, old, new in [
    [
        "TripleCharge",
        "BadTripleCount",
        "(quad R).card + T ≤ (K ∪ (P ∩ G)).card + ((P ∪ (G ∩ (A ∪ B ∪ C))) ∩ F).card",
        "(quad R).card + T + 1 ≤ (K ∪ (P ∩ G)).card + ((P ∪ (G ∩ (A ∪ B ∪ C))) ∩ F).card"
    ],
    [
        "PrescribedStar",
        "BadPrescribed",
        "4*T ≤ 3*k+2*t+3*w+2",
        "4*T ≤ 3*k+2*t+3*w+1"
    ],
    [
        "FlexBudget",
        "BadMove",
        "p+q+b ≤ i+w+a+h+l",
        "p+q+b+1 ≤ i+w+a+h+l"
    ],
    [
        "BalancedStart",
        "BadRounding",
        "3*k+2*t+2*w+1+e ≤ 4*T",
        "3*k+2*t+2*w+e ≤ 4*T"
    ],
    [
        "GeneralCenter",
        "BadCenter",
        "2*(G \\ F).card ≤ k+(F \\ Y).card+a+2*c+1",
        "2*(G \\ F).card ≤ k+(F \\ Y).card+a+2*c"
    ],
    [
        "SharpSlope",
        "BadSlope",
        "38*T+6*(quad R).card+2*(k-T-(A ∩ B).card) ≤ 33*k+7 ∨",
        "38*T+6*(quad R).card+2*(k-T-(A ∩ B).card) ≤ 33*k+6 ∨"
    ],
    [
        "SharpSlope",
        "BadSeven",
        "7*T+(quad R).card ≤ 6*k+1 ∨",
        "7*T+(quad R).card ≤ 6*k ∨"
    ],
    [
        "GeneralCenter",
        "BadIntersection",
        "(kd : K.card+T ≤ k) (kp : K ⊆ P)",
        "(kd : K.card+T ≤ k+1) (kp : K ⊆ P)"
    ],
    [
        "AnchorCost",
        "BadExterior",
        "8*T ≤ 6*k+4*t+5*w+2",
        "8*T ≤ 6*k+4*t+5*w+1"
    ],
    [
        "SmallMinimum",
        "BadPadded",
        "66*T+10*(quad R).card ≤ 57*k+9 ∨",
        "66*T+10*(quad R).card ≤ 57*k+8 ∨"
    ],
    [
        "WeightRound",
        "BadTolerance",
        "∃ η : ℕ, 0 < w + η ∧",
        "∃ η : ℕ, 1 < w + η ∧"
    ],
    [
        "RankSharp",
        "BadEquality",
        "57 * (4 * m + 1) + 9 := by",
        "57 * (4 * m + 1) + 8 := by"
    ],
    [
        "ChordParameters",
        "BadChord",
        "∃ η : ℕ, 0 < w + η",
        "∃ η : ℕ, 1 < w + η"
    ],
    [
        "ChordComparison",
        "BadGain",
        "y < 17 / 21",
        "y < 18 / 21"
    ],
    [
        "RankFamily",
        "BadLayer",
        "57*(4*m+1)+9 := by",
        "57*(4*m+1)+8 := by"
    ],
    [
        "TwinPrice",
        "BadPrice",
        "7*T+(quad R).card ≤ 6*k+1 ∨\n    82*T+14*(quad R).card ≤ 71*k+11 := by",
        "7*T+(quad R).card ≤ 6*k+1 ∨\n    82*T+14*(quad R).card ≤ 71*k+10 := by"
    ],
    [
        "ShiftedChoice",
        "BadExposure",
        "(F ∩ (P ∩ G)).card + (F \\ P).card ≤ u ∧",
        "(F ∩ (P ∩ G)).card + (F \\ P).card < u ∧"
    ]
]:
        data = (root / (target+".lean")).read_text()
        if data.count(old) != 1:
            raise SystemExit("missing or ambiguous mutation " + label)
        (root / (label+".lean")).write_text(data.replace(old,new))
        run(label, True)
print("All checks passed.", flush=True)
