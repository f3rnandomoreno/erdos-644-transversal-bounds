"""Compile from source in an isolated folder and replay each local module."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import shutil
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else here.parent
shared = {
    "Pressure": ("pressure", "50dbec09be46b02d0ccdac1675cc69761ff449398b5b79d7551e4f95e31199d5"),
    "Spreading": ("spreading", "6e9198417c4e5ad581a778b8730eff8fdb6a3ca4bca3cfbabdf1ee45bbc1e65d"),
    "StrictTriple": ("confinement", "76e8315dc085d064c4847886f2a63c53719828a4a6dea6fcbcfcb4b5390af489"),
    "PairGap": ("confinement", "c2fa16fdc3d3149117c8ec15c4f147e1b4b21f71295480da1f8532022660596e"),
    "Confinement": ("confinement", "aa7087c1e074d7fe13210e334a6a4b457fa001edf8f4b1e67d71252ef78fe8b3"),
    "Balanced": ("confinement", "df4ef388d976db6cdfb9ed4059df832cd7b3b134edb51d6994d689281f5b3d1d"),
    "StarBlock": ("centered-replies", "57fbacedee3bcb508472a45e71a4310dbda62f7ab13f7d19914c111d26434d52"),
    "ThreeStars": ("centered-replies", "5bcec3273e03a1a943461a0b4e965162b24e1c7b1b5b2e78e4ca2c98b3f8bc26"),
    "Moves": ("centered-replies", "13d8ec22ee7d9f955eb3c760552b0c0c6af6b3e8f1e5ec80696984976f229c4e"),
    "FlexRoutes": ("centered-replies", "3b3bd977caf4a7d631523af01a15d9907607a3deb607de1117517f2c1e668a26"),
    "BalancedStart": ("centered-replies", "1603337e449166a38acefcd68564dfca5444ccc6bd95b63de5a2bc86f3629eca"),
    "FlexBudget": ("centered-replies", "2884a9fbbf3f96c367e54310331567f7be73560f28ccc0b568aa29b02f1db118"),
    "FlexMove": ("centered-replies", "35ea363f355020dfea969979fad9f686131f92b2205a3cd21d60aff76059f430"),
    "SharpCore": ("centered-replies", "4c5c3ce328a94e04845353b0e9d4ed590e9c05d9be635c8d77263fef9306d283"),
    "SharpPair": ("centered-replies", "d239eb7d2ea864b0b462f7adaed03ae7f2ed2db6b609ca88492ffee8980bccc8"),
    "RankSharp": ("centered-replies", "838174357721ce23c1d1b78147e0431197c22cb73f3784f87747e6f7e21ee2b3"),
    "BarrierModel": ("two-positions", "2da11b026db32a7c4b825c4051e7b479b99a31ed756fe9dc3823565f6fb00a99"),
}
local = ["ExteriorTest","ExteriorScale","ExteriorReader","ExteriorVeto","ExteriorTrace","ExteriorCut","ExteriorWitness","ExteriorCounter","ExteriorExample","ExteriorModel","ExteriorMiddle","ExteriorSplit","ExteriorFour","SharedTrace","SharedBudget","SharedQuartet","ExteriorMixed","ExteriorFinal","ProjectionRange","ProjectionParameters","ProjectionDensity","ProjectionPick","ProjectionSites","ProjectionFibres","ProjectionShatter","ProjectionProof","ProjectionLift","ProjectionCost","ProjectionResistance","ProjectionCorollaries","ProjectionSupport","ProjectionGrowth","ProjectionIteration","ProjectionQuartet"]
lean = os.environ.get("LEAN_BIN", "lean")
version = sp.check_output([lean, "--version"], text=True).strip()
if "4.36.0" not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    raise SystemExit("use Lean 4.36.0 at the pinned revision")
print(version, flush=True)
shortcuts = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b")
allowed = re.compile(r"'[^']+' depends on axioms: \[propext, (?:Classical.choice, )?Quot.sound\]")
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p and Path(p).resolve() != here]
reports = []
with TemporaryDirectory(dir=here) as folder:
    root = Path(folder)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(root)] + paths))

    def run(name, bad=False):
        result = sp.run([lean, "-j2", "-DwarningAsError=true", "-o", name + ".olean",
                         name + ".lean"], cwd=root, env=env, text=True,
                        stdout=sp.PIPE, stderr=sp.STDOUT)
        if bad:
            if not result.returncode or "omega" not in result.stdout.lower() or "error" not in result.stdout:
                raise SystemExit("unexpected mutation result in " + name + "\n" + result.stdout)
            print("Rejected", name, flush=True)
            return
        if result.returncode:
            raise SystemExit(result.stdout)
        lines = result.stdout.splitlines()
        if (not lines and name != "Moves") or not all(allowed.fullmatch(line) for line in lines):
            raise SystemExit("unexpected output in " + name + "\n" + result.stdout)
        if name in local:
            reports.extend(lines)
        print(name, len(lines), "standard dependency reports", flush=True)

    for name in list(shared) + local:
        source = (repo / shared[name][0] if name in shared else here) / (name + ".lean")
        if name in shared and hashlib.sha256(source.read_bytes()).hexdigest() != shared[name][1]:
            raise SystemExit("unexpected shared source " + name)
        if shortcuts.search(source.read_text()):
            raise SystemExit("unexpected shortcut in " + name)
        shutil.copyfile(source, root / source.name)
        run(name)
    if reports != (here / "axioms.txt").read_text().splitlines():
        raise SystemExit("changed declaration list")
    for name in local:
        sp.run(["leanchecker", "-v", name], cwd=root, env=env, check=True)
    for name, label, old, new in [
        ("ExteriorTest", "LowDouble", "2 * T + (A ∩ G).card ≤ 2 * k + e := by",
         "2 * T + (A ∩ G).card + 1 ≤ 2 * k + e := by"),
        ("ExteriorScale", "NoBoundary", "9 * e + 2 * h ∨", "9 * e + h ∨"),
        ("ExteriorVeto", "FreeUnit", "large : 12 ≤ m", "large : 11 ≤ m"),
        ("ExteriorReader", "FailAtOne", "large : 2 ≤ k", "large : 1 ≤ k"),
        ("ExteriorCut", "CheaperOutside", "p + 8 * e + 2 * h ∨", "p + 7 * e + 2 * h ∨"),
        ("ExteriorTrace", "LowerContact", "2 * T + (U ∩ V).card ≤ 2 * k + e := by",
         "2 * T + (U ∩ V).card + 1 ≤ 2 * k + e := by"),
        ("ExteriorCounter", "ExtraResistance", "18 * (F", "17 * (F"),
        ("ExteriorMiddle", "DropRounding", "4 * e + 1 := by", "4 * e := by"),
        ("ExteriorSplit", "ExtraPoint", "2 * T < k + (k + 1) / 2 + c + (Z \\ Y).card + ((A",
         "2 * T + 1 < k + (k + 1) / 2 + c + (Z \\ Y).card + ((A"),
        ("ExteriorFour", "StrongerPrice", "71 * T + 9 < 23 * N + 13 * k ∨",
         "71 * T + 10 < 23 * N + 13 * k ∨"),
        ("SharedTrace", "IntervalEndpoint", "2 * m + r < 2 * a", "2 * m + r ≤ 2 * a"),
        ("SharedBudget", "WiderVeto", "cost : T + Z.card ≤ k", "cost : T + Z.card ≤ k + 1"),
        ("SharedQuartet", "CheaperQuartet", "29 * T ≤ 6 * k", "29 * T + 1 ≤ 6 * k"),
        ("ExteriorMixed", "ThirdUnit", "8 * T + 2 ≤ 6 * k", "8 * T + 3 ≤ 6 * k"),
        ("ExteriorFinal", "DetectAtEleven", "large : 12 ≤ m", "large : 11 ≤ m"),
        ("ExteriorFinal", "ThirdAnchorUnit", "8 * T + 2 ≤ 6 * k + 3 * c + 3 * r", "8 * T + 3 ≤ 6 * k + 3 * c + 3 * r"),
        ["ProjectionRange","TooSmall","10*r ≤ M","9*r ≤ M"],
        ["ProjectionLift","MoreStrict","4*T+1 ≤ 3*k+C+4*e","4*T+2 ≤ 3*k+C+4*e"],
        ["ProjectionCost","PriceCut","k+41*C+40*e ≤ 4*t","k+40*C+40*e ≤ 4*t"],
        ["ProjectionResistance","LargeBudget","35*r+31*c+9*L ≤ 2*k","34*r+31*c+9*L ≤ 2*k"],
        ["ProjectionCorollaries","TooWide","L < c+6*(F","L < c+5*(F"],
        ["ProjectionSupport","ExtraUnit","4*Z.card + 32*N ≤ 58*k+9","4*Z.card + 32*N ≤ 58*k+20"],
        ["ProjectionFibres","ShortFibre","(nd : D+b+i=l+r)","(nd : D+b+i=l+r+1)"],
        ["ProjectionShatter","ExtraPointInQ","(qc : Q.card = l-i)","(qc : Q.card = l-i+1)"],
        ["ProjectionGrowth","FasterStep","4*gap k T L (Y ∪ G) ≤","5*gap k T L (Y ∪ G) ≤"],
        ["ProjectionQuartet","HigherUnion","44*T+5 ≤ 12*k+12*(A","44*T+6 ≤ 12*k+12*(A"]
    ]:
        body = (root / (name + ".lean")).read_text()
        if label == "HigherUnion":
            # Keep the definitional unfolding in the proof identical to the new target.
            companion = "44*T+5 ≤ 12*k+12*(Y ∪ E)"
            if body.count(companion) != 1:
                raise SystemExit("changed unfolding in " + name)
            body = body.replace(companion, "44*T+6 ≤ 12*k+12*(Y ∪ E)")
        if body.count(old) != 1:
            raise SystemExit("changed mutation point in " + name)
        (root / (label + ".lean")).write_text(body.replace(old, new))
        run(label, bad=True)
print("All checks passed.", flush=True)
