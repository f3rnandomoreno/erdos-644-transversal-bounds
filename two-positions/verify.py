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
    ],
    "Spreading": [
        "spreading",
        "6e9198417c4e5ad581a778b8730eff8fdb6a3ca4bca3cfbabdf1ee45bbc1e65d"
    ],
    "Triangle": [
        "live-contacts",
        "bf71f335bb00e71ca0c7c681c5a793dccf9478e18e25574ec6d7be35539b2797"
    ],
    "Contact": [
        "live-contacts",
        "eca7eea229ae49d95c2d394a77c203ee15bca8ce896a5550efca1c9ec680dc8d"
    ],
    "Cluster": [
        "live-contacts",
        "1fcc281cbe37ccbfb30d622f89d62cfb7db81e21c7def27e7aa50530ad6aaa26"
    ],
    "Reader": [
        "live-contacts",
        "228df5215e0a50affa01efba6ca68985450319ec145be3fdbc63286135e3feb0"
    ],
    "ThreeFamilies": [
        "live-contacts",
        "bec87718b5b62af46638b55c91456d6c18e71a62e242bbfb61447ca657bc0d3f"
    ],
    "FourRows": [
        "live-contacts",
        "246f61a14ff0ab4648c0cb74f94b80ad1ccee0f3d9cb5526211da1ee2981122c"
    ],
    "TraceBounds": [
        "live-contacts",
        "9f403e0d1283f9cb37c99590854c7f81492c0c2e18428f1bf3aaf38baa3e50c8"
    ],
    "GeneralCharge": [
        "live-contacts",
        "e5ce1eee97868456045e30c78dec43e0ff809b152b11dd5ce88c41d603dbe088"
    ],
    "SpreadRows": [
        "live-contacts",
        "12ce9866f879fbacdf1d8262025b839d860f0ec8621c70d8542b59420c885916"
    ],
    "LiveCuts": [
        "live-contacts",
        "d7591c34574bfe4ccc5bad8fb0f01aa6abb5be63228acb0269c9b540089f6a90"
    ],
    "TriplePrice": [
        "live-contacts",
        "67de4946a018e7f76bf813e9dee8f1fea44fcdc8eac35559e689f0edb3352f82"
    ],
    "FourCuts": [
        "live-contacts",
        "82c8e704bd65942703844fbed988d7d0776de3efca0d27e5f82378762f462485"
    ],
    "SpreadBridge": [
        "live-contacts",
        "9e2b144b1f4ed54f6c53a017e1b500924c60cc031318ae19b4e670ade1e5cd1f"
    ],
    "LiveMinimum": [
        "live-contacts",
        "98118f8425652a791575a10d56f5737df2b7c4c6ee56b02903ab4395a84bebf1"
    ],
    "ContactBridge": [
        "live-contacts",
        "e090eb6878b74ec928eb60e9a3b4bcc82c159bd8b12488bd8f58ae96e6a4196d"
    ],
    "Optimal": [
        "live-contacts",
        "cf6406e63aa42ac4bac04f7f28b3c35b4c280aaaf40c0439a1ed35e8dc8c28d7"
    ],
    "Partners": [
        "live-contacts",
        "823280dff56c585e2b2e4891efae8371115dacbf18a62c8b287ac24357803f72"
    ],
    "FiveCost": [
        "live-contacts",
        "3ef091106419c4de2bb3b2164dafe54beedfaee526cf2c3101b954626369fc61"
    ],
    "SplitVetos": [
        "live-contacts",
        "9830559b50aceba6f93399d2adbeb24aea52fa111dd9d8bd1d734d3040547f9e"
    ],
    "LiveGain": [
        "live-contacts",
        "7d3730bfec25abee2e6e44cdad828bf83d18403f7a358ac1d12fdd2a4ffbeac1"
    ],
    "UniversalGain": [
        "live-contacts",
        "fafb8d731eb62cc4a09d255de70f6838917cccf47bd6b255fcc3649f0c7220f8"
    ],
    "CommonBridge": [
        "live-contacts",
        "d0f0270c7ecc8a0bc31f877fd4c9df1f7a0450b9a7b36aa76b9f842ff7857cdb"
    ],
    "Simultaneous": [
        "live-contacts",
        "f8a49e12aaf4c7824288dcaf1a79bf3b3c140d34a54ca0e74619cfd28c335681"
    ],
    "PairPayment": [
        "live-contacts",
        "47144fa7ebc9509f78087298b52a5442047ed9e073aa1175232c4c6057dc0837"
    ],
    "PairBranch": [
        "live-contacts",
        "73e8f098dab2c9b98c9a2109ad4530a514900b0a33679aa944f9cb457eb2013c"
    ],
    "PairCluster": [
        "live-contacts",
        "ff1926e035319c3ddcdee7a350ed25b9b82c944a56234b33c679e814f91d1d02"
    ],
    "MinimumPair": [
        "live-contacts",
        "a8977d6ea40fddf81505d7d54e7efe8bc494c3f071d3ca7665ff80965e32fcd6"
    ],
    "PairAll": [
        "live-contacts",
        "089c2f9634ec6d136ea837a7aef76a20dc84774f050850a29dafca517c7ffca5"
    ]
}
local = [
    "BarrierModel",
    "BarrierSix",
    "BarrierLow",
    "BarrierOne",
    "BarrierThreshold",
    "BarrierStar",
    "BarrierSplit",
    "BarrierCount",
    "BarrierCost",
    "BarrierCuts",
    "BarrierSupport",
    "BarrierReader",
    "ModelWidth",
    "ModelContacts",
    "ModelPayment",
    "TrimModel",
    "TrimContacts",
    "TrimWidth",
    "PlasmaFrame",
    "LiveMass",
    "PlasmaStock",
    "PlasmaReply",
    "PlasmaReader",
    "TrimFrame",
    "TrimArea",
    "TrimRetention",
    "TrimReader",
    "TrimCuts",
    "TrimCross",
    "TrimJoint",
    "TrimLayer",
    "TrimTests",
    "CompleteBarrier",
    "TwoMasks",
    "FiveModel",
    "HighTransfer",
    "FiveIncidence",
    "FivePairs",
    "FiveDisjoint",
    "FiveFinal",
    "HighApply",
    "TrimLimits",
    "TrimSharp",
    "JointReader",
    "SevenCounts",
    "SevenEdges",
    "SevenFinal",
    "SevenWidth",
    "SevenSharp",
    "SevenMixed",
    "BaseArea",
    "BasePair",
    "BaseCount",
    "SevenShape",
    "SevenBoundary",
    "SevenReader",
    "JointFraction",
    "MaskParity",
    "MaskCost",
    "FixedReply",
    "FixedThreshold"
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
            if not proc.returncode or "error" not in proc.stdout or "omega" not in proc.stdout.lower():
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
        "BarrierCount",
        "BadIndex",
        "(index L x).card) ≤ 41*m :=",
        "(index L x).card) ≤ 40*m :="
    ],
    [
        "BarrierSupport",
        "BadCharge",
        "Z.card ≤ (F ∩ G).card ∧",
        "Z.card+1 ≤ (F ∩ G).card ∧"
    ],
    [
        "BarrierSupport",
        "BadRadius",
        "(radius : 9*r < 4*T)",
        "(radius : 9*r ≤ 4*T)"
    ],
    [
        "TrimModel",
        "BadTrim",
        "theorem good_exists (margin : 3*(10*m)+2 ≤ 4*T₀)",
        "theorem good_exists (margin : 2*(10*m) ≤ 4*T₀)"
    ],
    [
        "TrimFrame",
        "BadFrame",
        "2*T < (A ∪ B ∪ C).card := by",
        "2*T+1 < (A ∪ B ∪ C).card := by"
    ],
    [
        "SevenCounts",
        "BadMass",
        "3*m<s.Z.card ∧ 4*m<s.W.card ∧ 10*m<s.Z.card+s.W.card",
        "3*m<s.Z.card ∧ 4*m<s.W.card ∧ 11*m<s.Z.card+s.W.card"
    ],
    [
        "SevenShape",
        "BadBoundary",
        "(width : 3*m ≤ (M.X ∩ R i).card ∧ 3*m ≤ (M.Y ∩ R i).card)",
        "(width : m ≤ (M.X ∩ R i).card ∧ m ≤ (M.Y ∩ R i).card)"
    ],
    [
        "MaskCost",
        "BadResidue",
        "(if m%4=2 then 1 else 0) ≤ B",
        "(if m%4=0 then 1 else 0) ≤ B"
    ],
    [
        "FixedReply",
        "BadFeasibility",
        "fixedPrice (3*n) ≤ 23*n-1",
        "fixedPrice (3*n) ≤ 23*n-2"
    ]
]:
        data = (root / (target+".lean")).read_text()
        if data.count(old) != 1:
            raise SystemExit("missing or ambiguous mutation " + label)
        (root / (label+".lean")).write_text(data.replace(old,new))
        run(label, True)
print("All checks passed.", flush=True)
