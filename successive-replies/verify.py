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
    "ExteriorTest": ("exterior-veto", "996f08ba3997b5f5ef17e8cfb609e358c77c42e62766e59084f271f7f7caa347"),
    "ExteriorTrace": ("exterior-veto", "ae6bd05a8ae6ae7cc97261451e99d4e8a2c846faadc4773267831069b24a5a58"),
    "SharedTrace": ("exterior-veto", "626a2a104a0806229e171898960d8087c0b10185550b614e4d95ea8bb3c2bfac"),
    "ExteriorScale": ("exterior-veto", "a318f082f820d07da6e7c4e7e03ff2d951043eaaefb76ba66228a9756fe1afd6"),
    "RankSharp": ("centered-replies", "838174357721ce23c1d1b78147e0431197c22cb73f3784f87747e6f7e21ee2b3"),
    "ExteriorReader": ("exterior-veto", "e26937e10fcce75468b76559706f7b81e8a6d0fe2c9a27cbff29de2cd68a0ee6"),
    "ExteriorVeto": ("exterior-veto", "55189d6f5ce5d5dae4d9aae05e68f5672d4843e79d14d1735fb82200aabb81cf"),
    "SharedBudget": ("exterior-veto", "8b4e8f1fee57159f4a8c04f383b7dbc8692eade075296b80d97cc11b024dec2a"),
    "StarBlock": ("centered-replies", "57fbacedee3bcb508472a45e71a4310dbda62f7ab13f7d19914c111d26434d52"),
    "ThreeStars": ("centered-replies", "5bcec3273e03a1a943461a0b4e965162b24e1c7b1b5b2e78e4ca2c98b3f8bc26"),
    "Moves": ("centered-replies", "13d8ec22ee7d9f955eb3c760552b0c0c6af6b3e8f1e5ec80696984976f229c4e"),
    "FlexRoutes": ("centered-replies", "3b3bd977caf4a7d631523af01a15d9907607a3deb607de1117517f2c1e668a26"),
    "BalancedStart": ("centered-replies", "1603337e449166a38acefcd68564dfca5444ccc6bd95b63de5a2bc86f3629eca"),
    "FlexBudget": ("centered-replies", "2884a9fbbf3f96c367e54310331567f7be73560f28ccc0b568aa29b02f1db118"),
    "FlexMove": ("centered-replies", "35ea363f355020dfea969979fad9f686131f92b2205a3cd21d60aff76059f430"),
    "SharpCore": ("centered-replies", "4c5c3ce328a94e04845353b0e9d4ed590e9c05d9be635c8d77263fef9306d283"),
    "SharpPair": ("centered-replies", "d239eb7d2ea864b0b462f7adaed03ae7f2ed2db6b609ca88492ffee8980bccc8"),
    "SharedQuartet": ("exterior-veto", "a7053f8e13d066d2b9701a49f0f1fed6c13e96a88fa0894ae8d71d4c75e5b5b0"),
    "ExteriorMixed": ("exterior-veto", "ba557f2642e4d3ef2e6a15734e06275a35fc81cc3d2362230494cfe54418d0c3"),
    "ExteriorFinal": ("exterior-veto", "a3289b75471bc8e39bd5bbf8d46d563ff154b820a379435ddc5176397a5c3d60"),
    "ProjectionRange": ("exterior-veto", "f8d02cdf25ae8d4f7b3b595e9b255f71e92d3cb4edee8e01ec6b69fa608e72cf"),
    "ProjectionParameters": ("exterior-veto", "c62529413b48252cf9f75d75a88c197e43f8a85cb172090759dfd1a09367316b"),
    "ProjectionDensity": ("exterior-veto", "3619d9213fa9163ead59b6b5740c502b6210d32e477417df41e94ec4acc989e3"),
    "ProjectionPick": ("exterior-veto", "963d063425ac8d516fcd425501fd5525c727cbaf81cc837221a8185ede71c86f"),
    "ProjectionSites": ("exterior-veto", "a5e76a4ddfa7116e0d122e43f32f481f6806ebca71f1df1c4cdd328ace94640e"),
    "ProjectionFibres": ("exterior-veto", "3d69b9355fe41773850937637368988856fb9225804edb36f3348291665946b4"),
    "ProjectionShatter": ("exterior-veto", "5949842d5605f0016e2d529c658dd1171684b854d3c36b5b5bbb484ae6c66465"),
    "ProjectionProof": ("exterior-veto", "0ab4cea3024f311e841894e2d70353db8534b9d6348a3490488a4fa54dd5546e"),
    "ProjectionLift": ("exterior-veto", "87743840549f9498612300d499267c601d428bc7b587332339e5f7df0dbcd426"),
    "ProjectionCost": ("exterior-veto", "078a55c2a8743a67eb0f3d1607f06febaa8bd58c38b97115acd1417c699735e2"),
    "ProjectionResistance": ("exterior-veto", "2698fd0eabb256c0be63b217042e23d58bcb3c7b01353b4350c15f4c21703347"),
    "ProjectionCorollaries": ("exterior-veto", "d26e6a42c033cda6796cd7a063555d0615f4e4615f51638c1b91782fb12e2784"),
    "ProjectionGrowth": ("exterior-veto", "ef588393c2e0957a4e91b616b563ebc335fa433c6bc4a47395c969172a11cac2"),
    "Triangle": ("live-contacts", "bf71f335bb00e71ca0c7c681c5a793dccf9478e18e25574ec6d7be35539b2797"),
    "Contact": ("live-contacts", "eca7eea229ae49d95c2d394a77c203ee15bca8ce896a5550efca1c9ec680dc8d"),
    "Cluster": ("live-contacts", "1fcc281cbe37ccbfb30d622f89d62cfb7db81e21c7def27e7aa50530ad6aaa26"),
    "Optimal": ("live-contacts", "cf6406e63aa42ac4bac04f7f28b3c35b4c280aaaf40c0439a1ed35e8dc8c28d7"),
    "ThreeFamilies": ("live-contacts", "bec87718b5b62af46638b55c91456d6c18e71a62e242bbfb61447ca657bc0d3f"),
    "FourRows": ("live-contacts", "246f61a14ff0ab4648c0cb74f94b80ad1ccee0f3d9cb5526211da1ee2981122c"),
    "TraceBounds": ("live-contacts", "9f403e0d1283f9cb37c99590854c7f81492c0c2e18428f1bf3aaf38baa3e50c8"),
    "GeneralCharge": ("live-contacts", "e5ce1eee97868456045e30c78dec43e0ff809b152b11dd5ce88c41d603dbe088"),
    "FiveCost": ("live-contacts", "3ef091106419c4de2bb3b2164dafe54beedfaee526cf2c3101b954626369fc61"),
    "SplitVetos": ("live-contacts", "9830559b50aceba6f93399d2adbeb24aea52fa111dd9d8bd1d734d3040547f9e"),
    "LiveCuts": ("live-contacts", "d7591c34574bfe4ccc5bad8fb0f01aa6abb5be63228acb0269c9b540089f6a90"),
    "LiveMinimum": ("live-contacts", "98118f8425652a791575a10d56f5737df2b7c4c6ee56b02903ab4395a84bebf1"),
    "SpreadRows": ("live-contacts", "12ce9866f879fbacdf1d8262025b839d860f0ec8621c70d8542b59420c885916"),
    "SpreadBridge": ("live-contacts", "9e2b144b1f4ed54f6c53a017e1b500924c60cc031318ae19b4e670ade1e5cd1f"),
    "UniversalGain": ("live-contacts", "fafb8d731eb62cc4a09d255de70f6838917cccf47bd6b255fcc3649f0c7220f8"),
    "TriplePrice": ("live-contacts", "67de4946a018e7f76bf813e9dee8f1fea44fcdc8eac35559e689f0edb3352f82"),
    "CommonBridge": ("live-contacts", "d0f0270c7ecc8a0bc31f877fd4c9df1f7a0450b9a7b36aa76b9f842ff7857cdb"),
    "Partners": ("live-contacts", "823280dff56c585e2b2e4891efae8371115dacbf18a62c8b287ac24357803f72"),
    "LiveGain": ("live-contacts", "7d3730bfec25abee2e6e44cdad828bf83d18403f7a358ac1d12fdd2a4ffbeac1"),
    "ContactBridge": ("live-contacts", "e090eb6878b74ec928eb60e9a3b4bcc82c159bd8b12488bd8f58ae96e6a4196d"),
    "FourCuts": ("live-contacts", "82c8e704bd65942703844fbed988d7d0776de3efca0d27e5f82378762f462485"),
    "Reader": ("live-contacts", "228df5215e0a50affa01efba6ca68985450319ec145be3fdbc63286135e3feb0"),
    "Simultaneous": ("live-contacts", "f8a49e12aaf4c7824288dcaf1a79bf3b3c140d34a54ca0e74619cfd28c335681"),
}
local = [
    "EscapeGame",
    "EscapeBoard",
    "EscapeProfile",
    "EscapeOpposite",
    "EscapeCut",
    "EscapePressure",
    "EscapeProjection",
    "EscapeHalf",
    "EscapeSimultaneous",
    "EscapeClusters",
    "EscapePalette",
    "EscapeFan",
    "EscapeExample",
    "EscapeDesign",
    "EscapeSeparation",
    "ReviewStaged",
    "ReviewSplits",
    "ReviewGeneral",
    "ReviewChoice",
    "ReviewAnchored",
    "ReviewConsequence",
    "ReviewStable",
    "ReviewLinked",
    "ReviewDeletion",
    "ReviewFamily",
    "ReviewSharp",
    "ReviewSeparation",
    "ReviewMarked",
    "ReviewSingle",
    "ReviewOptimal",
    "ReviewOverlap",
    "ReviewModification",
    "ReviewAnchoredLoss",
    "ReviewStrict",
    "ReviewMinimum",
    "LockDensity",
    "LockSupport",
    "LockPair",
    "LockContinue",
    "LockFrame",
    "LockLate",
    "LockGates",
    "LockBarrier",
    "LockExceptions",
    "OrderedPrices",
    "OrderedFrames",
    "ClosedPrices",
    "ClosedFixed",
    "ClosedAcross",
    "ClosedRegion",
    "ClosedWitness",
    "ClosedTogether",
    "ClosedChain",
    "PruneSet",
    "PrunePrice",
    "PrunePlay",
    "PruneLive",
    "PruneUniform"
]
lean = os.environ.get("LEAN_BIN", "lean")
version = sp.check_output([lean, "--version"], text=True).strip()
if "4.36.0" not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    raise SystemExit("use Lean 4.36.0 at the pinned revision")
print(version, flush=True)
shortcuts = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b")
allowed = re.compile(r"'[^']+' depends on axioms: \[propext, (?:Classical.choice, )?Quot.sound\]")
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p and Path(p).resolve() != here]
reports = []
with TemporaryDirectory() as folder:
    root = Path(folder)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(root)] + paths))

    def run(name, bad=False):
        result = sp.run([lean, "-j2", "-DwarningAsError=true", "-o", name + ".olean",
                         name + ".lean"], cwd=root, env=env, text=True,
                        stdout=sp.PIPE, stderr=sp.STDOUT)
        if bad:
            pattern = (r"'change' tactic failed" if name == "StricterPair"
                       else r"Application type mismatch" if name in {"ExtraLivePoint", "ExtraWidth", "ExtraVeto"}
                       else r"omega could not prove|Type mismatch|Application type mismatch" if name.startswith(("More", "ExtraDeletion", "Bigger", "Unpaid"))
                       else r"omega could not prove")
            if not result.returncode or not re.search(pattern, result.stdout) or "error" not in result.stdout:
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
        ("EscapeGame", "ExtraLivePoint", "    r+s+t < W.card := by", "    r+s+t+1 < W.card := by"),
        ("EscapeProfile", "FreeRound", "3*k+2*N+2*r+4*s+4*t+rounding k ≤ 6*T", "3*k+2*N+2*r+4*s+4*t ≤ 6*T"),
        ("EscapeCut", "CheaperCut", "k+2*Y.card+2*(Z \\ Y).card+14*u+2 := by", "k+2*Y.card+2*(Z \\ Y).card+14*u+1 := by"),
        ("EscapeHalf", "NoRounding", "Y.card+4*u+1 ≤ 2*T", "Y.card+4*u ≤ 2*T"),
        ("EscapeProjection", "LowerThreshold", "9*(c+(Z \\ Y).card)+56*u+8 ≤ 5*L", "9*(c+(Z \\ Y).card)+56*u+7 ≤ 5*L"),
        ("EscapeClusters", "ExtraWidth", "    s+t < (F \\ Y).card := by", "    s+t+1 < (F \\ Y).card := by"),
        ("EscapeFan", "LargerFan", "92*m+1 ≤ L.card+Z.card", "92*m+2 ≤ L.card+Z.card"),
        ("EscapeExample", "SmallerLoss", "12*m ≤ (F \\ Y).card+3 := by", "12*m ≤ (F \\ Y).card+2 := by"),
        ('LockDensity', 'UnpaidStep', '  use : X.card ≤ r + charge s t n', '  use : X.card < r + charge s t n'),
        ('LockSupport', 'BiggerAdaptive', '(k/4) (k/15000) s t', '(k/4) (k/14000) s t'),
        ('LockPair', 'StricterPair', '    2*T < k + 2*((F ∩ G) \\ D).card := by\n  by_contra! no', '    2*T+1 < k + 2*((F ∩ G) \\ D).card := by\n  by_contra! no'),
        ('LockContinue', 'BiggerThirteen', '(Heavy L (k/104))', '(Heavy L (k/103))'),
        ('LockFrame', 'ExtraDeletion', '(small : k+2*W.card ≤ 2*T)', '(small : k+2*W.card ≤ 2*T+1)'),
        ('LockLate', 'MoreLate', '(k/104)) s t F := by', '(k/103)) s t F := by'),
        ('LockBarrier', 'MoreEscape', '    k ≤ T + 3*c + 2*j + (F \\ U).card + (G \\ U).card + (R \\ U).card := by', '    k+1 ≤ T + 3*c + 2*j + (F \\ U).card + (G \\ U).card + (R \\ U).card := by'),
        ("ReviewStable", "FreeCapacity", "(room : Y.card+2*b+1 ≤ 2*T) (range : k+2+4*b ≤ 2*T)", "(room : Y.card+2*b+1 ≤ 2*T) (range : k+1+4*b ≤ 2*T)"),
        ("ReviewSplits", "FreeStage", "room : X.card + r+s+t ≤ T", "room : X.card + r+s+t ≤ T+1"),
        ("ReviewMarked", "ExtraReply", "16*m+1+(Z \\ P.U).card ≤ L.card", "16*m+2+(Z \\ P.U).card ≤ L.card"),
        ("ReviewMinimum", "ExtraSite", "(P.U \\ Z).card) (ny : Y.card ≤ 208*m)", "(P.U \\ Z).card) (ny : Y.card ≤ 208*m+1)"),
        ("ReviewSingle", "OneSaving", "12*m ≤ (F \\ Y).card+1 := by", "12*m ≤ (F \\ Y).card := by"),
        ("OrderedPrices", "CheaperStep", "(lim : n ≤ N) (room : 2*r+N*c ≤ 2*j+1)", "(lim : n ≤ N) (room : 2*r+N*c ≤ 2*j+2)"),
        ("OrderedFrames", "DeeperTrace", "(good : F ∈ Good M E h b N c)\n    (wide : h+w ≤ max ((4*T-3*k)/2+1) q)", "(good : F ∈ Good M E h b N c)\n    (wide : h+w ≤ max ((4*T-3*k)/2+1) q + 1)"),
        ("ClosedPrices", "StrictFee", "X'.card ≤ X.card + s + u", "X'.card < X.card + s + u"),
        ("ClosedFixed", "BetterRate", "31 + 8*(B%15) = 39*B", "31 + 8*(B%15) = 38*B"),
        ("ClosedAcross", "ExtraResistance", "(size : X.card+r ≤ j)", "(size : X.card+r ≤ j+1)"),
        ("ClosedRegion", "MorePoints", "2*L.card + loss (k/31248) (63+1)", "2*L.card + loss (k/31247) (63+1)"),
        ("ClosedWitness", "OneFreeSite", "(cap : s+t+2*X.card ≤ b)", "(cap : s+t+2*X.card ≤ b+1)"),
        ("ClosedTogether", "StrictFinish", "∃ Y, Y.card ≤ X.card+a ∧ P Y", "∃ Y, Y.card < X.card+a ∧ P Y"),
        ("ClosedChain", "SmallerTarget", "a.width + a.erase ≤ h ∧", "a.width + a.erase ≤ h + 1 ∧"),
        ("PruneSet", "DiscountLoss", "a*Y.card + V.card ≤ a*X.card + U.card", "a*Y.card + V.card < a*X.card + U.card"),
        ("PrunePrice", "SmallerTrace", "b*P.card + U.card ≤ b*(P ∩ U).card + L.card", "b*P.card + U.card < b*(P ∩ U).card + L.card"),
        ("PrunePlay", "ExtraVeto", "(veto : 2*(a*Z.card) ≤ P.card)", "(veto : 2*(a*Z.card) ≤ P.card+1)"),
        ("PruneLive", "LargerTrace", "b*max ((4*T-3*k)/2+1) q + U.card", "b*max ((4*T-3*k)/2+2) q + U.card"),
        ("PruneUniform", "LargerVeto", "(room : k ≤ b*j)", "(room : k ≤ b*j+1)")
    ]:
        body = (root / (name + ".lean")).read_text()
        if body.count(old) != 1:
            raise SystemExit("changed mutation point in " + name)
        (root / (label + ".lean")).write_text(body.replace(old, new))
        run(label, bad=True)
print("All checks passed.", flush=True)
