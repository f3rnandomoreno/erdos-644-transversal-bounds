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
    "Triangle": [
        "live-contacts",
        "bf71f335bb00e71ca0c7c681c5a793dccf9478e18e25574ec6d7be35539b2797"
    ],
    "StarBlock": [
        "centered-replies",
        "57fbacedee3bcb508472a45e71a4310dbda62f7ab13f7d19914c111d26434d52"
    ],
    "ThreeStars": [
        "centered-replies",
        "5bcec3273e03a1a943461a0b4e965162b24e1c7b1b5b2e78e4ca2c98b3f8bc26"
    ],
    "Moves": [
        "centered-replies",
        "13d8ec22ee7d9f955eb3c760552b0c0c6af6b3e8f1e5ec80696984976f229c4e"
    ],
    "FlexRoutes": [
        "centered-replies",
        "3b3bd977caf4a7d631523af01a15d9907607a3deb607de1117517f2c1e668a26"
    ],
    "BalancedStart": [
        "centered-replies",
        "1603337e449166a38acefcd68564dfca5444ccc6bd95b63de5a2bc86f3629eca"
    ],
    "FlexBudget": [
        "centered-replies",
        "2884a9fbbf3f96c367e54310331567f7be73560f28ccc0b568aa29b02f1db118"
    ],
    "FlexMove": [
        "centered-replies",
        "35ea363f355020dfea969979fad9f686131f92b2205a3cd21d60aff76059f430"
    ],
    "SharpCore": [
        "centered-replies",
        "4c5c3ce328a94e04845353b0e9d4ed590e9c05d9be635c8d77263fef9306d283"
    ],
    "AnchorCost": [
        "centered-replies",
        "f4ac23b6fb805dbdceaa25dce8dc82960e0c7b18369bba36ea707e96b9b98cc8"
    ],
    "WeightPick": [
        "centered-replies",
        "02640007ec01b7894be55a20cb37f037764947c6798ba36e47774770867b7072"
    ],
    "WeightProfile": [
        "centered-replies",
        "38c419bc7ab0d23a74999d2c93d0f327fc13a240026d5373474ff03ed3f0d0c3"
    ],
    "WeightExterior": [
        "centered-replies",
        "b5e2669dcb4a2a79d10fb31fcaebe150d6a654552c23aa4b71bd0365127110b8"
    ],
    "WeightVeto": [
        "centered-replies",
        "c4cba5abd7aa037efb3ee984d17a6285add4ab7b6f29694c8d5bef770cd1eaaf"
    ],
    "WeightParameters": [
        "centered-replies",
        "d90e5e8e078a2a3e709135deea001ea0658dd0a4f05f002de7f31c369efb1fd0"
    ],
    "WeightRound": [
        "centered-replies",
        "f2a47e327fe1b32bc3d50eb7e769cae063cf197452a75549703546a9a8a71046"
    ],
    "WeightFinite": [
        "centered-replies",
        "5d12aa00d8552853571530a6727a28542fa8aa5a91d84f88faa0f45c99ab0f8c"
    ],
    "WeightLimit": [
        "centered-replies",
        "09ebbe99f2ff23f5632dd25d8e7ad81f469bca2c9aee446f7ca1b616f21cb50f"
    ],
    "WeightBridge": [
        "centered-replies",
        "3286a03e176357e653500e90eb8400277389052a26395b944449d47b7b4fbd09"
    ],
    "ChordOrder": [
        "centered-replies",
        "b4b52a7027aee0ceafae8f2e3f2dd5a7332896d79ddcc88ee9ad906deb221dcb"
    ],
    "ChordSlope": [
        "centered-replies",
        "551863c8ecaaf6f972921e82d547598f4ecc1dc53f320cb9f9f80991cfc8090c"
    ],
    "ChordMass": [
        "centered-replies",
        "295600a59ebbca2cbfea5b4cced89d0df5d3a5729e49060bb1070549a2045bc4"
    ],
    "ChordParameters": [
        "centered-replies",
        "1bc517ef65145619b6d68ff9a41c408551949b3a7ed6d6c57c3a66664cda6bcb"
    ],
    "ChordReply": [
        "centered-replies",
        "0872c8676d3d27c41ea83840cb7619777cd3d07610170f26dcbbe1e8322ee99d"
    ],
    "ChordCenter": [
        "centered-replies",
        "cce90c62b853cd767805a98556a7052f5f2f4013cacaf86be81e5c7d048b6433"
    ],
    "ChordBound": [
        "centered-replies",
        "6b8b496b6d1ec7f5c8ed5b30e013a8b418ee3fce4750a3b863ee2fc58452c083"
    ],
    "Spreading": [
        "spreading",
        "6e9198417c4e5ad581a778b8730eff8fdb6a3ca4bca3cfbabdf1ee45bbc1e65d"
    ],
    "StrictTriple": [
        "confinement",
        "76e8315dc085d064c4847886f2a63c53719828a4a6dea6fcbcfcb4b5390af489"
    ],
    "ExteriorTest": [
        "exterior-veto",
        "996f08ba3997b5f5ef17e8cfb609e358c77c42e62766e59084f271f7f7caa347"
    ],
    "ExteriorTrace": [
        "exterior-veto",
        "ae6bd05a8ae6ae7cc97261451e99d4e8a2c846faadc4773267831069b24a5a58"
    ],
    "SharedTrace": [
        "exterior-veto",
        "626a2a104a0806229e171898960d8087c0b10185550b614e4d95ea8bb3c2bfac"
    ],
    "ExteriorScale": [
        "exterior-veto",
        "a318f082f820d07da6e7c4e7e03ff2d951043eaaefb76ba66228a9756fe1afd6"
    ],
    "RankSharp": [
        "centered-replies",
        "838174357721ce23c1d1b78147e0431197c22cb73f3784f87747e6f7e21ee2b3"
    ],
    "ExteriorReader": [
        "exterior-veto",
        "e26937e10fcce75468b76559706f7b81e8a6d0fe2c9a27cbff29de2cd68a0ee6"
    ],
    "ExteriorVeto": [
        "exterior-veto",
        "55189d6f5ce5d5dae4d9aae05e68f5672d4843e79d14d1735fb82200aabb81cf"
    ],
    "SharedBudget": [
        "exterior-veto",
        "8b4e8f1fee57159f4a8c04f383b7dbc8692eade075296b80d97cc11b024dec2a"
    ],
    "SharpPair": [
        "centered-replies",
        "d239eb7d2ea864b0b462f7adaed03ae7f2ed2db6b609ca88492ffee8980bccc8"
    ],
    "SharedQuartet": [
        "exterior-veto",
        "a7053f8e13d066d2b9701a49f0f1fed6c13e96a88fa0894ae8d71d4c75e5b5b0"
    ],
    "ExteriorMixed": [
        "exterior-veto",
        "ba557f2642e4d3ef2e6a15734e06275a35fc81cc3d2362230494cfe54418d0c3"
    ],
    "ExteriorFinal": [
        "exterior-veto",
        "a3289b75471bc8e39bd5bbf8d46d563ff154b820a379435ddc5176397a5c3d60"
    ],
    "ChordModulus": [
        "centered-replies",
        "c06ab41983f94d3e772729e7a3471c99674cb20b5b10fc6775cb151f7582e549"
    ],
    "ProjectionRange": [
        "exterior-veto",
        "f8d02cdf25ae8d4f7b3b595e9b255f71e92d3cb4edee8e01ec6b69fa608e72cf"
    ],
    "ProjectionParameters": [
        "exterior-veto",
        "c62529413b48252cf9f75d75a88c197e43f8a85cb172090759dfd1a09367316b"
    ],
    "ProjectionDensity": [
        "exterior-veto",
        "3619d9213fa9163ead59b6b5740c502b6210d32e477417df41e94ec4acc989e3"
    ],
    "ProjectionPick": [
        "exterior-veto",
        "963d063425ac8d516fcd425501fd5525c727cbaf81cc837221a8185ede71c86f"
    ],
    "ProjectionSites": [
        "exterior-veto",
        "a5e76a4ddfa7116e0d122e43f32f481f6806ebca71f1df1c4cdd328ace94640e"
    ],
    "ProjectionFibres": [
        "exterior-veto",
        "3d69b9355fe41773850937637368988856fb9225804edb36f3348291665946b4"
    ],
    "ProjectionShatter": [
        "exterior-veto",
        "5949842d5605f0016e2d529c658dd1171684b854d3c36b5b5bbb484ae6c66465"
    ],
    "ProjectionProof": [
        "exterior-veto",
        "0ab4cea3024f311e841894e2d70353db8534b9d6348a3490488a4fa54dd5546e"
    ],
    "ProjectionLift": [
        "exterior-veto",
        "87743840549f9498612300d499267c601d428bc7b587332339e5f7df0dbcd426"
    ],
    "ProjectionCost": [
        "exterior-veto",
        "078a55c2a8743a67eb0f3d1607f06febaa8bd58c38b97115acd1417c699735e2"
    ],
    "ProjectionResistance": [
        "exterior-veto",
        "2698fd0eabb256c0be63b217042e23d58bcb3c7b01353b4350c15f4c21703347"
    ],
    "ProjectionCorollaries": [
        "exterior-veto",
        "d26e6a42c033cda6796cd7a063555d0615f4e4615f51638c1b91782fb12e2784"
    ],
    "ProjectionGrowth": [
        "exterior-veto",
        "ef588393c2e0957a4e91b616b563ebc335fa433c6bc4a47395c969172a11cac2"
    ]
}
local = [
    "DualFrame",
    "DualSingle",
    "DualWeak",
    "DualOpposite",
    "DualLone",
    "DualPairs",
    "DualProjection",
    "DualMinimum",
    "DualVariation",
    "DualPotential",
    "DualDescent",
    "DualTests",
    "DualAverage",
    "DualHeavy",
    "DualPacking",
    "DualIncidence",
    "DualProbes",
    "DualCopy",
    "DualReplies",
    "DualHigh",
    "DualLow",
    "DualColumns",
    "DualLarge",
    "DualFour",
    "DualBound",
    "ProductAllocation",
    "ProductClasses",
    "ProductBarrier",
    "ProductSplit",
    "ProductProof",
    "VariableRank",
    "TriangleBridge",
    "ColumnFirst",
    "ColumnSecond",
    "ColumnThird",
    "DualComplete",
    "DualMargin",
    "DualExchange",
    "DualUniform",
    "DualLists",
    "DualCover",
    "DualPrune",
    "DualNear",
    "DualLinear",
    "DualEncode",
    "DualEndpoint",
    "DualOptimal",
    "DualContact",
    "DualEmpirical",
    "DualEnergy",
    "DualRepresentative",
    "ThresholdPairs",
    "ThresholdBollobas",
    "ThresholdRepresentatives",
    "DualKernel",
    "DualPreserve",
    "ThresholdTilt",
    "ThresholdEscape",
    "ThresholdBudget",
    "ThresholdPrice",
    "ThresholdBound",
    "ThresholdEndpoint",
    "ThresholdSix",
    "ThresholdChain",
    "ThresholdGrowth",
    "ThresholdResidual",
    "ThresholdSupport",
    "CommonCharge",
    "CommonExtension",
    "CommonIntersection",
    "CommonTight",
    "CommonLoad",
    "CommonExchange",
    "CommonBall",
    "CommonSeparation",
    "CommonFive",
    "CommonResidual",
    "CommonShift"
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
            expected = {"BadMissing":"linarith","BadVeto":"linarith","BadMany":"linarith","BadHead":"linarith","BadOverlap":"linarith","BadBall":"linarith","BadFive":"linarith","BadShift":"linarith",
                        "TooLargeSecond":"linarith", "DoubleSaving":"linarith", "FreeSlope":"linarith", "FreeWeight":"linarith", "CheapEndpoint":"linarith", "CostlyResidual":"linarith",
                        "BadDistance":"linarith", "BadCard":"linarith",
                        "BadSupport":"linarith", "BadPrune":"linarith", "BadPrecision":"linarith",
                        "BadSlope":"linarith", "BadThreshold":"linarith", "BadMargin":"linarith",
                        "BadCopy":"grind", "BadLarge":"grind"}
            if not proc.returncode or "error" not in proc.stdout or expected.get(name,"omega") not in proc.stdout.lower():
                raise SystemExit("unexpected mutation result for " + name + "\n" + proc.stdout)
            print("Rejected", name, flush=True)
            return
        if proc.returncode:
            raise SystemExit(proc.stdout)
        lines = proc.stdout.splitlines()
        if (not lines and name != "Moves") or not all(allowed.fullmatch(line) for line in lines):
            raise SystemExit("unexpected output from " + name + "\n" + proc.stdout)
        if name in local:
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
        "DualIncidence",
        "BadCharge",
        "(cross A C B D).card + (rich",
        "(cross A C B D).card + 2*(rich"
    ],
    [
        "DualOpposite",
        "BadSlope",
        "(fine : 1/31+5*(d-a)/31",
        "(fine : 1/32+5*(d-a)/31"
    ],
    [
        "DualLarge",
        "BadLarge",
        "((A ∩ C) ∩ D) ∪ (G",
        "∅ ∪ (G"
    ],
    [
        "DualCopy",
        "BadCopy",
        "side C B D ∪ (B ∩ D) ∪ (C ∩ E) ∪ V",
        "side C B D ∪ ((B ∩ D) \\ E) ∪ (C ∩ E) ∪ V"
    ],
    [
        "DualHigh",
        "BadThreshold",
        "31*S ≤ 250*m",
        "31*S ≤ 251*m"
    ],
    [
        "ProductAllocation",
        "BadAllocation",
        "(space : load L + u ≤ a + b)",
        "(space : load L + u ≤ a + b + 1)"
    ],
    [
        "ProductSplit",
        "BadSplit",
        "2*m < (common B D E).card + productCost",
        "2*m + 1 < (common B D E).card + productCost"
    ],
    [
        "ProductProof",
        "BadFixed",
        "2*m + (onlyOne A E B D).card <",
        "2*m + 1 + (onlyOne A E B D).card <"
    ],
    [
        "ColumnFirst",
        "BadFirst",
        "6*m < (B ∩ G).card + 2*(A ∩ C).card := by",
        "6*m+1 < (B ∩ G).card + 2*(A ∩ C).card := by"
    ],
    [
        "ColumnSecond",
        "BadSecond",
        "6*m < (outer A C B E).card +",
        "6*m + 1 < (outer A C B E).card +"
    ],
    [
        "ColumnThird",
        "BadThird",
        "7*m < 4*(A ∩ C).card + hits A C B := by",
        "7*m+1 < 4*(A ∩ C).card + hits A C B := by"
    ],
    [
        "DualMargin",
        "BadMargin",
        "(nn : 0 ≤ d) (cost : 250*d < 1)",
        "(nn : 0 ≤ d) (cost : 249*d < 1)"
    ],
    [
        "DualLists",
        "BadShort",
        "371*m+2 ≤ score F W A",
        "371*m+3 ≤ score F W A"
    ],
    [
        "DualLists",
        "BadLong",
        "250*m*W.card+2*m",
        "250*m*W.card+3*m"
    ],
    [
        "DualPrune",
        "BadPrune",
        "(below : n*t ≤ c)",
        "(below : n*t ≤ c+1)"
    ],
    [
        "DualNear",
        "BadPrecision",
        "(cost : c*D ≤ N*(248*k))",
        "(cost : c*D ≤ N*(248*k)+1)"
    ],
    [
        "DualEndpoint",
        "BadSupport",
        "(250*(m:ℚ)+1)*S.card ≤ 248*(k:ℚ)*k",
        "(250*(m:ℚ)+1)*S.card ≤ 247*(k:ℚ)*k"
    ],
    [
        "DualEnergy",
        "BadDistance",
        "M.energy G + 2*k/N",
        "M.energy G + 1*k/N"
    ],
    [
        "DualEmpirical",
        "BadScore",
        "score F univ A + k := by",
        "score F univ A + k - 1 := by"
    ],
    [
        "DualKernel",
        "BadCard",
        "(cost : (250*(m:ℚ)+1)*c ≤ 248*k)",
        "(cost : (250*(m:ℚ)+1)*c ≤ 249*k)"
    ],
    [
        "DualRepresentative",
        "BadDepth",
        "(X.erase x).card ≤ s := by",
        "(X.erase x).card < s := by"
    ],
    [
        "ThresholdPairs",
        "TooLargeSecond",
        "(small : B.card ≤ s)",
        "(small : B.card ≤ s+1)"
    ],
    [
        "ThresholdSix",
        "DoubleSaving",
        "6 + (∑ x ∈ V \\ quad R, ω x)",
        "7 + (∑ x ∈ V \\ quad R, ω x)"
    ],
    [
        "ThresholdTilt",
        "FreeSlope",
        "(11 : ℚ) / 3 ≤ tilt u",
        "(12 : ℚ) / 3 ≤ tilt u"
    ],
    [
        "ThresholdBound",
        "FreeWeight",
        "(668 - 540 * u) * (4",
        "(669 - 540 * u) * (4"
    ],
    [
        "ThresholdResidual",
        "CheapEndpoint",
        "≤ 47 * k + 754 * D + 696",
        "≤ 46 * k + 754 * D + 696"
    ],
    [
        "ThresholdEndpoint",
        "CostlyResidual",
        "2853 * (k : ℚ) ≤ 1450 * k",
        "2854 * (k : ℚ) ≤ 1450 * k"
    ],
    [
        "CommonCharge",
        "BadMissing",
        "(∑ x ∈ V \\ triples R, ω x) ≤ 3 * δ",
        "(∑ x ∈ V \\ triples R, ω x) ≤ 2 * δ"
    ],
    [
        "CommonExtension",
        "BadVeto",
        "(T : ℚ) - X.card ≤ k *",
        "(T : ℚ) - X.card + 1 ≤ k *"
    ],
    [
        "CommonIntersection",
        "BadMany",
        "3 * n * δ := by",
        "2 * n * δ := by"
    ],
    [
        "CommonTight",
        "BadSeven",
        "(triples R).card ≤ 2*k := by",
        "(triples R).card + 1 ≤ 2*k := by"
    ],
    [
        "CommonLoad",
        "BadHead",
        "(∑ i : Idx, ∑ x ∈ R i, ω x) ≤ 3 * M := by",
        "(∑ i : Idx, ∑ x ∈ R i, ω x) ≤ 3 * M - 1 := by"
    ],
    [
        "CommonExchange",
        "BadOverlap",
        "(∑ x ∈ A \\ B, ω x) ≤ 3*δ",
        "(∑ x ∈ A \\ B, ω x) ≤ 2*δ"
    ],
    [
        "CommonBall",
        "BadBall",
        "(price : 3 * n * (k : ℚ) * δ < l)",
        "(price : 3 * n * (k : ℚ) * δ ≤ l)"
    ],
    [
        "CommonFive",
        "BadFive",
        "5 - 2*M ≤ ∑ x ∈ triples R",
        "6 - 2*M ≤ ∑ x ∈ triples R"
    ],
    [
        "CommonShift",
        "BadShift",
        "3 * k * (2-m) ≥ n",
        "3 * k * (2-m) ≥ n+1"
    ]
]:
        data = (root / (target+".lean")).read_text()
        if data.count(old) != 1:
            raise SystemExit("missing or ambiguous mutation " + label)
        (root / (label+".lean")).write_text(data.replace(old,new))
        run(label, True)
print("All checks passed.", flush=True)
