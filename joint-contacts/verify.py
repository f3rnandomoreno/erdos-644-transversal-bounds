"""Compile from source in an isolated folder and replay each local module."""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
import re
import shutil
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else here.parent
shared = {
  "Pressure": [
    "pressure",
    "50dbec09be46b02d0ccdac1675cc69761ff449398b5b79d7551e4f95e31199d5"
  ],
  "TripleCharge": [
    "centered-replies",
    "5eb9c3432ea1c679a72b25d75d36ea7c146caf81a392fa606fa49b129c805974"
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
  "SharpPair": [
    "centered-replies",
    "d239eb7d2ea864b0b462f7adaed03ae7f2ed2db6b609ca88492ffee8980bccc8"
  ],
  "StarStart": [
    "centered-replies",
    "1388ae7c220845384b85976c295bb6fb24d4774d7ce3f9007692c4b228402724"
  ],
  "StarCapacity": [
    "centered-replies",
    "4b2d7b2aa8a7b0f72308ca7b182c8c813a7e9986266b3419dc34a145fbfc13c2"
  ],
  "PrescribedStar": [
    "centered-replies",
    "fa4fc83ffe2bcd17a05d464d121f29fe8314a56e03f4ecad2a4e9e269cff2a33"
  ],
  "GeneralCenter": [
    "centered-replies",
    "756f301248fa59a367a01983d6d3018ca2f0bc9427141ad90351834fb5409862"
  ],
  "SharpSlope": [
    "centered-replies",
    "8b7d960e899ee69d7c67c8a233d6be0493a15127ef8b7f4f6d61df1e9f27ba11"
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
  ],
  "ExteriorCut": [
    "exterior-veto",
    "ee8a8563757c85909002c8db4f3d83476b5d9df10075be9f85f24ef3c08c8241"
  ],
  "ExteriorWitness": [
    "exterior-veto",
    "f91bbb368b2c4ccfd3654d1bd2ce9e834ae273f887f46afd472484dbad4b6984"
  ],
  "ExteriorExample": [
    "exterior-veto",
    "bfe6083b05322de3232da09486a9fa99e82ef4f6664e9c9212475fd902f81001"
  ],
  "BarrierModel": [
    "two-positions",
    "2da11b026db32a7c4b825c4051e7b479b99a31ed756fe9dc3823565f6fb00a99"
  ],
  "ExteriorModel": [
    "exterior-veto",
    "86cbd6f032ab1bc51371572325bd335246c79962529d34d61f1a8c18cb35bd45"
  ],
  "ProjectionSupport": [
    "exterior-veto",
    "89bac143e624fca01224fde092f7771a841eed9012d2aa445fd269e7517af2f6"
  ],
  "ProjectionIteration": [
    "exterior-veto",
    "a0683d60acedc5ca31c0f9330043d7f93e76a2800be8a74a6cb940208cbe3872"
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
  "ThresholdEscape": [
    "fractional-packings",
    "db6ba88fc1ce75dd1f9449ecc0e817e317527c0b9fe71b83d25ecb3dcc7cfc89"
  ],
  "ThresholdBudget": [
    "fractional-packings",
    "e3686d048bc327846f206d98c5c94b839da7b30f7cd1d468d7fb07cddcbecc46"
  ],
  "ThresholdTilt": [
    "fractional-packings",
    "8b189ca63448e0a0a8f92056697cfc44f30c278bcbd2bf3e05529f2d46c6b8b6"
  ],
  "ThresholdPrice": [
    "fractional-packings",
    "fe2daad23aef245d2976fe85bf4da3588ddefa67613d967aabf9fdfd72d6771b"
  ],
  "ThresholdBound": [
    "fractional-packings",
    "423930000d19c7d605cb1c3b353d56e76e3df72174a317fad0b17755be1a1b42"
  ],
  "ThresholdEndpoint": [
    "fractional-packings",
    "2286028fb1f8217b75ec9e2f22f628e59915e3ba67874bf7de7328b88a860a26"
  ],
  "ChordModulus": [
    "centered-replies",
    "c06ab41983f94d3e772729e7a3471c99674cb20b5b10fc6775cb151f7582e549"
  ],
  "ThresholdSix": [
    "fractional-packings",
    "c03e9da21e5fb7c2418630bee7df7b5754351d99cb6bb9becaf8df7188d683c5"
  ]
}
local = [
  "PositiveFamily",
  "PositivePrefix",
  "PositiveResistance",
  "PositiveTriple",
  "PositiveProjection",
  "PositiveLayers",
  "PositiveLive",
  "PositiveSplit",
  "PositiveFour",
  "PositiveGrowth",
  "ContactWeights",
  "ContactResidual",
  "ContactDouble",
  "ContactMaximum",
  "ContactFour",
  "ContactCross",
  "ContactAny",
  "ContactThreshold",
  "ContactLoss",
  "ContactJoint",
  "ContactEndpoint",
  "ContactFive",
  "ContactCentres",
  "ContactSynchronise",
  "PriceFixed",
  "PricePair",
  "PriceReply",
  "PriceBalanced",
  "PriceGuard",
  "PriceSupply",
  "PriceMask",
  "PriceCentre",
  "PriceInvoice",
  "PriceTogether",
  "MassMultiplicity",
  "MassCommon",
  "MassCost",
  "MassCentres",
  "MassMask",
  "MassLoss",
  "MassLists",
  "MassHalf",
  "MassRatio",
  "MassUnion",
  "MassSix"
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
            pattern = (r"Type mismatch" if name == "HigherCharge"
                       else r"Application type mismatch" if name in {"BetterTrace", "FreeWeight"}
                       else r"Tactic .apply. failed" if name == "MoreThanHalf"
                       else r"linarith failed to find a contradiction" if name in {
                           "LowerLoss", "CheaperCentre", "EasierEndpoint", "FreeSite", "ExtraWeight",
                           "SubsidizedCentres", "NoExtraWeight", "ExtraEndpoint", "BelowHalf",
                           "BetterFraction", "SixSavings"}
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
        print(name, len(lines), "standard dependency reports", flush=True)
        return lines

    for name in list(shared) + local:
        source = (repo / shared[name][0] if name in shared else here) / (name + ".lean")
        if name in shared and hashlib.sha256(source.read_bytes()).hexdigest() != shared[name][1]:
            raise SystemExit("unexpected shared source " + name)
        if shortcuts.search(source.read_text()):
            raise SystemExit("unexpected shortcut in " + name)
        shutil.copyfile(source, root / source.name)
    modules = list(shared) + local
    jobs = {}
    def build(name, dependencies):
        for dep in dependencies:
            dep.result()
        return run(name)
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name in modules:
            imports = re.findall(r"(?m)^(?:public )?import (\S+)", (root / (name + ".lean")).read_text())
            deps = [jobs[item] for item in imports if item in modules]
            jobs[name] = pool.submit(build, name, deps)
        for name in modules:
            lines = jobs[name].result()
            if name in local:
                reports.extend(lines)
    if reports != (here / "axioms.txt").read_text().splitlines():
        raise SystemExit("changed declaration list")
    def replay(name):
        sp.run(["leanchecker", "-v", name], cwd=root, env=env, check=True)
        print("Replayed", name, flush=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(replay, local))
    changes = [
        ["PositiveResistance","GreaterCentre","T+(quad R).card ≤ L.card := by","T+(quad R).card+1 ≤ L.card := by"],
        ["PositiveTriple","GreaterDouble","r+(quad R).card ≤ P.card := by","r+(quad R).card+1 ≤ P.card := by"],
        ["PositiveProjection","FurtherPoint","(quad R).card + 5*T ≤ 4*k +","(quad R).card + 5*T+1 ≤ 4*k +"],
        ["PositiveLayers","GreaterLayer","(quad R).card + t ≤ U.card := by","(quad R).card + t+1 ≤ U.card := by"],
        ["PositiveLive","HigherCharge","T < J.card + (V ∩ ((B ∪ C) \\ A)).card := by","T+1 < J.card + (V ∩ ((B ∪ C) \\ A)).card := by"],
        ["PositiveFour","FewerQuads","2*(quad R).card+2*m+2*δ ≤","2*(quad R).card+2*m+2*δ+1 ≤"],
        ["ContactCross","LowerLoss","(z : ℚ) ≤ 3*k*δ := by","(z : ℚ) ≤ 2*k*δ := by"],
        ["ContactFive","CheaperCentre","(L ∩ F).card + 6*k*δ := by","(L ∩ F).card + 5*k*δ := by"],
        ["ContactEndpoint","EasierEndpoint","(quad R₃).card : ℚ)+24*k*δ <","(quad R₃).card : ℚ)+23*k*δ <"],
        ["ContactSynchronise","FreeSite","(r : ℚ)+6*k*δ < z+1","(r : ℚ)+6*k*δ < z+2"],
        ["PriceFixed","OneExtraPoint","(quad R).card+t ≤ (B ∩ V).card := by","(quad R).card+t+1 ≤ (B ∩ V).card := by"],
        ["PricePair","OneExtraContact","2*(quad R).card+r+t+b ≤","2*(quad R).card+r+t+b+1 ≤"],
        ["PriceReply","OneFreeRequest","((B ∩ Z) \\ A).card ≤ T)","((B ∩ Z) \\ A).card ≤ T+1)"],
        ["PriceBalanced","OneFreeLoss","2*q+2*a+b + (d-(A ∩ B).card)","2*q+2*a+b+1 + (d-(A ∩ B).card)"],
        ["PriceGuard","TighterBudget","(extra A C Z).card ≤ I.card+Z.card","(extra A C Z).card < I.card+Z.card"],
        ["PriceSupply","BetterTrace","(A ∩ B).card ≤ k-T := by","(A ∩ B).card < k-T := by"],
        ["PriceMask","HeavierMask","2*r+a+t+b ≤","2*r+a+t+b+1 ≤"],
        ["PriceCentre","ExtraWeight","(r : ℚ)+6*k*δ < Z.card+1","(r : ℚ)+6*k*δ < Z.card+2"],
        ["PriceInvoice","ExtraMaskSite","0 < r → 2*r+2*a+b ≤","0 < r → 2*r+2*a+b+1 ≤"],
        ["PriceTogether","FreeWeight","(r : ℚ)+6*k*δ < z+1","(r : ℚ)+5*k*δ < z+1"],
        ["MassMask","SubsidizedCentres","*k*δ < Z.card+1) :\n    Test","*k*δ < Z.card+2) :\n    Test"],
        ["MassLoss","NoExtraWeight","μ*(U ∩ quad R).card + 3*δ := by","μ*(U ∩ quad R).card + 2*δ := by"],
        ["MassLists","ExtraEndpoint","6*(ι.card+1:ℚ)*k*δ < 4*T","5*(ι.card+1:ℚ)*k*δ < 4*T"],
        ["MassHalf","BelowHalf","2*(∑ x ∈ Z, ω x) ≤ 1 + 2*δ","2*(∑ x ∈ Z, ω x) < 1 + 2*δ"],
        ["MassRatio","BetterFraction","(2*k+2*g)*(∑ x ∈ U, ω x)","(2*k+3*g)*(∑ x ∈ U, ω x)"],
        ["MassUnion","MoreThanHalf","k*(((ι.card : ℚ)-3)/2 +","k*(((ι.card : ℚ)-3)/3 +"],
        ["MassSix","SixSavings","2*(∑ i ∈ ι, toll U (R' i))+48*k*δ","2*(∑ i ∈ ι, toll U (R' i))+47*k*δ"]
    ]
    def test(change):
        name, label, old, new = change
        body = (root / (name + ".lean")).read_text()
        if body.count(old) != 1:
            raise SystemExit("changed mutation point in " + name)
        changed = body.replace(old, new)
        if label == "OneFreeRequest":
            # Keep the local abbreviation in step with the altered statement.
            before = "L.card ≤ T at cap"
            if changed.count(before) != 1:
                raise SystemExit("changed local abbreviation")
            changed = changed.replace(before, "L.card ≤ T+1 at cap")
        (root / (label + ".lean")).write_text(changed)
        run(label, bad=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(test, changes))
print("All checks passed.", flush=True)
