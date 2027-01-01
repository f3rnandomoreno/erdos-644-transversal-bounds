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
  "EscapeGame": [
    "successive-replies",
    "1b1e553460877289915c13b255834c4ca458480d709ef11a17bf4dc97943b9df"
  ],
  "EscapeBoard": [
    "successive-replies",
    "b07e989bb0cb405cbe487ad9e5e39758d6bfe283fdaa318273d5b874749e32a3"
  ],
  "EscapeProfile": [
    "successive-replies",
    "fd9713b144b3aa506a50d47a3a60ffe825bfcb1b437bfdedfb88d3018785f8d6"
  ],
  "EscapeOpposite": [
    "successive-replies",
    "a21b825566142fb455f8a21bc106ae04f090acac532e3e056baf70fbff0def69"
  ],
  "EscapeCut": [
    "successive-replies",
    "b55e0ae78a5bab742fbe5b588a390e7fc0456e91b16816897f0e1c6e6a698944"
  ],
  "StarBlock": [
    "centered-replies",
    "57fbacedee3bcb508472a45e71a4310dbda62f7ab13f7d19914c111d26434d52"
  ],
  "ThreeStars": [
    "centered-replies",
    "5bcec3273e03a1a943461a0b4e965162b24e1c7b1b5b2e78e4ca2c98b3f8bc26"
  ],
  "Guard": [
    "transfer-barrier",
    "24342a8604e79e71718704bf92b307aa3860a65d268032e4196f454450dd9f45"
  ],
  "Fan": [
    "transfer-barrier",
    "2dd3c4f0c5254f47a44ce7eb38be9453fc9c492e95ebc3340c9578d4bde9bdec"
  ],
  "Leak": [
    "transfer-barrier",
    "5a51fa8dc14c1b9e02f88606fb7cc2e1c366c6dd8d3a02637aca82ac7dbcec1a"
  ],
  "TripleCharge": [
    "centered-replies",
    "5eb9c3432ea1c679a72b25d75d36ea7c146caf81a392fa606fa49b129c805974"
  ],
  "PositiveFamily": [
    "joint-contacts",
    "1ead1727569d6a9f2e9da516dc873f1c6aecb5a0212466f3a361f1c9443e43ff"
  ],
  "PositivePrefix": [
    "joint-contacts",
    "7348ac96faddf4ce254bc71798063a18b12bb713681aca15e8bf42f1e716806b"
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
  "PositiveResistance": [
    "joint-contacts",
    "8ecf5d4440f82c8fbfaea4ad8b0a067f3cc9ae9588969feca23168a1d8b4c2df"
  ],
  "PositiveTriple": [
    "joint-contacts",
    "ccd5b6189a03483f7591dd82a41c9fcdfa4c2fa60e747ef32f778f12d3bdcd39"
  ],
  "PositiveProjection": [
    "joint-contacts",
    "d0078619cd7539ac5c445181ae8568fb940cbdb9c2da3e62cb73c5dcf914cfe9"
  ],
  "PositiveLayers": [
    "joint-contacts",
    "707050ea96566f902dfa6a72bd6895ec4c24ac1b080d02ac029cf541874229ea"
  ],
  "PositiveLive": [
    "joint-contacts",
    "bd18399407e11f890e0212c93abae38854e43814833c84151bc6c63099dd2552"
  ],
  "PositiveSplit": [
    "joint-contacts",
    "233c8ad45922e9276d3063c5c56f8218762cc065510b7c02489853e644b993a2"
  ],
  "PriceFixed": [
    "joint-contacts",
    "9fa0f86debca9edda3c0e050e1ac1a89bae2226e25a7c439f8fb71d65c0413fc"
  ],
  "PricePair": [
    "joint-contacts",
    "6918564b05b7b1d6cbcbd0d4b0929b90de36c4535cdaacb6d21c25264921ae74"
  ],
  "PriceReply": [
    "joint-contacts",
    "f07f7f4131de654c90e98e56b86dd3c79dbf5f3b5fbd2f8dda18d2bcd59bffa9"
  ],
  "PriceBalanced": [
    "joint-contacts",
    "3c9a607a8067196a3776d8dda3b009672a0c7275d1d4c1bd213ec2797c7b0fe4"
  ],
  "PriceGuard": [
    "joint-contacts",
    "6f7a67a93b7e8807495c92cfd07270becde823630f932027890eb3b607836569"
  ],
  "PriceSupply": [
    "joint-contacts",
    "868b2f842f1ab607afcf30335b85216c36033427f549a5b6657de835d6603e24"
  ],
  "PriceMask": [
    "joint-contacts",
    "6552f7d0bc095fcc07d5df841370184aab71e3d5a18147b85f92fdea31419490"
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
  ],
  "ContactWeights": [
    "joint-contacts",
    "bc7cba70318d36d35e0b3c9144092a1c80427985beb48a44708ea83f9771b64c"
  ],
  "ContactDouble": [
    "joint-contacts",
    "970082df180d3bcb8a3ec591fdd00cd22ad569c583ee9072a9ef6bde64625064"
  ],
  "ContactMaximum": [
    "joint-contacts",
    "45c8decf5ded5a06d34af8dcc87be146202c351e9e3fa5b1a9258e3b05cdb8fe"
  ],
  "ContactFour": [
    "joint-contacts",
    "64cae1265adfbe743b3221515986efe87f3f62d11bf44ba9aaf6f10715c5423e"
  ],
  "ContactCross": [
    "joint-contacts",
    "1f00b72e545d67bd5e6c2d2387dcd1d4e67773b5eb311129ca409beddb7840fb"
  ],
  "ContactResidual": [
    "joint-contacts",
    "4b20e5ff35c6b71b907823650c368a2b94b3134155b2a6d7ac0261cd93154b89"
  ],
  "ContactAny": [
    "joint-contacts",
    "13e650463d299d845fca787299c9c4ddc1b3e95739639a5bac3a9faaf6c9c30a"
  ],
  "ContactThreshold": [
    "joint-contacts",
    "20b3b33d72e8c19646128e0c4924f65ee79db0725227bb7c94b2730c5e7c30f8"
  ],
  "ContactLoss": [
    "joint-contacts",
    "56aa5a15456cb429598676986feecfa1a09be0b6babf1a1f8d7bb406236ffa3d"
  ],
  "ContactJoint": [
    "joint-contacts",
    "672bf927c1b57d7f1dd52cf2c6006ab9ea6019bcdcdc263e6b3e4dd8b0c8f885"
  ],
  "ContactEndpoint": [
    "joint-contacts",
    "0e74004dc6b7826c24a9bf59d8b218706563472a2ccc9e10e38dbe58cd5b39fd"
  ],
  "ContactFive": [
    "joint-contacts",
    "ca1bc620fb9423290beb225658be0bf5ff64e0a40c3959fa1609c1dbf76da690"
  ],
  "ContactCentres": [
    "joint-contacts",
    "9415d200e325a07fdce26aa5f89ab81b9e67b9624bcf0d5fbafb441d53446fdc"
  ],
  "ContactSynchronise": [
    "joint-contacts",
    "c0e1691094ce80c1fdafe23ebc3a5392e492c2198ef3eafc4c4d4cf23f843142"
  ],
  "PriceCentre": [
    "joint-contacts",
    "6244b2ed46c9e7633c14deb5c3c960b558bad895a03e21831b399886269f91bf"
  ],
  "PriceInvoice": [
    "joint-contacts",
    "f2d9d41b80c175043c52b43bc7d09fcbf1225b02a4389076cb8583fde25103cd"
  ],
  "PriceTogether": [
    "joint-contacts",
    "a68d39c947c8400ff768b5016db84ebf3948722503d9cdce97989bb7b864713b"
  ],
  "MassMultiplicity": [
    "joint-contacts",
    "e329b5352ecbbd45246143709006221784348d4a1ef21d38e5fdbfa1049f3c63"
  ],
  "MassCommon": [
    "joint-contacts",
    "7cbf60d7d45258d5caad52acf0c914ad4b5afd4e07fa108752adc29d0656faa9"
  ],
  "MassCost": [
    "joint-contacts",
    "3b0ff50b355294b90bdd704881be79391759ac0177d1dcbccede9b2c34111cba"
  ],
  "MassCentres": [
    "joint-contacts",
    "d02472b1ed821a1324510b57b4b283369f735fd974550505cfe7b6f86a3bb69c"
  ],
  "MassMask": [
    "joint-contacts",
    "3bbd981ec42b0778c4f0e60c45c81ec28c464c23a9f7a44b3114688bdbfac600"
  ],
  "MassLoss": [
    "joint-contacts",
    "8378554b1a34c29010277b080b67da4378d1a433fd6d91245a3c0f486ae313d1"
  ],
  "MassLists": [
    "joint-contacts",
    "a513cef28dba44903159397d896a858edb500c2c3cf1d00ad676c91b2d81ab79"
  ],
  "MassHalf": [
    "joint-contacts",
    "2d85f84c2f85f0874727d050d95e0fdc26e35cf4f1e098b4700d8ec4b2b3ea87"
  ],
  "MassRatio": [
    "joint-contacts",
    "cf0e5479641ce156e2828e75a008e9e64f0abda260728c4837e1f18300f94ebd"
  ],
  "MassUnion": [
    "joint-contacts",
    "9d778e0621b00aac26326d628aa758393f8841d4d552d7c384b7227556369dc4"
  ],
  "MassSix": [
    "joint-contacts",
    "3ce60d679a048271be8320b44a5a7a77b9ef61b1e7a56136ceaf931257a25749"
  ],
  "Budget": [
    "transfer-barrier",
    "5cde94c336fd26b6ec00acb1b23a9beab073e4c83fa60f6858c6f02f32ccfecd"
  ],
  "EscapeLaw": [
    "transfer-barrier",
    "676997270d91477368ed40ed77f110cf9c02acf30ed8bc1f950474ae6611291a"
  ]
}
local = ["ExteriorChain"]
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
            pattern = r"omega could not prove"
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
    changes = [("ExteriorChain","LowerPrice","1008*u+186 :=","1007*u+186 :="),("ExteriorChain","InternalDiscount","21*Z.card+159","20*Z.card+159"),("ExteriorChain","FreeVeto","180*r+1008","179*r+1008")]
    def test(change):
        name, label, old, new = change
        body = (root / (name + ".lean")).read_text()
        if body.count(old) != 1:
            raise SystemExit("changed mutation point in " + name)
        changed = body.replace(old, new)
        (root / (label + ".lean")).write_text(changed)
        run(label, bad=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(test, changes))
print("All checks passed.", flush=True)
