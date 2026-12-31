"""Replay in a fresh directory, including two deliberately invalid proof scripts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, os, re, shutil, subprocess

here = Path(__file__).resolve().parent
pressure = here.parent / "pressure" / "Pressure.lean"
lean = os.environ.get("LEAN_BIN", "lean")
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
if "4.36.0" not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    raise SystemExit("Expected the pinned Lean release")
if hashlib.sha256(pressure.read_bytes()).hexdigest() != "50dbec09be46b02d0ccdac1675cc69761ff449398b5b79d7551e4f95e31199d5":
    raise SystemExit("Pressure.lean changed")
env = os.environ.copy()
paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
with TemporaryDirectory() as td:
    work = Path(td)
    env["LEAN_PATH"] = os.pathsep.join([td] + paths)
    def run(name, bad=False):
        result = subprocess.run([lean,"-j2","-DwarningAsError=true","-o",name+".olean",name+".lean"],
            cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if bad:
            if result.returncode == 0 or "error" not in result.stdout or "omega" not in result.stdout.lower():
                raise SystemExit("Mutation failed for the wrong reason or unexpectedly compiled\n"+result.stdout)
            print("Rejected",name, flush=True)
            return
        if result.returncode:
            raise SystemExit(result.stdout)
        reports = result.stdout.splitlines()
        if not reports or any(not re.fullmatch(
                r"'[^']+' depends on axioms: \[propext, (?:Classical.choice, )?Quot.sound\]",line)
                for line in reports):
            raise SystemExit("Unexpected output\n"+result.stdout)
        if name == "Pressure":
            expected = (pressure.parent/"axioms.txt").read_text().splitlines()
        else:
            expected = [s for s in (here/"axioms.txt").read_text().splitlines() if s.startswith("'"+name+".")]
        if reports != expected:
            raise SystemExit("Axiom reports differ\n"+result.stdout)
        print(name,len(reports),"standard-axiom reports",flush=True)
    for src in (pressure,here/"Layer.lean",here/"Slack.lean",here/"Reader.lean"):
        data = src.read_text()
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b",data):
            raise SystemExit("Disallowed proof shortcut in "+src.name)
        shutil.copyfile(src,work/src.name)
        run(src.stem)
    for label,source,old,new in [
        ("LayerAtEquality","Layer","(small : l < d)", "(small : l ≤ d)"),
        ("NoStrictGap","Slack","(gap : l+2*r < d)", "(gap : l+2*r ≤ d)")]:
        body = (here/(source+".lean")).read_text()
        if old not in body:
            raise SystemExit("Mutation missing")
        (work/(label+".lean")).write_text(body.replace(old,new,1))
        run(label,True)
print("All checks passed.")
