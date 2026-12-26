"""Re-elaborate all proofs, including definitions. No project oleans required."""
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
root = Path(__file__).resolve().parent
groups = [('Fano',23),('Anclaje',10),('Intercambio',13),('Acople',8)]
src = [(root/'Erdos644/Defs.lean').read_text()]
expected = []
for name, count in groups:
    head, body = (root/(name+'.lean')).read_text().split('\n',1)
    if head != ('import Fano' if name == 'Anclaje' else 'import Erdos644.Defs'):
        sys.exit(f'Unexpected import in {name}')
    src.append(body)
    names = re.findall(r'^#print axioms (\w+)$',body,re.M)
    if len(set(names)) != count or len(names) != count:
        sys.exit(f'Check #print queries in {name}')
    space = 'IntercambioPrivadas' if name == 'Intercambio' else name
    for t in names:
        axioms = ('[propext, Quot.sound]' if (name,t)==('Acople','barrera')
                  else '[propext, Classical.choice, Quot.sound]')
        expected.append(f"'Erdos644.{space}.{t}' depends on axioms: {axioms}")
joined = '\n'.join(src)
if re.search(r'\b(sorry|sorryAx|axiom|admit|native_decide)\b',joined):
    sys.exit('Check proof sources')
with TemporaryDirectory() as d:
    p=Path(d)/'Selection.lean'
    p.write_text(joined)
    command=['lean'] if sys.argv[1:]==['--in-env'] else ['lake','env','lean']
    result=subprocess.run([*command,str(p)],cwd=root,capture_output=True,text=True)
    print(result.stdout,end='')
    if result.returncode or result.stdout.splitlines()!=expected:
        sys.exit('Lean check failed. '+result.stderr)
print(f'{len(expected)} declarations checked.')
