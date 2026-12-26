#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 - <<'PY'
from pathlib import Path
import hashlib
data=Path('cert_4_3.txt').read_bytes()
if hashlib.sha256(data).hexdigest()!='77abb7376db6c7a29648479e943f7d0b7174d5b9cd20015be9cfc9ce5beed000':
    raise ValueError('certificate checksum')
rows=data.splitlines()
if len(rows)!=249080 or rows[-1]!=b'N 4 1 15 14': raise ValueError('root')
for row in rows:
    tag,*values=row.split()
    n,m,*masks=map(int,values)
    edges,T=masks[:-1],masks[-1]
    u=0
    for v in edges:
        if v<1 or v>=2**59 or bin(v).count('1')!=4 or not v&T: raise ValueError(row)
        u|=v
    if not (tag==b'N' and 1<=m==len(edges)==len(set(edges))<=24 and 4<=n<=59
            and u==(1<<n)-1 and T>0 and T&~u==0 and bin(T).count('1')<=3):
        raise ValueError(row)
print('Input structure OK')
PY
sed '$d' cert_4_3.txt > "$work/no-root"
for v in vf verif; do
  "${CXX:-c++}" -std=c++17 -O3 "$v.cpp" -o "$work/$v"
  "$work/$v" cert_4_3.txt 4 3 > "$work/log"
  cat "$work/log"
  grep -q 'comprobados=249080 respuestas=38808191 .*38505328' "$work/log"
  if "$work/$v" "$work/no-root" 4 3 > "$work/negative" 2>&1; then exit 1; fi
  grep 'falta la raiz' "$work/negative"
done
