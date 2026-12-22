"""Reproduce the four independent page checks and compare the entire output."""
from pathlib import Path
import subprocess
import sys
import difflib

def main():
    root = Path(__file__).resolve().parent
    output = []
    for script in ('seven_rows.py','halves.py','energy22.py','p7.py'):
        result = subprocess.run([sys.executable,'-I','-B',str(root/script)],
                                cwd=root, stdout=subprocess.PIPE,
                                check=True, text=True, encoding='utf-8')
        output.append(result.stdout)
    expected = (root/'expected.txt').read_text(encoding='utf-8')
    actual = ''.join(output)
    print(actual,end='')
    if expected != actual:
        diff = difflib.unified_diff(expected.splitlines(True),actual.splitlines(True),
                                    fromfile='expected.txt',tofile='observed')
        raise SystemExit(''.join(diff))
    print("All four checks match expected.txt.")

if __name__ == '__main__':
    main()
