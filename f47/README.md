# A finite certificate for f(4,7) = 3

[Paper](f47.pdf) · [LaTeX](f47.tex) · [Certificate](cert_4_3.txt)

Use a 64-bit machine, a POSIX shell, Python 3.10 or later and a C++17 compiler such as Clang or GCC. Run the entire check from the downloaded directory.

~~~sh
sh check.sh
python3 counts.py cert_4_3.txt
~~~

Both C++ programs must exit successfully on the original data. Expect 249080 nodes and 38808191 representatives, with 38505328 local obstructions and 302863 earlier matches. Both final negative controls must report a missing root in Spanish. The independent Python count also reports 46880344 traces before symmetry reduction. Use only the supplied data with these specialized checkers.

Check the optional abstract lemma with Lean 4.36.0 by running **lean Descent.lean**. It assumes the root and descent properties proved for this instance by the paper and the certificate checks. It does not evaluate the data in Lean.
