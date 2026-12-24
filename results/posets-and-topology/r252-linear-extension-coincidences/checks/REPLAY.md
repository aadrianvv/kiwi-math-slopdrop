# R252: conditional transfer replay

**Role: SANITY-ONLY.** The [proof](../PROOF.md) is independent of this finite check. The [checker](verify.py) uses only Python's standard library.

From the directory containing `PROOF.md` run with assertions enabled:

~~~sh
python3 -I -B -u checks/verify.py
~~~

Python 3.12.16 on Linux x86-64, exit code 0. Expected output:

~~~text
11 formulas; 748 labelings; 5440 exact transfer matrices checked.
~~~

Boolean Möbius inversion computes the multilinear coefficients from the tests. The four oriented matrix entries are computed from the lower-vertex multiplicities. Their ratio is checked by multiplying rational contributions on consecutive coordinate gaps, without numerical logarithms. The script checks reversal symmetry, assignment-independent products, selector signs, and the two deleted-vertex initial weights.

The cases include unused variables, repeated literals, contradictory clauses, both boundary orders, failed overlaps and a fixed-seed sample. This checks the integrand, not a full extension enumeration, the pinning transformation or the mixed-volume formula.

SHA-256 of `checks/verify.py`:

~~~text
737ce297c8f71101bc8627e87a029d9af84003a4ed77e4a09f68da1e84c1fc41
~~~
