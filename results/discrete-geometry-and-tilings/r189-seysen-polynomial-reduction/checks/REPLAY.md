# R189: exact rational checks for the shear construction

**Role: SANITY-ONLY.** The [proof](../PROOF.md) does not rely on a computation. This program checks finite instances of [SHEARS.md](../SHEARS.md), not Gaussian estimates, the existence of a well-conditioned Gram–Schmidt flag, or an algorithm for general lattices.

From the directory containing `PROOF.md`, with Python 3 and SymPy installed:

```sh
python3 -B checks/verify.py
```

Run with assertions enabled (no `-O` or `PYTHONOPTIMIZE`). The replay used Python 3.12.16 and SymPy 1.14.0 on Linux x86-64. The only direct nonstandard import is SymPy; install it in an isolated environment with `python3 -m pip install sympy==1.14.0` if needed. The observed runtime was about 3 seconds. Exit code 0 and the following line are expected:

```text
exact right multipliers verified: 135
```

- **75 exhaustive inputs in a finite family.** For sizes 1 to 4 the entries strictly above the diagonal belong to {0, −1/2}. The counts are 1, 2, 8, 64.
- **60 fixed-seed rational inputs.** Four matrices at each size 2 to 16, using `Random(235235)`. Numerators are drawn from the integers in [−500, 500] and denominators from {1, 2, 7, 11, 19}.
- For every input, the [checker](verify.py) recomputes the full matrix product after every offset and checks new integrality and preservation of earlier offsets. At the end it checks an integer upper triangular right multiplier of determinant 1, the product identity, the two square-zero matrices, the inverse formula, and the entry bounds for the matrix and its inverse. All arithmetic in these assertions is exact.

SHA-256 of `checks/verify.py`: `2ff3ba33afaa554f9b0f8b6fdfea03a1f47981b2adbd9b802096eea2285426ad`.
