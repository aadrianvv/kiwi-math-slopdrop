# R210: exact checks of the binary matrices

**Role: SANITY-ONLY.** The [proof](../PROOF.md) is mathematical. The
[replay](verify.py) tests actual finite matrices without relying on
floating-point approximations or using the Walsh reduction as its
determinant calculation.

From the directory containing `PROOF.md` run:

```sh
python3 -I -B checks/verify.py
```

Use Python 3.12 with assertions enabled (no `-O`). Only the standard
library is required. The replay used Python 3.12.16 on Linux x86-64
and took about 7 seconds. Expect exit code 0 and this output:

```text
s=16, p=3, start=1, order=112, det=1, radix sign=-1, final bits=105
  encoded 0 at order 275
  encoded 1 at order 275
  encoded -113 at order 275
  encoded 26375145977752200703216699047935 at order 275
  encoded -8791715325917400234405566349312 at order 275
s=16, p=3, start=5, order=116, det=1, radix sign=1, final bits=105
  encoded 0 at order 279
  encoded 1 at order 279
  encoded -113 at order 279
  encoded 26375145977752200703216699047935 at order 279
  encoded -8791715325917400234405566349312 at order 279
s=16, p=5, start=1, order=196, det=1, radix sign=1, final bits=188
s=16, p=7, start=3, order=276, det=1, radix sign=-1, final bits=278
s=64, p=3, start=1, order=320, det=1, radix sign=-1, final bits=701
```

* Five systems, with $s=16,64$ and $p=3,5,7$ in the combinations
  above, cover both signs of the conference square and both signs of
  the radix. The two cycles starting at 1 and 5 for $(s,p)=(16,3)$
  in particular test sign changes at fixed dimensions of the main
  block.
* The script checks cycle coverage, the Walsh sign property and the
  conference square. It builds the full binary coefficient matrix
  including all helpers. Fraction-free elimination with row-pivot
  signs checks determinant $+1$, then integer back substitution solves
  for the first inverse column. The residual and **every** designated
  power, including the constant term, are checked.
* For both tested radices at $(16,3)$, five signed readouts are built
  and their determinants recomputed after replacing row one. These
  include zero, a negative integer and the largest positive value
  strictly below the digit limit. The test is not an exhaustive search
  over digit tuples or a verification of the prime-interval estimate.

SHA-256 of `checks/verify.py`:

```text
00175b8d6292129e24b0b3a350c1e2a47da8bbada4d119e1499b3e07d437c89a
```
