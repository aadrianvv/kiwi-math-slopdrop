# Replay — Wave 19.1

Role of the computation: **SANITY-ONLY**. The theorem (necessity and sufficiency of $`m\mid N`$) and
the companion effectiveness proposition are pure proofs; the scripts below only test the companion
proposition and the face-weight construction on small groups.

Environment: Python 3.13, standard library only. Run from the repository root.

```
python3 results/discrete-geometry-and-tilings/wave-19-1-product-simplex-exact-triangulation-denominator/checks/replay_regular_simplex_product.py
python3 results/discrete-geometry-and-tilings/wave-19-1-product-simplex-exact-triangulation-denominator/checks/independent_abelian_effectiveness.py
```

Runtime: under one second each (2026-12 campaign machine).

Expected output of the first script (sha256 of stdout `2c6ed123b93027a3e0cf1d2f0378e58ca2e14295a65113a5fb658515387655e0`):

```
r=1, m=2, N=2: all character coefficients nonnegative, last numerator degree 4 in s; all face weights checked
r=2, m=4, N=2: all character coefficients nonnegative, last numerator degree 10 in s; all face weights checked
r=2, m=4, N=4: all character coefficients nonnegative, last numerator degree 24 in s; all face weights checked
r=3, m=8, N=2: all character coefficients nonnegative, last numerator degree 22 in s; all face weights checked
```

What it checks: for $`H=(\mathbb Z/2)^r`$ and $`G=H\times H`$, every coefficient of
$`h^*_N(P,\rho;s^N)=\det(I-s^NV)\,\mathrm{Ehr}(P,\rho;s)`$ is a nonnegative integer combination of
irreducible characters (multiplicities computed exactly by the $`\pm1`$ character table), the
series terminates, and for every nonempty $`A\subseteq H`$ (with $`N=m`$) the face weights of the
sufficiency proof are positive integers, constant on stabiliser orbits, summing to $`N`$.

Expected tail of the second script (sha256 of stdout `441503824202cd8a5fb6b2ac3a70cc9f2152b013045726ebdde73c7d5af1b983`):

```
H1=Z(4,) H2=Z(4,) N=2 [exp does not divide N (control)]: numerator polynomial: False; all coefficients effective: False
H1=Z(3,) H2=Z(3,) N=2 [exp does not divide N (control)]: numerator polynomial: False; all coefficients effective: False
H1=Z(2,) H2=Z(3,) N=2 [exp does not divide N (control)]: numerator polynomial: False; all coefficients effective: False
COMPANION CLAIM CONFIRMED ON ALL exp|N CASES
```

It covers $`(H_1,H_2)`$ = $`(\mathbb Z/2,\mathbb Z/3)`$, $`(\mathbb Z/4,\mathbb Z/4)`$, $`(\mathbb Z/3,\mathbb Z/3)`$,
$`((\mathbb Z/2)^2,\mathbb Z/2)`$, $`((\mathbb Z/3)^2,\mathbb Z/3)`$, $`((\mathbb Z/2)^2,(\mathbb Z/2)^2)`$,
$`(\mathbb Z/4,\mathbb Z/2)`$, $`(\mathbb Z/6,\mathbb Z/2)`$ at $`N=\exp(G)`$, plus three negative controls.
Character multiplicities are computed in floating point and asserted to be within $`10^{-9}`$ of an
integer before the sign is read.
