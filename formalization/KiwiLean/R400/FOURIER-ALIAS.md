# R400: from the 24 samples to a true Fourier coefficient

This chapter formalizes the sampling-to-coefficient step of
[§5 of the Goldberg proof](../../../results/analysis-probability-and-optimization/r400-goldberg-holomorphic-constant/PROOF.md#5-verification-of-6-and-fourier-bounds)
and the error allowance used by `checks/general.py::fourier`. The inputs
are the convergent exact Fourier series at the stated sample points and
the coefficient bound (9), \( |D_k|\le3000/6^{|k|}\).

## Why aliasing occurs

Write \(\omega=\exp(2\pi i/24)\). Sample number \(j=0,\ldots,23\) has
angle \(\theta_j=2\pi(j-12)/24\), just as in the Python replay. After
multiplying the series by the \(n\)-th inverse character and taking the
finite average, the \(k\)-th coefficient is multiplied by
\[
  \frac1{24}\sum_{j=0}^{23}\omega^{(j-12)(k-n)}.
\]
If \(24\) divides \(k-n\), every term is one. Otherwise the geometric
sum is zero. Lean verifies this orthogonality and the summable
reindexing, so the exact average is \(\sum_{\ell\in\mathbb Z}D_{n+24\ell}\).
It is not a quadrature approximation.

## Where the error allowance comes from

Set \(r=6^{-24}\). The triangle inequality gives
\[
  24|\ell|\le |n+24\ell|+|n|,\qquad
  |D_{n+24\ell}|\le 3000\,6^{|n|}r^{|\ell|}.
\]
Remove the \(\ell=0\) term and sum the two geometric tails, starting
at exponent one. For \(|n|\le10\), the resulting error in the average is
at most
\[
  \frac{6000}{(1-r)\,6^{24-|n|}}
  \ \le\ \frac{6001}{6^{24-|n|}}.
\]
The last comparison is exact rational arithmetic.

## Handoff to the integer interval replay

`norm_le_rectangleMass` proves that a valid enclosing rectangle bounds
complex magnitude by the sum of its real and imaginary absolute bounds,
as in `Z.mag`. Given such a cap on the discrete average,
`fourierCoefficientCap24` transfers the cap plus the alias allowance to
the true coefficient. It also permits a constant offset.

- At zero, a cap below \(1/10\) for the shifted coefficient forces the
  integer winding to be \(-t\), **assuming** it is an integer.
- At nonzero modes, the millionth cap transfers to the logarithm
  coefficient, **assuming** its magnitude is \(|D_n|/|n|\).

This chapter does not derive (9) from the strip estimate, prove the
sample interval enclosures or their arithmetic, supply the whole table
(10), certify the majorant in §6, or prove the Goldberg theorem.

## Replay

From the repository root:

~~~sh
(cd formalization && lake env lean --error=hasSorry -DwarningAsError=true KiwiLean/R400/FourierAlias24.lean)
~~~

The Lean inequalities use exact arithmetic and summability. They do
not use floating point or a native decision procedure.
