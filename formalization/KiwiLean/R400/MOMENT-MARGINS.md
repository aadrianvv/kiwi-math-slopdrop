# R400: why the last two residue-moment systems are impossible

This chapter checks the end of
[§4 of the Goldberg proof](../../../results/analysis-probability-and-optimization/r400-goldberg-holomorphic-constant/PROOF.md#4-from-winding-and-approximation-to-a-contradiction).
It is independent of the word census. The normalized moment equations (8)
and the amplitude and remainder estimates obtained from (7) are hypotheses.

## One rule for both cases

Let \(\sigma_i\) be the signed integer residues and let \(v_i\) be the
factors in a vanishing weighted sum. If
\(\sum_i \sigma_i v_i=0\) and \(|v_i-1|\le d\), then
\[
  \left|\sum_i\sigma_i\right|
   =\left|\sum_i\sigma_i(v_i-1)\right|
   \le d\sum_i|\sigma_i|.
\]
The two cases supply total and net masses \((4,2)\) and \((5,1)\),
respectively. A strict defect margin below \(1/2\) or \(1/5\) therefore
contradicts the normalized moment.

An exponential perturbation has a rational upper bound. If
\(|g-1|\le d\) and \(|r|\le s<1\), split
\[
 g e^{-r}-1=(g-1)e^{-r}+(e^{-r}-1).
\]
Using \(e^s\le(1-s)^{-1}\), Lean proves
\(\left|g e^{-r}-1\right|\le (1+d)/(1-s)-1\).
Thus the first case, with \(g=1\) and \(s=47/200\), has defect at most
\(47/153<1/2\).

## The linear trial polynomial in the second case

With \(0\le x\le 27/50\) and \(|z|\le1\), the actual model is
\((1+yz)e^{-xz}\), with \(y=x(1+x^2/6)/(1+x^2/2)\).
Its first three nonconstant terms are
\(-az-bz^2+az^3\), where \(a=x-y\) and \(b=xy-x^2/2\). On the unit circle,
\[
 -az-bz^2+az^3=z^2\bigl(a(z-\bar z)-b\bigr).
\]
The real and imaginary parts are orthogonal. Lean checks
\(4a^2+b^2<(153/1000)^2\) over the whole amplitude interval and transfers
the resulting bound to the disk by the maximum modulus principle.

For the remaining terms, the code uses two finite Taylor truncations
(through degrees five and four), bounds the explicit fourth and fifth
coefficients, and applies the complex exponential remainder theorem.
At \(R=27/50\) the resulting rational bound is
\[
 \frac{3R^4}{24}+\frac{4R^5}{120}
   +\frac{7R^6}{4320}+\frac{R^6}{100}<\frac{13}{1000}.
\]
This gives model defect at most \(83/500\). With the remaining logarithmic
error at most \(1/40\), the combined defect is at most \(191/975<1/5\).

The zeroth and first moments allow the affine multiplier \(1+yz\):
their linear combination is exactly the vanishing weighted sum needed
above. The exported theorems
`KiwiLean.R400.oneMomentIncompatible` and
`KiwiLean.R400.twoMomentsIncompatible` state these conclusions at any
finite family of marked points. They do not derive the moments from
winding, establish (7), or prove the holomorphic Goldberg theorem.

## Replay

From the repository root:

~~~sh
(cd formalization && lake env lean --error=hasSorry -DwarningAsError=true KiwiLean/R400/MomentMargins.lean)
~~~

The inequalities use exact rational arithmetic and existing Mathlib theorems
for the exponential and maximum modulus. No floating point or native
decision procedure is used.
