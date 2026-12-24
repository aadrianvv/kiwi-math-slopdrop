# Four-knot tests through order 16

The [finite-order argument, §§3 and 7](../results/analysis-probability-and-optimization/r411-karlin-endpoint/PROOF.md) uses three-knot witnesses for 40 pairs. One more knot lets us use the two original bounds in (6) for **all 55 pairs** with $7\le n\le16$ and $3\le k\le n-4$. In this range the endpoint comparison needs neither the analytic improvement to $1/5$ nor the half-line transform tests.

## The claim

Write $r=n-k$, $D_k=T_n^{(k)}(1)$ and $\sigma_n=2^{n-1}n!$. For each of the ten orders there is a single real function $f$ of class $C^{n-1}$ with $|f|\le1$ on the nonnegative half-line and $\operatorname{Lip}(f^{(n-1)})\le\sigma_n$. Simultaneously for all the indicated derivative orders,

$$
\frac{|f^{(k)}(0)|}{D_k}>
\max\left\{\frac3{2k+1},
 \frac{n-1}{(k+1)(n-1+k)}
 \left(4+\frac{2(k+1)}{r-1}\right)^{k/n}\right\}.
$$

The [Lean theorem](KiwiLean/R411/FourKnotWitness.lean) is `KiwiLean.R411.Spline.Four.all_low_orders`. It supplies the endpoint side of this comparison. The interior estimates and the argument producing a stationary competitor are separate steps in Karlin’s theorem.

## Witness and proof

Take $a<b<c<d$ from the [ten integer quadruples](KiwiLean/R411/FourKnotData.lean), dividing each integer by $10^9$. Set

$$
 f(x)=\frac{19}{20}+2^{n-1}
 \left(2(a-x)_+^n-2(b-x)_+^n+2(c-x)_+^n-(d-x)_+^n\right).
$$

For $x\le y$, put $h_z=(z-x)_+-(z-y)_+$. Then $0\le h_a\le h_b\le h_c\le h_d\le y-x$. In particular $0\le h_a+(h_c-h_b)\le h_d$. The last derivative difference, after dividing by $\sigma_n$ and ignoring the overall sign, is $2(h_a-h_b+h_c)-h_d$. Its absolute value is at most $y-x$. This argument includes the knots. [Differentiating the truncated powers](KiwiLean/R411/SplineRegularity.lean) verifies regularity there.

Subdivide each of the four polynomial intervals into 32 equal cells. On a cell $[u,v]$ the degree-$n$ Bernstein control of $(z-x)_+^n$ at index $j$ is $(z-u)^{n-j}(z-v)^j$ for $v\le z$, and is zero for $z\le u$. All cells satisfy one of these conditions for each knot. With denominator $(32\cdot10^9)^n$, integer comparisons bound every unshifted control between $-39/20$ and $1/20$. [Bernstein interpolation](KiwiLean/R411/FourKnotEnvelope.lean) gives the same bounds on the full cells. Beyond $d$ the unshifted expression vanishes. The shift by $19/20$ gives the required norm bound.

Finally, the normalized jet has magnitude

$$
 \frac{\sigma_n(2a^r-2b^r+2c^r-d^r)}{r!D_k}.
$$

The numerator is positive in the given range. The [Chebyshev recurrence](KiwiLean/R411/ChebyshevEndpoint.lean) identifies $D_k$ with the factorial expression used in the certificates. Raising the positive quantities in the second comparison to the $n$th power leaves rational inequalities. Lean checks the controls and comparisons by kernel reduction. Numerical knot selection has no role in the proof.

Run `bash formalization/replays/check-top50-progress.sh R411` from the repository root with the pinned toolchain and dependencies.
