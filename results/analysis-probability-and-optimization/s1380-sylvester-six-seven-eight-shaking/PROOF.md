# The triangle minimizes planar eight-point convex position

Let \(p_n(K)\) be the probability that all \(n\) independent uniform points from a planar convex body \(K\) are vertices of their convex hull.

**Theorem.** For every planar convex body \(K\), \(p_8(K)\ge 323/66150\), with equality exactly for triangles.

Use the conditional chain and coefficient identities (1)–(5) from the [six-point manuscript](sylvester-six-shaking.md), for \(m=n-2\) interior abscissae and \(f=m+1\). These identities are valid for every \(m\). For nonempty interior-label multisets \(P,Q\) and fixed endpoint degrees \(a,b\), where \(|P|+|Q|+a+b=m\), write
\[
  E(P,Q;a,b)=D(P,Q,a,b)-D(PQ,\varnothing,a,b).
\]
We first reduce the strict positivity of all such differences to the case of distinct interior labels. This reduction works at every sample size and is separate from the finite eight-point certificate.

## 1. Removing collisions of hinge labels

Fix every labeled derivative except one interior label that shares its site with another label, and let its coordinate \(u\) vary over \([x_0,x_f]\). The derivative in the movable hinge direction is interpreted using the Green vector
\[
  g_{u}(i)=\frac{(\min(x_i,u)-x_0)(x_f-\max(x_i,u))}{x_f-x_0}.
\]
It is zero at \(u=x_0,x_f\), **not** the separate endpoint-height direction from the chain formulas. For each interior site \(i\), this is a nonnegative concave tent as a function of \(u\), affine off \(x_i\).

In either \(D\) term, apply the derivative in this variable first on whichever chain receives it. Pinning the first site applies the first derivative recursion before the other, fixed derivatives. Thus \(D\) is a nonnegative linear combination of the tents \(g_u(i)\): the weights are the fixed remaining child derivatives and the other chain's derivative. This remains true for the endpoint sums; now neither their index ranges nor their weights depend on \(u\).

Let \(W\) be the set of occupied *interior* sites among the fixed labels, without regard to color. In the **aligned** \(D\) term, the coefficient of \(g_u(i)\) vanishes at every \(i\in W\). Indeed, when pinning \(i\), the remaining fixed unit hinge at \(i\) is affine on both child intervals and has zero residual on either side, so its derivative kills the term. In particular aligned \(D\) is discrete harmonic at every site in \(W\), while mixed \(D\) is discrete superharmonic there. Here harmonicity means equality with the interpolation of the immediately adjacent abscissae; for a function \(F\) at \(x_i\) the interpolation weights for its values at \(x_{i-1},x_{i+1}\) are
\[
  \frac{x_{i+1}-x_i}{x_{i+1}-x_{i-1}},
  \qquad
  \frac{x_i-x_{i-1}}{x_{i+1}-x_{i-1}} .
\]
Thus \(E\) is superharmonic on \(W\) and zero at the two exterior states. Start the corresponding nearest-neighbor walk at the repeated site; stop on first reaching an interior site outside \(W\) or an exterior state. On the finite path this stopping time is almost surely finite. Equivalently, on each contiguous block of \(W\), compare with the affine interpolant of the two neighboring boundary values. Since at most \(m-1\) distinct interior sites can be occupied by the fixed labels, every block of \(W\) has at least one adjacent vacant interior site. The walk reaches such a vacancy with strictly positive probability. There the number of distinct labels has increased by one. Induction downward on the number of distinct labels proves strict positivity for all multisets if it holds for all distinct configurations. Neither color size nor either endpoint degree is changed by this step.

## 2. Exact comparisons for six interior abscissae

The [integer certificate](sylvester-eight-shaking-certificate.py) checks \(m=6\). It clears the same denominators and strips common positive gap factors exactly as in the [seven-point proof](sylvester-seven-shaking.md). It omits only repetitions, color exchanges (\(P>Q\)), and reflected endpoint degrees (\(a>b\)). For each comparison, the expanded polynomial has nonnegative coefficients and at least one positive coefficient. The nine rows below give all 496 comparisons. Run `python3 sylvester-eight-shaking-certificate.py 6`, or split them into independent runs with the two extra arguments \(a,b\).

| \(a\) | \(b\) | Comparisons | Nonzero coefficients | Sum of coefficients | Smallest nonzero | Largest |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 31 | 310969 | 1740364048 | 2 | 851198 |
| 0 | 1 | 90 | 1038303 | 18873979324 | 1 | 4011376 |
| 0 | 2 | 105 | 1070884 | 34913917596 | 1 | 12128540 |
| 0 | 3 | 60 | 368440 | 4065212172 | 1 | 1621023 |
| 0 | 4 | 15 | 15114 | 4891236 | 1 | 17122 |
| 1 | 1 | 105 | 2176073 | 216650044768 | 2 | 46605600 |
| 1 | 2 | 60 | 1074467 | 79771220571 | 2 | 19037381 |
| 1 | 3 | 15 | 139659 | 2115569015 | 2 | 1766976 |
| 2 | 2 | 15 | 221112 | 15010907136 | 2 | 16054764 |

The pure-color coefficients are unchanged by shaking. By §1 and the certificate all mixed coefficients decrease strictly, giving strict decrease for any abscissa tuple with a positive interior slope drop on each side. One can use the monomial taking one slope drop from each side and \(a=4,b=0\). The extremal-diagonal argument of the six-point proof supplies a positive-measure set of such tuples for every nontriangle, in an appropriate direction. Its affine normalization and compactness argument now show that only triangles minimize \(p_8\). Valtr's known triangle formula \(2^8(21)!/((7!)^3(16)!)\) is \(323/66150\).

This is the triangle lower bound at eight points. The all-sample-size lower bound is not claimed. The [all-sample-size ellipse upper bound](../../discrete-geometry-and-tilings/s0004-ellipse-convex-position/PROOF.md) is a separate theorem.
