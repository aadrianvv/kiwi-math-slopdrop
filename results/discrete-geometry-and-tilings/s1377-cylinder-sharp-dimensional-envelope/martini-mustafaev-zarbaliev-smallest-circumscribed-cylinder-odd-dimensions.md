# Ellipsoids do not maximize the smallest circumscribed cylinder in odd dimensions

**Theorem.** For every odd \(n\ge3\), there is an origin-symmetric convex polytope whose minimum volume of a circumscribed cylinder, divided by its own volume, is strictly larger than the corresponding ratio for any ellipsoid. More precisely, put \(N=n-1\), \(q_N=2^{-N}\binom N{N/2}\), and choose \((N-1)/N<a<1\). If \(K_a\) is the unit ball of the norm
\[
 g_a(x)=\sum_{j=1}^{N-1}|x|_{(j)}+a|x|_{(N)}
 \qquad(|x|_{(1)}\ge\cdots\ge |x|_{(n)}),
\]
then this minimum ratio is exactly
\[
 \boxed{\quad n q_N+
      q_N\,\frac{(Na-N+1)(1-a)}{N-1+a^2}\quad}.                        \tag{1}
\]
It is attained at a cylinder direction proportional to \((1,\ldots,1,a,0)\), with \(N-1\) ones. The first term \(nq_N\) alone is the ellipsoid value.

**Scope and priority.** [Mustafaev, *Open Problems for Inscribed Cones and Circumscribed Cylinders* (2023), Problem 3, p. 1](https://gexinonline.com/uploads/articles/article-cpam-104.pdf#page=1) poses the projection-times-line-section problem with the body's own volume in the denominator (Problem 5 concerns polar volume). The [introduction of Martini–Mustafaev–Zarbaliev, *Aequationes Mathematicae* 99 (2025)](https://link.springer.com/article/10.1007/s00010-024-01109-6) explicitly asks for the maximum, over origin-symmetric convex bodies, of the minimum projection-times-radial ratio. They credit Petty's opposite extremization (the minimum over bodies of the **largest** cylinder), not the present ratio. The present theorem excludes ellipsoids as maximizers in every odd dimension and gives an exact family, but does not determine the largest possible value or attribute a separate ellipsoid conjecture to those authors. Targeted searches did not locate the counterexample.

## 1. Cylinder volume and the signed-permutation formula

For a unit direction \(u\), take all lines parallel to \(u\) meeting \(K\), and cap this cylinder by supporting hyperplanes at \(\pm\rho_K(u)u\), where \(\rho_K(u)\) is radial distance. On every line over the projection \(K|u^\perp\), the separation between caps measured along the line is \(2\rho_K(u)\), regardless of the choice of supporting normal. Thus the ratio is \(2\rho_K(u)b_K(u)/V(K)\), where \(b_K(u)=V_{n-1}(K|u^\perp)\) and \(V=V_n\). The minimum is affine invariant, since invertible linear maps take cylinder lines, radial points and their support planes to the corresponding objects and preserve volume ratios. On the Euclidean ball it is \(2\kappa_{n-1}/\kappa_n=nq_N\), by the gamma formula with \(n\) odd.

The norm \(g_a\) is the combination with weights \(1-a,a\) of the sums of the largest \(N-1,N\) absolute coordinates. On each open sign-and-order cone its gradient permutes the vector \((1^{N-1},a,0)\) and signs its entries. Each such cone has the same cone measure on \(\partial K_a\), by signed-permutation symmetry. In Cauchy's projection formula, if \(\nu\) is the outer unit normal at a differentiable point \(x\) of \(\partial K_a\), then \(\nu/(x\cdot\nu)=\nabla g_a(x)\), since \(g_a\) is one-homogeneous and \(g_a(x)=1\). Cone measure is \((x\cdot\nu)dS(x)/(nV(K_a))\). Consequently, extending the quotient homogeneously to all nonzero directions, we obtain
\[
 \frac{2\rho_{K_a}(u)b_{K_a}(u)}{V(K_a)}
 =\frac{n F_a(u)}{g_a(u)},\qquad
 F_a(u)=\mathbf E_{\varepsilon,\pi}
        \left|\sum_i\varepsilon_i u_i A_{\pi(i)}\right|,
 \quad A=(1^{N-1},a,0).
\tag{2}
\]
Here \(\pi\) is a uniform permutation and the \(\varepsilon_i\) are independent symmetric signs. The finitely many order ties do not affect cone measure.

The numerator is symmetric, unconditional and convex. In particular it is nondecreasing in each absolute coordinate when the others are fixed: conditioned on the other signs and permutation, averaging the remaining sign gives \((|v+r|+|v-r|)/2=\max(|v|,|r|)\). Restrict to nonnegative sorted \(u\). Set its smallest coordinate to zero without changing the denominator or increasing the numerator. Keeping the next smallest coordinate fixed, average all permutations of the other \(N-1\) coordinates: the denominator is unchanged and the numerator decreases by convexity. Homogeneity reduces minimization of (2) exactly to \(u=(1^{N-1},t,0)\), \(0\le t\le1\).

## 2. Exact one-variable minimization

Let \(S_j\) be a sum of \(j\) independent symmetric signs, with \(S_0=0\). Put \(q=2^{-(N-2)}\binom{N-2}{(N-2)/2}\) and \(D=\mathbf E|S_{N-2}|=(N-2)q\). In the random assignment of the zero coefficient and the \(a\)-coefficient to two distinct coordinates of \((1^{N-1},t,0)\), the following table gives the count out of \(nN\) assignments and the corresponding sign-averaged absolute sum.
 
| Zero coefficient at | \(a\)-coefficient at | Count | Sign average |
| --- | --- | ---: | --- |
| zero coordinate | \(t\) coordinate | \(1\) | \(D+q\) |
| zero coordinate | unit coordinate | \(N-1\) | \(D+q\max(a,t)\) |
| \(t\) coordinate | zero coordinate | \(1\) | \(D+q\) |
| \(t\) coordinate | unit coordinate | \(N-1\) | \(D+qa\) |
| unit coordinate | zero coordinate | \(N-1\) | \(D+qt\) |
| unit coordinate | \(t\) coordinate | \(N-1\) | \(D+qat\) |
| unit coordinate | another unit coordinate | \((N-1)(N-2)\) | \(D+q(a+t-1)_+\) |

For an even base sum \(S_{N-2}\), only its zero values can be affected by adding signed terms of total size at most two; at zero the two-term sign average is \(\max(a,t)\). Also \(\mathbf E|S_{N-1}|=D+q\). In the last row, absent for \(N=2\), the base sum is odd \(S_{N-3}\) and has mean absolute value \(D\). Only values of absolute size one contribute an increment, and their probability is \(2q\). At either such value the increment is \((a+t-1)_+/2\). Thus the table is also valid at endpoints where signed values tie.

Sum the table, divide by \(nN\), use \(q_N=q(N-1)/N\) and \(g_a(1^{N-1},t,0)=N-1+at\). Subtracting the ellipsoid ratio in (2) gives the identity
\[
 \frac{nF_a(1^{N-1},t,0)}{N-1+at}-nq_N
 =q_N\,\frac{\Gamma_a(t)}{N-1+at},\quad
 \Gamma_a(t)=\max(a,t)+a+t-Nat-1+(N-2)(a+t-1)_+ .
\]
On \(0\le t\le1-a\) the numerator is \(2a-1+(1-Na)t\), decreasing and positive because its right-end value equals that in the next interval. On \(1-a\le t\le a\) it is \((Na-N+1)(1-t)\), positive and decreasing. Thus the quotient decreases up to \(a\). On \(a\le t\le1\) the numerator is \((1-a)(Nt-N+1)\); dividing by \(N-1+at\) gives a strictly increasing positive function (the derivative numerator is \((1-a)(N-1)(N+a)\)). The minimum is attained at \(t=a\), and substitution yields (1). For example \(a=3/4\) gives the explicit three-dimensional ratio \(77/50=1.54>3/2\).
