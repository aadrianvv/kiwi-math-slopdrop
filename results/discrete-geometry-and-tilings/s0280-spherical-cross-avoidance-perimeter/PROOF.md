# A sharp perimeter limit for avoiding a single spherical distance

Research draft, 18 December 2026. Let \(S^s\) have normalized round area \(\sigma\), \(s\ge2\) fixed, and let \(d\) denote geodesic distance. Write \(I_s(p)\) for the normalized perimeter of a spherical cap of measure \(p\). In particular \(I_s(1/2)=|S^{s-1}|/|S^s|\). All avoidance conditions below concern the **single exact distance**, not an interval of distances.

For \(0<\epsilon<\pi/4\), call \(A,B\subset S^s\) cross-avoiding when \(d(x,y)\ne\epsilon\) for all \(x\in A,y\in B\). The sets need not be individually independent. If \(p\in(0,1)\), define
\[
 D_s(p,\epsilon)=\inf\{1-\sigma(A)-\sigma(B):
                \sigma(A)=p,\ A,B\text{ measurable and cross-avoiding}\}.
\]
**Theorem.** As \(\epsilon\downarrow0\),
\[
 D_s(p,\epsilon)=\epsilon I_s(p)+o(\epsilon).
 \tag{1}
\]
If a sequence of pairs with \(\sigma(A_\epsilon)\to p\) attains the leading cost, i.e. its normalized deficit tends to \(I_s(p)\), then \(A_\epsilon\) tends in measure, after rotations, to a cap of measure \(p\), and \(B_\epsilon\) tends to its complement under the same rotations.

More generally the functional \((1-\sigma(A)-\sigma(B))/\epsilon\) on cross-avoiding pairs, with \(+\infty\) off that class, has a \(\Gamma\)-limit in \(L^1\times L^1\) equal to \(\operatorname{Per}(A)\) if \(B=A^c\) almost everywhere, and \(+\infty\) otherwise. Bounded-cost pairs are relatively compact along every sequence \(\epsilon\downarrow0\). Here \(\operatorname{Per}\) is distributional perimeter divided by \(|S^s|\). Since cross-avoidance is pointwise, when treating the functionals on equivalence classes of indicators, call a class admissible if it has cross-avoiding measurable representatives.

As a consequence, writing \(\alpha_s(\theta)\) for the maximal measure of a set on \(S^s\) containing no pair at geodesic distance \(\theta\), we obtain
\[
 \boxed{\displaystyle
 \alpha_s(\pi-\epsilon)=
 \frac12-\frac{|S^{s-1}|}{2|S^s|}\,\epsilon+o(\epsilon).}
 \tag{2}
\]
The near-extremizers at order \(o(\epsilon)\) converge to hemispheres in measure up to rotations. This proves the first-order near-antipodal conclusion of [DeCorte–Pikhurko, 2015, §10, conjecture following (18)](https://arxiv.org/pdf/1502.05030#page=20) on \(S^2\), and its natural analogue on all fixed spheres of dimension at least two. On \(S^2\) the correction is \(-\epsilon/4\). Their one-cap lower construction is credited. It does not establish exact one-cap maximality for any fixed nonzero \(\epsilon\). It is also distinct from [Ibiapina et al., October 2026](https://arxiv.org/abs/2610.27523), about the orthogonal angle, not the near-antipodal endpoint. The proof uses a nonlocal-perimeter compactness step of the familiar type used for nonlocal difference functionals (compare [Ponce–Spector](https://doi.org/10.1016/j.na.2016.08.028)); the sharp coefficient below does not follow from angular averaging, and uses local unit directions for the hard avoidance constraint.

## 1. Compactness from two steps of spherical averaging

Use Borel representatives by taking Borel subsets of full measure inside the original sets. This preserves pointwise avoidance and every \(L^1\) or volume calculation. Write \(f=1_A,g=1_B\) and \(\Delta=1-\int(f+g)\). Let \(T_\epsilon\) average over the distance-\(\epsilon\) sphere about the argument. It is positivity preserving, preserves integrals by rotation invariance, and is an \(L^1\) contraction. Cross-avoidance implies
\[
 e=1-g-T_\epsilon f\ge0,\qquad
 e'=1-f-T_\epsilon g\ge0.
\]
Both errors have integral \(\Delta\), so \(\Delta\ge0\). Also \(T_\epsilon^2f-f=e'-T_\epsilon e\), and consequently
\[
                  \|T_\epsilon^2f-f\|_1\le2\Delta .
 \tag{3}
\]
For a binary \(f\), the left side is exactly the two-step kernel integral of \(|f(x)-f(y)|\).

The two-step kernel has a density \(K_\epsilon(r)\) with respect to \(\sigma\), where \(r\) is distance from the original point. For \(0<r\le\epsilon\) it is bounded below by \(c_s\epsilon^{-s}\), with \(c_s>0\) independent of small \(\epsilon\). Indeed the spherical cosine rule for the two steps reads
\[
 t=\frac{\cos r-\cos^2\epsilon}{\sin^2\epsilon},
\]
where \(t\) has density proportional to \((1-t^2)^{(s-3)/2}\) as a coordinate on \(S^{s-1}\). Dividing its radial density by the round radial density \(\mathrm{const}\cdot\sin^{s-1}r\) gives
\[
 K_\epsilon(r)=\mathrm{const}_s
      \frac{\sin^{2-s}r}{\sin^2\epsilon}(1-t^2)^{(s-3)/2}.
\]
On \(0<r\le\epsilon\) we have \(1-t\asymp (r/\epsilon)^2\), \(1+t\asymp1\), and \(\sin r\asymp r\), so \(K_\epsilon(r)\asymp \epsilon^{1-s}/r\). This is where \(s\ge2\) is used.

Now let the deficit along a sequence be \(O(\epsilon)\). Equation (3) bounds
\[
 \epsilon^{-s}\iint_{d(x,y)\le\epsilon}|f(x)-f(y)|\,d\sigma(x)d\sigma(y)
                     \le C_s\Delta .
 \tag{4}
\]
Convolve \(f\) with a smooth normalized radial cutoff supported in \(d(x,y)<\epsilon/2\), of size \(O_s(\epsilon^{-s})\) and gradient \(O_s(\epsilon^{-s-1})\). The normalization is independent of \(x\); subtract \(f(x)\) in the differentiated integral. It follows that the mollifications are \(O(\Delta)\) from \(f\) in \(L^1\), and have gradients bounded in \(L^1\) by \(C_s\Delta/\epsilon\). Compactness in \(L^1\) and lower semicontinuity of variation give a subsequential limit \(f_0=1_{A_0}\) of finite perimeter. The limit is an indicator since the original indicators converge strongly in \(L^1\). The cap-radius averaging operators approximate the identity strongly on each fixed \(L^1\) function by density of continuous functions and contraction, and hence \(T_\epsilon f\to f_0\). Thus \(g\to1-f_0\) by the vanishing error \(e\). This establishes compactness along vanishing-distance sequences and complementarity of all bounded-cost limits.

## 2. The sharp lower coefficient via opposite individual shifts

Take any subsequence with \(f_\epsilon\to f_0\) and bounded normalized deficit. Fix a smooth partition of unity \(\{\varphi_j\}\) subordinate to tangent charts, and choose for each \(j\) a smooth tangent vector field \(V_j\) of unit length on a neighborhood of \(\operatorname{supp}\varphi_j\). Extend it smoothly with cutoff elsewhere, without requiring global unit length. The two maps
\[
                 \Phi_{j,\epsilon}^{\pm}(x)=\exp_x(\pm\epsilon V_j(x))
\]
are global diffeomorphisms for small \(\epsilon\): they are \(C^1\)-close to the identity and are local diffeomorphisms homotopic to the identity, hence coverings of degree one. On \(\operatorname{supp}\varphi_j\) they move by exactly the forbidden distance. Thus, for \(f^\pm=f_\epsilon\circ\Phi_{j,\epsilon}^{\pm}\),
\[
         2(1-g_\epsilon)-f^+-f^-\ \ge\ |f^+-f^-|.
 \tag{5}
\]
This follows for the two bits \(f^+,f^-\), because either \(g_\epsilon=1\) and both bits vanish, or \(g_\epsilon=0\) and the inequality is immediate.

Under pushforward by \(\Phi_{j,\epsilon}^{\pm}\), any fixed smooth density \(\psi\,d\sigma\) becomes
\[
        [\psi\mp\epsilon\,\operatorname{div}(\psi V_j)+O(\epsilon^2)]\,d\sigma,
 \tag{6}
\]
with the error uniform on the compact sphere. This is the ordinary first-order inverse-Jacobian formula; the maps have velocity \(\pm V_j\) at zero. Multiply (5) by \(\varphi_j\), sum and integrate. In the sum of the plus and minus shifted terms, the first-order Jacobians in (6) cancel. Since \(\sum\varphi_j=1\), we obtain
\[
     \Delta_\epsilon+O(\epsilon^2)
            \ge\sum_j\int\varphi_j
                  \left|\frac{f_\epsilon\circ\Phi_{j,\epsilon}^{+}
                                      -f_\epsilon\circ\Phi_{j,\epsilon}^{-}}2\right|\,d\sigma .
 \tag{7}
\]
After division by \(\epsilon\), the difference quotient in each term converges distributionally to the directional measure \(V_j\cdot D f_0\). Indeed against any smooth \(\psi\), subtraction in (6) gives the limit \(-\int f_0\,\operatorname{div}(\psi V_j)\,d\sigma\), using strong \(L^1\) convergence of the varying \(f_\epsilon\). Testing with \(|\psi|\le\varphi_j\) yields
\[
      \liminf_{\epsilon\downarrow0}\Delta_\epsilon/\epsilon
            \ \ge\ \sum_j\int \varphi_j\,|V_j\cdot D f_0|.
 \tag{8}
\]
Normalizing does not add a geometric factor: for any smooth tangent \(X\) with \(\|X\|_\infty\le1\), use sufficiently small tangent charts and choose the unit fields \(V_j\) so that \(X\) differs from \(|X(x_j)|V_j\) uniformly by at most \(\eta\) on each support, with the usual local orthonormal trivialization (if \(X(x_j)=0\), either unit direction works). The right side of (8) is then at least \(\int X\cdot Df_0-\eta |Df_0|(S^s)\). Sending \(\eta\downarrow0\) and taking the supremum over \(X\) proves \(\liminf\Delta_\epsilon/\epsilon\ge\operatorname{Per}(A_0)\).

For the matching recovery sequence, first take a fixed smooth domain \(A_0\) and \(B_\epsilon=\{x:d(x,A_0)>\epsilon\}\). The outer tube formula gives \(\Delta_\epsilon/\epsilon\to\operatorname{Per}(A_0)\). An arbitrary finite-perimeter set has smooth approximations in measure with convergent perimeters. One direct construction on the sphere is to average its indicator by smooth rotational approximate identities, which do not increase total variation, then choose regular levels by coarea; use levels bounded away from 0 and 1 by a quantity going to zero slower than the \(L^1\) smoothing error. A diagonal sequence of these domains and their outer complements gives the claimed recovery. At an infinite-perimeter or noncomplementary limit the \(\Gamma\) liminf statement follows by the bounded-cost compactness and (8); the recovery upper bound is vacuous there. This proves the \(\Gamma\)-limit.

## 3. Fixed-mass and antipodal consequences

At fixed \(p\), use a cap of measure \(p\) as \(A\), with the outside of its outer \(\epsilon\)-neighborhood as \(B\), to obtain \(D_s(p,\epsilon)\le \epsilon I_s(p)+O_p(\epsilon^2)\). For the reverse inequality take a nearly minimizing sequence; its bounded normalized cost gives a compactness limit \(A_0\) of measure \(p\). By (8) and spherical isoperimetry it costs at least \(I_s(p)\). The isoperimetric equality statement for finite-perimeter sets, e.g. [Bögelein–Duzaar–Fusco (2017)](https://www.iris.unina.it/handle/11588/633341), makes every limit cap-shaped at equality, giving the stability assertion. The same proof handles varying masses tending to \(p\).

If \(E\) avoids distance \(\pi-\epsilon\), the pair \((E,-E)\) cross-avoids distance \(\epsilon\). Thus \(p_\epsilon=\sigma(E)\le1/2\) by (3)'s nonnegative error. Conversely an open cap of radius \((\pi-\epsilon)/2\) avoids the forbidden distance and has measure \(1/2-\epsilon I_s(1/2)/2+O_s(\epsilon^3)\) by the round cap area formula. For near-extremizers this ensures \(p_\epsilon\to1/2\) with deficit \(O(\epsilon)\). Apply (8) and spherical isoperimetry at mass \(1/2\) to obtain the matching coefficient and hemispherical stability in (2).
