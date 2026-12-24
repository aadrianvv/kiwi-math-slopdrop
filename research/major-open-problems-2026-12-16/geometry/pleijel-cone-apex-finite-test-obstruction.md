# Arbitrarily many reversals of the Pleijel optimal apex, even with both limiting centers fixed

Same package as the Belloni–Horstmann–Kawohl cone-apex counterexamples. This is a finite-test obstruction and an arbitrarily long qualitative oscillation, not a separate named-question result.

**Theorem.** Fix \(c\in(0,1/3)\), and the analytic strictly positively curved planar body with support \(t(\theta)=1+c\cos 2\theta\). Given any finite list of distinct heights \(H_j>0\), and any desired signs in \(\{-,0,+\}\), there are reflection-symmetric analytic strictly positively curved bodies arbitrarily close to this fixed body (in every fixed smooth topology, or a fixed positive-width analytic strip depending on the finite height list) for which:
- both the small- and large-height limiting optimal apex projections equal the origin;
- the optimal projected apex's horizontal coordinate has the specified sign at every \(H_j\).

Taking alternating signs at successively ordered heights gives arbitrarily many sign reversals. Taking zeros at any finite test list and a nonzero sign at one unseen height shows that neither both endpoints nor any finite set of additional evaluations can force constancy. For a **fixed** convex body and a **fixed interior point**, that point is optimal at either all heights or only finitely many heights.

## 1. Independent response kernels at a noncircular symmetric body

Write moment functions for a support function \(g\) as
\[
      \mathcal I_F(g)=\int_0^{2\pi}(g+g'')F(g)\cos\theta\,d\theta.
\]
Only work with reflectively even \(g\), so the corresponding sine integral vanishes. As proved in the main note, the zero condition at a finite height \(H\) is \(\mathcal I_{F_H}(g)=0\), where \(F_H(s)=s/\sqrt{H^2+s^2}\); the two limiting zero conditions are given by \(F_0(s)=s^{-2}\) and \(F_\infty(s)=s\). At \(g=t\) all these scalars vanish by the \(\pi\)-periodicity of \(t\).

The derivative in an analytic direction \(q\) at \(g=t\) is
\[
      \left.\frac{d}{da}\right|_{a=0}\mathcal I_F(t+aq)
           =\int_0^{2\pi}q(\theta)\cos\theta\,\mathcal D F(t(\theta))\,d\theta ,
\]
where
\[
      \mathcal D F(s)
       =4(c^2-(s-1)^2)F''(s)+(12+4c-11s)F'(s).                      \tag{1}
\]
Indeed integrate the \(q''\) term by parts twice; the zeroth-order \(F\cos\theta\) terms cancel, and the other terms before factoring \(\cos\theta\) are
\(\cos\theta[t'^2F''(t)+(t''+t+t'')F'(t)]-2\sin\theta\,t'F'(t)\).
Now \(t'^2=4(c^2-(t-1)^2)\), \(t''=-4(t-1)\), and \(-2t'\tan\theta=4(c+1-t)\), the last identity holding by continuity even at \(\cos\theta=0\). This gives (1).

The real-analytic functions \(\mathcal D F_j(s)\) on \((1-c,1+c)\), as \(j\) ranges over all specified finite heights and the two endpoints, are linearly independent. To see this, for each distinct \(H>0\) continue from the positive real interval to near \(s=iH\) along a path avoiding \(0\) and all branch points \(\pm iH_j\). This can be done jointly for the finite family. At \(iH\) every other function is holomorphic in a small disk (for any continued choice of its branch). The second derivative of \(F_H\) is \(-3H^2 s(H^2+s^2)^{-5/2}\); the leading singularity in (1) has order \(5/2\), nonzero because the coefficient of \(F''\) has roots only \(1\pm c\), and the \(F'_H\) term has strictly lower order \(3/2\). Therefore any linear relation continued to this punctured neighborhood forces the coefficient of \(\mathcal D F_H\) to be zero. With all finite-height terms gone, the nonzero fourth-order pole at \(0\) of \(\mathcal D(s^{-2})\) forces its coefficient to be zero; \(\mathcal D(s)=12+4c-11s\) is not identically zero. This proves independence. Multiplying after composing with \(t\) by \(\cos\theta\) preserves independence: \(t\) ranges across \((1-c,1+c)\) on \(0<\theta<\pi/2\), where \(\cos\theta>0\).

## 2. Exact finite prescription and the fixed-body dichotomy

For each index let \(q_j(\theta)=\cos\theta\,\mathcal D F_j(t(\theta))\). They are real, reflectively even, \(\pi\)-antiperiodic and analytic on a common neighborhood of the real circle. In the finite-dimensional family \(g=t+\sum_j a_j q_j\), the map \(a\mapsto(\mathcal I_{F_i}(g))_i\) is real analytic near 0 with Jacobian \((\int q_i q_j)_{ij}\), positive definite by independence. The inverse function theorem prescribes the vector of moments exactly in a neighborhood of zero. Take the two endpoint coordinates zero and the finite-height coordinates small with the desired signs. For parameters sufficiently small \(g>0\) and \(g+g''>0\), so this is an actual analytic positively curved convex body with interior origin. The endpoint proof of the main note applies wherever both endpoint moments are zero.

The finite-height strictly convex surface-area objective has a unique optimum, and reflection forces it onto the horizontal axis. Its derivative along this axis at the origin is \(-\mathcal I_{F_H}(g)/2\), so the coordinate of the optimum has the sign of the prescribed moment (or is zero if the moment is zero). This uses strict convexity of the objective on the axis and the fact that \(0\) lies in the interior of the admissible interval; it does not require every finite-height optimum to be interior. The optimal position varies continuously in \(H>0\) by uniqueness and compactness of the domain. Thus alternation of strict signs really gives a separate crossing between each successive adjacent pair of test heights.

Finally for any fixed body and fixed interior \(x\), stationarity is the two-coordinate analytic equation (2) in the main note. The distances \(d_x\) range over a compact interval in \((0,\infty)\). The stationarity vector is therefore analytic in \(H>0\), in \(H^2\) near zero, and, after multiplication by \(H\), in \(H^{-2}\) near infinity, by convergent uniform binomial expansions against the finite normal measure. Infinitely many zeros would accumulate in the interior or at one of these two analytic ends and force both coordinates identically zero. Otherwise only finitely many heights have this fixed \(x\) as minimizer, as asserted.
