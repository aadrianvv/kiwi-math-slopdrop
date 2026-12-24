# The complete conditional support of binary-tree frozen percolation

[Ráth–Swart–Terpai (2021), Question 6, published p. 2285](https://staff.utia.cas.cz/swart/papers/AOP1507_published_paper.pdf#page=14) asks whether conditioning on **all** activation times leaves every burning time above the ordinary (open-or-frozen, before censoring) percolation threshold possible. The answer is yes. More strongly, the finite part of the conditional law is equivalent to Lebesgue measure on that random interval, and its remaining atom at infinity is strictly positive. This answers Question 6; it is not a classification of the extra randomness in Question 5 or of the fixed points in Problem 7.

### 1. Statement and the seed

Use the oriented binary tree, iid marks \(\tau_i\) uniform on \([0,1]\), and the distinguished recursive tree process
\[
 X_i=\Phi_{\tau_i}(X_{i1}\wedge X_{i2}),\qquad
 \Phi_u(y)=\begin{cases}y,&y>u,\\ \infty,&y\le u.\end{cases}
\]
The marginal \(\nu\) on \(I=[1/2,1]\cup\{\infty\}\) satisfies \(\Pr(X_i>s)=1/(2s)\) for \(1/2\le s\le1\). Let \(C_i\) be the infimum of levels \(t\) such that an infinite ray from \(i\) has all activation marks at most \(t\), and \(\xi_i=\Pr(X_i\in\cdot\mid(\tau_j)_j)\). Thus \(C_\varnothing=X'_\varnothing\) in the source question. The precise state-space interpretation of the requested support is \([C_\varnothing,1]\cup\{\infty\}\).

**Theorem.** Almost surely, simultaneously at every vertex,
\[
 \xi_i(dt)=g_i(t)\,dt+\xi_i(\{\infty\})\,\delta_\infty(dt),\qquad
 \xi_i(\{\infty\})>0,\quad g_i\in L^2([1/2,1]),
\]
and \(g_i(t)>0\) for Lebesgue-a.e. \(t\in(C_i,1)\), while \(g_i(t)=0\) for almost every \(t<C_i\). In particular \(\operatorname{supp}\xi_i=[C_i,1]\cup\{\infty\}\). A precise second-moment identity on every deterministic interval \(J=[a,1],\ a>1/2\), is
\[
 \mathbb E\|g_i\|_{L^2(J)}^2
   =f''(1)\int_a^1 \frac{t^{-4}}{2-1/t}\,dt,                        \tag{1}
\]
where \(f=f_{c_2}\) is the function in [RST Theorem 12 and (3.86)](https://arxiv.org/html/1910.09213#Thmtheorem12). Thus the global \(L^2\) norm is finite almost surely, although its square has infinite mean.

We use two exact consequences of the RST seed. With \(q_i(s)=\xi_i([1/2,s])\), the canonical two-replica law, obtained by conditioning on the marks and then taking replicas independently, gives by RST (3.86)
\[
 \mathbb E[q_i(s)(1-q_i(s))]
  =(2-1/s)(f(1)-1/2)>0\qquad (1/2<s\le1).                          \tag{2}
\]
Also the finite square restriction of that seed has a density, by RST Lemma 16 and the binary-to-MBBT coordinate map \(z(t)=2-1/t\). These are inputs from the published nonendogeny theorem, not new claims. The conditional measures can be chosen measurably from their own subtree marks; given all marks, the two full child states are independent with the respective child conditional laws. Indeed recursively independent subtrees follow first on finite truncations by the RTP independence axiom, and then on the full countable coordinate sets. Regular conditioning on the product mark space gives the stated factorization.

### 2. Positive infinity atom: a backward inequality

Let \(L_i\) be the infimum of the finite support of \(\xi_i\), with \(L_i=\infty\) if there is no finite support. Any finite burning state propagates down a ray of child states equal to it, and every mark on that ray is smaller than the state by the recursion; hence \(X_i\ge C_i\) almost surely and \(L_i\ge C_i\). Almost surely \(C_i>1/2\): the ordinary process at \(1/2\) is a critical binary offspring process with extinction almost surely, and if rays exist at levels decreasing to \(1/2\), finite branching gives a ray at \(1/2\) by compactness of the ray space. Also \(C_i<1\) almost surely, since the elementary probability of a ray at level \(t>1/2\) is \(2-1/t\), tending to \(1\) as \(t\uparrow1\).

Write \(A_i=\{\xi_i(\{\infty\})=0\}\), \(\beta(s)=\Pr(L_i>s)\), and \(h(s)=\Pr(A_i,L_i>s)\). At a node,
\[
 \xi_i(\{\infty\})=
 \Pr(X_{i1}\wedge X_{i2}\le\tau_i\mid(\tau_j)_j)
   +\xi_{i1}(\{\infty\})\xi_{i2}(\{\infty\}).
\]
The two terms are disjoint ways to yield infinity. Since the uniform parent mark is independent of the child support infima, it almost surely does not equal a finite child infimum. Therefore \(A_i\) occurs exactly when \(A_{i1}\cup A_{i2}\) occurs and \(\tau_i<\min(L_{i1},L_{i2})\). On this event the gate never fails and \(L_i=\min(L_{i1},L_{i2})\); this minimum is finite because at least one child is in \(A\). Conditioning on the two subtrees and integrating the parent mark gives, for \(1/2<s<1\),
\[
 h(s)=s(2\beta(s)h(s)-h(s)^2)
         +\int_s^1 \big(2\beta(u)h(u)-h(u)^2\big)\,du.
\]
For example, the factor \(2\beta h-h^2\) is the probability that both independent infima exceed the argument and at least one child is in \(A\).

The event \(\{L_i>s\}\) implies \(q_i(s)=0\). Pointwise \(1-q-\mathbf1_{\{q=0\}}\ge q(1-q)\) for \(q\in[0,1]\). Taking expectations and using (2) gives
\[
 \beta(s)\le \frac1{2s}-(2-1/s)(f(1)-1/2).
\]
Consequently on each interval \([a,1]\) with \(a>1/2\), \(1-2s\beta(s)\) has a uniform positive lower bound. Dropping the negative square terms in the equation for \(h\) yields \(h(s)\le K_a\int_s^1h(u)\,du\). The nonnegative integral \(H(s)=\int_s^1 h\) has \(H(1)=0\) and \(H'\ge-K_a H\) a.e.; hence \(e^{K_a s}H(s)\) is nondecreasing, and must vanish on \([a,1]\). The pointwise inequality gives \(h=0\) there. Sending \(a\downarrow1/2\), and using \(L_i\ge C_i>1/2\), proves \(\Pr(A_i)=0\).

### 3. Density and its exact positivity set

The bivariate seed CDF in the \(z\)-coordinates, for \(0<y\le x\le1\), is \((y+x)/2-x f(y/x)\) by RST (3.86). Its density is \(y f''(y/x)/x^2\) off the diagonal, with no diagonal mass by the source's Lemma 16. The ODE \(f'(r)=c_2 r/(f(r)-r/2)\) makes \(f\) smooth up to \(r=1\) since \(f(1)>1/2\). Thus the density \(K(t,s)\) in the original coordinates extends continuously to the diagonal on every square \(J^2\), \(J=[a,1]\), \(a>1/2\), and
\[
 K(t,t)=(z'(t))^2 f''(1)/z(t)=t^{-4}f''(1)/(2-1/t).
\]
In particular \(f''(1)>0\): differentiating the ODE and using the boundary equation \(f(1)(f(1)-1/2)=2c_2\) yields \(f'(1)=f(1)/2\) and \(f''(1)=f(1)^2/[4(f(1)-1/2)]\).

For a dyadic partition of \(J\), smooth \(\xi_i|_J\) by the density \(\xi_i(B)/|B|\) on each cell \(B\). The expectation of its squared \(L^2\) norm is
\[
 \sum_B\frac{\mathbb E[\xi_i(B)^2]}{|B|}
    =\sum_B\frac{\int_{B\times B}K(t,s)\,dt\,ds}{|B|}
    \le |J|\sup_{J^2}K.
\]
There are no endpoint atoms at deterministic endpoints, by the continuous finite marginal. The squared norms are nondecreasing by bin refinement and Jensen, so their supremum is finite almost surely. For each such mark realization the dyadic averaging martingale on \(J\) is bounded in \(L^2\); its \(L^2\) limit is the density of \(\xi_i|_J\), as integrals agree on every dyadic cell. These versions can be made jointly measurable by taking dyadic limits, and glued along a countable nested exhaustion by such intervals. Since \(K\) is continuous on \(J^2\), taking the limit in the displayed sum gives (1) by monotone convergence and the Riemann sum along the diagonal. Almost sure global \(L^2\) follows since \(C_i>1/2\) and there is no finite mass below \(C_i\). Divergence of the expectation of the global squared norm follows from (1) and the simple zero of \(z(t)\) at \(1/2\).

For a.e. \(t\in(1/2,1)\) the recursive conditional law now has the density equation
\[
 g_i(t)=\mathbf1_{\{\tau_i<t\}}
       \big[g_{i1}(t)\xi_{i2}((t,\infty])
            +g_{i2}(t)\xi_{i1}((t,\infty])\big].
\]
Here the finite child laws have no atoms, so the two contributions to the minimum have no finite ties. The gate only discards values \(\le\tau_i\). Both survival coefficients are strictly positive at every \(t\) by §2. By Fubini and countability of the tree, there is a deterministic full-measure set of \(t\) such that this equation holds almost surely at every node and \(\mathbb E g_i(t)=1/(2t^2)>0\). For each such \(t\), the event \(B_i(t)=\{g_i(t)>0\}\) satisfies
\[
 B_i(t)=\{\tau_i<t\}\cap(B_{i1}(t)\cup B_{i2}(t))
\]
almost surely. Its probability \(b_t>0\) therefore solves \(b_t=t(2b_t-b_t^2)\) by independence, and equals \(2-1/t\). Any configuration satisfying these Boolean relations at every node and \(B_i(t)\) has an infinite \(t\)-open ray from \(i\) (follow a child with the event at each step). The ordinary percolation event has exactly the same probability \(2-1/t\), so the events agree almost surely. Applying Fubini again, for almost every full mark realization this characterization holds for Lebesgue-a.e. \(t\), and the strict ray event is the condition \(t>C_i\) away from the single boundary point. This proves positivity and the exact support.

**Priority scope.** The proof uses the published bivariate seed and its pair-density calculation. A bivariate unconditional density alone does not give the needed conditional density without the near-diagonal bound, and neither of those facts alone gives strict positivity at infinity or the exact quenched support. A targeted search for the published Question 6, conditional burning-time support and its authors located the posing and the seed formulas but no direct solution. The separate restart fixed-point result advances Problem 7, not Question 6.
