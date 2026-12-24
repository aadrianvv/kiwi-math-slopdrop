# Enclosed affine area: a smooth obstacle need not give \(C^2\) across contact in hypersurface dimensions \(n\ge3\)

Research draft. Proposed proof, pending independent review. This argument uses the [near-sphere stationary uniqueness and stability theorem](NEAR-SPHERE.md) proved alongside it. It does not infer enclosed maximization by gluing an optimizer of a fixed-boundary graph problem.

## 1. Statement

**Theorem.** For each \(n\ge3\), in every \(C^2\) neighborhood of the unit sphere in \(\mathbb R^{n+1}\) there is a \(C^\infty\) uniformly convex enclosing hypersurface for which the affine-area maximizing subbody is unique and its boundary is \(C^{1,1}\) but not \(C^2\) in any neighborhood of some point of the free boundary. The enclosure can be invariant under rotations of the first two coordinates.

Thus the first question in [Sheng, Trudinger and Wang (STW), *Enclosed convex hypersurfaces with maximal affine area*, final Remark (4), manuscript p. 15](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=15) has a negative answer in these dimensions. This does not address analyticity of the free boundary for an analytic obstacle. The obstructing geometry requires a positive-dimensional fixed set for a codimension-two rotation action, and is absent for \(n=2\).

Recall the notation of the accompanying theorem. On \(S^n\) the reciprocal radial functions of the maximizing subbody and container are \(p\) and \(h\); the constraint is \(p\ge h\). Put
\[
 \alpha=1/(n+2),\qquad R_p=\nabla^2p+pI,\qquad
 \mathcal A(p)=\int_{S^n}p^{-n}(\det R_p)^\alpha,\qquad
 \mu_p=-D\mathcal A(p).
\]
In a small \(C^2\) neighborhood of \(h=1\) all smooth data have unique maximizers \(p_h\) in one common class (2), (7) of [NEAR-SPHERE.md](NEAR-SPHERE.md). In particular all these maximizers are \(C^{1,1}\), have positive definite \(R_p\) uniformly bounded away from degeneracy, and are smooth on the free set. Stationarity means that \(\mu_p\) is a nonnegative measure supported on \(\{p=h\}\), in addition to feasibility. We use two consequences of the accompanying proof:

1. Any member of the common class stationary for a nearby obstacle is its global maximizer, even if first obtained for different data.
2. Under \(C^2\) convergence of smooth obstacles inside the neighborhood, the maximizers converge uniformly, their reactions converge on smooth tests, and the maximizers converge smoothly on compact patches strictly free for the limiting problem.

All neighborhoods below may be shrunk in advance to lie in the one specified in the theorem. We will make changes with summably small \(C^2\) norms as well as ensuring smoothness. For positive \(h\) this close to 1, \(R_h>0\), so \(h\) indeed defines a uniformly convex enclosure by the radial second form formula.

## 2. A stationary seed with a zero-reaction patch

We need a smooth hypersurface arbitrarily close to the sphere in \(C^2\), with a nonnegative reaction that vanishes on an open cap. Work at the south pole, translating its height to zero for lower graph computations. With \(r=|x|\) in \(\mathbb R^n\), let
\[
       Q=r^2/2,\qquad b=1-\sqrt{1-r^2}.
\]
Replace the spherical lower graph by
\[
       g=Q+v,\qquad v=\beta\big(\log(r/r_0)\big)(b-Q),
        \qquad r_0=R e^{-L},                                         \tag{1}
\]
on a small fixed chart, retaining the unchanged sphere for \(r\ge R\). We arrange \(\beta=0\) on \((-\infty,0]\), \(\beta=1\) on \([L,\infty)\), so the inner patch is an exact paraboloid. Derivatives of \(\beta\) are in its logarithmic argument. Choose \(L\) large, fixed before \(R\) is taken small, so that
\[
 (\partial_t+2)(\partial_t+4)(\partial_t+n)(\partial_t+n+2)\beta
       \ \ge\ c S,\qquad S=\sum_{j=0}^4 |\beta^{(j)}|.                \tag{2}
\]
Indeed take \(\beta(t)=B(t/L)\), with
\(B(s)=\eta(s)/(\eta(s)+\eta(1-s))\), \(\eta(s)=e^{-1/s}\) for \(s>0\) and zero otherwise. For sufficiently small \(s>0\) all the first four derivatives of \(B\) are positive: their leading terms are \(e\,s^{-2j}e^{-1/s}\), by differentiation. All coefficients of the operator in (2) are positive, so this region is settled. Elsewhere on the transition \(B\) is bounded below by a positive constant and its scaled derivatives of positive order are \(O(1/L)\), proving (2).

Set \(F(H)=(\det H)^\alpha\). The Euler density for upward graph displacement is
\[
 E(g)=\partial_i\partial_j(DF(D^2g)_{ij}).
\]
At \(I\) the differential of \(DF\) maps \(H\) to \(\alpha(\alpha\,\operatorname{tr}(H)I-H)\). Hence
\[
 E(g)=-\alpha(1-\alpha)\Delta^2v
       +O\big(|D^2v|\,|D^4v|+|D^3v|^2\big).                          \tag{3}
\]
For \(0<r\le R\), \(|D^k v|\le C r^{4-k} S\) for \(0\le k\le4\) by differentiation. Since \(b-Q=r^4/8+O(r^6)\) with the corresponding derivative bounds, twice applying the radial Laplacian gives
\[
 \Delta^2v=\tfrac18(\partial_t+2)(\partial_t+4)
                 (\partial_t+n)(\partial_t+n+2)\beta+O(r^2 S).
\]
The error in (3) is \(O(r^2 S^2)=O(r^2 S)\), as \(S\) is bounded. Thus (2) shows \(E(g)\le0\) for small \(R\), and \(E(g)=0\) on \(r<r_0\). All transitions are smooth. The \(C^2\) size of the change from the sphere is \(O(R^2)\), giving uniform convexity for small \(R\).

Write \(p_*\) for the reciprocal radial function about the original sphere center. Its reaction is nonnegative, zero on the parabolic cap. To see the sign, a nonnegative variation \(\phi\) in \(p\) has normal speed \(-(\omega\cdot\nu)\phi/p^2\), with \(\nu\) the outward unit normal. On a lower graph this corresponds at fixed horizontal coordinate to a nonnegative height variation \(\dot g=\sqrt{1+|Dg|^2}(\omega\cdot\nu)\phi/p^2\). For support in the chart the area derivative is \(\int E(g)\dot g\) by the graph formula and integration by parts. On the unmodified sphere the sign follows from \(D\mathcal A(1)[\phi]=-n(1-\alpha)\int\phi\). The local conclusions combine by partition of unity. Choose \(R\) small enough that \(p_*\) belongs to the common class and is strictly inside the chosen obstacle neighborhood.

## 3. Activation off the axis

Take a round angular chart around the south pole, using \(x=(x',z)\in\mathbb R^2\times\mathbb R^{n-2}\) as the first \(n\) coordinates of \(\omega\) on the lower hemisphere. In the remainder \(x\) is this angular coordinate, not the horizontal coordinate of (1). Put \(P=\{x'=0\}\). Use smooth data invariant under rotations of \(x'\); the solution is invariant by uniqueness.

Suppose by contradiction that every such smooth obstacle sufficiently close to 1 has its maximizing surface \(C^2\) near every free-boundary point. Then each of these \(p\)'s is \(C^2\) throughout: use the free interior smoothness from the accompanying proof and equality to the smooth obstacle in the interior of contact. Radial and surface regularity are equivalent here by transversality. No common modulus of continuity of the second derivatives is assumed.

For such \(p\), **the reaction gives zero measure to \(P\)** in the chart. Indeed the local action of \(-D\mathcal A(p)\) on a test \(\phi\) is an integral of \(\phi\) and its derivatives of order at most two against continuous coefficients, by the formula for \(\mathcal A\). For any nonnegative compactly supported smooth test \(\phi\), use the tests \(\phi(x)\chi(x'/s)\) with a smooth nonnegative compactly supported cutoff equal to one near zero. The \(L^1\) norms of derivatives through order two are uniformly bounded as \(s\downarrow0\), by the \(O(s^2)\) tubular volume. For smooth coefficients the pairings tend to zero by integration by parts and shrinking volume. Uniform approximation of the continuous coefficients yields the same limit. Positivity proves the assertion.

Suppose \(h\) is a nearby smooth obstacle with solution \(p\) touching at an axis point in a chart ball \(D\), and raise \(h\) by a small symmetric nonnegative smooth bump compactly supported in \(D\) and positive at that point. Let \(q\) be the new maximizer. Necessarily \(q\ne p\) by exclusion. If \(\mu_q(D)=0\), then \(q\) is also stationary for \(h\): it is feasible, and outside \(D\) the contact constraint did not change. The common-class uniqueness principle contradicts \(q\ne p\). Hence \(\mu_q(D)>0\), so there exists a smooth nonnegative test \(\varphi\) compactly supported in \(D\setminus P\) with
\[
                       \int\varphi\,d\mu_q>0.                          \tag{4}
\]
This strict inequality persists under all sufficiently small \(C^2\) changes in the data. It forces contact in \(\operatorname{supp}\varphi\), without assuming continuity of the contact sets.

## 4. Smooth induction and diagonal control

Choose a smooth symmetric cutoff \(\chi_0\) supported inside the zero-reaction cap of \(p_*\), equal to one near its center, and define
\[
                   h_0=p_*-\varepsilon\chi_0 |x'|^2,
\]
where \(\varepsilon>0\) is fixed sufficiently small. This leaves \(p_*\) feasible and stationary, so \(p_0=p_*\) is the global maximizer for \(h_0\). On a central chart ball \(B_{a_0}\), the solution is smooth, has zero reaction and \(p_0-h_0=\varepsilon|x'|^2\).

Inductively, \(p_j\) maximizes for smooth symmetric \(h_j\) and on \(B_{a_j}\) satisfies
\[
       p_j\ \text{smooth},\qquad \mu_{p_j}=0,\qquad
                p_j-h_j=\varepsilon|x'|^2.                            \tag{5}
\]
Fix \(0<a_{j+1}<a_j/8\). Choose a ball \(D_j\) centered on \(P\) with closure in \(B_{a_j}\setminus\overline B_{a_j/2}\), possible because \(n\ge3\), and a symmetric smooth bump \(b_j\ge0\) supported there and positive at the center. Choose smooth symmetric cutoffs \(0\le\zeta_j,\xi_j\le1\) with \(\zeta_j\) supported in \(B_{a_j/2}\) and equal to one on \(B_{a_j/3}\), and \(\xi_j\) supported in \(B_{a_j/4}\) and equal to one on \(B_{a_{j+1}}\).

First lower \(h_j\) by \(\lambda_j\zeta_j\) for a sufficiently small \(\lambda_j>0\). The old solution remains feasible and stationary by (5), hence still globally maximizing. Now form
\[
             \widehat h_t=h_j-\lambda_j\zeta_j+t b_j,\qquad t>0.
\]
By §3 its maximizer \(\widehat p_t\) has a strictly positive reaction test (4) in \(D_j\setminus P\). As \(t\downarrow0\) with \(\lambda_j\) fixed, \(\widehat p_t\to p_j\) uniformly. The limiting problem at this stage is the **lowered** problem and has uniform slack \(\ge\lambda_j\) in \(B_{a_j/3}\). Thus convergence is smooth on \(\overline B_{a_j/4}\) by the accompanying stability result. Reset the obstacle there:
\[
 h_{j+1}=\widehat h_t+\xi_j(\widehat p_t-\varepsilon|x'|^2-\widehat h_t).
\]
On the support of \(\xi_j\) the bracket is \(\lambda_j+\widehat p_t-p_j>0\) for small \(t\). The new obstacle is smooth, tightens the constraint and still permits \(\widehat p_t\), so \(p_{j+1}=\widehat p_t\). The positive test in \(D_j\) persists unchanged. On the new ball, (5) holds since the solution was strictly free there before the reset.

To verify all limiting choices, the change at step \(j\) is
\[
          \lambda_j(\xi_j-\zeta_j)+t b_j+\xi_j(\widehat p_t-p_j).
\]
It can be made arbitrarily small in \(C^{j+2}\): the radii, cutoffs and finite derivative orders are fixed before choosing \(\lambda_j\), and then \(t\) is chosen by smooth convergence for that fixed \(\lambda_j\). Require a bound \(2^{-j-2}\delta_0\) on this norm with \(\delta_0\) sufficiently small for the entire sequence and all intermediate obstacles to stay in the chosen \(C^2\) neighborhood. Derivatives may be measured in a fixed finite atlas with increasing norms. This gives smooth convergence.

For each achieved stage \(j\), fix \(d_j=a_j/2\) and choose \(\sigma_j>0\) such that all previously secured positive tests (4) stay positive within \(C^2\) distance \(\sigma_j\) of \(h_j\), and both obstacle and maximizer change in uniform norm by less than \(2^{-j}d_j^2\) there. This is possible by the stability theorem and the finite number of tests at that stage. Also require at each step \(m\to m+1\)
\[
 \|h_{m+1}-h_m\|_{C^2}<
       \min_{0\le j\le m}2^{-(m-j+2)}\sigma_j .
\]
The entire future tail after stage \(j\) then costs at most \(\sigma_j/2\). These finitely many additional requirements at each step are compatible with the preceding construction.

## 5. Contradiction at the accumulation point

Let \(h_\infty\) be the smooth limit and \(p_\infty\) its maximizer. Write \(w=p_\infty-h_\infty\ge0\). The positive tests force off-axis contacts in every \(D_j\), accumulating at zero. In particular \(w(0)=0\). By the same tolerances and (5), for every unit \(e\in\mathbb R^2\times\{0\}\) on one common sequence,
\[
                   w(d_j e)=\varepsilon d_j^2+O(2^{-j}d_j^2).
\]
Hence zero is a free-boundary point. If \(w\) were \(C^2\) near zero, its minimum and these secants would give \(D^2_{x'x'}w(0)=2\varepsilon I_2\). Then \(D^2_{x'x'}w\ge\varepsilon I_2\) in a smaller ball. By symmetry \(D_{x'}w(0,z)=0\) and therefore
\[
                   w(x',z)\ge w(0,z)+\tfrac{\varepsilon}{2}|x'|^2
\]
there. This excludes all sufficiently close off-axis contacts, a contradiction.

The proof is existential: if the assumed \(C^2\) regularity fails at any intermediate smooth enclosure, that enclosure itself has the desired property. Otherwise the smooth limiting enclosure contradicts it. In both cases the independent near-sphere theorem supplies genuine global maximization, uniqueness and \(C^{1,1}\) bounds. \(\square\)
