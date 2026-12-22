# A convex polygon cannot even be asymptotically Steklov-isospectral to a smooth domain with holes

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

**Theorem.** Let \(P\) be a convex planar polygon, and let \(M\) be a smooth compact Riemannian surface with at least two boundary components. Their ordered Steklov eigenvalue sequences cannot differ by \(o(1)\) at infinity. This includes all bounded connected smoothly bounded multiply connected planar domains \(M\). In conjunction with the [finite-product obstruction](PROOF.md) in the simply connected case, no convex polygon is Steklov-isospectral to any bounded connected smoothly bounded planar domain.

This is a companion to the answer to [Dryden–Gordon–Moreno–Rowlett–Villegas-Blas, Conjecture 6.18](https://link.springer.com/article/10.1007/s12220-026-02597-5), whose smooth comparator was simply connected. The argument here only uses the known leading-order asymptotics (including multiplicities); the simply connected conclusion about actual spectra cannot be inferred from it. It does not cover reflex-angle polygons versus multiply connected smooth comparators.

## 1. A common recurrence forces a high order zero

Let \(P_P(z)\) be the entire characteristic cosine polynomial of the convex polygon in the normalization of [Dryden et al., Definition 2.2](https://link.springer.com/article/10.1007/s12220-026-02597-5). For genuine angles strictly in \((0,\pi)\), [Levitin–Parnovski–Polterovich–Sher, Theorem 1.4 and the quasi-eigenvalue formula (2.20)](https://dms.umontreal.ca/~iossif/steklov-corners.pdf#page=6) pair its positive real roots and the Steklov eigenvalues at \(o(1)\) distance in ordered lists, counting each positive root by its order of vanishing. The only issue of convention at zero is a possible initial finite contribution, fixed by counting a zero at zero with half its order. By [Krymski–Levitin–Parnovski–Polterovich–Sher, §1 (1.8)–(1.10)](https://discovery.ucl.ac.uk/id/eprint/10107885/1/inverse-paper-imrn-final.pdf#page=4), this applies in both cases, with or without even angles.

Let \(L_1,\ldots,L_b>0\) be the lengths of the \(b\ge2\) smooth boundary components. By [Girouard–Parnovski–Polterovich–Sher, Theorem 1.4](https://arxiv.org/pdf/1311.5533#page=2), the Steklov sequence of \(M\) is within \(o(1)\) of the ordered union of disk sequences: for each \(i\), one zero for each component and the levels \(2\pi k/L_i\), \(k\ge1\), each counted twice. The comparison of full ordered lists may differ by a finite index offset after removing zeros. Only the existence of high clusters, not an identification of their initial positive-list indices, matters below.

By simultaneous homogeneous recurrence for finitely many frequencies, there are \(T_j\to+\infty\) such that \(e^{i T_j L_i}\to1\) for all \(i\), and \(e^{i T_j \omega}\to1\) for every frequency \(\omega\) of \(P_P\). One proof is to apply the pigeonhole approximation theorem to integer multiples of the vector of all frequencies divided by \(2\pi\); either the approximating integers can be taken unbounded, or there is an exact positive integer return, whose multiples work. Consequently \(P_P(T_j+z)\to P_P(z)\) locally uniformly on \(\mathbb C\). For each \(i\) some \(2\pi k_{i,j}/L_i=T_j+o(1)\). These levels provide \(2b\) eigenvalues of \(M\), counted with multiplicity, in a shrinking interval about \(T_j\), even if some levels are equal. If the Steklov sequences of \(M,P\) differed by \(o(1)\), the root asymptotics for \(P\) would give at least \(2b\) positive roots of \(P_P\), with multiplicity, within \(o(1)\) of \(T_j\). The nonzero polynomial \(P_P\) then has a zero at zero of order at least \(2b\): choose a small complex disk centered at zero with no other zero in the closure, and apply Rouché to the uniformly convergent translates, which have at least \(2b\) roots in that disk for all large \(j\). If \(P_P(0)\ne0\), use a zero-free disk instead.

## 2. Order at zero is at most two for a convex polygon

We include the short transfer proof to verify this upper bound even at coinciding roots. Put \(Z=\operatorname{diag}(1,-1)\), \(X=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\), \(c_i=\cos(\pi^2/(2\alpha_i))\), and \(s_i=\sin(\pi^2/(2\alpha_i))\). Along an edge of length \(\ell\) use \(D_\ell(t)=e^{it\ell Z}\), and at a corner use \(I+c_iX\). Expanding the trace over its two propagation states gives
\[
 P_P(t)=\tfrac12\operatorname{tr}M_{\rm raw}(t)-\prod_i s_i .
\]
A state change contributes \(c_i\), and opposite sign states taken at every edge pair to give the cosine. For \(|c_i|<1\), divide the corner matrix by \(\sqrt{1-c_i^2}\), obtaining \(B_i=e^{(\operatorname{artanh}c_i) X}\in\mathrm{SU}(1,1)\). Any normalized positive-length transfer \(T\) of such corners and propagations satisfies \(T^{-1}T'=iZQ\), where
\[
 Q=\sum_\nu \ell_\nu P_\nu^*P_\nu>0
\]
for prefix products \(P_\nu\) just before their propagation. This follows by differentiating and using \(P_\nu^{-1}Z=ZP_\nu^*\).

If there are no even angles, so \(|c_i|<1\) for every \(i\), the full normalized product \(M\) at zero is \(\exp[(\sum_i\operatorname{artanh}c_i)X]\). The equality \(P_P(0)=0\) can then hold only when \(\prod_i s_i=\prod_i\sqrt{1-c_i^2}>0\) and \(M(0)=I\), as seen by comparing the trace to twice the normalizing factor. Now \(M'(0)=iZQ\), which has determinant \(\det Q>0\). The determinant identity \(\det M(t)=1\), expanded at \(I\), gives
\[
 \tfrac12\operatorname{tr}M(t)-1=-\tfrac12 \det Q\,t^2+O(t^3).
\]
In particular the order is exactly two when the zero is present.

At an even corner with \(c_i=\varepsilon_i\in\{\pm1\}\), the raw corner matrix is \(2u_{\varepsilon_i}u_{\varepsilon_i}^*\), \(u_\varepsilon=(1,\varepsilon)^\top/\sqrt2\), and \(\prod_i s_i=0\). Cyclically factoring the rank-one matrices makes \(P_P\) a nonzero constant times the product over successive even corners of \(f_i(t)=u_{\varepsilon_{i+1}}^*T_i(t)u_{\varepsilon_i}\), where \(T_i\) is the normalized transfer on the arc between them. At \(t=0\), each \(T_i\) is a product of boosts, so \(f_i(0)=0\) exactly when the endpoint signs differ. Each such zero is simple: \(T_i(0)^*u_{\varepsilon_{i+1}}\) is then a nonzero vector proportional to \(Zu_{\varepsilon_i}\), and \(T_i'=iT_iZQ\) makes its derivative a nonzero scalar multiple of \(u_{\varepsilon_i}^*Q u_{\varepsilon_i}>0\). The order at zero is therefore the number of cyclic sign changes among the even corners.

Each even corner costs at least \(\pi/2\) exterior turn, so a convex polygon has at most three, except for a rectangle with four right angles. In a cyclic sign list of length at most three there are at most two sign changes. In the rectangle the four signs all equal \(-1\). This proves the upper bound in every case and contradicts order at least \(2b\) in §1.
