# Explicit centering and Gaussian shape marks of maximum-volume Poisson–Delaunay simplices

Research proof, 19 December 2026.

**Scope and priority.** [Chenavier, SPA 124 (2014), §3.2 and Proposition 6, arXiv PDF p.19](https://arxiv.org/pdf/1310.5675#page=19) proves the planar maximum-area Gumbel law and discusses the higher-dimensional one-cell volume integral. [Otto, *Poisson approximation of Poisson-driven point processes and extreme values in stochastic geometry*, arXiv:2005.10116, §5 Theorem 5.1 and Example 5.2(a)](https://arxiv.org/pdf/2005.10116#page=18) (preprint 2020, Bernoulli 31 (2025)) subsequently proved quantitative Poisson approximation for large-volume cells in every dimension at implicit one-cell quantiles, as well as an explicit planar result. Thus neither the general quantile-normalized unmarked Poisson law nor planar explicit centering is claimed as new. Here the new conclusions are the explicit higher-dimensional tail constant, log-log centering and Gaussian shape-fluctuation marks, obtained by resolving the angular integral near regular simplices. [Hug–Schneider 2004](https://link.springer.com/article/10.1007/s00454-003-0818-3) previously proved qualitative conditional concentration near regular-simplex shape; [Rathie 1992](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/on-the-volume-distribution-of-the-typical-poissondelaunay-cell/307FB451B478536B6B9523C02B13F686) develops the typical-cell volume distribution via moments, with explicit densities in dimensions 1–3; [Gusakova–Thäle](https://arxiv.org/abs/1909.05589) gives moments and high-dimensional log-volume fluctuations. A [2026 volume-distribution survey](https://arxiv.org/abs/2608.13615) describes dimension-explicit Meijer-G representations; these should also be distinguished from the fixed-dimensional geometric tail asymptotic and joint shape law proved here. Radius maxima are a different problem and may exhibit clustering.

Let the underlying Poisson nuclei in \(\mathbb R^d\), \(d\ge2\) fixed, have intensity \(\lambda>0\). For a Delaunay simplex \(K\) let \(c(K),r(K)\) denote its circumcenter and circumradius and let \(A(K)=\operatorname{Vol}_d K\). Set
\[
 m=d+1,\quad \nu=m/d,\quad k=(d-1)(d+2)/2,\quad g=d(d-1)/2,\quad
 V_*=\sqrt d\,\nu^{m/2}/d!,\qquad \gamma=d-1-k/2.
\]
Thus \(V_*\) is the volume of the regular simplex inscribed in the unit sphere. Define the positive constant
\[
 \mathsf C_{d,\lambda}=
 \frac{\lambda}{d(d+1)\kappa_d^{\,d}}\,
 V_*(2\pi)^{k/2}\,
 \frac{(2\nu)^{g/2}\prod_{j=1}^d |S^{j-1}|}{(2/\nu)^{(k-d)/2}},
 \tag{1}
\]
where \(\kappa_d\) is the unit-ball volume and \(|S^0|=2\). Put \(B(K)=\lambda\kappa_d A(K)/V_*\). For a fixed bounded Borel window \(W\) of volume one, let \(W_n=n^{1/d}W\) and
\[
 b_n=\log n+\gamma\log\log n+\log\mathsf C_{d,\lambda}.
\]
Then \(\max_{c(K)\in W_n}B(K)-b_n\) converges to the standard Gumbel law. In fact the point process of normalized centers \(n^{-1/d}c(K)\) and heights \(B(K)-b_n\), restricted above any fixed height, converges to a Poisson process of intensity \({\bf1}_W(z)\,dz\,e^{-x}dx\). The precise additional Gaussian shape marks are specified below. In \(d=2\), (1) gives \(3\lambda\) and \(\gamma=0\), recovering Chenavier's \(3/2\) at his underlying intensity \(1/2\). No planar unmarked result is claimed as new.

## 1. One-cell integral and the angular Hessian

Use the ordered normalized vertices \(u=(u_1,\ldots,u_m)\in\mathcal M=(S^{d-1})^m\) and write \(V(u)=\operatorname{Vol}_d\operatorname{conv}(u_1,\ldots,u_m)\), \(v(u)=V(u)/V_*\), \(T=\lambda\kappa_d r^d\). Independent uniform orderings of the vertices of each unordered cell can be used if labels are needed. Spherical Blaschke–Petkantschin and the factorial Mecke formula give the following cell intensity measure in \((c,T,u)\):
\[
 \frac{\lambda}{d(d+1)\kappa_d^{\,d}}\,
 dc\,T^{d-1}e^{-T}\,dT\,V(u)\,d\sigma^{\otimes m}(u),\qquad B=T v(u),
 \tag{2}
\]
where \(\sigma\) is surface area. In fact the geometric Jacobian is \(d!V(u)r^{d^2-1}\), divide \(\lambda^m\) by \(m!\) for unordered cells, multiply by the void probability, and change radius to \(T\). This is the Miles typical-cell formula used in [Chenavier (45)–(46), PDF pp.15–16](https://arxiv.org/pdf/1310.5675#page=15).

Choose a fixed labeled regular frame \(u^0=(v_1,\ldots,v_m)\) with \(v_i\cdot v_j=-1/d\) for \(i\ne j\). The maximizer set is its labeled orbit \(\mathcal O=O(d)u^0\). Indeed augment each \(u_i\) by last coordinate \(1/\sqrt d\). All columns have the same norm \(\sqrt\nu\), so Hadamard gives the stated \(V_*\) and equality precisely at mutually orthogonal augmented columns. Thus, writing
\[
 E_{ij}(u)=\nu^{-1}(u_i\cdot u_j+1/d)-{\bf1}_{i=j},
 \qquad v(u)=\det(I+E(u))^{1/2},
\]
the smooth penalty \(I(u)=1/v(u)-1\) near the orbit is
\(I(u)=\tfrac14\|E(u)\|_F^2+O(\|E(u)\|_F^3)\), since \(E\) has zero diagonal.

Here is the Hessian with respect to the product-sphere metric. Put \(U=(v_i)_{i=1}^m\) as a \(d\times m\) matrix; \(UU^T=\nu I_d\) and \(U{\bf1}=0\). Write a tangent variation of the columns uniquely as \(A=M U+a{\bf1}^T\). The skew part of \(M\) is exactly the orbit tangent, and is orthogonal to the part with \(M=M^T\). On that normal part tangency of the sphere columns gives \(\operatorname{tr}M=0\) and \(U^T a=-s\), where \(s_i=v_i^T Mv_i\). Conversely every symmetric trace-zero \(M\) gives this normal variation via the unique \(a\). Then
\[
 \|A\|_F^2=\nu\|M\|_F^2+m|a|^2,\qquad
 \|E'(A)\|_F^2=4\|M\|_F^2+2d|a|^2.
 \tag{3}
\]
For the second identity use \(E'(A)=\nu^{-1}(U^TA+A^TU)\): the \(U^TMU\) term is orthogonal to the two terms coupling \({\bf1}\) and \(U^Ta\), and the latter two are orthogonal to one another.

The map \(S:M\mapsto s\) has \(SS^*=(1-d^{-2})I\) on \({\bf1}^\perp\); the Gram entries of its trace-zero rows \(v_i v_i^T-I_d/d\) are \((v_i\cdot v_j)^2-1/d\). Consequently on \(\ker S\), \(a=0\), and on \(\operatorname{im}S^*\), \(|a|^2=\nu^{-1}\|s\|^2=(d-1)\|M\|_F^2/d\). From (3) the Hessian \(H\) of \(I\) on the normal space \(N_{u^0}\mathcal O\) has eigenvalues
\[
    1\quad(\text{multiplicity }d),\qquad
    2/\nu\quad(\text{multiplicity }k-d),
 \tag{4}
\]
since the quadratic term of \(I\) is \(\|E'(A)\|_F^2/4\). It is positive definite. The metric on the orbit pulls back to the Frobenius metric on \(O(d)\) multiplied by \(\nu\). Under the map \(Q\mapsto Qe_d\), the Frobenius horizontal metric is twice the Euclidean spherical metric; the fiber is \(O(d-1)\) with its Frobenius metric. Starting with \(O(1)\) of volume \(2\) gives
\[
 \operatorname{Vol}_{\mathcal M}(\mathcal O)=(2\nu)^{g/2}\prod_{j=1}^d |S^{j-1}|.
 \tag{5}
\]
There is no permutation quotient in (5), since the columns there are labeled and the ordered intensity (2) already has the factorial divisor.

## 2. Tail and limiting shape marks

Integrating \(T\) in (2) over \(T>b/v(u)\) gives the upper incomplete gamma \(\Gamma(d,b/v(u))\); its exact finite-series expression has leading term \((b/v(u))^{d-1}e^{-b/v(u)}\). On a fixed tubular neighborhood of \(\mathcal O\), the angular integral is therefore a normal Laplace integral for the penalty \(bI(u)\). In normal exponential coordinates \(q\in\mathcal O\) and \(\xi\in N_q\mathcal O\), the quadratic part is \(\frac12\langle H_q\xi,\xi\rangle\), \(H_q\) is (4) transported by rotation, the volume density of the chart tends to one as \(\xi\to0\), and \(V(u)\to V_*\). In a sufficiently small fixed neighborhood \(I(u)\ge c|\xi|^2\); rescale \(\xi\) by \(\sqrt b\) and apply dominated convergence. Off that neighborhood \(v(u)\le1-\epsilon\) and the gamma integral is exponentially smaller: its polynomial times \(e^{-b/v}\) is bounded by an exponentially decaying function of \(b\) uniformly there, including near \(v=0\). This proves the tail **per unit spatial volume**
\[
 \mathbb E\#\{K:c(K)\in W,\ B(K)>b\}
 \sim \mathsf C_{d,\lambda}\, b^\gamma e^{-b}. \tag{6}
\]
The Hessian determinant and orbit volume are exactly the factors in (1). For \(d=2\), \(V_*=3\sqrt3/4\), \(k=2\), and the orbit volume is \(4\pi\sqrt3\), giving the stated planar check.

For the additional marks, use the unique tubular representation
\(u=\operatorname{Exp}_{Q u^0}(Q\xi)\), with \(Q\in O(d)\) and \(\xi\in N_{u^0}\mathcal O\) small. Outside this tube the mark can be assigned arbitrarily. Mark each height by \(Q\) and \(\sqrt{b_n}\xi\). The limiting mark law in (6) at \(b=b_n+x\) is Haar probability on \(O(d)\) times the centered normal law \(N(0,H^{-1})\) on the fixed normal space, with \(H\) as in (4). This follows from the same dominated convergence with any bounded continuous test in the rescaled tubular coordinates. Local mark limits for heights in intervals follow by differences of exceedances, giving product intensity in height. In particular for the Palm typical cell conditioned on high volume the rescaled normal deviation and the excess normalized volume converge to independent \(N(0,H^{-1})\) and \(\operatorname{Exp}(1)\), independent of orientation. One can omit the random orderings by pushing this law to the natural permutation quotient.

## 3. No clustering of large-volume cells and Poisson convergence

Fix a lower height \(x\) and put \(b=b_n+x\), \(R=(b/(\lambda\kappa_d))^{1/d}\). Every selected cell has circumradius at least \(R\). All but an event of probability \(o(1)\) can be restricted to \(T\le2b\), hence \(r\le 2^{1/d}R\), and to normalized shapes so near \(\mathcal O\) that their convex hull contains \((1/(2d))B(0,1)\). Indeed the expected number excluded in volume \(n\) is \(o(1)\), from (2) and the exponentially small angular error in (6). In particular all their vertices and circumballs lie within distance \(2^{1/d}R\) of the circumcenter.

Two different remaining cells have circumcenters separated by at least \(R/d\). To see this, write \(c_2-c_1=ae\), \(a>0\), and suppose \(r_1\ge r_2\). The second normalized simplex has some vertex \(u\) with \(u\cdot e\le-1/(2d)\). Its physical vertex \(c_2+r_2u\), even if shared, cannot lie inside the first circumball. Therefore
\[
 r_1^2\le |ae+r_2u|^2\le r_2^2+a^2-ar_2/d,
\]
giving \(a\ge r_2/d\). Distinct simplices cannot have coincident circumcenters almost surely: if radii differ a vertex of the smaller lies in the larger empty ball, and if equal there are at least \(d+2\) cospherical Poisson points. Thus the union of any such pair of circumballs has Poisson mean at least \((1+\eta_d)b\) for some \(\eta_d>0\): the two radius-\(R\) subballs centered at \(c_1,c_2\) have centers separated by \(R/d\), so the second contains a fixed positive fraction of an \(R\)-ball outside the first.

Here are factorial moments of the restricted marked process, for any fixed number \(l\) of cells. Group a tested ordered tuple by connectivity of its centers using edges of length at most \(2\cdot2^{1/d}R\). Different groups have disjoint circumball interiors and cannot share Poisson vertices (up to measure-zero boundary equality). In a group of \(j\ge2\) cells, all its distinct vertices are within \(C_l R\) of one chosen vertex, which is within \(2^{1/d}R\) of the bounded scaled window \(W_n\), in a region of volume \(O(n)\). Expand all possible equalities among vertex labels; only finitely many patterns occur, with at most \(j(d+1)\) distinct vertices in this group. In each pattern apply factorial Mecke to the distinct vertices. The spatial integral for the chosen anchor is \(O(n)\), each other vertex contributes a volume \(O(b)\), and the union of circumballs has void cost at most \(e^{-(1+\eta_d)b}\). If any of the chosen vertices falls in an open circumball the tuple is invalid and can simply be dropped. Thus a nonsingleton group contributes
\[
 O\big(n b^{j(d+1)-1}e^{-(1+\eta_d)b}\big)=o(1).
\]
Groups can be bounded independently after retaining the factorization of their void probabilities and dropping the separation restriction in the integrals; singleton factors use the exact one-cell estimate (6) and are \(O(1)\). Thus every term with a nonsingleton group is negligible, including shared-vertex patterns.

For the all-singleton term the factorial Mecke integral is precisely the product of the one-cell integrals except for the exclusion of pairs of centers within \(2\cdot2^{1/d}R\). Removing this exclusion changes the integral by \(O(R^d/n)=o(1)\) for any fixed \(l\): the one-cell center density is spatially constant and integrated over a window of volume \(n\), with bounded-total-mass height and mark factors. Spatial restrictions can only reduce the error bound. This proves convergence of all mixed factorial moments of counts in disjoint continuity sets to those of independent Poisson variables, and hence Poisson process convergence above \(x\) with independent marks given in §2. Finally the tail mean (6) controls arbitrarily high heights, and the maximum has the stated Gumbel law. \(\square\)
