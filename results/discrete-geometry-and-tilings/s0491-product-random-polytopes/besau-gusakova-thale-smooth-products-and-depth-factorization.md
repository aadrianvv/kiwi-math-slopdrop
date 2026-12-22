# Random polytopes in convex products: marginal Tukey depths and weighted smooth factors

*Research draft. Independently checked; no external peer review.*

**Original scope and priority.** Besau–Gusakova–Thäle [arXiv:2411.19163, §5, printed p. 32](https://arxiv.org/pdf/2411.19163#page=33), Conjecture 5.1 asks whether products of twice-differentiable positive-curvature convex bodies of the same block volumes as balls have the same expected face-count orders and ordinary missing-volume order as the corresponding product of balls. The answer is yes. This follows from a pointwise factorization of depth, Schütt–Werner's general affine-area theorem and Pafis's later general log-concave face-count theorem. The factorization in fact supplies a dimension-uniform order formula for arbitrary uniform convex products. A separate cap-covering argument below also handles density weights of all real exponents above \(-1\) on smooth factors, and does not require the sampling law to be log-concave or the blocks to be independent within a point.

In particular, the matching *orders* for the original nonnegative-beta model (Conjecture 5.2) already follow from [Pafis, arXiv:2612.01179, Theorem 1.3](https://arxiv.org/pdf/2612.01179#page=4), because those block-beta laws are log-concave. The weighted smooth-product statement, including nonlog-concave densities, is not that corollary. No exact leading constants are asserted here.

## 1. Uniform sampling: an order formula for arbitrary convex factors

Let \(K_i\subset\mathbb R^{d_i}\) be any convex bodies, \(K=\prod_{i=1}^{m}K_i\), \(d=\sum d_i\). Let \(\mu_i\) and \(\mu\) be normalized volume on \(K_i\) and \(K\), respectively. Denote by \(\tau_i\) and \(\tau\) their Tukey depths, the infima of the masses of closed halfspaces containing the given point. Then for every \(x\in K\),
\[
 \prod_i\tau_i(x_i)\ \le\ \tau(x)\ \le\ m^d\prod_i\tau_i(x_i). \tag{1}
\]
To see this, put \(D_i(u,y)=h_{K_i}(u)-\langle u,y\rangle\) for unit \(u\). A halfspace of \(K\) through \(x\) is a cap with test \(\sum_i v_i D_i(u_i,y_i)\le\sum_i v_iD_i(u_i,x_i)\) for \(v_i\ge0\), not all zero. It contains the product of the caps \(D_i(u_i,y_i)\le D_i(u_i,x_i)\); on zero-weight blocks one can take all of \(K_i\). Translating any containing halfspace to have boundary through \(x\) cannot increase its mass. This proves the lower bound. If \(x_i\) is interior for all \(i\), choose minimizing directions \(u_i\) by continuity on the sphere and put \(a_i=D_i(u_i,x_i)>0\). The choice \(v_i=1/a_i\) gives a cap contained in the product of block caps with heights \(ma_i\). Such an enlarged cap maps into the cap of height \(a_i\) by homothety of ratio \(1/m\) about any support point, so its mass is at most \(m^{d_i}\tau_i(x_i)\). If one block point is on the boundary, its supporting hyperplane extended to \(K\) gives zero depth, as required.

For independent \(X_i\sim\mu_i\) put \(F(t)=\mathbb P(\prod_i\tau_i(X_i)\le t)\), and let \(w_\mu(t)=\mu\{\tau\le t\}\). Equation (1) gives \(w_\mu(t)\le F(t)\le w_\mu(m^d t)\). The dimension-uniform fixed-ratio wet-part bound for log-concave measures, recalled in [Pafis, Eq. (1.4)](https://arxiv.org/pdf/2612.01179#page=2) from his previous work, gives \(F(t)\asymp_d w_\mu(t)\) for \(t\) small depending only on \(d\) since \(m\le d\). Pafis's Theorems 1.2–1.3 therefore imply, for \(n\) sufficiently large depending only on \(d\),
\[
 \mathbb E f_j(P_n)\asymp_d nF(1/n)\quad (0\le j<d),\qquad
 \frac{\operatorname{vol}(K)-\mathbb E\operatorname{vol}(P_n)}
      {\operatorname{vol}(K)}\asymp_d F(1/n). \tag{2}
\]
The case \(d=1\) is immediate. The missing-volume input can equally be taken from Bárány–Larman's classical random-polytope theorem for uniform bodies. No smoothness or common volume convention was needed for (1)–(2).

Here is a useful product-tail rule. For independent \(0<U_i\le1\) with \(\mathbb P(U_i\le t)\asymp t^{a_i}(1+\log(1/t))^{b_i}\) as \(t\downarrow0\), \(a_i>0,\ b_i\ge0\), set \(a=\min a_i\), \(I=\{i:a_i=a\}\) and \(B=\sum_{i\in I}(b_i+1)-1\). Then \(\mathbb P(\prod U_i\le t)\asymp t^a(1+\log(1/t))^B\). Indeed, bin \(Y_i=-\log U_i\) into intervals \([Lk,L(k+1))\) for a fixed sufficiently large \(L\). The bin masses are at most \(C e^{-La_i k}(1+k)^{b_i}\) for all \(k\), and at least \(c e^{-La_i k}(1+k)^{b_i}\) for every sufficiently large \(k\), by subtracting the two tail bounds and choosing \(L\) large. For fixed total bin index \(s\), factor out \(e^{-La s}\). The nonleading factors then have summable exponentially decaying weights. The convolution of the leading polynomial weights is \(O((1+s)^B)\); it is also bounded below by \(c(1+s)^B\) for large \(s\), by allocating every leading index within fixed positive fractions of \(s\) and fixing nonleading indices to one positive-mass bin. For the lower count, the first \(|I|-1\) indices can independently range in a small interval around \(s/|I|\), and the last is determined. Sum \(s\) above \(\log(1/t)/L\), with an additive shift at most \(m\) between upper and lower bounds.

By [Schütt–Werner, *The convex floating body* (1990)](https://journals.msp.org/mscand/article/view/1313), the volume of a wet part at relative cap depth \(t\) is asymptotic to a positive constant times \(t^{2/(d_i+1)}\) whenever the generalized affine surface area of the factor is positive. The wet part is the complement of the floating body up to its null boundary, and relative and absolute cap volumes differ only by a fixed scalar. Their theorem requires no \(C^2\) continuity; in particular each factor in Conjecture 5.1 has positive affine area. In dimension one the wet mass is \(2t\) for small \(t\). Hence for \(D=\max_i d_i\), \(\ell=\#\{i:d_i=D\}\), (2) gives
\[
  \mathbb E f_j(P_n)\asymp n^{(D-1)/(D+1)}(\log n)^{\ell-1},\qquad
  \operatorname{vol}(K)-\mathbb E\operatorname{vol}(P_n)
       \asymp n^{-2/(D+1)}(\log n)^{\ell-1}. \tag{3}
\]
These are the orders for the ball product, proving the conjecture. For a fixed polytope factor one can also insert its classical wet profile \(t(\log(1/t))^{d_i-1}\) into (2); thus arbitrary mixtures with polytopal factors are permitted, and such factors are nonleading whenever at least one positive-affine-area factor has dimension at least two.

## 2. Smooth factors with comparable, possibly nonproduct densities

Suppose now that each \(K_i\) of dimension at least two is \(C^2\) with strictly positive Gaussian curvature, and that factors of dimension one are intervals. Let \(\eta_i(y)=\operatorname{dist}(y,\partial K_i)\). On \(K\) let the sampling density and a second finite measure's density be comparable, respectively, to
\[
       \prod_i\eta_i^{\beta_i}\quad\text{and}\quad\prod_i\eta_i^{\beta_i'},
       \qquad \beta_i,\beta_i'>-1,
\]
with positive comparison constants independent of the point. Scale the factors so that \(\eta_i\le1\), which changes only such constants. Put \(q_i=(d_i+1)/2+\beta_i\), \(\delta_i=(d_i-1)/(2q_i)\), \(\delta=\max_i\delta_i\), \(\ell_\delta=\#\{i:\delta_i=\delta\}\), \(a'=\min_i(\beta_i'+1)/q_i\), and \(\ell'=\#\{i:(\beta_i'+1)/q_i=a'\}\). For the hull of i.i.d. samples from the first law, the second measure's mean missing mass and all face counts satisfy
\[
 \mathbb E\nu(K\setminus P_n)\asymp n^{-a'}(\log n)^{\ell'-1},
 \qquad \mathbb E f_j(P_n)\asymp n^\delta(\log n)^{\ell_\delta-1}
       \quad(0\le j<d). \tag{4}
\]

Here are the geometric inputs for transferring the [dyadic cap argument for beta balls](besau-gusakova-thale-negative-beta-all-faces-and-missing-volume.md). Use one block temporarily. Write \(p(u)\) for the support point of outward normal \(u\), and \(D(u,y)=h(u)-\langle u,y\rangle\). There are fixed internal and external tangent ball radii \(0<\rho\le R\) at every \(p(u)\). Indeed the quadratic Taylor bounds in the boundary's tangent charts and compactness give, for any boundary points \(p,q\), \(c|p-q|^2\le u(p)\cdot(p-q)\le C|p-q|^2\). The lower bound away from the diagonal uses that two distinct points cannot share a supporting plane, since the joining segment would violate the strictly positive local curvature. The lower bound shows \(K\subseteq B(p-Ru(p),R)\) for large \(R\). Since the normal map is Lipschitz on the compact boundary, the same inequality at \(q\) gives \(u(q)\cdot(q-p)\ge\rho|u(p)-u(q)|^2/2\) for sufficiently small \(\rho\); against each supporting plane this proves \(B(p-\rho u(p),\rho)\subseteq K\). Intervals satisfy the same ball statements in dimension one.

For the measure of density \(\eta^\beta\), the cap \(D(u,y)\le t\) has mass comparable to \(\min(t,1)^{(d_i+1)/2+\beta}\), uniformly in \(u\). For small \(t\), \(\eta(y)\le D(u,y)\le t\). The external ball gives \(|y-p(u)|^2\le2R D(u,y)\). Thus the closest-boundary feet of the cap are in a boundary patch of surface area \(O(t^{(d_i-1)/2})\). Normal collar coordinates \(y=p-s u(p)\) for small \(s>0\) have Jacobian bounded above and below and \(\eta(y)=s\). The latter holds uniquely for \(s<\rho\) by inclusion of the radius-\(s\) ball tangent internally inside the radius-\(\rho\) ball, and every sufficiently close interior point has a normal nearest foot. For the upper cap bound integrate \(s^\beta\) from \(0\) to \(t\) on the indicated patch. For the lower cap bound use \(|p-p(u)|\le c_1\sqrt t\), which implies \(D(u,p)\le t/4\) by the upper quadratic height bound, and \(s\in[t/4,t/2]\); this patch has surface area at least \(c_2t^{(d_i-1)/2}\). The one-dimensional argument is simply integration from an endpoint. This also proves that the weighted deficit distribution has \(\mathbb P(\eta^{q_i}\le s)\asymp s^{(\beta_i'+1)/q_i}\) near zero for the normalized one-block weight \(\eta^{\beta_i'}\).

For completeness the two nets used in the transfer require different counts. The external ball implies
\[
 D(v,y)\le D(u,y)+\sqrt{2R D(u,y)}\,|v-u|+\frac R2|v-u|^2. \tag{5}
\]
In fact \(h(v)-v\cdot p(u)\le R(1-v\cdot u)\); the linear difference then uses the above bound on \(|y-p(u)|\). For a cap of depth \(h>0\) with weights \(v_i\) in block directions \(u_i\), put \(t_i=h/v_i\), with \(t_i=\infty\) for zero weights. Use \(b_i=2^{-j_i}\), \(j_i\ge0\), with \(b_i/2<t_i\le b_i\) if \(t_i\le1\) and \(b_i=1\) otherwise. Choose for each block at scale \(b_i\) a maximal \(\varepsilon\sqrt{b_i}\)-separated spherical net. By spherical packing it has \(O(b_i^{-(d_i-1)/2})\) centers, with only \(O(1)\) in any ball of radius \(C\sqrt{b_i}\) for fixed \(C\). Choose \(a=1/(64m)\) and \(\varepsilon\le\sqrt{a/\max R_i}\). After snapping each \(u_i\) to a net center \(u_i'\), (5) in the two directions implies: the product of the caps \(D_i(u_i',y_i)\le a b_i\) is strictly inside the original cap, and every point of the original section lies in the product of the caps \(D_i(u_i',y_i)\le 2b_i\) on the \(b_i<1\) blocks (take the full other blocks). Indeed the inner original deficit is at most \(3ab_i<t_i/m\), and the snapped outer deficit is less than \(2b_i\) when the original deficit is at most \(b_i\). The inner and outer product patches have sampling masses bounded below and above, respectively, by constants times \(P=\prod b_i^{q_i}\), using just comparison with the product weights.

A facet has \(d\) samples in that outer patch and all other samples outside the inner patch. Union-bound over tuples and snapped centers, as in the ball proof, gives
\[
 C n^d\sum_{j_i\ge0}\left(\prod_i 2^{j_i(d_i-1)/2}\right)P^d e^{-c nP}
          =O\big(n^\delta(\log n)^{\ell_\delta-1}\big).
\]
To check the sum, put \(S=\sum q_i j_i\). Extract \(2^{\delta S}\) from the net multiplicity; each nonleading coordinate retains a summable factor \(2^{-(\delta-\delta_i)q_i j_i}\). In a unit band for \(S\) each choice of nonleading indices leaves at most \(C(1+S)^{\ell_\delta-1}\) leading tuples, by fixing all but one of the leading indices. The remaining band sum is centered at \(S=\log_2 n\), with exponential decay on the upper side and faster decay on the lower side. Absolute continuity gives general position.

For a fixed query \(x\in\operatorname{int}K\), put \(P_x=\prod\eta_i(x_i)^{q_i}\). A nearest-boundary direction \(u_i(x_i)\) has \(D_i(u_i(x_i),x_i)=\eta_i(x_i)\). Weights \(1/\eta_i(x_i)\) give a cap through \(x\) of mass at most \(C P_x\). Take the smaller side if necessary to ensure mass at most \(1/2\). Its void probability is at least \(e^{-C'nP_x}\), a lower bound for exclusion since the separating hyperplane is null. Conversely any separating cap through \(x\) has \(b_i\ge\eta_i(x_i)\) if \(b_i<1\), and \(|p(u_i)-x_i|\le\sqrt{2R_i b_i}\). Its normal is within \(C\sqrt{b_i}\) of a fixed nearest-foot normal of \(x_i\) by the normal map's Lipschitz bound (the chosen foot is within \(\eta_i(x_i)\) of \(x_i\)). Thus only \(O(1)\) snapped centers per scale are possible, including \(b_i=1\) where the net is fixed finite. With \(J_i=\lfloor\log_2(1/\eta_i(x_i))\rfloor\), the inner-patch union bound is at most
\[
  C\sum_{k_i\ge0}\exp\!\left[-c nP_x\,2^{\sum_i q_i k_i}\right],
\]
where \(k_i=J_i-j_i\). This is \(O(e^{-c' nP_x})\) for \(nP_x\ge1\) and the trivial bound suffices otherwise. We obtain pointwise two-sided exponential exclusion bounds.

To integrate the pointwise bounds against \(\nu\), use comparison with the product measure of block weights \(\eta_i^{\beta_i'}\) and the above product-tail rule with \(U_i=\eta_i^{q_i}\), \(b_i=0\) in the rule. For an upper bound on the exponential integral, split \(n\prod U_i\) into \([0,1]\) and the dyadic bands \((2^k,2^{k+1}]\); rapid exponential decay makes their sum comparable to the product tail at \(1/n\). The band estimate follows from the power-log upper tail also for \(2^{k+1}/n\) away from zero by adjusting the constant. The lower bound only uses \(\prod U_i\le1/n\). This proves the first assertion of (4). Choosing \(\nu\) equal to the sampling law and applying Efron's identity gives the vertex order, since \((\beta_i+1)/q_i=1-\delta_i\). Simplicial face incidence bounds every \(f_j\) between \(f_0/(j+1)\) and \(\binom d{j+1}f_{d-1}\), proving the rest of (4). Independence of the blocks within a sample was never used in this argument.
