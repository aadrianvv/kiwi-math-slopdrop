# Quenched fixed-face laws for high-dimensional Poisson polytopes

For fixed \(\alpha>0\), let \(P_{d,\alpha}\) be the convex hull of a Poisson process on \(\mathbb R^d\setminus\{0\}\) with density \(\|x\|^{-d-\alpha}\). The deterministic intensity normalization does not affect face counts. Write \(f_{k-1}=f_{k-1}(P_{d,\alpha})\), and set
\[
 A_\alpha=
 \frac{2^{\alpha/2-1}\Gamma((\alpha+1)/2)}{\sqrt\pi}
          \left(\frac{\alpha+2}{\alpha}\right)^{\alpha/2},
 \qquad s_\alpha=A_\alpha^{-1/\alpha},\quad
 v_{k,\alpha}=\frac{s_\alpha^{\alpha k}}{k!}
          \frac{\Gamma(1+\alpha/2)^k}{\Gamma(1+\alpha k/2)}.
\]
For every fixed \(k\ge1\),
\[
 d^{-k(1+\alpha/2)} f_{k-1}\longrightarrow v_{k,\alpha}
 \quad\text{in probability and in every fixed }L^p,\ 1\le p<\infty. \tag{1}
\]
Hence the conditional probability that a uniformly chosen unordered set of \(k\) vertices is a face converges in probability, and also in mean, to
\[
 q_{k,\alpha}=\frac{\Gamma(1+\alpha/2)^k}{\Gamma(1+\alpha k/2)}.
 \tag{2}
\]
It lies strictly between zero and one for \(k\ge2\); the random polytope fails to be \(k\)-neighborly with probability tending to one.

This answers the literal fixed-\((\alpha,k)\) convergence question [Kabluchko 2021, Open Question 1.8, (1.10), and the \(\alpha=1\) Conjecture 1.9](https://arxiv.org/pdf/2110.08201#page=4). In his \(\alpha=1\) normalization \(P_{d,1}\) is, up to scale, the dual of the stationary isotropic Poisson hyperplane zero cell; \(s_1=\sqrt{2\pi/3}\) and \(q_{k,1}=\kappa_k/2^k\), as conjectured. Kabluchko's Theorems 1.4–1.5 already give the expectation asymptotics with exactly these constants. We prove concentration, a microscopic Palm face criterion, and relative variance \(o(1)\), **not** an equivalent for the variance or a statement for growing \(k\) or varying \(\alpha\). Earlier expectation formulas and the high-dimensional typical Poisson–Voronoi cell (\(\alpha=d\)) concern different or weaker scopes.

## 1. A face test in Gaussian coordinates

In polar coordinates the directions \(U_i\) are independent uniform on \(S^{d-1}\), and, up to common scale, the atom radii are \(\Gamma_i^{-1/\alpha}\), where \(\Gamma_i\) are the rate-one Poisson arrival times, independent of the directions. This follows by the radial transformation \(r\mapsto r^{-\alpha}\) from the radial intensity proportional to \(r^{-1-\alpha}\,dr\). Almost surely the hull is a full-dimensional polytope with zero in its interior: the iid directions eventually have a finite subset whose positive hull is the whole space, and the remaining atoms converge to zero. General position follows from absolute continuity, simultaneously for every finite list. Define the scaled inverse radii
\[
 t_i=\Gamma_i^{1/\alpha}/d^{1/\alpha+1/2},\qquad D_d=d^{1+\alpha/2}.
 \tag{3}
\]
The marks \(t_i\) form a Poisson process with intensity \(D_d\alpha t^{\alpha-1}\,dt\).

Insert \(k\) distinguished atoms independently of the remaining process, with deterministic scaled marks \(t_1^*,\ldots,t_k^*>0\) and independent uniform directions \(U_\ell^*\). We show that the probability these atoms span a \((k-1)\)-face tends to
\[
                 1_{\{\sum_\ell(t_\ell^*)^2<s_\alpha^2\}},
            \quad\text{if }\sum_\ell(t_\ell^*)^2\ne s_\alpha^2. \tag{4}
\]
Rescaling the support plane to have right side one and writing its outward normal as \(d^{1/\alpha+1/2}z\), the strict supporting plane test is
\[
 U_\ell^*\cdot z=t_\ell^*\quad(1\le\ell\le k),\qquad
 U_i\cdot z<t_i\quad(i\text{ in the remaining process}). \tag{5}
\]
Conversely even weak feasibility is necessary for the face. The plane has a positive support value because zero is interior. The \(k\) equalities have a unique least norm solution \(z_0\) in the span of the \(U_\ell^*\). Its squared norm is the quadratic form in the inverse of their Gram matrix, whence \(s_d=\|z_0\|\to s=(\sum(t_\ell^*)^2)^{1/2}\) in probability by fixed-\(k\) asymptotic orthogonality.

Represent the remaining directions as \(U_i=G_i/\|G_i\|\), with independent standard Gaussian vectors, independent also of all the \(\Gamma_i\) and the inserted atoms. Use \(z=z_0+w\), where \(w\) lies in the perpendicular \((d-k)\)-space. Conditional on the inserted directions, write each \(G_i\cdot z=s_d g_i+(\mathsf A w)_i\), where the \(g_i\) are independent standard normals independent of the standard Gaussian matrix \(\mathsf A\). Truncate at \(N=\lceil d^{2+\alpha/2}\rceil\). For any fixed \(0<\epsilon<1/2\), with probability tending to one all \(N\) Gaussian norms are between \((1-\epsilon)\sqrt d\) and \((1+\epsilon)\sqrt d\), by their chi-square tails and the polynomial value of \(N\). Thus the first \(N\) constraints on \(w\) are sandwiched, with strict slack, between
\[
   \mathsf A w\le b^\pm,\qquad
   b^\pm_i=(1\pm\epsilon)(\Gamma_i/d)^{1/\alpha}
                         \pm\epsilon-s_d g_i . \tag{6}
\]
These bounds are multiplicative in the arrival contribution; no additive small error on all the high indices is needed. Crucially \(b^\pm\) are conditionally independent of \(\mathsf A\).

We record also a norm bound to justify the truncation and later the vertex-count tails. For \(M=\lceil C d\rceil\) independent standard Gaussian rows in \(\mathbb R^d\), with \(C\) sufficiently large, there is an event of probability \(1-e^{-c d}\) on which
\[
 \max_i\|G_i\|\le2\sqrt d,\qquad
 \inf_{\|v\|=1}\max_{1\le i\le M}G_i\cdot v\ge c. \tag{7}
\]
For the second assertion, at a fixed \(v\) a Chernoff bound gives a constant fraction of the coordinates \(G_i\cdot v\) at least one, except with probability \(e^{-cM}\). Thus the Euclidean norm of their positive-part vector is at least \(c'\sqrt M\). This extends by a sufficiently fine constant-radius net of size \(e^{O(d)}\), since the matrix operator norm is at most \(4\sqrt M\) with probability \(1-e^{-cM}\); the latter bound follows from a \(1/2\)-net and chi-square tails for \(\|(G_i\cdot v)_i\|_2\). The first assertion of (7) uses the single-row tails and a union bound. If a vector \(z\) satisfies the actual first \(M\) constraints in (5), even weakly, then on (7)
\[
 \|z\|\le C_\alpha(\Gamma_M/d)^{1/\alpha}. \tag{8}
\]
Indeed multiply each inequality by \(\|G_i\|\) and use (3). The right side in (8) is bounded by a fixed constant with probability \(1-e^{-c' d}\). Meanwhile \(t_N\to\infty\) in probability, since \(\Gamma_N/N\to1\) and \(N/D_d\to\infty\). Thus a solution even weakly feasible for the first \(N\) actual constraints automatically meets the remaining constraints strictly on these events.

## 2. Statistical dimension for the Farkas cone

For real \(c>0,b\), consider the vector \(B_i=c(\Gamma_i/d)^{1/\alpha}+b-s_d g_i\), \(1\le i\le N\), with \(s_d\to s>0\); this convergence can first be taken deterministic. Set \(C_B=\{v\ge0: B\cdot v\le0\}\). Farkas's lemma says that \(\mathsf A w\le B\) is infeasible exactly when \(\ker\mathsf A^t\) contains \(v\ge0\) with \(B\cdot v<0\). The polar of \(C_B\) is the sum of the negative orthant and the ray generated by \(B\), a closed polyhedral cone. From distance to the polar, its statistical dimension is
\[
 \delta(C_B)=\mathbb E_H\inf_{\lambda\ge0}
       \sum_{i=1}^{N}(H_i-\lambda B_i)_+^2 ,
 \tag{9}
\]
where the \(H_i\) are fresh independent standard normals, and the expectation is conditional on \(B\). The exact limit of this quantity is
\[
 \frac{\delta(C_B)}{d}\ \longrightarrow\
 \inf_{\lambda>0}\Phi_{s,c,b}(\lambda),\qquad
 \Phi_{s,c,b}(\lambda)=\int_0^\infty
       \mathbb E(H+\lambda s g-\lambda(c x^{1/\alpha}+b))_+^2\,dx.
 \tag{10}
\]

Here are details of the variational limit. For each fixed \(T\), \(\max_{i\le Td}|\Gamma_i/d-i/d|\to0\) in probability by the maximal variance estimate for centered sums of exponentials, and the power \(x^{1/\alpha}\) is uniformly continuous on every compact subinterval of \([0,\infty)\). On a compact positive \(\lambda\)-interval, the rescaled sum over \(i\le Td\) converges uniformly in probability to the corresponding truncated integral. Indeed after replacing the arrivals by \(i/d\) using this maximum and averages of Gaussian polynomials, independence gives pointwise convergence to the Riemann sum by the variance bound \(O_T(1/d)\). For uniformity use a finite \(\lambda\)-mesh: the summands' Lipschitz constants on compacts have bounded averages, by the Gaussian first and second moments and bounded arrival arguments. For the omitted indices use \(\Gamma_i\ge i/2\) simultaneously for \(i>Td\), except with probability exponentially small in \(Td\) by Chernoff and summation. The remaining positive parts, uniformly over \(\lambda\) in a fixed positive compact interval, are bounded by \((|H_i|+C|g_i|+C-c'(i/d)^{1/\alpha})_+^2\) with fixed constants. Their expected average tail tends to zero as \(T\uparrow\infty\), by Gaussian tails. Hence uniform compact convergence holds on \((0,\infty)\).

The minimum cannot escape these compacts. Its value at \(\lambda=1\) is bounded in probability by the preceding estimates. For \(\lambda\) sufficiently small choose a large fixed \(T\) and use the first \(Td\) terms with \(1\le H_i\le2\) and \(|g_i|\le1\). These have a fixed positive limiting fraction, and the arrivals in this range are bounded in probability by \(2T\) after dividing by \(d\). For \(\lambda\) sufficiently small every such term is at least \(1/4\), so their scaled sum can be made arbitrarily large by increasing \(T\). For \(\lambda\) large use the first \(d\) terms with \(H_i\ge0\) and \(g_i\) above a sufficiently large fixed bound: with high probability arrivals there are bounded by \(2d\), and \(s_d\ge s/2\), so a fixed positive fraction of terms are at least \(\lambda^2\). The deterministic integral has the same two coercive bounds. This gives convergence in probability of the infimum. It holds in \(L^1\) before conditioning on \(B\): the infimum is nonnegative and dominated by the scaled sum at \(\lambda=1\), which is bounded in \(L^2\). On the event \(\Gamma_i\ge i/2\) for all \(i>d\), this follows from Minkowski's inequality and the same summable Gaussian-tail envelope in \(L^2\), plus the first \(d\) summands. On its complement, independent of the Gaussians and exponentially rare, use the crude polynomial-in-\(d\) bound for the \(L^2\) norm coming from dropping the nonnegative arrival thresholds. Jensen's inequality for conditional expectation proves (10) as stated. All the estimates are valid if \(s_d\) is independent of the background, bounded near \(s\) with probability tending to one, and converges in probability to \(s\): restrict to a fixed compact subset of \((0,\infty)\), where the bounds are uniform, and replace \(s_d\) by \(s\) using the same compact Lipschitz and tail estimates. The deterministic minimum is continuous at \((s,1,0)\), by compact convergence of the integrals and the local uniform coercive bounds just given.

At \(c=1,b=0\) the integral is explicit:
\[
 \Phi_{s,1,0}(\lambda)=
  \frac{2\,\mathbb E(G_+)^{\alpha+2}}{(\alpha+1)(\alpha+2)}
      (1+\lambda^2s^2)^{(\alpha+2)/2}\lambda^{-\alpha},
       \quad G\sim N(0,1).
\]
To see this integrate first \(x\) after setting \(x=t^\alpha\), or use the beta integral with parameters \((\alpha,3)\). The minimum is attained at \(\lambda^2s^2=\alpha/2\). Substituting the Gaussian positive moment gives \(\inf_\lambda \Phi_{s,1,0}(\lambda)=A_\alpha s^\alpha\).

The kernel of \(\mathsf A^t\) is a Haar subspace of codimension \(d-k\), conditionally on \(B\). The [conic Crofton formula, (5.10)](https://arxiv.org/pdf/1303.6672) and conic Gauss–Bonnet imply that the probability this kernel meets a non-subspace cone \(C\) nontrivially is at most \(2\mathbb P(V_C>d-k)\), and its complement is at most \(2\mathbb P(V_C\le d-k)\), where \(V_C\) has the conic intrinsic volumes as its distribution. The zero cone is understood separately. As \(\mathbb EV_C=\delta(C)\) and [McCoy–Tropp, Theorem 4.5](https://arxiv.org/pdf/1308.5265) gives \(\operatorname{Var} V_C\le 2\delta(C)\), a gap of order \(d\) above or below \(d-k\) decides intersection with probability tending to one whenever \(\delta(C)=O(d)\). This sharper width is useful because \(N\) can be much larger than \(d^2\).

If \(s<s_\alpha\), choose \(\epsilon>0\) small so that the limit in (10) for \(b^-\) in (6) is strictly below one. With probability tending to one no nonzero vector of its cone lies in the kernel, so Farkas gives feasibility of the lower system. This strictly satisfies the actual first \(N\) constraints and, by (7)–(8), all further constraints. If \(s>s_\alpha\), choose \(\epsilon>0\) small so the limit for \(b^+\) is strictly above one. Then the cone for \(b^+\) meets the kernel nontrivially with probability tending to one. Its witness has strictly negative dot product with the actual right side, since \(v\ge0\), \(v\ne0\) and \(b^+\) is at least \(\epsilon\) larger in each coordinate. This proves infeasibility by Farkas. We have proved (4) without using any limiting assertion at equality.

## 3. From finitely many Palm points to the whole fixed-\(k\) face count

On the first-block event (7) and the event \(\Gamma_M\le2M\), every vertex has scaled mark bounded by a fixed \(B\): its supporting vector \(z\) in the normal convention (5) satisfies (8), and equality at that vertex forces \(t_i=U_i\cdot z\le\|z\|\). Enlarge \(B\) so \(B>s_\alpha\). This controls every \(k\)-face, since each of its vertices satisfies the same bound. In the compact mark interval \([0,B]\), Mecke's formula and (4) show that the expected number of \(k\)-subsets on which the actual face test differs from the deterministic predicate \(\sum_i t_i^2<s_\alpha^2\) is \(o(D_d^k)\). Indeed integrate the Palm error over \([0,B]^k\) against \(\prod_i\alpha t_i^{\alpha-1}dt_i\) and multiply by \(D_d^k/k!\); the threshold sphere has zero product measure. Markov's inequality and the first-block event therefore control the total discrepancy in probability. For \(k=1\) this also identifies the vertex set up to \(o_{\mathbb P}(D_d)\) discrepancies with the atoms of mark less than \(s_\alpha\). Alternatively, the known mean vertex asymptotic can remove the tails: the expected normalized vertex count already captured on \([0,B]\), for any fixed \(B>s_\alpha\), tends to \(s_\alpha^\alpha\) by (4) and Mecke, the full mean from Kabluchko's formula. Hence the number of omitted vertices is \(o_{\mathbb P}(D_d)\), and the number of omitted \(k\)-faces is at most this number times \(f_0^{k-1}=O_{\mathbb P}(D_d^{k-1})\).

On \([0,B]\) the Poisson empirical measure of the marks divided by \(D_d\) converges weakly in probability to \(\alpha t^{\alpha-1}\,dt\), by its mean and variance against bounded continuous tests. Repeated-atom tuples contribute \(O_{\mathbb P}(D_d^{k-1})\); excluding them and using zero mass of the threshold sphere gives the limit number of tuples divided by \(D_d^k\):
\[
 \frac1{k!}\int_{\sum_i t_i^2<s_\alpha^2}\prod_i \alpha t_i^{\alpha-1}\,dt_i
  =\frac{s_\alpha^{\alpha k}}{k!}
           \frac{\Gamma(1+\alpha/2)^k}{\Gamma(1+\alpha k/2)}.
\]
The last step is the Dirichlet integral \(x_i=(t_i/s_\alpha)^2\). This gives (1) in probability. Dividing by \(\binom{f_0}{k}\), with \(f_0/D_d\to s_\alpha^\alpha\), proves (2). The ball in the positive orthant occupies strictly less than the whole box in the limiting product measure if \(k\ge2\), and occupies positive measure. This proves the nonneighborliness assertion.

Finally partition the Gaussian rows into successive blocks of \(M\) and let \(J\) be the first block satisfying (7). It is geometric with success probability at least \(1-e^{-cd}\), independent of the Poisson arrivals. On that block, any supporting vector satisfies \(\|z\|\le C_\alpha(\Gamma_{JM}/d)^{1/\alpha}\). Thus all vertices have \(\Gamma_i\le C'_\alpha d^{\alpha/2}\Gamma_{JM}\), taking \(C'_\alpha\ge1\). Conditional on \(J\) and \(\Gamma_{JM}\), the number of arrivals by this enlarged time is \(JM\) plus an independent Poisson variable of mean \((C'_\alpha d^{\alpha/2}-1)\Gamma_{JM}\), by the Poisson strong Markov property. Gamma and Poisson moments and the uniformly bounded moments of \(J\) now give \(\sup_d\|f_0/D_d\|_p<\infty\) for every finite \(p\); for example \(\|\Gamma_\ell/\ell\|_p\le \|\Gamma_1\|_p\) by convexity. Since \(f_{k-1}\le\binom{f_0}{k}\), uniform integrability at all fixed orders follows. This proves the remaining moment assertion in (1), including \(\operatorname{Var}(f_{k-1})/(\mathbb E f_{k-1})^2\to0\).