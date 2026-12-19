# Poisson approximation at every finite-perimeter set: exact joint fluctuations and the centering obstruction

Research draft, 19 December 2026.

**The old question.** [Reitzner–Spodarev–Zaporozhets, *Set reconstruction by Voronoi cells* (2012), Remark 2.2, equations (4) and (5)](https://arxiv.org/pdf/1111.4169#page=4) conjecture two normal limits for every finite-volume finite-perimeter Borel set: one for signed volume and one for the absolute error with its leading mean \(c_d\operatorname{Per}(A)\lambda^{-1/d}\) subtracted. Their Corollary 2.2 gives both upper variance orders on this class, and Theorem 2.1 gives the first-order absolute mean. [Schulte 2012, Theorem 1.1](https://arxiv.org/abs/1111.6466) gives the convex signed CLT and matching variance order. [Yukich 2015, Theorem 2.2 and Corollary 2.1](https://arxiv.org/pdf/1312.6595#page=9) gives both exact variances on his smooth class and true-mean CLTs under the stated boundary hypotheses. [Thäle–Yukich 2016, Theorem 1.1 and §2](https://arxiv.org/pdf/1503.08963#page=8) treat, in particular, signed variance for compact gentle regular-closed admissible sets; these do not exhaust finite-perimeter sets, even up to null modification. For the Delaunay circumcenter version, [Reitzner–Strotmann, Theorems 2.1–2.4](https://arxiv.org/pdf/2410.23003#page=3) give unbiasedness, convex signed variance order and quantitative CLT, and the general finite-perimeter absolute mean. The result below gives exact variances and a joint CLT for either model at every finite-perimeter target. This proves (4), but independently refutes (5) with its printed centering. The true-mean-centered replacement is true.

**Theorem.** Fix \(d\ge2\). Use either the Voronoi reconstruction \(A_\lambda\) (take the cells whose nuclei lie in \(A\)) or the Delaunay reconstruction (take the simplices whose circumcenters lie in \(A\)), from a homogeneous Poisson process on \(\mathbb R^d\) of intensity \(\lambda\). Write
\[
V_\lambda=|A_\lambda|-|A|,\qquad W_\lambda=|A_\lambda\triangle A|.
\]
There are finite strictly positive model-dependent constants \(v_1,v_2\), given by (6) below, such that for every Borel \(A\) with \(|A|,\operatorname{Per}(A)<\infty\),
\[
\lambda^{1+1/d}\operatorname{Cov}\big((V_\lambda,W_\lambda)\big)
 \longrightarrow \operatorname{Per}(A)\operatorname{diag}(v_1,v_2),
\]
\[
\lambda^{(d+1)/(2d)}
 \big(V_\lambda,W_\lambda-\mathbb E W_\lambda\big)
 \ \Longrightarrow\ N\big(0,\operatorname{Per}(A)\operatorname{diag}(v_1,v_2)\big).
\tag{1}
\]
No assumption is made on the topological boundary, on boundedness of \(A\), or on a chosen representative modulo null sets. In every dimension \(d\ge2\) there is a bounded open finite-perimeter \(A\), the same for both models, for which
\[
\lambda^{(d+1)/(2d)}
 \big(W_\lambda-c_d\operatorname{Per}(A)\lambda^{-1/d}\big)\ \longrightarrow\ -\infty
 \quad\text{in probability}.
\tag{2}
\]
Here \(c_d\) is the corresponding model's known leading-mean constant. Already the unit cube has a nonzero limiting shift when \(d=3\) and (2) when \(d\ge4\).

## 1. Spatial allocation and integrated exponential covariance

Work first at unit intensity. For Lebesgue-a.e. \(x\) let \(x+D(x)\) be its nearest Poisson nucleus in the first model and the circumcenter of its containing Delaunay simplex in the second. Use measurable tie conventions; the random cell boundaries have volume zero. This field is jointly stationary and orthogonally invariant, with the corresponding vector transformation of \(D\). Put \(D_R(x)=0\) if no appropriate cell is certified using sites in \(B(x,2R)\); in the Voronoi case only search for a nearest site within \(R\); in the Delaunay case search among simplices containing \(x\) with empty circumball of radius at most \(R\). Every such ball is contained in \(B(x,2R)\), so a successful certificate is exact. If the true Delaunay radius lies in \([r,2r]\), its center lies in \(B(x,2r)\) and its open circumball contains one of a bounded number of fixed balls of radius \(r/4\) obtained from an \(r/4\)-net of \(B(x,2r)\). Void probabilities and a dyadic sum give \(\mathbb P(\text{radius}>R)\le C e^{-cR^d}\); the nearest-site version is immediate. Since \(|D|\) is at most that radius, for \(R\ge1\)
\[
 \mathbb E|D(0)-D_R(0)|\le Ce^{-cR^d}.
\tag{3}
\]
Fields truncated at radius \(R\) on locations separated by \(>4R\) depend on disjoint Poisson regions.

For a finite-volume finite-perimeter set \(B\), let
\[
X_B(x)=1_B(x+D(x))-1_B(x),\qquad U_B(x)=(X_B(x),|X_B(x)|),
\]
with superscript \(R\) for truncation. The integrals of these coordinates are the two errors at unit intensity; their absolute first moments are finite. Indeed, the BV translation inequality gives
\[
 \int \mathbb E|X_B(x)|\,dx\le \operatorname{Per}(B)\,\mathbb E|D(0)|,\qquad
 \int\mathbb E|U_{B,a}(x)-U^R_{B,a}(x)|\,dx
 \le C\operatorname{Per}(B)e^{-cR^d}.
\tag{4}
\]
To see this, integrate first against the one-location joint law of \((D,D_R)\), independent of the location by stationarity, and use \(\int |1_B(x+u)-1_B(x+w)|dx\le |u-w|\operatorname{Per}(B)\). This also gives invariance modulo deterministic null sets. The signed integral has mean zero by translation invariance of Lebesgue measure and Fubini.

For a lag \(z\) and coordinates \(a,b\), abbreviate the covariance at \(x,x+z\) by \(C_B^{ab}(x,z)\). The coordinates are bounded by one. For \(|z|\ge10\), replace both fields by \(R=|z|/5\); the truncated covariance vanishes. The difference of covariances is bounded by twice each \(L^1\) difference in (4), pointwise in \(x\) before integrating. For \(|z|<10\), bound by \(2\mathbb E|X_B(x)|\). Thus
\[
 \int |C_B^{ab}(x,z)|\,dx\le C\operatorname{Per}(B)e^{-c|z|^d}.
\tag{5}
\]
In particular the integrated score has finite second moment: for the nonnegative absolute score, integrate its covariance plus the integrable product of its means; it also bounds the signed score. The covariance of the integrals is the integral of the covariance kernel.

The analogous integrated bound for the covariance of the correction \(U_B-U_B^R\) is \(C\operatorname{Per}(B)e^{-cR^d}\) after integrating in \(z\) as well. For \(|z|\le 10R\) use the second bound of (4), paying \(O(R^d)\). For \(|z|>10R\), replace the two untruncated terms in the correction by truncations at \(\rho=|z|/5\ge R\); the corrections now have disjoint determining balls and the comparison costs \(Ce^{-c\rho^d}\operatorname{Per}(B)\). Decrease \(c\) to absorb the polynomial factors. This proves the \(L^2\) approximation of centered scores by their centered truncations.

## 2. The BV halfspace covariance limit

We use a consequence of [Kiderlen–Rataj 2018, Theorem 1.1(7)](https://arxiv.org/pdf/1708.09191#page=3). Let \(\psi:\{0,1\}^m\to\mathbb R\) vanish at the two constant patterns; let \(w_i\in\mathbb R^d\) be fixed. For \(B=TA\),
\[
 T^{1-d}\!\int\psi(1_B(x+w_1),\ldots,1_B(x+w_m))\,dx
 \longrightarrow
 \int_{\partial^* A}\int_{\mathbb R}
      \psi\big((1_{\{s+w_i\cdot n(y)<0\}})_{i=1}^m\big)\,ds\,d\mathcal H^{d-1}(y).
\]
Here \(n\) denotes the measure-theoretic outer normal. For proof, expand \(\psi\) in the basis of functions \(\max_{i\in I} b_i\), nonempty \(I\subset[m]\), for the functions that vanish at \(0\) (triangular expansion in nonempty squarefree monomials). Its coefficients sum to zero. For each basis term apply that theorem to the union of \(A-w_i/T\) over \(i\in I\), after subtracting \(|A|\). To use the version with a finite translating set containing zero, translate that set by one of its members; the union volume is unchanged and the support integral changes by a linear normal term of integral zero. Indeed \(\int_{\partial^*A}n\,d\mathcal H^{d-1}=0\) by Gauss–Green with smooth cutoffs tending to one and gradients uniformly \(O(R^{-1})\), since \(|A|<\infty\). Its first variation is the boundary integral of \(-\min_{i\in I}w_i\cdot n\), which is precisely the integral of the halfspace basis term minus \(1_{\{s<0\}}\). Also, the absolute value of the left side is at most \(\|\psi\|_\infty\operatorname{Per}(A)\sum_{i>1}|w_i-w_1|\), by the BV translation inequality. This permits random shifts with integrable norms for any fixed \(z\).

For a unit vector \(n\), define \(b_1(s,u;n)=1_{\{s+u\cdot n<0\}}-1_{\{s<0\}}\) and \(b_2=|b_1|\). Let \(D',D''\) be independent copies of \(D(0)\), and let \(e=e_d\). Define the constants
\[
 v_{ab}=\int_{\mathbb R^d}\int_{\mathbb R}
 \left[
   \mathbb E\,b_a(s,D(0);e)b_b(s+z\cdot e,D(z);e)
 - \mathbb E\,b_a(s,D';e)b_b(s+z\cdot e,D'';e)
 \right]\,ds\,dz,\qquad v_a=v_{aa}.
\tag{6}
\]
The inner covariance is integrable in absolute value over \(s,z\): compare with independent local truncations for \(|z|>10\), using \(\int |b_a(s,u;n)-b_a(s,w;n)|ds\le |u-w|\), and use \(\mathbb E|D(0)|\) at small lags. The same proof works uniformly in \(n\).

By stationarity, \(\int C_{TA}^{ab}(x,z)\,dx\) is the difference of two expected deterministic pattern integrals, for shifts \(0,D(0),z,z+D(z)\), and the shifts with independent displacements. Use \(\psi(b_0,b_1,b_2,b_3)=g_a(b_1-b_0)g_b(b_3-b_2)\), \(g_1(u)=u,\ g_2(u)=|u|\). Apply the BV halfspace limit just proved, first under the expectations for fixed \(z\) and then under the lag integral using (5). By orthogonal invariance the integrated halfspace expression is independent of \(n\). This gives the covariance limit in (1) at unit intensity on \(TA\), normalized by \(T^{d-1}\). For \(a\ne b\), the change \((z,s)\mapsto(-z,-s)\), stationarity under the orthogonal map \(-I\) with displacements negated, and \(b_1(-s,-u;n)=-b_1(s,u;n),\ b_2(-s,-u;n)=b_2(s,u;n)\) off finitely many endpoints show \(v_{ab}=0\).

## 3. Strict positivity

For the Voronoi model, apply Yukich's cited variance lower bounds (both functionals) to a ball and use the exact limit in §2. For the signed Delaunay volume do the same with Theorem 2.3 of Reitzner–Strotmann. Here is a separate positive-variance witness for the Delaunay absolute error.

In fixed-size coordinates put a core \(B(0,2)\) at a boundary point of a large ball \(B\); the limiting test set is \(H=\{x_d\le0\}\). Place finitely many guards near radius \(10\) so every \(10u\), \(|u|=1\), has a guard within 1. No empty circumball meeting the core can have center \(c\) with \(|c|\ge20\): its radius is at least \(|c|-2\), and the guard in direction \(c\) is at distance at most \(|c|-9\) from \(c\). Nor can its radius exceed 32 once \(|c|<20\). Thus any Delaunay simplex that changes upon altering the core lies in \(B(0,52)\), its defining ball does also, and its status is determined by the sites there. This includes tuples with all vertices outside the core: their status can change only if their previously empty ball meets an altered point. The guard property is open; prescribe exactly one point in each small disjoint guard neighborhood and no other noncore points in \(B(0,60)\), a positive-probability event.

For the core template take the \(d\) bottom vertices \((\sqrt{1-\eta^2}\,v_i,-\eta)\) at small \(\eta>0\), where the \(v_i\) form a centered regular \((d-1)\)-simplex on the tangent unit sphere, and the top vertex \(e_d\). The simplex \(S\) has circumball \(B(0,1)\); \(|S\setminus H|-|S\cap H|>0\) by letting \(\eta\downarrow0\). Its center is the only possibly plane-centered Delaunay simplex of the local template. In fact the guards may be chosen generically so that all subsets of \(d+1\) points are affinely independent, no \(d+2\) points are cospherical, and each other tuple's circumcenter lies off \(H\)'s boundary. To verify the last condition, ensure that every \(d\) tangent projections are affinely independent (true for the core subsets and generic for the rest). For any other tuple, keep its \(d\) vertices other than some guard fixed; their equidistant-center line is transverse to the tangent plane. The free guard must be on a specific sphere to make the full circumcenter lie on the plane, a null condition. All these conditions involve finitely many tuples and persist in sufficiently small neighborhoods.

Translate just the core template by \(\pm h e_d\), for small fixed \(h>0\). Every finite local Delaunay incidence persists, by the strict empty-ball signs and affine independence. Actual simplices with a core vertex are decided inside the guard block, whereas the guard-only tuples have identical empty-ball status in the two core alternatives, including the test against sites outside the block. The test indicators of all other affected circumcenters stay fixed. For a simplex \(Q\), its contribution to the absolute error is \(|Q\setminus H|\) if its center is in \(H\) and \(|Q\cap H|\) otherwise. Contributions of the other local simplices vary continuously, and the change for \(S\) tends, as \(h\downarrow0\) across the two signs, to \(|S\setminus H|-|S\cap H|>0\). Therefore the two core alternatives have values separated by a fixed positive gap; each alternative is a positive-probability event of exactly one point in each of \(d+1\) small prescribed neighborhoods and no others. Shrink the neighborhoods, including those for the guards, to preserve that gap uniformly. For \(B=T B^d\) in tangent coordinates the indicators of these strictly off-plane centers equal the halfspace indicators for large \(T\); the volume of the difference from \(H\) inside the block is \(O(T^{-1})\), uniformly in the tangent location. The same separation holds for \(B\).

Pack \(\Omega(T^{d-1})\) disjoint radius-60 guard blocks along the sphere of radius \(T\), by a fixed-distance maximal separated net. Condition on the exterior of their cores, and reveal also the cores whose prescribed guards failed. The remaining cores have independent Poisson configurations. Variation in any such core changes the estimated set only within its own block, for all core configurations, by the empty-ball guard argument. Thus given the conditioning the absolute volume error is a constant plus independent block innovations (one can compare to all these cores empty). Each has variance bounded below by the product of the two event probabilities times the squared separation. A positive expected fraction of guard events succeed. The law of total variance gives a lower bound of order \(T^{d-1}\), proving \(v_2>0\) for Delaunay.

## 4. A joint CLT without boundary covering assumptions

Fix a linear combination of the two coordinates, and write \(Y_T\) for its centered unit-intensity integral on \(TA\). It is enough to take \(\operatorname{Per}(A)>0\) and a nonzero combination; otherwise (5) settles the degenerate cases. Replace \(D\) by \(D_R\), where \(R=(C_0\log(2+T))^{1/d}\) for a fixed sufficiently large \(C_0\). Section 1 shows that the centered difference is \(o_{L^2}(T^{(d-1)/2})\). Partition the integral into unit lattice cubes, and denote the centered scores by \(Z_i\). Then \(|Z_i|\le C\), their dependency graph has maximal degree \(O(1+R^d)\), and
\[
 \sum_i\mathbb E|Z_i|\le C\operatorname{Per}(TA)=O(T^{d-1}),
\]
by (4) and the uniform first moments of \(D_R\). For each \(T\) keep finitely many cubes so that the discarded sum of \(\mathbb E|Z_i|\) is at most \(T^{-10}\); its variance is at most \(C(1+R^d)T^{-10}\) by finite dependence (and \(L^2\) limits of cube sums). This also avoids any boundedness assumption on \(A\).

For \(k\ge3\), only connected \(k\)-tuples (repetitions permitted) contribute to the cumulant of the sum. With one index \(i\) fixed there are \(O_k((1+R^d)^{k-1})\) such tuples, by choosing a spanning tree on the positions. Each joint cumulant has absolute value at most \(C_k\mathbb E|Z_i|\) by the moment–cumulant formula: bound all but the anchored factor using \(|Z_j|\le C\). After rescaling by \(T^{-(d-1)/2}\), the cumulant therefore tends to zero, bounded by \(O_k((\log(2+T))^{k-1}T^{-(d-1)(k/2-1)})\). The rescaled variance has its strictly positive limit by §§2–3 and the truncation bounds. Moment convergence to the determinate normal law and Cramér–Wold give the asserted joint limit. Finally set \(T=\lambda^{1/d}\): dilation takes the process to unit intensity and divides both volume errors by \(T^d\) on returning to \(A\). This gives (1) as printed.

## 5. The conjectured leading-mean centering is false

The one-point allocation identity, with \(D=D(0)\) at unit intensity, is
\[
 m_A(T):=\mathbb E W_{T^d}
 =\mathbb E|A\triangle(A-D/T)|,\qquad
 Tm_A(T)\le c_d\operatorname{Per}(A),\qquad c_d=\mathbb E|D\cdot e|>0.
\tag{7}
\]
The inequality follows from the directional BV translation bound \(\int |1_A(x+z)-1_A(x)|dx\le\int_{\partial^*A}|z\cdot n|d\mathcal H^{d-1}\). The corresponding first variation (the two-point case of §2, or [Galerne 2011](https://ias-iss.org/ojs/IAS/article/view/22)) gives equality in the limit, identifying this constant with the known first-order mean constant. Strict positivity holds since the allocation has a nonzero displacement with positive probability and is isotropic.

**A single bounded open counterexample in every \(d\ge2\).** Let \(T_j=2^{j^2+10j}\). Put disjoint cubes \(Q_j\) of side \(2^{-j-3}\) in a bounded region, with positive gaps between individual cubes. In \(Q_j\) put \(M_j\) disjoint balls of radius \(r_j\le T_j^{-2}\), choosing \(r_j\) further small so their total perimeter is between \(2^{-j}\) and \(2^{1-j}\). This is possible on a spacing-\(3r_j\) grid: the target number is \(O(2^{-j}r_j^{1-d})\) and the capacity is \(\Omega(|Q_j|r_j^{-d})\). All closures are strictly inside their cubes. Their open union \(A\) has perimeter the sum of the ball perimeters, by the BV sum upper bound and localization around the separated individual balls for the reverse inequality. For an individual radius-\(r\) ball \(J\), \(Tm_J(T)\le2T|J|=(2Tr/d)\operatorname{Per}(J)\). For \(T\in[T_j,T_{j+1}]\) this bound for all balls of batch \(j+1\) is at most \((c_d/2)\operatorname{Per}(J)\) when \(j\) is large. For all other balls use (7). The translation error is subadditive under this disjoint union by the triangle inequality for indicator differences. Consequently
\[
 T^{(d+1)/2}\big[m_A(T)-c_d\operatorname{Per}(A)/T\big]
 \le -(c_d/2)\,T_j^{(d-1)/2}2^{-j-1}\longrightarrow-\infty.
\]
Together with the tight mean-centered fluctuations in (1), this gives (2) along the full limit for either model.

**Even the cube in \(d\ge3\).** For \(A=[0,1]^d\), the exact symmetric difference for a shift \(z\) is \(2[1-\prod_i(1-|z_i|)_+]\). Using (3) and symmetry,
\[
 m_A(T)=2d\,c_d/T
 -2\sum_{i<j}\mathbb E|D_iD_j|/T^2+O(T^{-3}),
\]
with strictly positive second coefficient in magnitude by isotropy and nonzero displacement. It gives a negative mean shift at \(d=3\) and divergence at \(d\ge4\). Even for \(A=B^d\), the shift of length \(h\le2\) has difference volume \(4\kappa_{d-1}\int_0^{h/2}(1-s^2)^{(d-1)/2}ds=2\kappa_{d-1}h-\kappa_{d-1}(d-1)h^3/12+O(h^5)\). Its nonzero negative \(T^{-3}\) mean correction gives a shift at \(d=5\) and divergence at \(d\ge6\). These obstructions concern the deterministic leading-term centering only, not the limiting Gaussian law at the true mean.
