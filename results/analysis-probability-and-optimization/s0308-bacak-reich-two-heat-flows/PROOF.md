# When barycentric Markov flow equals Dirichlet-energy gradient flow

[Bačák–Reich, *The asymptotic behavior of a class of nonlinear semigroups in Hadamard spaces* (2014), §6, Conjecture 6.3](https://webdoc.sub.gwdg.de/ebook/serien/e/MPI_Math_Nat/preprint2014_55.pdf#page=13), asks whether their resolvent heat semigroup of the barycentric Markov operator agrees with the energy heat flow of Sturm. [Bačák's 2018 Problem 5.7 and footnote 13, PDF p. 19](https://arxiv.org/pdf/1807.01355#page=19) restate it for the full domain and correct the cited Sturm theorem number to 8.4. The answer is negative even on a three-point space, with the objects taken in that restatement and even after correcting the scalar time scale. We give both exact finite-kernel and exact target-space characterizations. These concern the two **continuous** semigroups in that conjecture, not the firm nonexpansiveness of the one-step map.

## 1. Normalization and statement

Let \(P\) be finite reversible with positive vertex masses \(\mu_i\), and prescribe fixed boundary values on the complement of free set \(D\). The free-site metric is \(d_2^2=\sum_{i\in D}\mu_i d(f_i,g_i)^2\); constrained configurations retain the pinned values. Write \(B f_i=\operatorname{bar}(\sum_j p_{ij}\delta_{f_j})\) for \(i\in D\), with \(B\) leaving the prescribed values outside \(D\) unchanged. The resolvent \(R_h f=(1+h)^{-1}f\oplus h(1+h)^{-1} B R_h f\) is the original one, and \(T_t=\lim_{n\to\infty}R_{t/n}^n\) the original heat semigroup. The map \(B\) is nonexpansive on constrained configurations, by the barycenter coupling inequality and \(\sum_{i\in D}\mu_i p_{ij}\le\mu_j\) (distances outside \(D\) vanish for pairs).

Use the scalar-correct energy
\[
 \mathcal E(f)=\frac14\sum_{i,j}\mu_i p_{ij}d(f_i,f_j)^2.
\]
Bačák's \(E\) as printed is \(2\mathcal E\); the gradient flow of \(E\) at time \(t/2\) is that of \(\mathcal E\) at \(t\). The normalization is forced on scalar targets by the weighted quadratic derivative \(\nabla_i \mathcal E=f_i-\sum_j p_{ij}f_j\) on free sites. Thus the literal unreparametrized question in that convention already has a factor-of-two issue. The negative conclusions below do not depend on that issue.

**Finite-kernel theorem.** For a fixed reversible kernel and free set \(D\), \(T_t=S^{\mathcal E}_t\) for every Hadamard target, all initial and boundary values, and all \(t\ge0\), if and only if every free site has at most one non-self neighbour with \(p_{ij}>0\). Pinned neighbours count in this condition. The single unit tripod detects every failure.

**Target-space theorem.** Fix any **one** three-site kernel with identical strictly positive rows. For a Hadamard space \(H\), the two normalized flows for this kernel agree on all data in \(H\) if and only if \(H\) is isometric to a closed convex subset of a Hilbert space. In that case equality holds for all finite reversible kernels, also with pinned data.

For the literal unrescaled gradient flow of the energy printed by Bačák in (21), equality for all targets and data for a fixed finite kernel is possible only when every free row is an identity row. In fact, a single nontrivial free row yields a scalar initial configuration where \(Bf-f\ne0\) (choose a non-self neighbour with value 1 and all other sites zero); the two generators on scalars differ by a factor of two. Identity free rows make both flows constant. The tripod comparison below shows that the negative answer itself is not just a normalization issue.

## 2. Necessity for a given finite kernel

In a tripod choose arms \(A,B,C\). Give every site strictly positive radius. In the initial open chart with fixed arms, each free coordinate is just an open interval of radii, with the weighted Euclidean product metric. For a point \(y\) on the tripod let \(s_A(y)\) be its radius with positive sign on \(A\), negative on the other two arms (zero at the origin); similarly for \(B,C\). Each signed-radius function is 1-Lipschitz. For \(f\) and \(R_h f\) both in the chart with respective radial coordinates \(r_i,\widehat r_i\), the coordinate of the defining interpolation can be signed along the input arm \(A_i\). It gives exactly
\[
 \widehat r_i-r_i
   =h\bigl(s_{A_i}((B R_h f)_i)-\widehat r_i\bigr).                           \tag{1}
\]
Indeed along the geodesic from the input to the barycenter this signed coordinate is linear until reaching the center; while the interpolation point stays in the chart it is its positive radius. The implicit iterates stay in the chart for sufficiently small total time: \(d_2(z,R_hz)\le h\,d_2(z,Bz)\) by the fixed-point equation and nonexpansiveness, and \(d_2(z,Bz)\) is bounded on a fixed bounded neighbourhood of the input. On the chart the vector field \(r\mapsto (s_{A_i}(B_i r)-r_i)_{i\in D}\) is Lipschitz since \(B\) and the signed radii are Lipschitz. Thus (1) is ordinary implicit Euler there, and the original semigroup initially solves this ODE. Equivalently, on that small time interval its Euler iterates have error \(O(h)\), obtained by summing the \(O(h^2)\) local truncation error and applying the Lipschitz bound in (1). The energy-gradient flow initially solves the usual weighted gradient ODE on the open chart, by the metric EVI tested with chart competitors.

Suppose a free site \(i\) has distinct non-self neighbours \(j,k\) of positive transition probabilities. Put \(j\) on arm \(B\) at radius \(1/p_{ij}\), \(k\) on arm \(C\) at radius \(1/p_{ik}\), and every other site, including \(i\), on arm \(A\) at the same radius \(0<r<1\). These may include pinned sites. The row \(i\) has first radial moments \(1,1\) on \(B,C\), and at most \(r\) on \(A\). Its barycenter is exactly the origin, because no arm moment exceeds the sum of the others (minimizing the piecewise quadratic on each arm proves this criterion). Hence (1) gives initial radius velocity \(-r\) at \(i\) for \(T_t\). In contrast, the initial radius velocity for \(S_t^{\mathcal E}\) there is
\[
 -p_{ij}(r+1/p_{ij})-p_{ik}(r+1/p_{ik})
 = -2-(p_{ij}+p_{ik})r,
\]
by reversibility in differentiating the quadratic energy. This differs from \(-r\). Uniform scaling fits the entire finite example into the unit tripod.

For an especially transparent time-scale-independent comparison, use three free sites, all rows \((1/3,1/3,1/3)\), and on the three different arms start at radii \(1,1,1/2\). The barycenter stays at the center under common shrinkage, so the Markov orbit has radii \(e^{-t}(1,1,1/2)\). The energy flow differentiates to \(r_i'=-(r_i+\sum_j r_j)/3\) initially, not a velocity proportional to the starting vector. Thus even a reparametrization of this single Markov orbit cannot produce the energy orbit.

## 3. Sufficiency for a given finite kernel

If each free site has at most one non-self neighbour, a free component is either a closed pair, an isolated free site with at most one pinned neighbour, or an isolated identity site. Reversibility prevents a free edge having only one direction. For a closed free pair, both procedures preserve the product of the closed geodesic interval joining the two initial values: \(B\) takes geodesic averages there, so does the fixed-point construction of \(R_h\); for the energy proximal map, projecting both trial coordinates to that interval decreases the pair energy and both distance penalties, so uniqueness puts its minimizer inside. For a single free site with a pinned neighbour, use the same argument with the geodesic interval from its initial value to the pinned value. Thus each block reduces to the scalar equations on a geodesic interval and both limits solve the same normalized scalar ODE. Blocks have independent dynamics, so this proves sufficiency without any restriction on \(a+b\) for a free pair. In particular swapping has the same normalized continuous flows on a two-site block, though its one-step map is not firmly nonexpansive.

## 4. Target-space characterization by rank-one kernels

For an identical-row kernel of positive weights \(\mu_i\) summing to one, write \(b=\operatorname{bar}(\sum_i\mu_i\delta_{f_i})\). Its barycenter is unchanged when all inputs move along their geodesics toward \(b\) by the same proportion. Indeed, the first variation of the squared-distance potential at \(b\) along any other geodesic multiplies by the common radius factor: the initial angles to the input rays stay the same and their lengths multiply. All such one-sided derivatives were nonnegative by minimality, and convexity along geodesics implies they still certify minimality. It follows directly from the fixed-point equation that \(R_h\) moves all coordinates toward this same \(b\) by factor \(1/(1+h)\) in their remaining radii. Thus
\[
 T_t f_i=[b,f_i]_{e^{-t}},
\]
where \([b,f_i]_s\) means fraction \(s\) of the distance from \(b\) to \(f_i\).

If \(T_t=S_t^{\mathcal E}\), its squared metric speed is \(e^{-2t}V\), where \(V=\sum_i\mu_i d(b,f_i)^2\). Convex gradient-flow energy dissipation gives \(\mathcal E(f)=\int_0^\infty e^{-2t}V\,dt=V/2\), since the configuration tends to constant \(b\) and the energy tends to zero. Therefore
\[
 \sum_{i,j}\mu_i\mu_j d(f_i,f_j)^2=2V.                                    \tag{2}
\]
For the fixed weights, write them as \((A p,A(1-p),\gamma)\) with \(A=1-\gamma\) and \(0<p,\gamma<1\). Take arbitrary inputs \(x,y,z\); let \(m\) be the two-point weighted barycenter of \(x,y\), \(G(w)=p\,d(x,w)^2+(1-p)d(y,w)^2\), \(C=G(m)=p(1-p)d(x,y)^2\), and \(m_t=[m,z]_t\), \(D=d(m,z)\). The full potential is \(F(w)= A G(w)+\gamma d(z,w)^2\), and (2) reads
\[
 V=A^2 C+A\gamma G(z)=\min_w F(w).
\]
CAT(0) convexity of squared distance gives \(G(m_t)\le(1-t)C+tG(z)-t(1-t)D^2\). At \(t=\gamma\) it yields \(F(m_\gamma)\le A^2C+A\gamma G(z)\), so equality holds and \(m_\gamma\) minimizes \(F\). The function \(G(m_t)-t^2D^2\) is convex and therefore, since the preceding inequality is equality at an interior fraction, is affine on \([0,1]\). Consequently the derivative of \(F(m_t)\) at its interior minimum \(t=\gamma\) is \(A(G(z)-C-D^2)\): the derivatives of \(At^2D^2\) and \(\gamma(1-t)^2D^2\) cancel there. Thus \(G(z)=C+D^2\).

This is exact equality in the CAT(0) squared-distance inequality at the fixed fraction \(1-p\) for every \(x,y,z\). On any segment the squared distance to \(z\), minus the square of the constant-speed parameter times the squared segment length, is affine at that fraction of every subsegment. Repeated subdivision at this fraction has mesh tending to zero, so continuity gives the same affine identity everywhere. Iterating it gives, for every finitely supported probability \(\nu\), a point \(b_\nu\) with \(\int d(w,z)^2\,\nu(dw)=C_\nu+d(b_\nu,z)^2\) for all \(z\). Averaging over \(\nu\) gives \(2C_\nu=\iint d(w,z)^2\,d\nu(w)d\nu(z)\). For signed finitely supported coefficients of total zero, normalize their positive and negative parts to probability measures with the same scaling; the signed squared-distance quadratic form is then minus twice that scaling squared times the squared distance between the two barycenters. This is the standard squared-distance criterion for an isometric embedding into a Hilbert space, also obtained directly by completing the span of the positive semidefinite kernel \((d(x,o)^2+d(y,o)^2-d(x,y)^2)/2\). The image is convex since geodesics go to straight segments, and closed by completeness.

Conversely, inside a closed convex Hilbert subset all barycenters in question are linear averages. The free/pinned Markov matrix (identity rows at the boundary) is stochastic. Its scalar resolvent is a convergent geometrically weighted average of powers, and its continuous heat semigroup is a Poisson-weighted average of powers. Both preserve the convex subset and pinned values. Its generator on free sites is exactly the negative gradient of \(\mathcal E\) there. Thus the normalized flows agree.

**Priority scope.** The 2014 conjecture references [Sturm's 2001 paper](https://link.springer.com/article/10.1007/PL00009916); the comparison above follows the explicitly corrected gradient-flow formulation in the 2018 preprint and is insensitive to an overall choice of energy scale. Searches for the two conjecture numbers and the two-flow comparison did not locate the classifications or a tripod counterexample. No claim is made about approximate semigroup equality or about metric-space topologies unrelated to these heat flows.
