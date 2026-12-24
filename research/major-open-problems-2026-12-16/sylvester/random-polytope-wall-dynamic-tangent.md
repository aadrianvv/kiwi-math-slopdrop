# Brownian tangent and quadratic variation of the boundary-hull Gaussian process

Use the stationary continuous Gaussian vector process \(G\) of [the nested log-time theorem](random-polytope-wall-dynamic.md), for the face vector and the surface-area deficit of a fixed \(d\)-polytope, \(d\ge3\), with the same boundary-density hypotheses. Write \(V=\operatorname{Cov}(G(0))\) and \(L=\operatorname{im}V\).

**Theorem.** There is an explicit matrix \(J\), the integrated squared effect of one new point, with \(J\ge V\) in the positive-semidefinite order and \(\operatorname{im}J=L\). On any compact log-time interval \(G\) has a continuous semimartingale realization as its initial value, a Brownian motion of covariance rate \(J\), and an adapted absolutely continuous drift with square-integrable derivative. In particular its quadratic variation is \(J\) times elapsed time. At each fixed log time \(v\),
\[
 \left(\epsilon^{-1/2}\big[G(v+\epsilon s)-G(v)\big]\right)_{-T\le s\le T}
 \ \Longrightarrow\ \left(W_J(s)\right)_{-T\le s\le T}
 \quad\text{in }C[-T,T] ,
 \tag{1}
\]
where the two halves of \(W_J\) are independent Brownian motions with rate \(J\), and the tangent is independent of \(G(v)\) in joint convergence. This does not claim that \(G\) is Brownian on the original time scale, or that its drift has independent increments.

## 1. The energy constant

Use \(S_A(\delta,1)\) of the dynamic theorem in the common two-wall coordinates, and let \(D_z\) add the same deterministic observation \(z\) to its time-one configuration. Let \(\Lambda_{y,a,i}\) be the spatial intensity on those two walls at time one, equal to \(y,ye^{-a}\) against coordinate Lebesgue measure on the respective walls. With the convention suppressed there for \(y,a,i\), set
\[
 J=\frac{1}{(d-1)!(d-2)!}
 \sum_A\sum_{i=d-1}^{d}
 \int_0^\infty\!\int_0^\infty\!\int_{\mathbb R^d}
       \int \mathbb E\big[D_z S_A(0,1)\,(D_z S_A(\delta,1))^{\mathsf T}\big]
                   \,d\Lambda_{y,a,i}(z)\,d\delta\,\frac{dy}{y}\,da .
 \tag{2}
\]
This is a product expectation, not a centered covariance of the two differences. The matrix is real symmetric positive semidefinite by its finite-size construction below; the integral entries are absolutely convergent.

For the proof use the marked Poisson model, \(M=(\log n)^{d-2}\), on a fixed compact time interval \([a,b]\). Let \(F_n(\eta)\) be the auxiliary score vector of the flag and surface companions, holding the area normalization at \(n\). Deterministic old-wall terms have no effect and may be included. Put \(D(u)=\operatorname{diag}(1,\ldots,1,e^u)\) and \(\lambda_u=ne^u\mu\). For the unmarked process \(\eta_u\) of observations present at \(u\), define the one-birth energy field
\[
 H_n(u,\eta)=\int [D(u)D_z F_n(\eta)]\,[D(u)D_z F_n(\eta)]^{\mathsf T}\,d\lambda_u(z).
 \tag{3}
\]
Then \(\mathbb E H_n(u,\eta_u)/M\to J\) for each fixed \(u\), and its norm is bounded uniformly in \(u,n\) after division by \(M\).

Indeed expand the two integrated scores, and use §2 of [the connected insertion bound](random-polytope-wall-optimal-normal-rate.md) on the graph of two score occurrences sharing the inserted point. Before integrating labels this gives an absolutely dominating envelope exponential in their separation, times their two \(y,a\) envelopes. This estimate covers the possibility that the inserted point supplies a rare-wall anchor. Use a first label \(t\), a displacement \(t'=t+\delta\), and \(y=ne^u e^{-T}\). If the two flags differ, the common patch intensity vanishes in the limit at fixed nondegenerate chamber parameters as in §3 of the flag theorem, so the one-insertion integral vanishes there. For the same flag, in the unshifted \(w\) coordinates both the Poisson intensity and the intensity for the shared inserted point converge on bounded boxes to the two-wall law. Thus all terms in the two add-one differences converge under local coupling and dominated integration. Null plane and dummy-boundary coincidences are unchanged by integrating one additional point of the same continuous wall law. Formula (7) of the flag theorem then gives the prefactor in (2), after integrating over the strict simplex chamber and taking the \(\log n\) normalization. The envelope just noted permits dominated convergence and gives the uniform bound. The factor \(D(u)\) is precisely the surface normalization \(ne^u\) that appears in the formula through \(y\).

## 2. Brownian part plus square-integrable drift

Write \(\mathcal L_{n,u}F_n(\eta)=\int D_z F_n(\eta)\,d\lambda_u(z)\) for the birth generator. The centered normalized path
\[
 X_n(u)=M^{-1/2}\big[D(u)F_n(\eta_u)-\mathbb E D(u)F_n(\eta_u)\big]
\]
has the exact decomposition \(X_n(u)=X_n(a)+N_n(u)+A_n(u)\), where \(N_n\) is the marked compensated Poisson integral of \(D(u)D_zF_n(\eta_{u^-})/\sqrt M\), starting at zero, and \(A_n\) is the integral from \(a\) to \(u\) of
\[
 M^{-1/2}\big[D(v)\mathcal L_{n,v}F_n(\eta_{v^-})+D'(v)F_n(\eta_{v^-})
       -\mathbb E(D(v)\mathcal L_{n,v}F_n(\eta_{v^-})+D'(v)F_n(\eta_{v^-}))\big].
\]
This just sums the individual birth jumps and differentiates the smooth area multiplier between births. Predictable compensation is legitimate since the local-score moment integrals and the Poisson count bounds are finite on the compact interval. The auxiliary path has the same limit as the actual one by the uniform good event of the dynamic theorem.

The centered drift derivative has uniformly bounded second moment. For the generator apply [Poisson Poincaré (Last–Penrose, Theorem 18.7)](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=205) and
\[
 D_w \mathcal L_{n,u}F_n=\int D_{w,z}^2F_n\,d\lambda_u(z).
\]
On squaring and integrating over \(w,z,z'\), the connected-graph estimate with two second differences sharing \(w\) gives \(O(M)\). The \(D'(u)\) term costs \(O(M)\) by the static variance estimate with sample size \(ne^u\). Consequently \(\mathbb E\int_a^b |A_n'(u)|^2\,du\le C_{a,b}\), and \(A_n\) is tight in the uniform topology; any limit \(A\) has square-integrable derivative a.s. and in expectation, by compactness of bounded \(H^1\) balls with \(A_n(a)=0\) and lower semicontinuity of the derivative energy.

The predictable bracket of \(N_n\) is \(M^{-1}\int_a^u H_n(v,\eta_{v^-})\,dv\). For each entry,
\[
 \operatorname{Var}(H_{n,ij}(u,\eta_u))=O(M)                       \tag{4}
\]
uniformly on the compact interval. To see this, apply Poisson Poincaré again. The \(L^2\) norm of the add-one difference \(D_w H_{n,ij}\) is bounded by the sum of integrals of the products of \(L^4\) norms
\[
 \|D^2_{w,z}F_i\|_4\|D_zF_j\|_4,\quad
 \|D_zF_i\|_4\|D^2_{w,z}F_j\|_4,\quad
 \|D^2_{w,z}F_i\|_4\|D^2_{w,z}F_j\|_4 .
\]
Smooth deterministic multipliers are bounded on \([a,b]\). Square these integrals and integrate over \(w,z,z'\). Every resulting four-factor graph is connected, since each \(z,z'\) is paired with at least one incident second difference, and both share \(w\). The insertion bound proves (4). It follows by integrating the standard deviations, then by dominated convergence of the means from §1, that
\[
 \mathbb E\sup_{a\le u\le b}
 \left\|\langle N_n\rangle(u)-(u-a)J\right\|\longrightarrow0 .
\]
The expected sum of cubes of the normalized jumps is \(O(M^{-1/2})\): use the marked Poisson compensator and the connected bound with three copies of the first difference sharing the inserted variable. Hence the squared large-jump bound in the [multidimensional martingale FCLT (Whitt, Theorem 2.1(ii))](https://arxiv.org/abs/0712.1929) holds, and the predictable bracket has no jumps. The theorem gives \(N_n\Rightarrow W_J\) on this compact interval.

To verify a semimartingale realization, take a joint subsequential limit of \((X_n(a),N_n,A_n)\), which is tight by these bounds. Its sum has the unique law of \(G\) on the interval. The limiting \(N\) is a martingale with bracket \((u-a)J\) relative to the filtration of this joint triple. This follows by testing the martingale and product-minus-bracket identities against bounded continuous functions of the initial value and past coordinates. For the first identity \(L^2\) bounds suffice. For the product identity, the fourth moments are uniformly bounded: the optional bracket differs from the predictable trace bracket by a compensated sum of squared jumps, whose \(L^2\) norm is \(O(M^{-1/2})\) by the connected four-first-difference bound; the predictable trace bracket has bounded \(L^2\) norm by (4) and its bounded expectation. The usual martingale fourth-moment inequality now gives the required uniform integrability. This passes the identities to the limit at every time because all three limit paths are continuous. Lévy's martingale characterization on the range of \(J\), with its null directions identically zero, makes \(N\) Brownian relative to the joint filtration. Together with the \(H^1\) drift bound this proves the semimartingale statement.

For positivity, Poisson Poincaré for each static scalar statistic and the limit in (3) give \(\theta^{\mathsf T}J\theta\ge\theta^{\mathsf T}V\theta\). Conversely, on the good geometric event the face vector lies in the fixed affine space of dimension \(d-2\) from §4 of the flag theorem. Adding a surface coordinate leaves a fixed affine space of dimension at most \(d-1\), and equality of rank is known for \(V\). If \(\theta\) is orthogonal to \(L\), the scalar statistic is therefore constant on this event, before and after one insertion, for \(\mu\)-almost every inserted point. Insertion preserves the occupied neighborhoods, and the general-position exceptional inserted points have zero intensity. On the complementary event the local statistic has polynomial count bounds, and the probability is \(O(e^{-c n})\), so its contribution to (3) is exponentially small, including the total insertion factor \(ne^u\). This shows that \(J\) has exactly the same nullspace as \(V\).

## 3. The two-sided tangent

A fixed-interval whole-path semimartingale realization does not alone give the claimed tangent at **every** fixed time. The preceding variance estimates do. At finite \(n\) an increment of the centered drift of length \(h\) has \(L^2\) norm at most \(C h\), while that of the martingale is at most \(C h^{1/2}\) and its energy expectations converge to \(hJ\). Orthogonality of martingale increments on disjoint intervals therefore gives, after passing to the fixed-time Gaussian limits, covariance \(hJ+O(h^{3/2})\) for an increment with itself. For disjoint increments of lengths \(h,k\) the covariance in norm is at most \(C(h\sqrt{k}+k\sqrt h+hk)\). The moment passage uses the uniform fixed higher moments from the dynamic theorem. Partial overlaps are handled by splitting at their endpoints. An increment starting at \(v\) has covariance \(O(h)\) with \(G(v)\): its martingale part at finite \(n\) is orthogonal to the past and its drift costs \(O(h)\). An increment ending at \(v\) has the same bound, by first using its starting point and then adding its own variance.

Rescale time and space in (1). These covariance estimates give the independent two-sided Brownian finite-dimensional laws and zero in the limit for covariance with \(G(v)\). Also \(\mathbb E\|G(t+h)-G(t)\|^{2q}\le C_q h^q\) since the limit is Gaussian and the covariance of increments is \(O(h)\) uniformly on compact sets. The corresponding rescaled bounds give \(C\)-tightness by Kolmogorov for \(q>1\), proving (1). As another consequence, on any deterministic sequence of partitions with mesh tending to zero, the increment outer products sum in \(L^2\) to \(J\) times the interval length: the diagonal fourth moments cost \(O(\mathrm{mesh})\) after summing, and the off-diagonal Gaussian covariances of the products are sums of squared increment covariances, also \(O(\mathrm{mesh})\) by the displayed disjoint-interval bound. This is a true positive-dimensional Brownian roughness signature since \(J\) is nondegenerate on \(L\).


**Prior scope.** [Groeneboom (1988)](https://doi.org/10.1007/BF00342231) obtains a Brownian limit for a spatial process indexed by supporting-line slope for interior samples in a planar polygon. Here the index is log sample size in a nested experiment, the underlying law is on the boundary of a polytope, and the Brownian law is a local tangent of a stationary multivariate Gaussian process. The one-birth matrix and its relation to the static covariance concern this different time parameter and sampling model.
