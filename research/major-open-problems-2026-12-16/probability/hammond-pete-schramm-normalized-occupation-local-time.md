# Normalized connection occupation converges to dynamical-percolation local time

This proves [Hammond–Pete–Schramm, published Conjecture 2.2](https://math.berkeley.edu/~alanmh/papers/LocalTimeIICHPS.pdf#page=14) (2015, [DOI](https://doi.org/10.1214/14-AOP950); Conjecture 2.1 in the [2012 arXiv version](https://arxiv.org/pdf/1208.3826#page=13)). The models are critical site percolation on the triangular lattice and critical bond percolation on \(\mathbb Z^2\), independently resampled at rate 1. Put \(A_R=\{0\leftrightarrow R\}\) in the authors' notation, with the origin a single hexagon in the site model and a single vertex in the bond model, and put \(p_R=\mathbb P(A_R)\). Then for every bounded time interval \(J\),
\[
                  L_R(J):=\frac{1}{p_R}\int_J{\bf1}_{A_R}(\omega_s)\,ds
                         \ \longrightarrow\ \mu(J)\qquad\text{in }L^2,
 \tag{1}
\]
where \(\mu\) is the already constructed cylinder-martingale local time of their Theorem 1.6. In fact the cumulative processes converge in \(L^2\) of the uniform norm on compact time intervals. The same proof gives a canonical two-arm occupation local time, with its own Palm IIC law, in both models (§5); existence and dimension of the two-color exceptional set are prior.

The essential new estimate is uniform spatial localization of the **time-integrated** normalized Fourier energy. The annular inner/outer arm factors keep the small probability \(p_R\) in the pivotal bound; a bulk two-time four-arm bound by itself is not a bound for the normalized event.

## 1. Definitions and inputs

In [HPS §1.4](https://arxiv.org/pdf/1208.3826#page=7), \(B_R\) is the ball for graph distance, a lattice hexagon of centers in the triangular case. Their \(\partial B_R^c\) is the inside boundary layer of that ball. Thus \(A_R=\{0\leftrightarrow \partial B_R^c\}\), using only hexagons in the ball: any connection can be cut at its first hit of the layer. The same proof works for square graph balls (lattice diamonds), or the equivalent ordinary square-box radius convention for square bonds, with bonds up to the first hit of the boundary. All these outer polygons are convex, have \(O(1)\) sides, inradius and diameter comparable to \(R\), and lie in fixed enclosing half-planes through their sides. We retain the exact normalizing probability for the chosen event, and do not replace it by the annulus probability. RSW, a fixed-scale connection at the origin and static quasi-multiplicativity imply comparison up to constants with the corresponding one-arm probabilities for annuli, including bounded changes of outer shape or fixed scale factors in radii.

We use two probabilistic inputs. Throughout, \(s\) is elapsed dynamical time, and \(\tau(s)=1-e^{-s}\) is the probability of at least one refresh at a prescribed coordinate. If \(\pi_\sigma(u,v;\tau)\) denotes the joint probability of the same arm event in both configurations at noise \(\tau\), then for every fixed \(s_0>0\),
\[
 \pi_\sigma(u,v;\tau(s))\le C_{s_0}\,\alpha_\sigma(u,v)^2
 \quad(s\ge s_0),\qquad
 \pi_4(k;\tau(s))\le C_{s_0}(1+k)^{-2-c}.
 \tag{2}
\]
The first bound is for any of the fixed arm types used below; the second is for an alternating bulk four-arm event from a fixed microscopic radius to \(k\). These follow from [Tassion–Vanneuville, Theorem 1.4, Proposition 4.1 and Proposition 6.1](https://arxiv.org/pdf/2011.04572), whose applicability to square bonds is explicit in §10. In the first bound, if the inner scale is below the fixed sensitivity radius at \(\tau(s_0)\), cut there and use quasi-multiplicativity with the bounded inner scales; the lost static factors are bounded away from zero at fixed \(s_0\). The second bound uses the superquadratic ratio above that same fixed sensitivity radius; make the constant cover smaller \(k\). Monotonicity then covers \(s\ge s_0\). Buffers of a bounded number of lattice spacings and fixed-factor changes of scales are harmless by inclusion, RSW and static comparison. The input on the diagonal is [HPS (1.17)–(1.18)](https://arxiv.org/pdf/1208.3826#page=11):
\[
 \lim_{s_0\downarrow0}\sup_R
              \int_0^{s_0}p_R^{-2}\,
                 \mathbb P(A_R(\omega_0),A_R(\omega_s))\,ds=0 .
 \tag{3}
\]
In fact their bound gives a positive power. These are stationary, unconditioned two-time probabilities.

We will need a single-time half-plane three-arm bound with exponent \(\beta>1\), in the full range of side directions and for either order of the two colors:
\[
 \mathbb P(\text{two arms of one color and one of the other in the
   padded half-plane between }d\text{ and }r)
      \le C\bigl((1+d)/r\bigr)^\beta .
 \tag{4}
\]
Here all arms are disjoint, the center of the annulus lies within a bounded distance of the supporting line, \(d\ge1\), and padding has bounded microscopic width. For the alternating order and arbitrary direction this follows, for example, from [Shmalo, Lemma 5.1](https://arxiv.org/pdf/2609.15388#page=11), by independent central inversion. For clarity the same argument gives the useful nonalternating orders as well. Fix one of the two-one color words in semicircle order. Take a half-turned image of it in the opposite half-plane, translating the rotation center a bounded distance in the outward normal direction to separate the two sets of site/edge coordinates. This is a lattice symmetry (choose a nearby lattice center outside the original half-plane by a sufficiently large bounded distance), works with all side directions and preserves both the primal and dual lattices in the bond model. The two events are independent with the same probability. Their simultaneous occurrence gives six arms in a common bulk annulus with inner radius \(C(1+d)\) and outer radius \(r/C\), with the original three-color word repeated in cyclic order. This follows by truncating the two disjoint families to the common annulus; the half-turn preserves cyclic order, and the same-color ends within a triple do not matter. The repeated word is \(001001\) up to cyclic shift and color exchange, regardless of the ordering of its three letters. For this six-arm pattern [Tassion–Vanneuville, Eq. (15) and §10](https://arxiv.org/pdf/2011.04572#page=17) give \(C((1+d)/r)^{2+c'}\) in both models, by the five-arm estimate and Reimer's inequality. Taking the square root proves (4); when the common annulus has bounded aspect ratio use the trivial bound. This proof includes the one-lattice-spacing boundary case and does not assume a continuum boundary exponent for the square lattice.

## 2. Localization of normalized simultaneous pivotals

It will be helpful also to allow \(A_R\) to be the event of one blue and one yellow arm from a fixed microscopic inner boundary to the outer boundary, with the customary primal and dual paths in the bond case. This is the intersection of the blue connection and the yellow connection, because opposite-color arms are automatically disjoint in the planar lattice model and there is no further cyclic order test for two colors. A coordinate pivotal for this intersection is pivotal for at least one of its two constituents: a flip changes the blue indicator in one monotone direction and the yellow indicator in the other, so a change of the intersection necessarily changes the constituent that fails on one side of the flip. The constituent may differ at the two times. All the upper bounds below allow this, because the bulk four-arm event is alternating independently of the pivotal color, while at the outer boundary we use only one single-time mixed three-arm event. In the inner and outer annular factors each pivotal configuration supports the full required arm type once the bit itself is removed from these regions.

For either \(A_R\), let \(p_R=\mathbb P(A_R)\). We claim for every \(s_0>0\), uniformly in \(R\) and \(s\ge s_0\), that for some \(c_0>0\),
\[
 \frac{1}{p_R^2}\sum_{x\notin B_M}
     \mathbb P\bigl(x\text{ pivotal for } A_R\text{ at times }0,s\bigr)
                  \le C_{s_0}(1+M)^{-c_0}.
 \tag{5}
\]
Bits \(x\) are hexagons or bonds; a bond position is its midpoint, with any bounded buffer at \(B_M\) absorbed by constants.

We explain the deterministic arm constraints, including the boundary. In a configuration pivotal for an open connection, take a simple open path through the bit in the open-bit version, and a simple opposite-color separating circuit around the source in the closed-bit version. Such a circuit exists by the matching-lattice/dual circuit criterion for a failed connection from the inner source to the outer boundary. For the fixed inner-boundary arm one can fill the interior of the source with its prescribed color, which does not change the required connection in the original annulus. For square bonds use the dual circuit and the crossed primal bond, and exchange primal and dual for a yellow constituent. For a blue site connection the blocked open component misses the outermost layer, so its exterior neighbors are sites of the original ball and are all actually closed. The outer matching contour of those sites supplies a separating circuit of actual closed hexagons, not of prescribed exterior colors. For square bonds the same outer boundary uses dual edges crossing actual closed edges incident to the blocked source component; every such primal edge has both ends in the ball. The geometric dual traces can extend only a bounded lattice distance beyond the polygon, which is the only padding being used. The analogous statement holds for a yellow source after interchanging primal and dual. A separating circuit must use the changed bit (or cross the primal bond if it is dual), because the open connection in the other version crosses it. Thus the two disjoint portions of the separating circuit and the two disjoint portions of the open path at the bit give four alternating arms in any local annulus whose outer radius is less than a fixed small multiple of both the distance to the source and distance to the outer boundary. No constraint on the state of the bit at time 0 or time \(s\) is used: these arm portions away from it exist whenever it is pivotal.

For bits in a bulk dyadic shell at distance \(r\) from the origin with \(r\le c_1R\), take the four-arm block from a fixed microscopic radius about \(x\) to \(c_2 r\). In addition take an inner required arm event up to radius \(c_3r\) about 0 and an outer required arm event from \(C_3r\) to the target, at each time. Constants can be chosen so the three blocks have disjoint sets of coordinates, even after microscopic buffers. An outer annulus of empty or bounded aspect ratio can be omitted at fixed cost. By the product independence of the *pairs* of colors on these three sets, (2) bounds the two nonlocal factors by \(C_{s_0}\) times their squared static probabilities. The product of those two static probabilities is at most \(C p_R\) by arm separation and quasi-multiplicativity, with the fixed-scale source convention absorbed in \(C\). Hence for each such \(x\) the normalized pivotal probability is at most \(C_{s_0}(1+r)^{-2-c}\). There are \(O(r^2)\) bits per shell, and the dyadic sum over \(r\ge cM\) is \(O(M^{-c})\).

For bits of distance at least \(c_1R\) from the origin use \(d=1+\operatorname{dist}(x,\partial B_R)\) and a nearest side line of the convex supporting polygon, with projection point \(y\) on that line. Here \(\partial B_R\) in this distance denotes the geometric polygon boundary. Equivalently take a side of minimal slack among the finitely many supporting half-planes; it has distance comparable to \(d\), also for a corner. There are \(O(Rd)\) possible bits at each dyadic boundary distance \(d\). There is a local alternating four-arm constraint in the ball of radius \(c_4d\) about \(x\), except at bounded \(d\) where we use the trivial bound. The separating circuit's two portions issued from \(x\) must both escape a ball of radius \(c_5R\) about \(y\), because the circuit surrounds the source at distance of order \(R\) from that side. The source-going portion of the open path has the same escape property. These three arms are disjoint within the supporting half-plane of the polygon, with at most a bounded padding for dual bonds/hexagons. Truncate them between distances \(C_4d\) and \(c_5R\) from \(y\), where \(C_4\) is chosen to leave a gap between this half-plane block and the local four-arm block. When \(d\) is a fixed fraction of \(R\), omit the half-plane block; the bound \(C(d/R)^\beta\) is then trivial after increasing the constant. Use the half-plane event at only one of the two times. This construction needs neither a prescribed order of the three colors nor a smooth boundary at the nearest corner. Both \(y\)-centered half-plane arms and \(x\)-centered local arms lie away from a fixed small central ball, where the full arm event at both times remains required. By (2) and fixed-factor static comparison the central two-time factor is at most \(C_{s_0}p_R^2\). The two other factors are independent of this factor and of each other and have bounds \(C_{s_0}d^{-2-c}\) and \(C(d/R)^\beta\) by (2) and (4). Thus the entire exterior region, even before removing the bits in \(B_M\), contributes at most
\[
             C_{s_0}R^{1-\beta}
                      \sum_{\substack{d\ \mathrm{dyadic}\\1\le d\le CR}}
                                          d^{\beta-1-c}
             \le C_{s_0} R^{-c_0},
 \tag{6}
\]
where \(0<c_0<\min(c,\beta-1)\) absorbs a possible logarithm. If any bit of this region is outside \(B_M\), then \(R\ge cM\); if not, its contribution is zero. This proves (5).

## 3. Time smoothing and the exact spatial projection estimate

Put \(g_R={\bf1}_{A_R}/p_R\), and let \(g_{R,M}=\mathbb E[g_R\mid\omega|_{B_M}]\) on the static product space. Denote by \({\cal H}_M(J)\) the full space-time history of the bits in \(B_M\) on \(J\). Spatial independence of the entire coordinate trajectories shows that
\[
 \mathbb E[L_R(J)\mid {\cal H}_M(J)]
                    =\int_J g_{R,M}(\omega_s)\,ds.
\]
There is no conditioning of outside refresh patterns, on either time endpoint or on a selected hitting time, in this identity. In the uniform-product Walsh basis write \(\widehat g_R(S)\). For \(J\) of length \(T\), stationarity and the independent rate-one resampling semigroup give the exact formula
\[
 \mathbb E\left[(L_R(J)-\mathbb E[L_R(J)\mid{\cal H}_M(J)])^2\right]
 =2\int_0^T(T-s)\!
       \sum_{S\not\subseteq B_M} e^{-s|S|}\widehat g_R(S)^2\,ds .
 \tag{7}
\]
For \(s\le s_0\) the sum is at most the full two-time normalized joint probability in (3). For \(s\ge s_0\), use \(1_{\{S\not\subseteq B_M\}}\le\sum_{x\notin B_M}1_{\{x\in S\}}\). Let \(D_x g_R\) be half the difference between setting bit \(x\) to plus and minus, defined on all other bits. The diagonal Fourier identity is
\[
 \sum_{S\ni x} e^{-s|S|}\widehat g_R(S)^2
   = e^{-s}\mathbb E[D_xg_R(\omega_0)D_xg_R(\omega_s)]
   \le \frac{e^{-s}}{4p_R^2}
                   \mathbb P(x\text{ pivotal at both times}).
 \tag{8}
\]
This holds for nonmonotone \(g_R\) as well by bounding the absolute product of the derivatives. Combining (5), (7) and (8) yields the uniform spatial truncation estimate
\[
 \sup_R\mathbb E\left[(L_R(J)-\mathbb E[L_R(J)\mid{\cal H}_M(J)])^2\right]
       \le 2T \sup_R\int_0^{s_0}\mathbb E[g_R(\omega_0)g_R(\omega_s)]\,ds
                 + C_{T,s_0}(1+M)^{-c_0}.
 \tag{9}
\]
The right-hand side can be made arbitrarily small, first by choosing \(s_0>0\) small and then \(M\) large. The use of large-distance pivotality is solely after the fixed positive time cutoff.

## 4. Identification and cumulative-process convergence

For each fixed \(M\), the state space of \(\omega|_{B_M}\) is finite. Under the static law conditioned on \(A_R\), this marginal converges to the corresponding IIC marginal (Kesten for the one-arm case). Therefore \(g_{R,M}\) converges uniformly on that finite state space to exactly the cylinder density \(M_{B_M}\) of HPS (1.2). This proves \(L^2\) convergence of the projections in (7) for each fixed \(M\) to the martingale approximant (1.4). Uniform approximation (9) makes \(L_R(J)\) Cauchy in \(L^2\) and identifies its limit with the HPS \(\mu(J)\), either by Theorem 1.6 or by letting \(M\to\infty\) in the martingale approximants. This proves (1).

The diagonal bounds in HPS in fact bound the positive expected \(\gamma\)-energy of the finite measures on a bounded interval, for some \(\gamma>0\). Pointwise L² occupation convergence on deterministic rational cuts yields vague convergence in probability; see the parallel general construction in §5 below. Passing bounded continuous truncations of \(\lvert t-u\rvert^{-\gamma}\) to the limit (and then using monotone convergence) gives atomlessness of \(\mu\), also known in HPS. For any fixed deterministic finite partition of \([a,b]\), the maximum difference between the two cumulative functions on the whole interval is bounded by the maximum of their differences at the grid points plus the largest \(\mu\)-mass of a partition cell. The first term tends to zero in \(L^2\) for a fixed partition by (1). For partitions with mesh tending to zero the second tends to zero a.s. by atomlessness and in \(L^2\) by domination by \(\mu[a,b]\). This proves the claimed \(L^2\)-uniform convergence of cumulative processes.

## 5. Two-color companion

For \(A_R\) the two-color radial arm event from a fixed microscopic inner boundary, take the auxiliary source and geometry exactly as in the multi-arm IIC definition: triangular site with a fixed admissible inner scale, or square bond with the two prescribed types \(O,C\), where \(C\) is a dual path of closed-crossed bonds. These events are the intersection of the two individual opposite-color arms, as used in §2. Their static normalized cylinder densities converge by [Damron–Sapozhnikov, Theorem 1.6](https://arxiv.org/pdf/0903.4496#page=6) (and the corresponding triangular version used in [Yao](https://arxiv.org/pdf/1510.02540#page=5)); choosing the standard boxes of those definitions instead of graph balls only changes the geometry in §2 by fixed factors. On the diagonal, the proofs of [Tassion–Vanneuville, Theorems 1.5 and 10.1](https://arxiv.org/pdf/2011.04572#page=26) give, for these two-arm events,
\[
       \sup_R\int_0^1 s^{-\gamma}
          \frac{\mathbb P(A_R(\omega_0),A_R(\omega_s))}{p_R^2}\,ds<\infty
\]
for every \(\gamma<2/3\) on the triangular lattice and every \(\gamma<1/2\) on the square lattice. This is their finite-radius energy estimate, not just a dimension assertion. It gives (3). The required annular and graph-ball comparisons use static quasi-multiplicativity and fixed-factor bounds, retaining the actual \(p_R\). Thus (9) proves \(L^2\) convergence of the two-arm normalized occupations to the limit of their own cylinder-martingale approximants. The finite projections are martingales in the spatial radius by consistency of the static cylinder densities and independence of outside dynamics. The same argument applies to bounded deterministic time test functions by bounding the two time weights in (7) by a constant.

For completeness these limits define an atomless stationary random measure of intensity 1. On a bounded time interval the finite-radius measures are tight in probability since their masses converge in \(L^2\). Along a further subsequence of any subsequence, get simultaneous almost-sure convergence of integrals against a countable dense family of continuous tests and of the total mass; this gives a unique finite measure, and identifies the limit in probability. Use consistent compact intervals to assemble the line measure. Its energy bound and atomlessness follow by the truncated kernel argument in §4. In particular there is the same \(L^2\)-uniform convergence of the two-arm cumulative processes. The measure is supported on times with the prescribed two infinite arms from the specified inner boundary: for any finite radius the approximants eventually live on the closure of its finite arm event in time, so the limit is supported on the intersection of these closures. At times with no refresh, all finite-radius events agree with their closures locally unless the event does not hold; at the countably many refresh times the left and right configurations a.s. have no infinite clusters. The latter follows by conditioning on any one coordinate's clock schedule: at each of its event times the left and right colors and the other coordinates have their usual independent critical marginals, and then one takes the countable union. At a refresh, membership in every closure would give all arm events on one side by the finite-event nesting, hence an infinite arm in that side's configuration. Finally, nested finite arm events imply infinite arms by locally finite path compactness.

Under the stationary time-Palm law of this measure the configuration is exactly the static two-arm IIC. Indeed, for any bounded cylinder \(h\) and bounded interval \(J\), the expected integral \(\mathbb E\int_J h(\omega_s)\,dL_R(s)\) is \(|J|\mathbb E[h\mid A_R]\) by stationarity. On finite time windows the cylinder test has only finitely many jumps and the limiting measure is atomless, so its integral passes to the limit in probability via weak convergence. The \(L^2\)-bounded total masses give uniform integrability. The right-hand side tends to \(|J|\nu_2(h)\) by the static multi-arm IIC limit. This proves the Palm assertion. It does not assert that every two-arm exceptional time is in the support, or that the measure arises by time Minkowski content.

**Priority and scope.** HPS already proved existence of the one-arm cylinder-martingale local time, conditional equality if (1) converges, and its one-arm Palm law. Tassion–Vanneuville already proved the dynamical two-arm stability, the two-color exceptional-time dimension result, and the finite-radius energy bounds used here; Shmalo's independent-inversion boundary comparison is credited in (4). The substantive new step is the uniform spatial truncation (9), giving the literal normalized-occupation \(L^2\) limit in both lattices and the two-arm occupation/Palm construction. Targeted searches for this exact HPS conjecture and for the two-arm local time located no earlier proof. The distinct HPS questions about full support and Minkowski content are not answered here.