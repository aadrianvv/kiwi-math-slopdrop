# Uniform near-critical conditional chemical stretch on the triangular lattice

## 1. Target and result

Gábor Pete, *Probability and Geometry on Groups*, [author's notes, Question 12.35 and (12.43), pp.169–170](https://math.bme.hu/~gabor/PGG.pdf#page=170), asks whether the expected chemical distance divided by graph distance, conditional on connection, is uniformly bounded in both endpoints for every p>p_u, and whether the bound diverges with an exponent strictly below 1 as p decreases to p_u. The question is already Question 12.28 in the [January 2013 version of Pete's notes](https://www.yumpu.com/en/document/view/7453492/my-notes-on-probability-and-geometry-on-groups). The adjoining illustrative 1/9 calculation is explicitly for nearby sites, not the supremum over endpoint separations (and literally adjacent connected sites have distance one in the site model). His general transitive-graph question remains open here.

For Bernoulli **site** percolation on the triangular lattice with p>1/2=p_u, write D_p(x,y)=infinity if disconnected and otherwise the length of a shortest open path. Let L=L(p) denote the usual finite-size correlation length, let π₂(r) be the critical two-open-arm probability from a fixed microscopic radius to r, and put

    K(p)=sup_{x≠y} E_p[D_p(x,y) | x↔y]/d_T(x,y).

There are absolute C,c>0 and b>0 such that, as p decreases to 1/2,

    c L(p)^b ≤ K(p) ≤ C L(p) π₂(L(p)).                         (1)

The upper bound holds for every p>1/2 after flooring L(p) at a large absolute constant. In particular with the backbone exponent ξ≈0.3566668367,

    limsup_{p↓1/2} log K(p)/log(1/(p−1/2)) ≤ (4/3)(1−ξ)
       ≈ 0.85777755 < 1,

and the corresponding liminf is positive. Thus the literal all-pairs question has an affirmative answer in this specific model, but the exponent in (1) is an upper bound, not an asserted exact divergence exponent. Both finite and infinite clusters are included in the conditioning. The lower bound also gives a canonical model in which a zero exponent cannot suffice.

The fixed-p linear chemical-distance baseline is classical (e.g. [Antal–Pisztora, 1996, Theorems 1.1–1.2](https://www.stat.berkeley.edu/users/aldous/206-SNET/Papers/antal_pisztora.pdf#page=2) for supercritical lattice bonds). [Damron–Hanson–Sosoe, *On the chemical distance in critical percolation II*, Corollary 2 and Proposition 13](https://arxiv.org/pdf/1601.03464#page=9) treat critical square-lattice bonds, including unrestricted point-to-point tails and the four-arm connection-radius observation. Their critical tail exponent does not bound the first moment. The result here uses the backbone mass, a cap at L, and open **infinite-cluster** circuits to localize even very widely separated endpoints; it does not assert a near-critical chemical-distance scaling limit or give the critical first moment.

## 2. Inputs, and a marked-path estimate

Use the maximum coordinate norm in lattice basis coordinates, rhombic balls B(z,r), and denote |x−y| by r. This norm is comparable with d_T with deterministic factors. Integer roundings and a bounded lattice padding on annuli are understood; all nontrivial annular tests can be taken with one unused lattice layer between distinct supports. Distinct p-open sites are independent.

Write Π_j(a,b) for critical annular arms, with one open arm for j=1, two open for j=2 and alternating for j=4. Use fixed small inner radii for π_j(b), setting π_j(b)=1 below them. The classical inputs, in the precise form used here, are:

* Near-critical RSW for bounded aspect shapes of scale at most L, quasi-multiplicativity including bounded-factor extensions, and comparison of p-arm probabilities to their critical counterparts when the outer radius is at most L: [Nolin, Proposition 16 and Theorem 26](https://arxiv.org/pdf/0711.4948#page=29), [Theorem 26 at PDF p.38](https://arxiv.org/pdf/0711.4948#page=38). Also θ(p)≍π₁(L) and L=(p−1/2)^(−4/3+o(1)) by his [Proposition 32](https://arxiv.org/pdf/0711.4948#page=52) and [Corollary 39](https://arxiv.org/pdf/0711.4948#page=58).
* [Nolin, Lemma 37 and Remark 38](https://arxiv.org/pdf/0711.4948#page=56) give the bound C exp(−cS/L) for closed crossings of fixed-aspect rectangles at scale S, using the color swap p↔1−p, in the easy as well as the hard direction. Thus the same bound holds for failure of an open circuit in any fixed-modulus annulus of inner radius S. It also bounds the existence of a closed path of diameter ≥S in B(z,CS), for fixed C, by a finite rectangular cover, not a microscopic endpoint union. For the latter, use the coordinate with span ≥S, choose a fixed-grid subinterval of length S/4 between its extrema, and take a crossing in the corresponding strip spanning the full bounded box in the other coordinate.
* Choose λ=3/4 and β=9/8. Uniformly for 1≤a≤b,

      Π₂(a,b)≥c(a/b)^λ,      Π₄(a,b)≤C(a/b)^β.                (2)

  The color-specific exponents satisfy ξ∈(1/4,2/3) and α₄=5/4 by [Beffara–Nolin, Theorems 4–5](https://projecteuclid.org/journals/annals-of-probability/volume-39/issue-4/On-monochromatic-arm-exponents-for-2D-critical-percolation/10.1214/10-AOP581.full), [Nolin–Qian–Sun–Zhuang, Theorem 1.1](https://arxiv.org/pdf/2309.05050#page=2), and [Smirnov–Werner, Theorem 4](https://www.unige.ch/~smirnov/papers/smw-j.pdf#page=8). For clarity about uniformity in a, both fixed-ratio continuum annulus probabilities exist (Beffara–Nolin (4.1) for monochromatic arms; the fixed-ratio convergence in Smirnov–Werner/Nolin §5 for polychromatic arms), with these exponents as the ratio tends to infinity. Choose a large fixed block ratio M so its limiting probabilities lie strictly on the desired side of M^(−λ) and M^(−β), even allowing two quasi-multiplicative constants per block. Above a fixed inner cutoff their discrete probabilities obey the same inequalities after allowing one such constant. Iterate the fixed-ratio blocks; bounded radii and the final incomplete ratio are absorbed by arm extension and RSW. This proves (2). In particular π₂(a)≤Cπ₂(b)(b/a)^λ.

All these estimates remain valid if L is floored at an absolute L₀: the artificially added range has bounded integer radii, and p there is bounded away from 1/2. For the two-arm upper estimates this bounded-range comparison is trivial, as it is for upper bounds on mixed arm probabilities. Uniform positive lower bounds for open crossings in bounded regions follow at p≥1/2.

Denote a=min(r,L). Then

    P_p(x↔y) ≥ c π₁(a)^2.                                   (3)

For r≤L use the critical probability as a lower bound: an open circuit surrounding both sites in a fixed-ratio annulus around their midpoint, with each site reaching outside that annulus, guarantees connection. RSW, Harris and fixed-factor one-arm extension give the product bound at criticality for every r. For r≥L use uniqueness and Harris on {x,y∈C∞}, with θ(p)≍π₁(L).

Let E_x,E_y be the open one-arm events in balls of radii a/100 around the endpoints (make the event vacuous if the test size is microscopic). For a candidate vertex v put m_v=1+min(|v−x|,|v−y|,L), and let F_v be the two-open-arm test centered at v, to radius at most m_v/1000, with fixed microscopic inner radius (vacuous below it). Every vertex of every simple open x-to-y path satisfies F_v: the two portions of the path up to their first exits from the test ball are disjoint, except at v which is not tested. Consequently the event of occupying v on a selected simple path implies the increasing test I_v=E_x∩E_y∩F_v.

    P_p(I_v) ≤ C π₁(a)^2 π₂(m_v).                            (4)

Here is a disjoint-support proof which also works after adding spatially separated mixed arm requirements. The endpoint balls are mutually disjoint. Away from one of them the corresponding full one-arm test is independent of F_v. If v is within twice the radius of the endpoint ball, replace that endpoint test by an inner one-arm to one fourth of its distance to v and an outer annular one-arm starting at twice that distance, ending at a/100. Short or microscopic factors may be dropped, truncating the inner test at a/100 when appropriate. The required tests are then spatially disjoint from F_v, and their product probabilities are at most Cπ₁(a) by comparison and quasi-multiplicativity: the lost annulus has bounded modulus. With microscopic distances F_v is vacuous and no replacement is needed. This proves (4).

Two summations used below follow from (2) and planar volume growth. For S≥r,

    Σ_{v∈B(x,2S)} π₂(m_v) ≤ C S² π₂(min(S,L)).              (5)

For r≥L, any center z and any fixed c₀>0,

    Σ_v exp(−c₀|v−z|/L) π₂(m_v) ≤ C(c₀) L²π₂(L).          (6)

Indeed, near either endpoint use the annular sum of t·π₂(t) through the reference scale, which is dominated by its last dyadic scale since λ<2. Away from their neighborhoods the weight is bounded by the arm probability at the reference scale (up to constant factors). In (6) use the exponential weight only for the latter part; the two neighborhoods have unweighted sums ≤CL²π₂(L).

## 3. Endpoint separation at most L: a four-arm charge

On connection choose a simple path with the smallest integer radius of its containing ball centered at x, breaking ties deterministically. Treat connection already in B(x,16r) as the base shell. The other shells are

    no connection in B(x,S), but connection in B(x,2S),
    S=16r·2^k, k≥0.

The base-shell conditional expected length is at most C r²π₂(r) by (3)–(5) (the same summation in B(x,16r), with constants adjusted).

On a detour shell, the initial and final pieces of the simple path give two disjoint open arms through the annulus from B(x,2r) to the boundary of B(x,S). Take the last inner exits before their first outer hits in the two directions of traversal. They are proper arcs and divide that annulus into two quadrilaterals. There can be no open crossing from one of the open arcs to the other in either quad within B(x,S), because the respective tails already connect to x and y there. Planar site duality in the hexagonal representation provides a closed inner-to-outer crossing in each quad. They lie on opposite sides of the open arcs, so with an inner/outer lattice buffer this is an actual alternating four-arm event. In particular there are four alternating arms in the annulus with inner radius 4r and outer U=min(S/4,L/8), whenever U>4r. Set its probability factor to 1 when the annulus is empty.

For an occupied vertex v combine this with the disjoint tests used in (4). The endpoint tests are within B(x,4r). If F_v overlaps the four-arm annulus, remove from the latter the interval of radii between |v−x|/2 and 2|v−x| (endpoints rounded out). The remaining inner and outer subannuli still carry four alternating arms and have disjoint support from F_v and the endpoint tests. Their product probability is at most CΠ₄(4r,U) by comparison, quasi-multiplicativity and the bounded modulus removed, including when a subannulus is empty. Dropping this annulus costs a constant, not a power of its scale.

For S≥16L there is an additional factor C exp(−cS/L). In fact, a surrounding open circuit in either annular window [S/2,5S/8] or [3S/4,7S/8] centered at x would join the two endpoint portions of the given global x–y path before it leaves B(x,S). Thus neither circuit is present. Use the window disjoint from the support of F_v; one always exists since the test radius is at most (L+1)/1000. Both are disjoint from all retained mixed and endpoint tests. Failure in the chosen window has this exponential bound by §2 and is independent of them. For S<16L the same factor can be included by enlarging C. This argument never multiplies a decreasing event by a mixed event via Harris.

Using (2) with bounded-factor radius changes, the probability of the detour shell together with v on the path is therefore at most

    C π₁(r)^2 π₂(m_v) · (r/min(S,L))^β · exp(−cS/L).

The factor (r/min(S,L))^β is within an absolute factor of 1 in the vacuous four-arm cases. Sum over v by (5), divide by (3) and by r, and sum over S. If S≤L, the summand is bounded by

    C Lπ₂(L) (S/L)^(1−λ) (r/S)^(β−1),

which is summable uniformly. For S>L it is at most C Lπ₂(L)(r/L)^(β−1)(S/L)^2 exp(−cS/L), also summable. The base shell after division by r is ≤C Lπ₂(L)(r/L)^(1−λ). This proves the claimed all-scale bound on pairs with r≤L.

## 4. Endpoint separation at least L: infinite-connected circuit localization

For each lattice vertex z and integer k≥1 consider the increasing event H_z(k) that there is a simple open circuit in the annulus between 2kL and 3kL about z, surrounding the inner ball, which belongs to C∞. Its failure probability is at most C exp(−ck). Indeed, missing a circuit has the stated bound by §2. If the ball B(z,kL) meets C∞, any open infinite ray from that ball hits any such circuit. The probability that B(z,kL) misses C∞ is also ≤C exp(−ck): wire/declare open the inner ball of half that radius, without changing its exterior. The wired ball still has no infinite open path, since the original exterior portion of such a path would include a vertex of C∞ in B(z,kL). Its finite reachable component has an outer closed site circuit surrounding the wired ball by triangular matching duality. Its outer radius lies in some dyadic range [2^j kL/2,2^(j+1)kL/2]; because it encloses z its diameter is at least a constant times that radius. The fixed-box closed-path estimate in §2 and a dyadic sum give the claim.

Let R_z be the first integer k with H_z(k), and choose a deterministic circuit Γ_z at that k. It is not necessary that H_z(k) be nested: {R_z>k} is decreasing and is contained in H_z(k)^c. As a result R_z has the uniform exponential tail. If x↔y in a finite cluster, its path cannot cross Γ_x and hence a simple path is contained in B(x,3R_x L). For each v on that path, R_x≥max(|v−x|,r)/(3L). This is a decreasing event, so Harris and (4) yield an upper bound Cπ₁(L)^2π₂(m_v) exp(−c|v−x|/L) for joint path occupancy and finite connection. By (6), the unconditional length contribution is at most Cπ₁(L)^2 L²π₂(L).

Now suppose x,y∈C∞. Along a deterministic lattice route take centers z₀=x,...,z_m=y at successive distances at most L, with m≤C r/L. For successive u,z, define K_{uz} to be the first integer k for which R_u,R_z≤k and an open circuit about u exists between radii 5kL and 7kL enclosing the ball of radius 5kL. Failure up through k is decreasing and has probability ≤C exp(−ck), since failure at k alone is bounded by the union of the two anchor failures and the missing outer circuit. Both Γ_u and Γ_z lie strictly inside the outer circuit when this succeeds, and their open paths to infinity must intersect it. Therefore the anchors are connected inside B(u,7K_{uz}L). Likewise x and y connect to their own anchor circuits inside B(x,3R_x L) and B(y,3R_y L), respectively. Concatenate through these anchor circuits and erase loops. There is a simple path in the union of these finitely many random balls. No independence of radii or choice of circuits is asserted.

For each constituent ball centered at u (including the endpoint balls), a vertex v can belong to it only if its decreasing radius-tail event at |v−u|/(C L) occurs. If v also belongs to the final simple path then I_v occurs, regardless of which joins survive loop erasure. By Harris, the joint probability is at most Cπ₁(L)^2π₂(m_v) exp(−c|v−u|/L). Summing separately over all balls by (6) shows that the infinite-cluster contribution to unconditional length is at most C(1+r/L)π₁(L)^2 L²π₂(L). Adding the finite-cluster contribution and dividing by (3) and r proves (1)'s upper bound. In particular the lower probability of the two endpoint arms was never paid twice by a Cauchy–Schwarz argument.

## 5. A positive lower power

Take r a fixed small fraction of L, x=0 and y at lattice-coordinate distance r. Any open path from x to y contains a subpath crossing the annulus of radii r/4 and r/2 about x, using only this annulus and a bounded lattice padding. Its status set is disjoint from the two endpoint arm balls of radii r/100. Uniformly as p decreases to 1/2, the probability that this annulus admits **any** open crossing of at most r^(1+b) steps tends to zero, for some b>0.

Here the latter is precisely the tortuosity implication of [Aizenman–Burchard, Theorem 1.3, (1.21) and proof at (6.8)](https://arxiv.org/pdf/math/9801027#page=9), applied after rescaling the annulus to fixed size. To check their (H2), use site independence for well-separated cylinders and an opposite-color transverse crossing of probability uniformly bounded below in each fixed-aspect cylinder. The latter follows from near-critical RSW, first using finitely many lattice-aligned quads with overlapping margins to fit any cylinder orientation; all scales considered are ≤L since r is a small fraction of L. The microscopic cutoff can be taken to be C/r, so the margins contain actual lattice sites even in the smallest tested cylinder. Their positive capacity bound for every macroscopic crossing in a bounded window, with a stochastically positive lower prefactor, gives a covering number at mesh at least a stochastic positive constant times r^(1+b') for some b'>b>0. A lattice path with at most r^(1+b) steps cannot meet it, since its covering number is at most a constant times its number of steps. A subsequence is not needed.

On x↔y the two endpoint one-arms are required. Disjointness gives an upper bound o(π₁(r)^2) for the joint event of connection and D_p(x,y)≤r^(1+b). By (3) it is o(1) conditional on connection. The conditional mean divided by r is therefore at least c r^b, giving the lower bound in (1).

Scope: strictly supercritical triangular site percolation, expected stretch over all deterministic pairs. No assertion for planar bond universality, exact exponent, critical finite mean, exponential cluster repulsion on arbitrary graphs, or the general transitive-graph question.