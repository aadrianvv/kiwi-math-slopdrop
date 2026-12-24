# A chemical-distance improvement at critical dynamical percolation

Research manuscript, 19 December 2026. Same Hermon–Sousi Question 1.11 package; independent audit requested. No claim to identify the critical order.

We use the square-lattice **bond** model and rate conventions of [the critical mixing manuscript](hermon-sousi-critical-dynamical-percolation-mixing-and-diffusivity.md). The compact form-bound improvement is to replace the full cluster mass squared by the product of a reservoir mass and an open-path length. In particular there is a fixed \(\beta<1/2\) such that, uniformly for \(0<\mu\le1\),
\[
 t_{\rm mix}(n,\mu),\ t_{\rm rel}(n,\mu)
       \le C\left[n^2\mu^{-\beta}+\frac1{\mu\pi_1(n)}\right],
 \qquad
 \sigma_a^2(\mu)\ge c\mu^\beta\quad (|a|=1).
 \tag{1}
\]
Here the variance coefficient is for the walk on \(\mathbb Z^2\) with initially stationary edges. This strengthens the \(\beta=1/2\) bounds in the companion, not its lower bound for torus mixing. The main mechanism is static percolation geometry; the \(\mu\) and \(n\) limits need not be taken in any particular order.

## 1. Chemical reservoirs with uniform positive probability

Let \(\pi_1(r)\) be the open one-arm probability, \(\pi_3(r)\) the two-open, one dual-closed three-arm probability, and \(M(r)=r^2\pi_1(r)\). All radii are integer, with immaterial shifts for dual vertices. We use standard fixed-factor extension of these arm probabilities. We use the elementary uniform one-arm comparisons from §2 of the companion:
\[
 c(u/v)^{1/2}\le\pi_1(v)/\pi_1(u)\le C(u/v)^\alpha
 \quad(1\le u\le v),\qquad 0<\alpha<1/2 .
 \tag{2}
\]
Write \(S^\circ_s\) for the length of the shortest open circuit in \(B(3s)\setminus B(s)\) surrounding \(B(s)\), set to zero when there is no circuit. Put
\[
 L(r)=r^{2-\delta}\pi_3(r)+\mathbb E S^\circ_{6r},
 \tag{3}
\]
where \(\delta>0\) is allowed by [Sosoe–Reeves, *An estimate for the radial chemical distance in 2d critical percolation clusters*, Thm. 1.1](https://arxiv.org/pdf/2001.07872#page=2). Their theorem is for precisely \(p_c=1/2\) square-lattice bond percolation, conditional on the specified vertex reaching the boundary, and controls the shortest radial length by \(C r^{2-\delta}\pi_3(r)\) after any fixed-factor dilation. A shortest radial path stops at its first boundary hit. [Damron–Hanson–Sosoe, *On the chemical distance in critical percolation*, Thm. 1 and (2)–(4) of the introduction](https://arxiv.org/pdf/1506.03461#page=3) give \(\mathbb E S^\circ_s=o(s^2\pi_3(s))\) for this same ratio-three annulus; the elementary innermost-circuit estimate there already suffices with \(O(s^2\pi_3(s))\). In particular \(c r\le L(r)=o(r^2\pi_3(r))\); the lower uses only RSW and that any surrounding circuit has length at least \(c r\).

In a centered tile of side \(64r+O(1)\), put cores \(D_-\) and \(D_+\) of sup radius \(\lfloor r/8\rfloor\) centered at \((\pm4r,0)\), with axes exchangeable. With probability at least an absolute \(c_*>0\) the tile contains selected sets \(A_-\subset D_-\) and \(A_+\subset D_+\) of equal size \(\lfloor b M(r)\rfloor\), for a fixed \(b>0\), such that every pair in \(A=A_-\cup A_+\) is joined by an open path of length at most \(C L(r)\) **in the tile**. This is for all sufficiently large \(r\).

Indeed, count in either core the vertices reaching the sup boundary at radius \(24r\) about that vertex. The mean is comparable to \(M(r)\), while the second moment is \(O(M(r)^2)\): at separation \(u\) the two radius-\(u/4\) vertex arms and the annular arm from \(2u\) to \(r\) about the first vertex use three disjoint sets of edges; their product is \(O(\pi_1(u)\pi_1(r))\) by arm gluing. A direct one-arm bound covers bounded \(u\), and \(\sum_{u\le r}u\pi_1(u)\le C r^2\pi_1(r)\) by (2). Paley–Zygmund supplies a fixed positive probability of at least \(2bM(r)\) in each core. These **unrestricted-length** count events and existence of a surrounding open circuit in \(B(18r)\setminus B(6r)\) are increasing. Harris and RSW give their intersection probability \(\ge c_0>0\).

For each vertex \(x\) in a core, the unconditional probability that it has a radial arm but every such arm has length exceeding \(K L(r)\) is at most \(C\pi_1(r)/K\), by the conditional radial expectation in (3) and Markov. The expected number of these bad vertices in a core is therefore \(O(M(r)/K)\), and the probability of losing more than \(b M(r)\) is \(O(1/K)\). The probability that a circuit exists but the shortest has length larger than \(K L(r)\) is also \(O(1/K)\). Subtract these three probabilities from \(c_0\) with \(K\) a sufficiently large *fixed* constant. There is no association assertion for any of the length cutoffs. Choose the vertices and shortest circuit lexicographically where needed. Each selected short radial path starts inside the circuit and ends outside \(B(18r)\), since \(24r-(4r+r/8)>18r\). It meets the circuit in a lattice vertex by planarity. All these segments lie in the tile. Via the circuit any two selected vertices now have an open walk of length at most \(3 K L(r)\), and loop erasure gives the stipulated path. We do not require the full cluster to be confined or distinct across tiles.

## 2. Passing the new form bound to the walk

For a good tile \(T\), define \(V_A(H)=\sum_{x\in A}|H(x)-\bar H_A|^2\). Choose a simple path as above for every pair in \(A\). The pairwise variance identity and Cauchy–Schwarz give
\[
 V_A(H)=\frac{1}{2|A|}\sum_{x,y\in A}|H(x)-H(y)|^2
       \le C M(r)L(r)\sum_{e\subset T,\ e\ {\rm open}}|\nabla_e H|^2 .
 \tag{4}
\]
In fact, for each pair the bound uses the whole edge sum times its path length, and there are \(|A|^2\) pairs. No edge congestion or disjointness of paths inside one tile is assumed. Across disjoint tiles the full edge sets in (4) are disjoint, even if a cluster meets several tiles. Also \(V_A(H)\le\sum_{x\in A}|H(x)|^2\).

For \(\phi(x)=e^{i\theta\cdot x}\), take the core separation along the largest-magnitude coordinate of \(\theta\). Opposite-core pairs have phase difference of magnitude \(\ge c|\theta|r\) if \(r|\theta|\le c_1\). This follows by the projection lower bound from separation \(8r-O(r/4)\) in the major coordinate, separation \(O(r/4)\) in the other, and no wrap for the small total phase. Thus \(V_A(\phi)\ge cM(r)|\theta|^2 r^2\). For \(\phi(x)=a\cdot x\) the identical bound has \(|a|\) instead of \(|\theta|\) without any smallness condition. Tiles of side \(O(r)\) use product lattice probabilities on the torus for \(r\le c_2n\), and at least \(c n^2/r^2\) disjoint tiles fit.

Let \(\nu\) be stationary bond law and \(\mathcal E=\mu\mathcal E_{\rm b}+\mathcal E_{\rm o}\) the joint form, with bond heat-bath form \(\mathcal E_{\rm b}\) at refresh rate one and walker form \(\mathcal E_{\rm o}\). For a translation sector \(F(x,\eta)=\phi(x)h(\tau_x\eta)\) set \(m=\mathbb E_\nu h\). Sum \(V_A\) over good tiles and divide by \(n^2\). Its expectation on \(\phi\) is at least \(c M(r)|\theta|^2\), on \(F\) at most \(C M(r)L(r)\mathcal E_{\rm o}(F)\) by (4), and on \(F-m\phi\) at most \(\operatorname{Var}_\nu h\le\mathcal E_{\rm b}(F)\). The seminorm triangle inequality gives
\[
 c|m|^2M(r)|\theta|^2
 \le C\bigl(M(r)L(r)+\mu^{-1}\bigr)\mathcal E(F).
 \tag{5}
\]
In infinite volume use one tile, normalization by its volume, and \(F(x,\eta)=a\cdot x+h(\tau_x\eta)\). The stationary variance functional \(\mathcal J_a(h)\) is the sum of rates times squared increments of \(F\) per root site. The same proof gives
\[
 \mathcal J_a(h)\ge
 c\,\frac{M(r)|a|^2}{M(r)L(r)+\mu^{-1}}.
 \tag{6}
\]
Here that tile's expected sum of walker squared gradients, divided by its volume, is bounded by the stationary open increment contribution to \(\mathcal J_a(h)\) by translation invariance. The correction term is \(\operatorname{Var}_\nu h\le C\mu^{-1}\mathcal J_a(h)\) by the independent bond gap. The infinite-volume Poisson-equation martingale argument in §5 of the companion identifies \(\sigma_a^2=\inf_h\mathcal J_a(h)\).

More precisely, define \(\bar B(r)=\max_{1\le s\le r}M(s)L(s)\), and let \(R_\mu\) be the largest dyadic integer with \(\mu\bar B(R_\mu)\le1\). This exists and is finite for small \(\mu\), since \(L(r)\ge c r\) and (2) gives \(M(r)\ge c r^{3/2}\). For \(R=\min\{R_\mu,\lfloor c_2 n\rfloor\}\) our bounds give
\[
   t_{\rm mix},t_{\rm rel}\le C n^2/(\mu M(R)),\qquad
   \sigma_a^2\ge c\mu M(R_\mu).
 \tag{7}
\]
For the finite-volume assertion, in (5) take \(r\asymp\min\{R,c_1/|\theta|\}\) and use (2), when the scale is sufficiently large, to get \(M(r)\ge cM(R)(r/R)^{2-\alpha}\). In a unit-normalized sector with \(|m|^2<1/2\) the environmental gap alone gives energy \(\ge\mu/2\). At the remaining bounded-away-from-zero frequencies the one-edge comparison with the unrestricted walker, followed by averaging over \(\eta\), gives energy at least \(c\mu\) when \(|m|^2\ge1/2\). For this comparison an unrestricted walker step on a closed edge is replaced by flipping it open, taking the step and flipping it back. Averaging this length-three gradient inequality under the invariant product law gives the claimed factor \(c\mu\).

Writing \(\theta=2\pi j/n\) with least-residue representatives \(j\), these estimates give on every \(j\ne0\) an energy of at least \(c\kappa |j|^\alpha\) per unit norm, with \(\kappa=\mu M(R)/n^2\). For low frequencies use \(|\theta|^2(1+|\theta|R)^{-(2-\alpha)}\ge c n^{-2}|j|^\alpha\) since \(R\le n\); for high frequencies use \(M(R)\le C n^{2-\alpha}\). The mean-zero constant Fourier sector has gap at least \(\mu\). This proves the relaxation estimate. For clarity, the usual worst-start TV upgrade is as follows. Refresh until the environment is within \(1/16\) of product, costing \(O(\log n/\mu)\); replace its marginal by product while preserving walker conditional laws. The repaired density has squared norm \(V\le n^2\). Until \(V\) is bounded, if environmental variance is at least \(V/2\), the form is \(\ge\mu V/2\). Otherwise the averaged spatial density has squared norm \(\ge V/2\), with each normalized Fourier coefficient bounded by 1. Frequencies \(|j|\le c\sqrt V\) with small fixed \(c\) cannot hold more than \(V/4\) of this mass. The sector estimate gives form \(\ge c'\kappa V^{1+\alpha/2}\). Integration of \(-V'=2\mathcal E\) then costs \(O((\log n)/\mu+\kappa^{-1})\); a further \(O(\kappa^{-1})\) from the gap brings the TV error below the target. Here \(\kappa^{-1}\ge c n^\alpha/\mu\) absorbs all environmental time. This proves (7) for sufficiently large \(n\) and sufficiently small \(\mu\).

## 3. Fixed power gain and scope

[Reimer's disjoint occurrence theorem](https://doi.org/10.1017/S0963548399004113) gives \(\pi_3(r)\le C\pi_1(r)^3\). Indeed, outside a constant-size inner box, the two open paths and the closed dual path certify three disjoint bond-coordinate sets: an open primal edge cannot be the edge certified closed by a dual step. The three relevant arm events individually have probability \(O(\pi_1(r))\), since there are only a fixed number of possible starts and the \(p=1/2\) dual-closed law is the same square-lattice bond law up to translation. Apply the product inequality twice; joint disjoint witnesses imply the iterated disjoint-occurrence event. In particular this use does not apply the increasing-events-only BK inequality to a mixture of open and closed events.

By (2)–(3),
\[
 M(r)L(r)\le C M(r)^2\pi_1(r)^2
            \le C M(r)^{2-\gamma},\qquad
 \gamma=\frac{2\alpha}{2-\alpha}>0 .
 \tag{8}
\]
The second inequality uses \(M(r)\le C r^{2-\alpha}\). The same upper bound holds for \(\bar B(r)\), increasing its constant, since \(\sup_{s\le r}M(s)\le C M(r)\) by (2). The largest dyadic \(r_\mu\) with \(M(r_\mu)\le b_0\mu^{-1/(2-\gamma)}\) satisfies \(M(r_\mu)\asymp\mu^{-1/(2-\gamma)}\), since \(M(2r)\le4M(r)\) and \(M(r)\to\infty\). For small fixed \(b_0\), (8) ensures \(r_\mu\le R_\mu\); hence \(M(R_\mu)\ge cM(r_\mu)\) by (2). If the torus cutoff binds then \(M(R)\asymp n^2\pi_1(n)\) by the fixed-factor comparison. Taking \(\beta=1-1/(2-\gamma)\in(0,1/2)\) in (7) proves (1). Bounded \(n\) or \(\mu\) bounded away from zero are absorbed by the one-edge comparison (with the same smoothing argument) and, for infinite-space variance, (6) at one fixed large scale.

**Priority and scope.** The relevant original question is [Hermon–Sousi 2020, Question 1.11, printed p. 10](https://api.repository.cam.ac.uk/server/api/core/bitstreams/572faf85-c15f-408c-93c4-7fd5c86d942c/content#page=10); its subcritical-side prediction is revisited in [Lelli–Stauffer 2024, §1.2](https://link.springer.com/article/10.1007/s00440-024-01262-8). The exact older diffusivity lower of order \(\mu\) is [Gu–Jiang–Peres–Shi–Wu–Yang, (1.8)](https://arxiv.org/pdf/2407.15162#page=4), which also proves a separate critical upper bound. The radial/circuit chemical estimates, electrical path inequality and static arm computations are prior. The new use is to select two high-mass **subsets** for which every pair has a certified short connection, and obtain (5)–(8). This does not identify a critical exponent, handle higher dimensions, or establish all-rate supercritical-side separation.
