# The pure-power window law and Minkowski content

Research companion to [LOCAL-TIME](PROOF.md), [SUPPORT](SUPPORT.md) and [ONE-ARM](../r398-triangular-one-arm/PROOF.md). We answer the first, Minkowski, part of [Hammond–Pete–Schramm, Question 2.7](https://arxiv.org/pdf/1208.3826#page=16) up to the deterministic choice of normalization of content. The second question about Hausdorff gauges is separate.

## 1. Statement

Use **triangular site** percolation, stationary, critical, with independent rate-one resampling. Write $E$ for the times at which zero is in an infinite open cluster, $\mu$ for HPS local time with mean Lebesgue measure, and $q_t=\mathbb P(E\cap[0,t]\ne\varnothing)$. We obtain a constant $0<C_{\rm time}<\infty$ such that
$$
          q_t\sim C_{\rm time}\,t^{5/36}\quad (t\downarrow0).       \tag{1}
$$
Thus, almost surely for all bounded intervals $I$, and in $L^2$ for every such fixed interval,
$$
    \lim_{\epsilon\downarrow0}
       \frac{|\{s\in I:\operatorname{dist}(s,E)\le\epsilon\}|}
            {(2\epsilon)^{5/36}}
                       = C_{\rm time}\,\mu(I).                     \tag{2}
$$
We characterize $C_{\rm time}$ by a limit below; we do not claim it is one in this convention. We do not claim these pure-power statements for square bonds.

The proof first obtains a scaling limit for **finite-radius hits**, relative to their static arm probability. The conditioning cost at the source is removed by an outward circuit coupling. The time mesh error is relative, not absolute. The uniform exponential-horizon comparison of SUPPORT then permits sending the scaled radius to infinity.

## 2. Scaling inputs and conventions

Use the graph balls $B_R$ of LOCAL-TIME, centered at zero. Let $A_R$ be connection from zero to layer $R$ and $\pi_R=\mathbb P(A_R)$. By ONE-ARM,
$$
         \pi_R\sim c_1 R^{-5/48},\qquad c_1>0.                     \tag{3}
$$
Use $m(R)=R^2 a(R)$ with the four-arm comparison weight of LOCAL-TIME. This satisfies $m(R)\asymp R^{3/4}$ by [Du–Gao–Li–Zhuang (DGLZ), Theorems 1.2–1.3](https://arxiv.org/pdf/2205.15901#page=3).

For time normalization we need the **limit** for the particular four-arm weight in the rescaled dynamics of [Garban–Pete–Schramm (GPS), (1.4), Definition 1.3, Theorem 1.8](https://arxiv.org/pdf/1305.5526#page=5). In their notation
$$
    r(h)=h^2/\alpha_4^h(h,1),\qquad
    \alpha_4^h(h,1)\sim c_4 h^{5/4},\qquad 0<c_4<\infty.          \tag{4}
$$
Here $h$ denotes mesh, and the arm is alternating from one site (four paths starting at neighbors) to the unit box. The four-arm input is external: we invoke DGLZ Theorem 1.3, including its reliance on Binder–Richards, and the GPS ratio comparison. We make the outer-shape adjustment explicit.

DGLZ use a disk up to mesh-sized boundary shifts, with microscopic source the same single hexagon, see their §2.2. The ratio of the disk and box probabilities from that source has a finite positive limit by the proof of [GPS, *Pivotal, cluster and interface measures*, Proposition 4.9 (4.28)](https://arxiv.org/pdf/1008.1378#page=59), taking the other outer domain to be the disk. Indeed their [Proposition 3.6](https://arxiv.org/pdf/1008.1378#page=37) has **any** piecewise smooth simply connected outer domain containing zero. In detail, for a fixed small inner square radius $b>10h$, first factor each microscopic probability as the four-arm probability from that square to the target times the conditional probability of continuation down to the single site. The ratio of the former probabilities converges by GPS Lemma 2.9, with positive finite limit by RSW and arm separation. The ratio of the continuations is $1+O(b^\kappa)$ for some $\kappa>0$, uniformly for small $h$, exactly as in the proof of (4.28). To recall the mechanism, couple the induced alternating faces at $b$ by Proposition 3.6. On success the four-arm continuation through identical faces is the same interior test: the four arms meet the four faces, with extensions to the exterior already supplied, and their unexamined interior has product law. In the face exposure one stops along the four interfaces at the inner square; on the good event consecutive interfaces share tiles, confining the interior (GPS §3). On the exceptional records one still needs four arms in the fresh inner square of radius $b/2$, costing at most a constant times the unconditional inner four-arm weight; this is comparable to either conditional continuation by quasi-multiplicativity. This is why the comparison is relative. First letting $h\to0$ and then $b\downarrow0$ yields the ratio limit, bounded away from zero and infinity by quasi-multiplicativity. A microscopic change at the disk rim is harmless also by sandwiching between DGLZ disk radii $h^{-1}\pm O(1)$ in lattice units. This proves (4).

Consequently, for fixed $K>0$, $\lambda\to\infty$ and
$$
                     R=\lfloor K\lambda^{4/3}\rfloor,\qquad h=1/R,
$$
the clock factor $\lambda r(h)$ tends to $c_4^{-1} K^{-3/4}$. At any fixed finite list of times $s_i/\lambda$, the critical configurations in mesh $1/R$ converge jointly in the quad-crossing topology to GPS dynamical percolation at times $c_4 K^{3/4}s_i$. Indeed GPS resample at rate $r(h)$, so one uses times $s_i/(\lambda r(h))$ there. GPS Theorems 1.8–1.9 apply; stationary càdlàg limits have almost surely no jump at any prescribed time, since the jump set has zero Lebesgue measure. By Skorohod coupling and [GPS Lemma 2.10](https://arxiv.org/pdf/1305.5526#page=17), finite Boolean combinations of one-arm events in fixed piecewise smooth annuli at these times therefore have limiting probabilities.

We use the annuli bounded by the regular graph-norm hexagons at levels $0<\delta<1$ and $1$. Let $F_\delta$ denote their open arm, with a tile chain going from inside the smaller to outside the larger boundary in the GPS convention. In original lattice units the **outer** test is exactly reach of graph layer $R$. Indeed the projection of a tile about its center in graph norm is at most $2/3<1$, the centers have integer norm, and each layer-$R$ tile meets both sides of the level curve. The **inner** test is connection from the set of tiles meeting the inside of the level $\delta R$; this includes centers strictly inside and adds at most one layer. We can stop a path at its last such tile on the way out, so $F_\delta$ is measurable off $B_{\delta R-2}$. The same interpretation follows by thickening a connecting chain to a narrow quad, or following the tiles in a crossing; a tile connected at a vertex is also edge-adjacent in this tiling. Exact convention at the inner layer does not matter in the argument below, provided the GPS event itself is used.

## 3. Microscopic source at finitely many times

For every finite list $0=s_0<s_1<\cdots<s_j$ the ratio
$$
       \frac{\mathbb P(\bigcap_{i=0}^j A_R(\omega_{s_i/\lambda}))}
            {\pi_R}                                                \tag{5}
$$
has a limit for fixed $K$. View this as probability conditioned on $A_R$ at time zero. We approximate it in two stages.

**Replace the future events.** Replace $A_R$ for $i>0$ by $F_\delta$ for small fixed $\delta>0$, at an additive cost $O_{K,s_j,j}(\delta^\xi)$ in (5), for some absolute $\xi>0$ and all sufficiently large $\lambda$. Clearly $A_R$ implies $F_\delta$. Put $D=\lfloor\sqrt\delta R\rfloor$. If the origin reaches layer $D$ at the future time and there is an open circuit between layers $2\delta R$ and $D/2$, then $F_\delta$ implies $A_R$ by gluing. The conditional probability of no such circuit is $O(\delta^\xi)$, by RSW at disjoint scales and Harris: the no-circuit event is decreasing and the two-time pair is associated (or condition on the resampling pattern and use independent bits).

At time zero $A_D$ holds under the conditioning. The conditional probability that $A_D$ changes before $s_j/\lambda$ is at most the **unconditional** expected change count divided by $\pi_R$. By LOCAL-TIME §2, (3) above and $m(D)\asymp D^{3/4}$ this is bounded by
$$
     \frac{C s_j m(D)\pi_D}{\lambda\pi_R}
                       \lesssim_{K,s_j}\delta^{(3/4-5/48)/2}.
$$
Taking the union bound proves the replacement.

**Replace the conditioning.** Now for $0<\theta\ll\delta$, replacing $A_R$ at time zero by $F_\theta$ as the conditioning costs at most $C(\theta/\delta)^\xi$ in probabilities of events depending only on trajectories outside $B_{\delta R-2}$. Here is the outward version of the circuit argument in ONE-ARM §8.

The two time-zero laws are conditioned on reach to layer $R$ from sources inside $B_{2\theta R}$: from the site zero or from the inner target of $F_\theta$. Use disjoint geometrically spaced blocks of annuli between $B_{3\theta R}$ and $B_{\delta R/2}$ and work from inside to outside. In each block search for the **innermost** open surrounding circuit $\Gamma$ of a wide annulus, exposing its inside and the circuit but not its strict exterior. The innermost choice is determined inward, by the inner envelope property of planar surrounding circuits. Under either conditioning a found circuit must connect to the source. Its exterior is fresh product percolation conditioned on reaching $R$ from this open circuit; earlier records are entirely on the inside.

Let the search annulus be outside $B_d$ and inside $B_{l/16}$ with $l/d$ a large fixed factor, and take a trial annulus $[l,2l]$ farther out in the block. Given any such $\Gamma$, the distribution of the innermost trial circuit $\sigma$ dominates a fixed positive multiple of
$$
 \frac{\mathbb P(\sigma\text{ innermost in }[l,2l],\
                         d\leftrightarrow R)}{\pi(d,R)} .
$$
Indeed in an unrestricted configuration a path from $d$ to $R$ must meet $\Gamma$, and the segment from its last contact supplies a connection in the exterior when $\Gamma$ is forced open. This does not affect the trial annulus. The conditioning probability for reaching $R$ from $\Gamma$ is at most $\pi(l/8,R)\lesssim\pi(d,R)$ by quasi-multiplicativity. The common submeasure has positive mass by Harris and RSW.

Use this minorization to couple trial records whenever both searches succeed. On agreement one can use the identical exteriors because both circuits already connect inward and both exterior laws are conditioned on continuation to $R$. On failure complete only that block and continue, using the correct conditional marginals throughout. The number of blocks is of order $\log(\delta/\theta)$ when that ratio is large. In either full marginal, more than a quarter of the searches failing has probability exponentially small in the number of blocks, by independence at product law and Harris under either increasing conditioning, taking sufficiently wide search annuli. Otherwise, no agreement requires at least half as many unsuccessful paired attempts as blocks, again exponentially unlikely by successive conditioning. This proves the power estimate at time zero. Use the same independent resamplings on the common exterior to extend the coupling to the future.

We have approximated (5) by
$$
       \frac{\mathbb P(F_\theta(\omega_0),\
                     \bigcap_{i=1}^j F_\delta(\omega_{s_i/\lambda}))}
            {\mathbb P(F_\theta(\omega_0))}
$$
with an error tending to zero by taking $\delta$ small and then $\theta/\delta$ small, uniformly for sufficiently large $\lambda$. For fixed parameters this ratio converges by §2; the denominator is bounded below by RSW. This proves (5).

## 4. Taking the time mesh to zero

Let $N_b$ count changes of $A_R$ during a stationary interval of length $b$, and $V_R$ be its pivotal count. We have
$$
  \mathbb E N_b\lesssim b\,\pi_R m(R),\qquad
  \mathbb E[N_b(N_b-1)]\lesssim b^2\pi_R m(R)^2.                     \tag{6}
$$
For the second inequality two ordered instants $s<t$ have joint change intensity $\tfrac14\langle V_R,P_{t-s} V_R\rangle$, where $P$ is the resampling semigroup. This follows by reversibility: the post-change stationary flux at the first mark and the pre-change rate at the second both have weight $V_R/2$ (see LOCAL-TIME §2). It is at most $\mathbb E V_R^2/4$, bounded by LOCAL-TIME (6) at time separation zero. Integrating proves the claim.

For fixed $S>0$ divide $[0,S/\lambda]$ into $n$ equal intervals and test at all $n+1$ endpoints. By stationarity, (5) and inclusion-exclusion, the probability of any grid hit divided by $\pi_R$ converges for each $n$. A missed hit needs two or more changes in a mesh interval. Its probability divided by $\pi_R$ is at most $C S^2(m(R)/\lambda)^2/n=O_{K,S}(1/n)$ by (6). Hence
$$
       g_K(S)=\lim_{\lambda\to\infty}
            \frac{\mathbb P(\exists\,s\in[0,S/\lambda]: A_R(\omega_s))}
                 {\pi_R}
$$
exists. The ratio is at most $1+C_K S$ by (6), and at least one.

## 5. Removing the spatial cutoff and exponential clock

Write $c_\lambda(R),c_\lambda(\infty)$ for the exponential-horizon hit probabilities in SUPPORT. By dominated convergence in the density of $S=\lambda T_\lambda$, and (3),
$$
     \lim_{\lambda\to\infty}\lambda^{5/36} c_\lambda(R)
        = D_K:= c_1 K^{-5/48}\int_0^\infty e^{-S}g_K(S)\,dS .
$$
The sensitivity scale in SUPPORT satisfies $r_{1/\lambda}\asymp\lambda^{4/3}$ by the four-arm input. Thus SUPPORT (1) gives
$$
         \lim_{\lambda\to\infty}\lambda^{5/36} c_\lambda(\infty)
                   =\lim_{K\to\infty}D_K=:D_*\in(0,\infty).
$$
Indeed $D_K$ is nonincreasing; the matching upper and lower comparisons follow from $c_\lambda(\infty)\le c_\lambda(R)\le(1+o_K(1))c_\lambda(\infty)$ uniformly for large $\lambda$, and positivity follows from SUPPORT (3) and (3) here.

Finally with $\rho=5/36$,
$$
      c_\lambda(\infty)=\int_0^\infty e^{-\lambda t}\,dq_t
               \sim D_* \lambda^{-\rho}.
$$
Here $q_0=0$ and $q_t$ is the distribution function of the first nonnegative hit, since $E$ is closed. To see the precise Tauberian conclusion directly, the measures $e^{-x}\lambda^\rho\,dq_{x/\lambda}$ on $[0,\infty)$ have Laplace transforms tending, at every $s\ge0$, to $D_*(1+s)^{-\rho}$, including convergence of total masses. They therefore converge weakly to $D_* e^{-x} x^{\rho-1}dx/\Gamma(\rho)$. Integrating $e^x\mathbf1_{[0,1]}$ yields $\lambda^\rho q_{1/\lambda}\to D_*/\Gamma(1+\rho)$. This is (1), with that limit as $C_{\rm time}$. Equation (2) follows from LOCAL-TIME (2).
