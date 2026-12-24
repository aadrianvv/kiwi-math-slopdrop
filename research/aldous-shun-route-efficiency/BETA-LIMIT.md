# Limiting approximation ratio for β-skeleton graph routes

Research draft. Proposed proof, not externally reviewed.

This note uses the graph convention in [the strict-gap argument](GAP.md): one can change edges at cities, not at incidental crossings. We identify the sharp leading constant of the distance-conditioned supremum $R_\beta$ by a directed random graph. With the [optimum limit](LIMIT.md) this gives a limiting approximation ratio strictly between 1 and infinity. We claim neither a numerical evaluation nor this same limit in the junction convention.

## 1. Parabolic lenses

Use a rate-one Poisson process in coordinates $(t,u)$ and insert $(0,0)$ and $(r,0)$, $r>0$. For any two vertices with $t_0<t_1$, write $\ell(t)$ for linear interpolation between their heights. Put a directed edge from the first to the second precisely if the region
$$
t_0<t<t_1,\qquad
|u-\ell(t)|<\frac{(t-t_0)(t_1-t)}{t_1-t_0}
\tag{1}
$$
is empty of other vertices. Its energy is $(u_1-u_0)^2/(2(t_1-t_0))$. Let $Z(r)$ be the infimum of total energy of a directed path between the inserted vertices, divided by $r$. Set
$$
g(r)=\mathbb E Z(r),\qquad g_*=\sup_{r>0} g(r).
$$

**Theorem.** With $c_{\rm mean}$ from [the directed patch formula](LIMIT.md) and $c_L=(3\pi)^{3/2}/4$,
$$
0<g_*<\infty,\qquad
R_\beta\sim g_*\,\beta^2,\qquad
\lim_{\beta\downarrow0}\frac{R_\beta}{R_{\rm opt}(L_\beta)}
=g_*(c_L/c_{\rm mean})^{4/3}\in(1,\infty).
\tag{2}
$$

The main issue is uniformity over arbitrarily large separation, since $R_\beta$ is a supremum taken after averaging at each separation.

## 2. Compact scaled distances

Write $S=\beta^{-1/2}$ and use the area-preserving map $(t,u)\mapsto (St,\beta S u)$. In the pulled-back process with the two inserted points as above, let $Z_\beta(r)$ be the physical route relative excess divided by $\beta^2$, and write $g_\beta(r)=\mathbb E Z_\beta(r)=\rho_\beta(rS)/\beta^2$. The [local estimate](PROOF.md), §1, gives for every fixed positive integer $p$
$$
\mathbb E Z_\beta(r)^p\le C_p(1+r)^{C_p},\qquad 0<\beta\le1/4 .
\tag{3}
$$
Indeed the proof there bounds $Z_\beta$ by $M^\gamma\log M$ with an exponentially small upper tail for $M$ beyond a polynomial in $1+r$. The same bound holds for chords of arbitrary orientation with $r$ replaced by physical chord length divided by $S$, in a Poisson process of intensity at most one with up to two additional fixed points. This strengthened form will be used below. The same proof without extra points gives $g_\beta(r)\le Cr^2$ for $0<r\le1$, and §2 there gives $\sup_{\beta,r}g_\beta(r)<\infty$ in the indicated parameter range.

For any $\beta_j\downarrow0$, $r_j\to r>0$, couple the scaled city process by using the same Poisson sample with just the right inserted point moving. Almost surely all limiting longitudinal coordinates are distinct and no third point is on a boundary of (1). These are countably many null incidences by the continuous point densities, including triples involving both inserted points. For each fixed pair of limiting vertices, the finite-$\beta_j$ edge test stabilizes to (1): the pulled-back lenses are in a common compact region and converge to the indicated parabolic lens, as calculated in (4) of [the strict-gap argument](GAP.md). Only finitely many points can affect each such test. All these assertions hold simultaneously almost surely for this sequence.

For a physical path written in scaled coordinates, normalized excess between the two inserted points is
$$
\frac1{r_j}\sum_{\rm steps}
\frac{\sqrt{(\Delta t)^2+\beta_j^2(\Delta u)^2}-\Delta t}{\beta_j^2}.
\tag{4}
$$
Every term is nonnegative. At a fixed limiting forward step the summand tends to the energy in §1, while at a backward step it diverges. A bound on (4) forces the path to lie in a fixed scaled compact rectangle, by the physical ellipse with major axis $Sr_j(1+C\beta_j^2)$. There are finitely many simple candidate paths there.

It follows that $\liminf_j Z_{\beta_j}(r_j)\ge Z(r)$ almost surely: if the liminf is finite, pass to a subsequence of simple paths of bounded normalized cost realizing it, and then to a fixed vertex list. By the edge test and (4) this is a directed limiting path. By Fatou and (3), $Z(r)$ is finite almost surely. Conversely every fixed finite directed path can be transferred to all sufficiently large $j$, with convergence of its normalized cost by (4). Taking the infimum proves almost sure convergence. By (3) it also gives
$$
g_{\beta_j}(r_j)\longrightarrow g(r).
\tag{5}
$$
In particular $g$ is continuous: for $r_j\to r$ choose $\beta_j\to0$ small enough to approximate $g(r_j)$ within $1/j$ using fixed-distance convergence. Sequential compactness now gives uniform convergence on compact subintervals of $(0,\infty)$. We have shown $g_*<\infty$. Also $g_*>0$: when the direct parabolic lens contains a point, no zero-energy path exists almost surely, and bounded energy restricts candidates to a compact rectangle by Cauchy–Schwarz, so the infimum is strictly positive on this positive-probability event.

## 3. Long chords: selection with small Palm bias

We claim that whenever $\beta\to0$ and $r\to\infty$,
$$
\limsup g_\beta(r)\le g_*.
\tag{6}
$$
Use a large fixed $h$ in scaled coordinates. Set $k=\lfloor r/h\rfloor$ and $b=r/k\in[h,2h]$, for large $r$. At each interior division point $ib$ take the box
$$
B_i=[ib-h/8,ib+h/8]\times[-1,1]
$$
of area $\lambda=h/2$. In each nonempty box choose a uniform city using independent randomization. If the box is empty, choose the city nearest the horizontal line in the entire strip $[ib-h/8,ib+h/8]\times\mathbb R$. Together with the inserted endpoints, these choices give waypoints $P_0,\ldots,P_k$ in increasing longitudinal order. For step $i$ let
$$
d_i=\sqrt{(\Delta t_i)^2+\beta^2(\Delta u_i)^2}
$$
be its physical chord length divided by $S$, and let $V_i$ be its physical relative route excess divided by $\beta^2$ in the full city configuration. Concatenating gives
$$
g_\beta(r)\le
\frac1r\sum_{i=1}^k
  \mathbb E\left[\frac{d_i-\Delta t_i}{\beta^2}+d_i V_i\right].
\tag{7}
$$
The first sum divided by $r$ is $O(h^{-2})$: $\Delta t_i\ge3h/4$ and the transverse coordinates have bounded second moments. In an empty box's strip the excess of the chosen absolute offset over 1 has exponential tail $e^{-(h/2)t}$ at $t\ge0$, conditionally on emptiness.

We bound the other terms, always using just the one or two relevant boxes, with no conditioning on how other waypoints were selected. We give details of the selection bias.

* For a nonempty box of area $\lambda$, a uniform choice has the following **unconditional subprobability** formula including the nonempty event. Integrate over a uniform site in the box, inserted in a fresh Poisson process, and weight by $\lambda/(1+N)$ where $N$ is the fresh count in that box. This is the one-point Mecke formula with the reciprocal original count. For two distinct boxes the weights multiply by the two-point formula. Conditional on nonemptiness alone, the extra normalizing factor is $(1-e^{-\lambda})^{-1}$.
* For an empty box use the first-point property in the strip: given the chosen site the rest is Poisson outside the central empty sub-strip and absent inside it. The original two chord endpoints remain fixed. Other strips are independent. Thus the terms $\mathbb E[d_i V_i]$ conditional on any pattern of the one or two box emptiness indicators are bounded by a fixed polynomial in $1+h$, uniformly in $\beta,r$. Indeed use (3) with the actual step separation, at most two extra fixed sites and the possibly empty regions; the other weights for nonempty boxes are at most $2\lambda$ each for large $h$, and all transverse moments are bounded. This argument also applies to the first and last steps, where a chord endpoint is a waypoint.

Consequently any bounded number of end steps contributes $o_{r\to\infty}(1)$ to (7) for fixed $h$. Per other step the contribution of either box being empty is bounded by $C(1+h)^C e^{-h/2}$. Now discard from the main estimate the first and last 30 steps as end steps. For a remaining step with both boxes nonempty integrate over independent uniform sites $P,Q$ in those boxes, with a fresh Poisson process and the two weights above. Here $h/2\le d_i\le4h$. Let $V^+$ be the normalized excess with the two original chord endpoints added and $V^0$ that without them.

For the fresh counts the event that either $N+1<\lambda(1-\lambda^{-1/4})$ has probability at most $2e^{-c\sqrt\lambda}$ by a Poisson lower-tail bound. Its contribution to the weighted expectation of $d_i V^+$ is at most $C(1+h)^C e^{-c'\sqrt h}$ by (3), Cauchy–Schwarz and the crude weight bound $\lambda^2$. On the complementary event the product weight is at most $(1-\lambda^{-1/4})^{-2}$; after applying this bound we may drop the event indicator.

For fixed such sites we have
$$
\mathbb E V^+\le\mathbb E V^0+o_{\beta\to0;h}(1)
=g_\beta(d_i)+o_{\beta\to0;h}(1)
\tag{8}
$$
uniformly in $r$ and the remaining steps. Indeed the original chord endpoints are at physical distance greater than $4S d_i$ from $P$ by the choice of end steps. If $V^0<\beta^{-2}$ a shortest route in the unaugmented graph has length below $2S d_i$, so neither distant point can invalidate any of its edges. Every edge lens is contained in the disk about either of its endpoints of radius the edge length. Such a shortest path exists by local finiteness inside a bounded ball. On the other event use (3) on both versions and Cauchy–Schwarz, obtaining an error $O_h(\beta^2)$. Adding a point is not being assumed to improve a β-skeleton.

By (5), the right side of (8) is at most $g_*+o_{\beta\to0;h}(1)$. For the two independent uniform sites the mean of $d_i$ is at most $b+C\beta^2/h$. Thus (7), with $k/r=1/b$, gives
$$
\limsup_{\beta\to0,\ r\to\infty} g_\beta(r)
\le C/h^2+(1-\lambda^{-1/4})^{-2}g_*+
      C(1+h)^C e^{-c'\sqrt h}.
$$
Sending $h\to\infty$ proves (6).

## 4. Conclusion

Fixed scaled distances give the lower bound on the limiting supremum by (5); this works also for an essential supremum by uniform convergence on compact bands and continuity of $g$. For the upper bound pass to subsequences of almost-maximizing scaled distances tending to zero, a positive finite value, or infinity. Use respectively the small-distance estimate in §2, (5), and (6). Hence $R_\beta/\beta^2\to g_*$. The unit lens formula of [the main argument](PROOF.md) gives $c_\beta\sim \beta/3$ by integration of its half-width, so $L_\beta\sim c_L\beta^{-3/2}$. The optimum equivalent in [the directed patch theorem](LIMIT.md) now gives the ratio in (2), and the [strict-gap theorem](GAP.md) makes that ratio strictly greater than 1.

