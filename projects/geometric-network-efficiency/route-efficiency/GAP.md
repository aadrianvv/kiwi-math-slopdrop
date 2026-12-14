# A strict factor gap for β-skeleton graph routes

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r249.md)

Proposed proof. The review is internal, not peer review or formal verification.

This companion to [the main theorem](PROOF.md) concerns the standard **graph-distance** convention on a β-skeleton: its vertices are the cities, and traversing a crossing does not permit changing edges. The optimizing networks use the auxiliary junctions permitted in [Aldous–Shun (2010), §5.3](https://www.stat.berkeley.edu/~aldous/Papers/STS335.pdf#page=10). We do **not** assert the following strict inequality if the benchmark already makes every crossing a junction. The two-sided order bounds in the main theorem apply to both interpretations.

**Theorem.** There is an absolute $c>0$ such that, for all sufficiently small $\beta$,
$$
(1+c)R_{\rm opt}(L_\beta)\le R_\beta\le C R_{\rm opt}(L_\beta).
$$
Thus the family is order optimal at high budgets but, with graph routes, is not optimal to a factor tending to one.

The upper bound follows from [the main argument](PROOF.md). Put $S=\beta^{-1/2}$ and fix constants $c_0,C_0>0$ with
$$
c_0\beta^2\le R_{\rm opt}(L_\beta)\le R_\beta\le C_0\beta^2.
\tag{1}
$$
We will construct a same-budget competitor with a uniform improvement over the **supremum** in (1). A fixed positive-probability crossing pattern alone would only give improvement on a compact band of scaled distances. We first build a different network to treat both tails.

## 1. A same-budget network with inexpensive tails

Fix a large constant $b>1$ so that the $b\beta$-skeleton has density at most $L_\beta/2$ for all sufficiently small $\beta$, by the lens formula. We will augment it to a network $F$ of density at most $L_\beta$ satisfying
$$
\rho_F(s)\le C_1\beta^2\quad\text{for all }s,\qquad
\rho_F(s)\le(c_0/2)\beta^2\quad\text{for }s/S\notin[a,A]
\tag{2}
$$
for fixed $0<a<A<\infty$. The first bound and the small-distance tail for sufficiently small $a$ follow from §§1–2 of the main argument, since the augmentation does not increase distances.

For the other tail we use a sparse Poisson subnetwork. Here are details of the spanner estimate needed for it, a version of the [stretch–length construction](../stretch-length/PROOF.md) included for completeness. For rate-one Poisson cities and desired excess $0<e<1$, put $\delta=c_*\sqrt e$, $H=\delta^{-1/2}$ and $w=\delta^{1/2}$ with $c_*$ a small absolute constant. Buy all edges of length below $H$. For pairs at distance $D\ge H$, buy the edge only if there is no other city within transverse distance $w$ of the chord with projection in its middle third. Otherwise split at such a city. Each child length is at most $3D/4$ and their sum is at most $D(1+Cw^2/D^2)$ by the Pythagorean theorem. Thus recursion terminates and the final stretch is at most $1+e$: bound it by the product of those factors along a branch with largest cumulative factor. The sum of $w^2/D^2$ along any branch of splits is at most $(w/H)^2/(1-(3/4)^2)=O(\delta^2)$. The expected length density is at most
$$
C\int_0^\infty D^2 e^{-c D/H}\,dD=O(e^{-3/4})
$$
by the two-point formula and the void probability, increasing the constant for $D<H$. Local finiteness follows by the same integration with the hit measure of a fixed ball. On scaling to intensity $f>0$ the density bound becomes $C\sqrt f\,e^{-3/4}$.

Choose $e=\eta\beta^2$ with $0<\eta<c_0/8$. Mark cities independently with a fixed probability $f>0$ so small that this spanner on marked cities uses density at most $L_\beta/2$. Add it to the $b\beta$-skeleton. All constants hereafter may depend on $b,\eta,f$ but not on $\beta$.

For a pair of Palm cities at distance $s\ge 6S$, take coordinates with the chord from $(0,0)$ to $(s,0)$. Choose the marked city nearest the line in each of the longitudinal strips $[S,2S]$ and $[s-2S,s-S]$. Their absolute transverse offsets have tail $e^{-2fSt}$ at $t\ge0$. Use the $b\beta$-skeleton for the first and last legs and the marked spanner for the middle leg. The sum of the three Euclidean chord lengths has expectation at most $s+C_f\beta^2 S$ since each longitudinal advance is at least $S$, the transverse differences have second moments $O_f(S^{-2})$, and $S^{-3}=\beta^2 S$. The expected extra cost of the exterior legs over their chords is at most $C_{b,f}\beta^2 S$ by (3) of the main argument. In fact, conditional on the selected marked sites, the remaining marked process is Poisson outside the empty sub-strips and the unmarked process is unchanged. The union has intensity at most one, with at most two other fixed sites besides the endpoints of each leg, and the exterior chord lengths divided by $S$ have uniformly bounded moments of every fixed order. The middle spanner guarantee is deterministic once built and is unaffected by those selections. Thus
$$
\rho_F(s)\le\eta\beta^2+C_{b,f}\beta^2 S/s.
$$
This gives (2) for sufficiently large fixed $A$.

## 2. A uniformly favorable crossing pattern on the remaining band

Use the original β-skeleton but allow switching at every crossing. Call this network $J$; its density is unchanged, and its route lengths cannot increase. We show for some $\kappa>0$ depending only on the fixed $a,A$ that
$$
\rho_J(s)\le\rho_\beta(s)-\kappa\beta^2
\qquad (aS\le s\le AS).
\tag{3}
$$

With Palm cities at $(0,0),(s,0)$ use coordinates $(t,u)$ denoting the actual point $(st,s\beta u)$. In these coordinates the endpoints are $X=(0,0), Y=(1,0)$. Ask for one other city very close to each of
$$
P=(0.8,0.256),\qquad Q=(0.2,0.256),\qquad Z=(0.5,-0.22),
$$
and no other cities in $[-2,3]\times[-2,2]$. More precisely use three sufficiently small fixed disjoint open rectangles about these locations with exactly one city in each. The scaled process has intensity $\beta s^2\in[a^2,A^2]$, so the event has probability bounded below by a strictly positive constant independent of $s,\beta$ on this band.

We verify the geometric margins. For a chord whose scaled longitudinal endpoints are $t_0<t_1$, its lens in these coordinates converges to the region about the linear interpolation of the two heights with half-width
$$
\frac{(t-t_0)(t_1-t)}{t_1-t_0},\qquad t_0<t<t_1.
\tag{4}
$$
Indeed, in an orthonormal chord frame apply the unit half-width formula of §1 of the main argument, multiply by the actual chord length and divide the transverse coordinate by $s\beta$. The chord angle is $O(\beta)$, the longitudinal chord fraction is $(t-t_0)/(t_1-t_0)+O(\beta^2)$ in bounded coordinates, and the limiting half-width follows by rationalization. These estimates are uniform for the indicated small neighborhoods. All three lenses used below lie inside the large rectangle for small $\beta$.

At the displayed positions the $XY$ lens contains $Z$, since $0.22<1/4$. The $XP$ lens misses $Q$: the height discrepancy there is $0.192$ and the half-width $0.15$. It misses $Z$ as well: the discrepancy is $0.38$ versus half-width $0.1875$. The remaining endpoint $Y$ is beyond the lens. Symmetry gives the same conclusions for $YQ$. Thus $XY$ is absent and $XP,YQ$ present. These last two edges cross at $(0.5,0.16)$, allowing a route of relative excess
$$
\sqrt{1+0.32^2\beta^2}-1=(0.0512+o(1))\beta^2 .
$$
On the original graph any route must use an intermediate city. For a fixed $(t,u)$ with $0<t<1$, the relative excess of the two-segment route through that point is
$$
\left(\frac{u^2}{2t(1-t)}+o(1)\right)\beta^2 .
$$
The coefficient is $0.0968$ for $Z$ and $0.2048$ for $P,Q$. Points outside the large rectangle cannot do better, since the ellipse of all intermediates with excess at most $0.09\beta^2$ lies strictly inside it. All comparisons are strict; by shrinking the neighborhoods and taking $\beta$ small, the crossing route has excess at most $0.06\beta^2$, and routes through any intermediate city have excess at least $0.08\beta^2$ by the triangle inequality. The event thus gives (3).

## 3. Combine the two competitors

Use $F$ with a fixed probability $\lambda\in(0,1)$ and $J$ otherwise. Both have density at most $L_\beta$. In the band of (3) the mixture profile is at most
$$
R_\beta-\big((1-\lambda)\kappa-\lambda C_1\big)\beta^2,
$$
and outside it is at most $R_\beta-\lambda c_0\beta^2/2$ by (1)–(2). Choose $\lambda$ small enough to make both improvements positive. This gives
$$
R_{\rm opt}(L_\beta)\le R_\beta-c_2\beta^2
$$
for an absolute $c_2>0$. The supremum over separations is taken **after** the profile average. Translation ergodicity causes no change to the infimum by §6 of the main argument. Now (1) gives the claimed strict factor.
