# Polylogarithmic approximation of minimum circle distortion

Research draft. Proposed proof, not externally reviewed. This is a companion to the [line algorithm](POLYLOG.md), whose equations and sections are denoted by a prefix L.

Let $G=(V,E)$ be a connected unweighted graph on $n\ge2$ vertices with distance $d$. Let $c_\circ$ be the minimum distortion of its vertex metric into a circle of arbitrary circumference, with shorter-arc distance, normalizing to non-contraction.

**Theorem.** There is a randomized expected polynomial-time algorithm obtaining distortion $c_\circ\log^{O(1)}(2n)$. The circumference is chosen by the algorithm, not prescribed. This also treats the cycle case of a subdivision host, not arbitrary host graphs.

[Birmelé, de Montgolfier, Planche and Viennot, ISAAC 2017, Propositions 5, 15 and 16](https://leoplanche.github.io/assets/isaac.pdf#page=5) already relate circle distortion to dominating isometric cycles or shortest paths and give an $O(c_\circ^2)$ distortion algorithm. See also [Carpenter, Fomin, Lokshtanov, Saurabh and Sidiropoulos, Theorem 5.12](https://arxiv.org/pdf/1712.06747#page=2) for polynomial-in-optimum bounds for general fixed subdivision hosts.

There are two issues beyond the line. One has to recover which lifts of neighboring vertices should be close, without being given a cut of the optimal circle. Also, directed profiles on the lift can traverse most of their period even in a single local label. The latter labels will be paid for globally. We retain the notation $P_*$ for polylogarithmic factors as in the line proof.

## 1. Choosing a cyclic lift

Try integers $1\le D\le2n$ and circumferences $1\le C\le n^2$; the unsuccessful guesses need not produce any particular approximation. Indeed, in any cyclic order replace each gap by the graph distance between its endpoints: all gaps weakly decrease, and both arcs between every pair are still at least the graph distance by the triangle inequality. The optimum is then integral, attained on an edge; a line layout followed by inclusion in a sufficiently long circle gives the bound $2n$. A line layout will also be tried using the line theorem.

We first dispose of the case $\operatorname{diam}G\le10^8D$. A circle witness gives a real clock by taking distance to one fixed position on the circle, divided by $D$. Its graph-edge increments are at most one and its range length is at most $n$. Use just one ball equal to $V$ with any fixed root and the list of trees from L§1, with stretch bound $W$. The total weight of label spans at any clock value is at most $K=10^{11}WD$. As in L§1 each such descendant set meets a window of radius one; that window is contained in at most two arcs of length $2D$ in the original circle, and each arc's vertices can be connected in circle order with total graph cost at most $2D$, plus at most $10^8D$ to the root. Taking expectations proves the bound. Apply L§§2–8 without the ordering constraint, profiles or remote test: use $\pi_j=0$, $Z_j=\varnothing$, $H=0$. The rest of the clock polytope and all path tests have this real witness, and (L11) follows from the padded bump alone. For the routing use the entire rooted tree of minimum ancestor count per bin; transitions cost at most $10^8D$, so the same conclusion follows without radial separation. The resulting line embeds isometrically in a circle.

Assume now $\operatorname{diam}G>10^8D$ and consider an optimum witness with this guess. Extend its vertex map along each graph edge by the shorter arc, of length at most $D$. If every closed walk has zero winding, this map lifts to the line with the same edge bound, by summing signed increments along paths from a fixed root. Non-contraction is preserved. Thus the line algorithm suffices in that case.

Otherwise choose a shortest closed walk of nonzero winding. It is a simple cycle and is isometric: a shortcut shorter than both arcs would split it into two shorter closed walks, at least one of nonzero winding. Such a shortest cycle occurs in a polynomial list, even though we do not know the winding. From each root take one arbitrary breadth-first tree and all simple fundamental cycles, trying both orientations. Indeed from a root on a shortest nonzero cycle of length $m$, each of its edges together with the two tree paths to the root gives a closed walk of length at most $m$ (use distances around the cycle). Their windings sum to the original winding. Cancel common tree segments on a nonzero one to obtain a fundamental cycle, necessarily of the same minimum length.

Write the guessed cycle as $p_0,\ldots,p_{m-1}$ cyclically. A nonzero winding covers the circle, so every vertex is within graph distance $D$ of the cycle by non-contraction. Check isometry and this domination, and require $m>10^8D$ and $\omega=C/D>10^8$. These follow for the witness from $\operatorname{diam}G\le m/2+2D$ and $C\ge2\operatorname{diam}G$. Choose for each vertex $x$ the index $r(x)$ of a nearest cycle point, using representatives in $[0,m)$. Each lift $x^k$ has index $r(x)+km$, also denoted by $r$ when the lift is understood. For adjacent vertices, pair lifts with index difference at most $2D+1$, uniquely up to simultaneous translation, by isometry. Write $T$ for the shift adding $m$ to the index.

**Witness lifting claim.** In one orientation there are lifts of the witness clocks to these vertices satisfying
$$
 t_{Tx}=t_x+\omega,\qquad |t_y-t_x|\le1\ \text{on paired edges},\qquad
 t_y>t_x\ \text{if }r(y)>r(x)+8D .
 \tag{1}
$$
To see this, traverse the interpolated cycle with parameter increasing by one per edge, and lift its circle values before division by $D$ to a continuous real function $F$. Orient so $F(u+m)=F(u)+qC$ with integer $q>0$. All contacts with a given vertex position modulo $C$ lie within $3D$ of a lift of its nearest index: an endpoint of the touching cycle edge is at graph distance at most $D$ from that vertex, so isometry bounds the circular index difference by $2D$ plus the edge length in the parameter.

No interval of parameters of length at most $20000D$ can have image of range length at least $C-D$. Otherwise a cycle segment with at most $20000D+2$ edges comes within circle distance $2D$ at its vertices of every position, contradicting the graph diameter. For a fixed vertex the gaps between its consecutive index windows of radius $3D$ have $F$ strictly between consecutive translates of its position. The gap's two delimiting levels advance by $qC$ from one gap to the next. If $q\ge2$, the intervening window must span at least $C$. Thus $q=1$, and each window contains exactly one translated *value* of the position, possibly visited several times. Define $Dt_x$ at each lift by this value. After the window, all later gaps and windows have strictly larger values: each subsequent window contains a translate at least $C$ higher and has range less than $C$. This proves the order in (1). For paired graph edges the two contacts lie in an interval of length at most $9D$, so their difference cannot have magnitude at least $C-D$; the edge bound follows from the original circle distance. This proves the claim.

## 2. A periodic polytope

Place anchors on the cycle at indices $32Di$ for $0\le i<J=\lfloor m/(32D)\rfloor$, repeated by translation. Consecutive spacings are between $32D$ and $64D$. A lift has block index $I$ equal to the ordinal of its last anchor at or before it, with $I(Tx)=I(x)+J$. Take the labels of L§1 in the balls $B_i=B_d(a_i,4096D)$, one per base anchor, using the tree list and forest convention there. A vertex lies in at least one and at most 257 balls. Lift each ball with indices within $4097D$ of the anchor, by isometry, and translate it with that anchor. Its edges are paired; every lifted $F_e$ has block span at most 258. These lifts of labels will be called copies. The lifted witness span of a copy has length less than $\omega$ by the short-segment bound in §1, since all contacts lie within $4100D$ of the anchor index.

At any fixed clock value the total weight of copies spanning it is at most $K=10^{11}WD$. Indeed at most one copy of each base label contributes. By (1) the contributing base descendant sets meet a circular clock window of radius one, so the path-union calculation of L§1 applies. There are at most 258 contributing base anchors: all lie within distance $(8192+2)D$ of one another along the isometric cycle and thus in one arc of that length, since $m>10^8D$. Similarly every unit interval on the clock circle contains base $z_e$ of weight at most $K$.

Use $M,B$ as in L§2 but take $N$ largest with $B^N\le\omega/100$ and $s_j=B^{N-j}$. Thus $\omega<100B s_0$, $s_N=1$, and $N+1<M$. The base pseudometrics $\sigma_j,\chi_{j;i,b}$ live on the original vertex set. Keep the edge condition, the middle bound of (L2), (L4), and use
$$
 \sum_e p_e\le 2K\omega,\qquad
 \sum_e p_e\operatorname{diam}_{\sigma_j}F_e\le K\omega/s_j
 \tag{2}
$$
in place of the full-range bound. Do not impose the ordering part of (L2) on the base.

In the witness use the circular clock distance divided by $s_j$, capped at one, for $\sigma_j$. For $\chi_{j;i,b}$ first collapse the complement of the open circular clock ball of radius $2s_i$ about $b$ to one point: take the minimum of the circular distance and the sum of distances to the complement. Divide by $s_j$ and cap at one. The weighted spans estimate proves (2) and (L4) by integration, since a label's lifted span projects to an arc, and its distance after collapse is bounded by the length of that arc inside the open ball. The middle bound of (L2) follows by unit intervals. The same tests (L5)–(L6) are valid: if earlier centers are within $s_i$ in circular clock distance of the starting point, the radial distance function from that point divided by the current scale and capped at one is constant on each earlier collapsed set. It is thus 1-Lipschitz for each of the corresponding scaled and capped quotient distances. Exactly the first-failure argument of L§2 applies.

For directed profiles use a separate pseudometric $\widehat\sigma_j$ on the lifts. Its values lie in $[0,1]$, dominate the corresponding base $\sigma_j$, are invariant under simultaneous translation, and equal one when the absolute index difference exceeds $m+8D$. Impose the ordering part of (L2) on it for $x\prec y$ defined by $r(y)>r(x)+8D$, and the edge bound on paired edges. Impose (L3) and its separate edge condition on the lifts with $\widehat\sigma_j$ and paired edges, counting **all copies** in the oscillation sum for any one lifted anchor. Profiles translate together with their anchors. The witness is exactly that of L§2 for the lifted real clocks: (1) proves saturation at the required separation. The weight estimate above integrated over a profile's transition interval proves its budget.

This is a polynomial-size base polytope. Only relative shifts of bounded size need be stored. For instance, the profile is forced to the corresponding signed endpoint outside index distance $m+8D$ from its anchor. Triangles of index span greater than $2(m+8D)$ automatically hold since two sides have length one. For profile Lipschitz tests at pairs farther than $m+8D$ the bound $2\widehat\sigma_j$ is automatic; remaining tests need only pairs near the anchor or the two identical saturated values. The order checks similarly reduce to bounded relative shifts, and only copies within $m+8D+8194D$ of the anchor in index can have nonzero oscillation. Intervals of twenty consecutive sheets, up to translation, more than suffice.

## 3. Retained profiles on the lift

Use the parameters of (L7) and both nets of L§4 with $\widehat\sigma_j$. Select the greedy primaries in one period starting at its first anchor, then repeat this selection by translation. Include the last anchor of each period and expand by 50 on **both sides across period boundaries**. Individual $\beta$ profiles are defined on the lift by L§4 with the threshold loads of all copies; the deletion is translated with the anchor. Each profile increases by a total
$$
 .18s_j\epsilon\le w_\beta\le .2s_j\epsilon
$$
from its left to its right saturated value. Use $C_0=10^5$ as in L§4. For each net use
$$
 \Gamma(x)= C_0^{-1}\sum_{\beta}(\beta(x)-\beta(o)),\qquad
 P_\Gamma=C_0^{-1}\sum_{\beta\ {\rm in\ one\ period}} w_\beta
$$
where $o$ is a fixed lift, and the first sum is over the infinite repeated net. Only finitely many differences are nonzero for each $x$, by saturation. We have $\Gamma(Tx)=\Gamma(x)+P_\Gamma$: group the differences $\beta(Tx)-\beta(x)$ by translation orbits and telescope.

The following details justify transferring the net estimates.

* Parts 1 and 2 of L§4 hold on the lift for $\widehat\sigma_j$; use the zero set
$$
 Z_j=\{z\text{ on the base}: \text{ a lift }\widehat z\text{ has some lift }b
 \text{ with }|I(\widehat z)-I(b)|\ge30,\ 
 \widehat\sigma_j(\widehat z,b)\le\lambda\}.
$$
Here $b$ can lie over any vertex, and witnesses can be translated. Indeed failure to have the specified anchor near a bracket forces that whole bracket to be within one greedy run, since the first and last anchors and their neighbors are included. The strict order is available for block differences at least two. Even when the two bracketed points are incomparable, their distances to the common preceding primary are each bounded by its distance to the right bracket, less than $\epsilon$. This supplies the same contradiction. No inference from small circular $\sigma_j$ to a choice of a small directed lift is needed.
* At most $C_0$ individual profiles per net can vary on lifts of block span at most 258. The argument of L§4 part 3 still works: on either exterior side, between the extreme varying anchors the distance in $\widehat\sigma_j$ is at most $\epsilon/10$ and thus their index separation is at most $m+8D$. That interval meets at most three periods. Within each period there is at most one primary in it. Expansion by 50 and the endpoint additions still leave the bound well below $C_0$. In particular $\Gamma$ has paired-edge jumps at most one.
* Write $\widehat\pi_j$ for the supremum of absolute differences of the individual $\beta$ and the two $\Gamma$ coordinates. On **any finite set of lifts** of $\widehat\pi_j$-diameter at most $c_1 t$, the number of varying profiles in a net is
$$
 O_{c_1}(1+t/(s_j\epsilon)).
 \tag{3}
$$
For bounded block span use the preceding observation. Otherwise take the two extreme indices. As in (L8), each interior primary with earlier and later interior primaries in its period gives an increase of at least $.18s_j\epsilon$ between the extremes. The removed first and last interior primaries per period and the endpoint additions cost a constant per period after expansion. The number of periods met is at most $O(1+c_1t/P_\Gamma)$: all but at most two full shifts of the leftmost point within the span precede the rightmost point under $\prec$, so use monotonicity and the period of $\Gamma$. This suffices as $P_\Gamma\ge .18s_j\epsilon/C_0$. Exterior varying anchors are handled as in the preceding bullet.

On the base take the quotient pseudometric
$$
 \pi_j(x,y)=\min_{k\in\mathbb Z}\widehat\pi_j(\widehat x,T^k\widehat y).
 \tag{4}
$$
Simultaneous translation is an isometry, so the triangle inequality follows by composing the minimizing shifts. For lifts in one period, each $\Gamma$ difference has magnitude at most $2P_\Gamma$ by bracketing one lift by the other's shifts by two periods and using $\prec$. An individual $\beta$ difference is at most $C_0P_\Gamma$ for its own net. Thus shifts $|k|\le C_0+4$ suffice, considering the larger of the two periods. In particular the minimum is attained, (4) is polynomially computable and its graph-edge bound is one.

## 4. Base rounding and the cost of wraps

Run L§5 on the base with this $\pi_j$ and $Z_j$. Use cutoff $10000KB/\theta$ instead of $100KB/\theta$ in the common deletion, since the top-level budget in (2) is at most $100KB$. No other change in the bumps, carriers or path tests is needed. In (L11), if $z\in Z_j$ is close to $x$ in the localized metric and $\sigma_j(z,y)>\alpha/2$, **every** lift of $y$ has $\widehat\sigma_j$-distance greater than $\alpha/2$ from a witnessing lift of $z$. Part 2 of the net estimates therefore gives $\pi_j(z,y)\ge4v_j$ after minimizing over translates. This proves (L11), hence (L12), and gives the same final base pseudometric $\delta=\delta_N\le d$ construction.

A label is exceptional if, on a copy, any one $\Gamma$ has oscillation greater than $P_\Gamma/2$. The *total* weight of exceptional labels is at most $P_*K$. Indeed, for a fixed net and level,
$$
 \sum_{e\ {\rm on\ base}} p_e\operatorname{osc}_{\widehat F_e}\Gamma
 \le C_0^{-1}\sum_{\beta\ {\rm in\ one\ period}}
         \ \sum_{\rm copies} p_e\operatorname{osc}_{\widehat F_e}\beta
 \le (100K/\epsilon)P_\Gamma.
 \tag{5}
$$
On the left choose one copy per label. The first inequality moves the translation sum from anchors to labels. The second integrates the retained threshold loads. Sum the resulting weight estimate over nets and levels.

On a nonexceptional label each pair in its lifted copy satisfies
$$
 \widehat\pi_j(\widehat x,\widehat y)\le 2C_0\,\pi_j(x,y).
 \tag{6}
$$
If the shift zero minimizes (4), this is immediate. Otherwise the minimizing nonzero shift forces the cost to be at least $P_\Gamma/2$ for each of the two nets, by nonexceptionality. Use the individual profile ranges and the zero-shift bounds for $\Gamma$.

We claim (L13) for the base labels. For $R=1$ use (L12) and the middle bound of (L2) just as in L§6; if even $u_0\le t$, use (2) since $\omega\le100B s_0\le P_*t$. The exceptional labels already satisfy (L13) by their total weight. For all others the first-level bump argument is unchanged: its large-radius fallback now uses $K\omega/s_j\le100KBs_0/s_j$ in (2). For the profile argument, choose a lift of the ball center and, separately for each label at that level, the copy putting $z_e$ within $\widehat\pi_j$-distance $t$ of this lift by (4). This is possible by translating the entire copy. Its points are then within $(1+4C_0)t$ by (6), since $\operatorname{diam}_\delta F_e<2R\le2t$. A profile witness on the base gives a lifted difference at least $R$, and if a $\Gamma$ witnesses it an individual profile does too by the bound on the number varying on the copy. Now (3) and the same retained-threshold integration as in L§6 apply to the lifted union, with a fixed larger diameter constant and with loads already counting all copies. This proves (L13).

## 5. Periodic layout

Smooth the integer lift indices by
$$
 r_*(x)=\min_{y:\ |r(y)-r(x)|\le m/4} (r(y)+2d(\bar x,\bar y)),
$$
where bars denote projection to the base. For such lifts, $d(\bar x,\bar y)\ge |r(y)-r(x)|-2D$ by isometry. Thus any minimizer has index within $4D$ of $x$ and $|r_*(x)-r(x)|\le4D$. The minimizer is also a candidate at a paired neighbor, so $r_*$ has paired-edge jumps at most two. It increases by $m$ under $T$.

Set $A_0=10^6 M$ and, on the lift, put
$$
 H(x)=A_0 r_*(x)/D+C_0\sum_{j,\ {\rm nets}}\Gamma(x),
 \qquad P_H=A_0 m/D+C_0\sum_{j,\ {\rm nets}}P_\Gamma.
$$
Then $H(Tx)=H(x)+P_H$. On paired edges the jumps are at most $3A_0$. On each nonexceptional label copy the oscillation is at most $P_* h_e$, with $h_e=\max(1,\operatorname{diam}_\delta F_e)$, by (6) and the lift index span at most $8194D$. If $I(y)-I(x)\ge30$, then
$$
 H(y)-H(x)\ge 900 A_0,\qquad H(y)-H(x)\ge\delta(\bar x,\bar y).
 \tag{7}
$$
Indeed the first follows from the spacings and the bound on $r_*-r$, and each profile increment is nonnegative. These increments dominate every $\pi_j$ by (4). A nonzero bump difference at level $j$ requires at least one endpoint outside $Z_j$, so these very lifts have $\widehat\sigma_j(x,y)>\lambda$. By the fine net there is a profile increment at least $4v_j$ on the lift, dominating the bump. This proves (7).

As in (L17) take the private random perturbation $\psi$ on the base and use
$$
 g(x)=2L H(x)+\psi(\bar x),\qquad \Lambda=2L P_H.
$$
The base output of this stage is read modulo $\Lambda$. The weighted crowd proof of L§7 works on $[0,\Lambda)$ with a possibly truncated last $R$-bin. Here are the details needed for reduction modulo the period. We have $\operatorname{diam}\delta\le P_H$: for the profile metrics use same-period representatives, with individual ranges at most $C_0P_\Gamma$ and summed-coordinate differences at most $2P_\Gamma$. For bumps at level $j$ use $s_j\theta\le .18s_j(\lambda/10)$, which is bounded by $C_0P_\Gamma$ for that fine net. Thus the multiplier $U/(8M)$ selected for a nontrivial tuple factor, with $U<a$ and $a$ the base distance to predecessors, is at most $\Lambda$. Its swept interval can meet at most two translates of a specified bin, costing at most $2/m'+16MR/U\le40MR/a$ with the notation of L§7. The rest of the weighted tuple argument is identical. In particular we obtain weight at most $P_*K$ per $R$-bin simultaneously. We apply the same adaptive base-point search of L§8: each tested list is on the base, each failed path inequality has the same norm bound, and no test of an unknown winding or unknown optimal order is required.

Form $\lfloor\Lambda/(8LA_0)\rfloor$ equal cyclic bins. Their widths are between $8LA_0$ and $16LA_0$, since $P_H\ge A_0m/D$. Paired edge jumps in $g$ are at most $7LA_0$, so edges are in the same or neighboring bins. No cyclic bin is empty: the paired lifts along the guessed cycle itself advance one sheet in one turn, so the lifted values advance by $\Lambda$ in jumps shorter than a bin. By (7) vertices of any two consecutive bins have circular block distance less than 30. Indeed for a more remote pair, all choices of lifts have block separation at least 30 and $g$-difference of magnitude at least $900LA_0$. A set of pairwise circular block distances less than 30 lies in at most 30 cyclically consecutive blocks since $J>100$ (unwrap about one member).

Consequently for a given bin its points are within $2048D$ of the first anchor of such a run, using the nearest cycle point at cost at most $D$ and at most 30 spacings of at most $64D$. Apply the forest routing of L§7 in this ball. For nonexceptional ancestor labels of a bin member the oscillation of $g$ on the chosen copy is at most $P_*h_e$, so at scale $R$ their base positions modulo $\Lambda$ lie in an arc of length at most $P_*R$. Even if this covers the entire circle it meets at most $P_*$ of the crowd bins. All exceptional labels together cost at most $P_*K$ by (5). Thus each bin connects for cost at most $P_*K$ exactly as in the line proof, including detours from components rooted at the boundary of the enlarged ball.

Take the first-visit orders cyclically and use graph distances as consecutive gaps, including the closing gap. This is noncontracting on both arcs. Each graph edge has an arc spanning at most two bin orders and a transition of cost $O(D)$, so the resulting distortion is at most $P_*K\le P_*D$. All additional guesses and lifted comparisons take polynomial resources. Taking the best measured output proves the theorem.
