# The two polar-set tests of Garban, Pete and Schramm

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r414.md). This is not peer review or formal verification.

This note uses [the capacity estimates](CAPACITY.md), including their local annular exploration. We give deterministic criteria for both selective-noise questions and prove that the pivotal and spectral tests agree.

## 1. Statement

Use a fixed Jordan quad $Q$ and its dilates in either critical triangular-site or square-bond percolation, with the GPS crossing sign $f=f_{RQ}$. Write $P=P_R$ for the pivotal bits, $S=S_R$ for the spectral sample. All notation $a(r)=\alpha_4(r)$, $C_r(A)$ and tile conventions are as in [CAPACITY, §1](CAPACITY.md). In particular the capacity is the reciprocal minimum energy using kernel $a(|x-y|)/a(r)$. Let $U_R$ be **any deterministic** family of sets of bits, $V_R=U_R^c$, and $\mathcal F_{U_R}$ the revealed-bit field.

The question is [GPS, *The Fourier spectrum of critical percolation*, §11 Question 4 and Remark 8.6](https://arxiv.org/pdf/0803.3750#page=83), with the setup of their Proposition 8.2. The first equivalence in each line below is already their Parseval test. The assertion is that the last equivalence in **each** line holds.

**Theorem.**
$$
\begin{aligned}
 \|f-\mathbb E[f\mid\mathcal F_{U_R}]\|_2\to0
   &\iff \mathbb P(S\subset U_R)\to1
    \iff \mathbb P(P\subset U_R)\to1,\\
 \|\mathbb E[f\mid\mathcal F_{U_R}]-\mathbb E f\|_2\to0
   &\iff \mathbb P(\varnothing\ne S\subset U_R)\to0
    \iff \mathbb P(\varnothing\ne P\subset U_R)\to0 .
\end{aligned}                                                       \tag{1}
$$
Here containment allows equality. The first line is asymptotic decisiveness and the second asymptotic cluelessness. These are not assertions of equivalence of the two laws for arbitrary events; compare [Shmalo, *Entropy and singularity of spectral and pivotal sets in planar percolation*](https://arxiv.org/abs/2609.15388), on discrete singularity for triangular square crossings and the separate GPS questions about entropy and singularity.

The first line holds precisely when
$$
        C_R(V_R\cap RK)\to0
             \quad\text{for every compact }K\subset\operatorname{int}Q.    \tag{2}
$$
For the second, call the following condition **bulk thickness**. For every compact $K\subset\operatorname{int}Q$, there are $\kappa>0$ and $s_0>0$ such that every fixed coordinate square $B$ centered in $K$ with radius (half-side) $0<s<s_0$ satisfies
$$
               \liminf_{R\to\infty} C_{sR}(V_R\cap R B)\ge\kappa .   \tag{3}
$$
The constants in (3) can depend on $K$ but not on $B$. Take $s_0$ small enough to keep the squares in the interior; use half-open squares to assign centers. Both tests in the second line are equivalent to (3).

The argument uses the GPS estimates for spectral samples very substantially. Its pivotal part needs different conditioning: a hit of $P$ is not itself a partial Fourier sum. We give the finite pivotal lower-tail tightness argument explicitly rather than assume the estimate stated without details in GPS Remark 1.7.

## 2. Preparations and decisive sets

Put $m(r)=r^2a(r)$. By [CAPACITY, (5)](CAPACITY.md) there exist $c,C,\epsilon>0$ with
$$
 c(r/R)^{1-\epsilon}\le m(r)/m(R)\le C(r/R)^\epsilon
                     \qquad(1\le r\le R).                           \tag{4}
$$
We will use **boundary avoidance**: for $T=P,S$ and each $e>0$ there is a compact $K\subset\operatorname{int}Q$ such that
$$
            \limsup_{R\to\infty}\mathbb P(T\not\subset RK)< e .       \tag{5}
$$
For $S$ this is [GPS (7.8)](https://arxiv.org/pdf/0803.3750#page=74). For $P$ in a square, cover small fixed relative corner neighborhoods first: a pivotal there requires a one-arm event across a macroscopic annulus from the corner neighborhood, of probability tending to zero with that neighborhood. With the corners excluded, the boundary strip of width $\delta R$ can be covered by $O(1/\delta)$ half-disks, each requiring three half-plane arms to a fixed relative radius, of probability $O(\delta^2)$ by GPS (4.12). The appendix gives the general Jordan-quad justification, not using any rectifiability.

Now (2) and the first line of (1) follow immediately from (5) and [CAPACITY, Theorem 1](CAPACITY.md). For later use, in any fixed bulk the maximum number of points of $T$ in a square of radius $\delta R$, divided by $m(R)$, tends to zero in probability as first $R\to\infty$ and then $\delta\downarrow0$. Indeed for $B$ a bulk box of radius $r\ge1$,
$$
      \mathbb E|T\cap B|^2
         \le C r^2 a(R)m(r),                                       \tag{6}
$$
by the two-point bound (CAPACITY (6)) and summing dyadic shells about each site using (4). A cover by $O(\delta^{-2})$ boxes of radius $3\delta R$, such that each test box is in a cover box, gives an upper bound $C\gamma^{-2}\delta^\epsilon$ for exceeding $\gamma m(R)$. The same bound up to fixed factors holds for the maximum in disks or annuli of comparable outer size.

## 3. The spectral test under bulk thickness

Fix a compact bulk and let $B$ be a box of lattice radius $r$ there, $B'$ the concentric third, $W$ any deterministic set of bits outside $B$. Write $\Lambda_B$ for the event that the exterior allows both outcomes by choosing the bits in $B$, and $L=\mathbb E[\mathbb P(\Lambda_B\mid\mathcal F_{W^c})^2]$. For $x,y\in B'$ we use
$$
\begin{aligned}
 \mathbb P(S\cap B\ne\varnothing,\ S\cap W=\varnothing)&\le4L,\\
 \mathbb P(x\in S,\ S\cap W=\varnothing)&\ge c L a(r),\\
 \mathbb P(x,y\in S,\ S\cap W=\varnothing)&\le C L a(|x-y|)a(r).
\end{aligned}                                                       \tag{7}
$$
These are [GPS Lemma 2.2, Propositions 5.2–5.3](https://arxiv.org/pdf/0803.3750#page=50), using the local first moment estimate in the proof of their [Proposition 5.11, §5.6](https://arxiv.org/pdf/0803.3750#page=63) for general quads. The estimates are uniform above a fixed lower cutoff on $r$ in a fixed compact bulk, enlarged slightly inside the quad. A coincident pair uses the same upper estimate by the single four-arm annulus in the second moment proof. For $A\subset B'$ apply Cauchy–Schwarz to
$\mathbf1_{\{S\cap W=\varnothing\}}\sum_{x\in A}\nu(x)\mathbf1_{\{x\in S\}}$
and minimize energy. This gives
$$
 \mathbb P(S\cap A\ne\varnothing,\ S\cap W=\varnothing)
             \ge c C_r(A)L
             \ge c' C_r(A)\mathbb P(S\cap B\ne\varnothing,\
                                      S\cap W=\varnothing).          \tag{8}
$$

Assume (3). Tile over the bulk with disjoint boxes $B_i$ of radius $r=\delta R$ for small fixed $\delta>0$, keeping those meeting $RK$ from (5). Their centers in fixed coordinates are deterministic, in a slightly enlarged compact bulk. Put $A_i=B_i'\cap V_R$. Then $C_r(A_i)\ge c_K>0$ for sufficiently large $R$ by (3) and (4). The constant does not deteriorate as $\delta$ decreases; the lower threshold on $R$ may. There are only finitely many boxes at each fixed $\delta$.

Here is the needed sieve, in the spirit of GPS §6. Write $X,Y$ for the numbers of boxes and target pieces hit by $S$ respectively. For each $i$ choose $W$ by including each $A_j$, $j\ne i$, independently with probability $p$. Average (8) and sum over $i$. For $0<p<1$ this gives
$$
       -\frac d{dp}\mathbb E(1-p)^Y
                     \ge c_K' \mathbb E[X(1-p)^Y].
$$
On the left the marked hit is not tested for avoidance; on the right omitting it only increases the weight. Integration yields $\mathbb E[X;Y=0]\le 1/c_K'$. But on $S\ne\varnothing$, except for arbitrarily small probability, $S\subset RK$ and $|S|\ge b\,m(R)$ for a fixed $b>0$, by (5) and [GPS Theorem 7.4](https://arxiv.org/pdf/0803.3750#page=73). By (6), $X$ can thus be made larger than any prescribed constant with the same exceptions, taking $\delta$ small then $R$ large. This proves $\mathbb P(\varnothing\ne S\subset U_R)\to0$.

## 4. Pivotal conditioning

Here and below all patches are strictly in a fixed enlarged compact bulk. Use the disks $H_r$ of CAPACITY §2. Consider a patch with outer disk $H_{Lr}$ and inner disk $H_r$, for a large fixed integer $L$. Explore the annulus **inwards** as in CAPACITY §3, from its outer rim, exposing also return caps. A good patch has exactly four through interfaces and their inner tips have pairwise distances at least $\xi r$, for a fixed small $\xi>0$. Its revealed data furnish four alternating terminal chains. Leave unqueried bits fair, and let the state be which opposite pair connects through the remaining disk with those chains as terminals.

For clarity about simultaneous use, take any finite collection of disjoint outer patches with a lattice margin. Expose the entire exterior of the collection and perform these explorations separately. Fully expose every nongood patch. For each good patch reveal only its additional state, not the remaining bits individually. Given all these data the remaining interiors are conditionally independent, each with the product law conditioned on its prescribed state and the exploration. This follows by exposure one bit at a time, followed by conditioning on one function of each separate group.

The crossing sign is determined by these data: replace each remaining disk by its boundary connectivity, using the channel observation of CAPACITY §3. Any interface from the outer rim back to it cuts off a fully exposed cap; the exposed terminal chains are the only access to the remaining region from the caps or exterior. Thus preserving the state of one patch preserves the crossing **even under any changes outside the entire outer patch**. The annular starting rim uses only cells of the patch. In particular the pivotal status of every bit outside the outer patch is unchanged by a state-preserving resampling of its interior. Call a good patch *active* if, holding all other states fixed, changing its state changes the sign. Activity is read from the data, and a pivotal inside the central $H_{r/2}$ implies activity for a good patch: flipping that bit cannot change its annulus exploration.

We record quantitative bounds conditional on the exploration of a good patch. Each state has probability at least $c_\xi>0$. Indeed use the inward hookup of CAPACITY §3 with four disjoint corridors to a central square, completing either crossing by fixed-scale RSW connections. Further, for $x$ a bit within distance $r/100$ of the center and for either prescribed state, the joint probability of this state and that flipping $x$ changes the state is at least $c_\xi a(r)$. Route four alternating arms from $x$ to distance $r/5$ in the unqueried center, continuing them to the respective chains by that same hookup. Here and below the particular radii may be reduced by fixed factors to fit inside the polygon. Require the bit at $x$ in the specified color. The four-arm extension and RSW estimates give the bound; the opposite state after the flip follows from duality. Conversely, having $x,y$ both state-pivotal has conditional probability at most $C a(r)a(|x-y|)$ before prescribing the state, by the disjoint local annuli entirely in the unqueried central disk, just as in (6) of CAPACITY. After prescribing the state this bound loses at most $1/c_\xi$.

Consequently, given all the data, for each active patch and any deterministic $A$ in that central $r/100$-ball,
$$
 \mathbb P(P\cap A\ne\varnothing\mid\text{data})\ge c C_r(A),\qquad
 \mathbb P(|P\cap H_{r/2}|\ge c m(r)\mid\text{data})\ge c.           \tag{9}
$$
Use the weighted second moment for the first bound and ordinary Paley–Zygmund on the $r/100$-ball for the second. The central witnesses in different active patches are conditionally independent: changing a central bit affects only the state of that patch, and all other states used for activity are fixed. All constants are uniform for fixed $L,\xi$ and large $r$.

## 5. Many good scales and pivotal lower-tail tightness

Choose $L,\xi$ as follows. At lattice scales tending to infinity the probability of either six or more through interfaces, or four with bad inner tip separation, is at most
$$
                          L^{-2-\theta}                              \tag{10}
$$
for some absolute $\theta>0$. Indeed six through interfaces give six alternating arms, costing $O(L^{-2-\theta_0})$ for $\theta_0>0$ by [SSt, Corollary A.8](https://arxiv.org/pdf/math/0504586#page=59) for square bonds and the same standard bound for triangular sites. Choose $\theta<\theta_0$, then $L$ sufficiently large. Choose $\xi$ last using the inward separation estimate in CAPACITY §3. If there is a pivotal inside $H_{r/2}$, the annulus necessarily has at least four through interfaces by the rim observation of CAPACITY §2. Thus on such a pivotal, failure of goodness implies the event counted by (10); **it is that annular event**, not the pivotal event, to which independence will be applied.

Take a fixed small $\delta>0$ and partition over $K$ by nested grids of squares of sides
$$
               t_k=\delta R M^{-(k-1)},\qquad 1\le k\le n,
                  \qquad M=100 L .
$$
Centers can be rounded to lattice translates when placing the patches of inner scale $r_k=8t_k$. Every bit of a square is in $H_{r_k/2}$ of that patch for all large $R$ (with $n$ fixed). Each descendant's entire outer patch is strictly inside the ancestor's inner disk, with ample margin. Thus along each deterministic chain the events in (10) are independent. At a fixed level, a fixed number $J=O(L^2)$ of grid colors makes the patches of the same color disjoint with margins.

Fix $0<\rho<1$ with $(2+\theta)(1-\rho)>2$. A union bound shows that, except with probability at most
$$
             C_K\delta^{-2} M^{2n} 2^n L^{-(2+\theta)(1-\rho)n},       \tag{11}
$$
**every** pivotal in $RK$ has a good patch at at least $\rho n$ levels along its chain. Indeed the terminal squares specify the chains; a violating pivotal forces an exceptional annulus on at least $(1-\rho)n$ of them. Take $L$ large enough initially for the bound to vanish as $n\to\infty$ at fixed $\delta$, always taking $R$ large after fixing the grids.

We now prove
$$
   \lim_{\tau\downarrow0}\limsup_{R\to\infty}
                  \mathbb P(0<|P|\le\tau m(R))=0.                   \tag{12}
$$
Suppose otherwise. Along a sequence $R\to\infty$ the event $0<|P|\le\tau_R m(R)$ has probability at least $e>0$ where $\tau_R\to0$. Take the boundary error below $e/4$ in (5). For any small $\delta$, take $n$ so (11) is below $e/4$. Averaged over the $nJ$ choices of level and color, with probability at least $e\rho/(2J)$ there is at least one active patch and the original total is positive but at most $\tau_R m(R)$. Indeed any one pivotal in the compact bulk supplies such a patch at a fraction $\rho$ of the levels, in one color each.

For each choice of level and color use the conditioning of §4, selecting the first active patch in a fixed order if any. Resample **only** its remaining bits from their conditional law, independently of their old values. This preserves the full percolation law. It is not a choice made by looking at where the tiny sample was. Conditional even on all old values, with probability at least $c$ it now has $c m(r_k)$ or more central pivotals by (9). The pivotal bits outside that patch are unchanged. Consequently, averaged over the choices, with probability at least $c e\rho/(2J)$ the new total is at least
$\min_{k\le n} c m(r_k)\ge b(\delta,n)m(R)$
for some fixed $b(\delta,n)>0$ by (4), and the new total outside the selected patch is at most $\tau_R m(R)$.

For every $\gamma>0$ we can take $\delta$ sufficiently small first that the probability of *any* outer patch of diameter $O(L\delta R)$ in this bulk containing more than $\gamma m(R)$ pivotals is less than $c e\rho/(4J)$ by (6). The bound applies to the resampled configuration since its marginal law is unchanged, and does not depend on $n$. We have proved for each $\gamma$ that, for all sufficiently large indices in the sequence,
$$
      \mathbb P\big(b(\delta,n)\le |P|/m(R)\le 2\gamma\big)
                             \ge c e\rho/(4J).
$$
Choose arbitrarily many disjoint intervals of this type, each next upper endpoint below the previous lower endpoint. This contradicts total probability one and proves (12). We use no sharp lower-tail exponent for pivotals.

## 6. The pivotal test under bulk thickness

Assume (3). Outside an arbitrarily small exception, on $P\ne\varnothing$ the entire set is in a fixed bulk and has size at least $b m(R)$ for some fixed $b>0$, by (5) and (12). In the grids of §5 every active patch has conditional probability at least $p_*>0$ of containing a central pivotal in $V_R$, by (9) with a small concentric square inside the $r_k/100$-ball. Use (3) on a slightly enlarged compact bulk, with the fixed unrounded centers and a smaller square to allow rounding. For every fixed finite collection of levels the bound holds for all sufficiently large $R$, and $p_*$ does not depend on the chosen levels or $\delta$.

Fix a large integer $D$. Take $\delta$ sufficiently small that, with arbitrarily small error, no outer patch contains more than $\rho b m(R)/(4JD)$ pivotals, by (6). Then take $n$ so that (11) is small. On the remaining event with $P$ nonempty, at least a fraction $\rho/2$ of levels have at least $\rho b m(R)/2$ pivotals lying in the squares of good patches: indeed the average fraction of all pivotals so covered is at least $\rho$. At each such level some color therefore has at least $D$ active patches. For a fixed level and color the probability of at least $D$ active patches but no pivotal in $V_R$ is at most $(1-p_*)^D$ by §4, conditionally testing the central sets. Averaging over level and color shows that $\mathbb P(\varnothing\ne P\subset U_R)$ is bounded above by the exceptional probabilities plus $(2J/\rho)(1-p_*)^D$. This proves the desired convergence.

## 7. Thin patches force nonvanishing containment

Suppose (3) fails in some compact $K$. There are then arbitrarily small **fixed** squares $B$ centered there with arbitrarily small $\liminf C_{sR}(V_R\cap RB)$, where $s$ is the radius. We show that a sufficiently small capacity threshold, uniform over all such sufficiently small squares, forces a positive lower bound on both nonempty containment probabilities along a subsequence. That positive lower bound itself may depend on the chosen square.

Write $B_0=RB$, $u=sR$, $A=V_R\cap B_0$. Use also concentric boxes $B_1,B_2$ of radii $10^5u,10^6u$. Assume $s$ small enough to keep all these and a further fixed buffer inside an enlarged compact bulk. In particular (15) of CAPACITY on a disk of radius $r=3\cdot10^4 u$ inside $B_1$ shows that the probability of the local rim test for $A$ is at most $C C_u(A)$, for any of its three versions. This uses only the norm and fixed-factor comparisons in (4). The disk center may be rounded.

**Spectrum.** Take $W=B_0^c$ in (8), with box $B_0$ and target its central third. The capacity of that third at scale $u$ is bounded below by testing uniform weights and summing shells as in (6). Here $L=\mathbb P(\Lambda_{B_0})^2\gtrsim (a(R)/a(u))^2$ by four arms and RSW extension to the target arcs. For instance the exterior must allow either crossing when the central patch is filled accordingly; one can force the separated arms to end on the four sides of a smaller core inside $B_0$ and change that core. Hence
$$
        \mathbb P(\varnothing\ne S\subset B_0)
                                   \ge c (a(R)/a(u))^2 .             \tag{13}
$$
To subtract the effect of $A$ without losing a power of the arm probability, use $g=\mathbb E[f\mid\mathcal F_{B_1}]$. For the coupled pair of inside colors, average over the **same** exterior. A change requires one of the two orientations of the local rim test, and also four arms in the independent exterior of $B_1$ to a fixed bulk radius. Thus
$$
 |g-g^A|\le C\frac{a(R)}{a(u)}
       \mathbf1_{\{\text{either oriented local resampling test succeeds}\}} .
$$
By orthogonality the probability of $S\subset B_1$ and $S\cap A\ne\varnothing$ equals $\tfrac12\mathbb E(g-g^A)^2$. It is therefore at most $C (a(R)/a(u))^2 C_u(A)$. Together with (13) this proves the positive lower bound for $S$ along a subsequence of sufficiently small local capacity, since $s>0$ is fixed.

**Pivotals.** Here the exterior must be protected from having other pivotals. We detail the construction to distinguish it from simply requiring four arms. Arrange a central open-crossing witness in the inner part of $B_0$ through a bit $x$, with two open arms west and east and two closed arms north and south (the latter joining if $x$ is flipped). Before reaching the rim of $B_0$, duplicate **each open arm** into two disjoint open continuations that remain disjoint outside $B_0$ all the way to its target arc. Continue the single closed arms, in their own sectors, to the two other target arcs. Terminate paths a little beyond the arcs, away from the corners. These conditions give a pivotal $x$, and no exterior bit of $B_0$ can be pivotal, since the two open crossings share bits only inside $B_0$.

Here is a uniform local probability bound for this construction. In the central square of radius $u/4$ ask for such a four-arm witness with straight disjoint end strips, $x$ in the central square of radius $u/100$ and open. Its probability is at least a constant: at each such $x$ it costs at most a constant factor beyond $a(u)$ by arm separation and RSW; pair probabilities are at most $C a(u)a(|x-y|)$ by the disjoint inner annuli, so use (6)'s shell sum and the second moment method. Within $B_0$ attach a transverse open bar to each open end, two separated open continuations to each bar, and straight closed continuations to the other ends. Keep the resulting six strips disjoint outside $B_0$, running to the band between $B_1$ and $B_2$. One may use for example horizontal open lanes on each side at offsets $\pm u/8$ after the branching and centered vertical closed lanes, all with sufficiently small fixed relative widths. Join to the bars well inside $B_0$. The fixed-ratio portion up to the band costs a constant independent of $s$ by RSW and same-color attachment as in CAPACITY §3.

Use an event $G$ on bits **outside $B_1$** extending the six strips from the band to the arcs, including transverse attachments in their straight overlaps. This costs at least $c(B)>0$ uniformly in large $R$ by disjoint fixed-shape corridors in scaled coordinates and RSW. Indeed one can route in the annulus between the inner square and the quad to two separated subarcs on each of the west and east arcs and one on each remaining arc, maintaining cyclic order. The fixed $B$ allows a finite chain of rectangles along each route. Color attachments in the band and disjointness can be maintained by using narrower terminal strips for the local event. By association on the overlaps, the probability of simultaneous success is at least $c_0\mathbb P(G)$, with $c_0>0$ independent of $B$. On success a pivotal of $A$ would force the local $+$ rim test, independent of $G$. Subtracting that possibility gives
$$
         \mathbb P(\varnothing\ne P\subset U_R)
                         \ge \mathbb P(G)\big(c_0-C C_u(A)\big).
$$
The threshold for the local capacity is again independent of the chosen square. This finishes the proof of (1)–(3) subject only to (5) for general Jordan quads.

## Appendix. Keeping pivotals away from an arbitrary quad boundary

We give the details of (5) for $P$. They are relevant for the **generality of the quad**, not needed for the axis-parallel square case. Work in fixed coordinates with mesh tending to zero. Use a plane homeomorphism $h$ taking the unit square to $Q$ with the marked arcs corresponding. We use the stability under side perturbations of [Schramm–Smirnov (SS), Lemma A.1](https://arxiv.org/pdf/1101.5820#page=37), and its lowest-crossing argument. In particular the signs for the images under $h$ of rectangles obtained by moving the four sides by at most $d$ in parameter coordinates agree except with probability tending to zero as first mesh $\to0$, then $d\to0$. Move one side at a time; the joining arcs have uniformly small diameters by uniform continuity and opposing sides stay apart. The order comparison permits using lattice approximations sandwiched between slightly easier and harder such rectangles. We supply the extra step for **pivotal points**, since closeness of crossing signs alone does not imply closeness of their pivotal sets.

Fix an orientation, say an open crossing to the west and east sides. First, on that sign except for a probability tending to zero, there is a crossing of a harder rectangle extending beyond the two target arcs and inset from north and south. Thus no bit in a sufficiently thin fixed north or south collar is pivotal. For the west side we instead start with a crossing directed from an **inset** west side to an **extended** east side. Its continuation to the actual west side will be made twice, disjointly.

Here are precise choices. For small $d>0$ take the rectangle in parameter coordinates
$$
           [d,1+d]\times[d,1-d]
$$
and adjoin a strip on its left out to coordinate $-d$. Draw these domains in the plane by $h$, with the west inset side as a common crosscut. Use lattice disk approximations with boundaries along tile edges, in the trivalent representation of CAPACITY §2, with the three vertical and two horizontal arcs tracking the indicated arcs with error $o(d)$ in chart coordinates, at fixed $d$ as mesh tends to zero. The four corners of the right-hand rectangle can be assigned by cuts inside boundary edges, shifting by one edge if necessary.

We recall some details on these approximations and crossing conventions.

* Such a drawing only needs a simple outer cycle and one crosscut. For example approximate the outside Jordan boundary by a simple polygonal curve in a thin collar, tracking its parametrization, and then by a cycle of tile edges. One elementary construction is to mark finitely many short successive arcs along the Jordan curve; away from small disjoint neighborhoods of their endpoints the trimmed arcs have disjoint tubular neighborhoods. Route polygonal paths along them in these neighborhoods and join successive ends within the endpoint neighborhoods, erasing loops. The arcs and neighborhoods can be chosen arbitrarily small in chart coordinates by uniform continuity of $h,h^{-1}$; use endpoint neighborhoods that are images of small disjoint disks in the chart, trimming each adjoining arc at its passage through the disk boundary. Polygonal routes can be followed by tile-edge walks within a bounded mesh error, and any backtracks can be erased. Equivalently the same routing in those finitely many open neighborhoods can be done directly by tile-edge walks. For the interior crosscut continue its ends slightly through the cycle and keep the segment between the last bottom and first top contacts, erasing loops. Only a small neighborhood of the corresponding chart parameter can be lost by backtracking. These constructions give a disk made of whole tiles and two such subdisks.
* A crossing in such a disk implies one in a slightly easier chart rectangle, and a crossing in a slightly harder chart rectangle implies one in the disk. Indeed one need only extract the portion between the new end arcs in the enlarged transverse band, using positive chart margins. For square bonds, the bounded local changes in the trivalent drawing are absorbed by the margins: original and altered tile paths convert within bounded lattice error by CAPACITY §2. In particular an open crossing from beyond west to beyond east staying inset transversally certifies the actual open sign; the analogous closed crossing extending beyond north and south certifies the opposite sign. In the latter case it can run through interiors and common-edge interiors of closed cells, avoiding the open tiles. The same comparisons apply to any small perturbation of a chart rectangle, by sandwiching with slightly further shifts. Thus the initial inset-to-extended crossing exists on the open sign except for small error by SS. For the reverse sign and a closed test use planar duality on the approximating disk: if its desired closed crossing fails there is an open crossing of the transverse quad, which implies an open crossing of a slightly easier perturbation of $Q$. Again SS bounds the error. This avoids assuming a dual convention at any exceptional points of the original boundary.

Condition on the lowest open crossing $L$ in the right-hand disk, from its left rim to its right rim. Only its open cells and information below it are required. This is the usual lowest-crossing property used in SS Appendix A: one may draw the path along the embedded cell-center graph with terminals on the designated edges. The lower envelope of two crossing paths is again a crossing using portions of them (take the lower boundary of their union, erasing loops). Thus the event that a particular simple crossing is lowest is determined by it and the cells on its lower side; a competing crossing dipping below gives a lower one using only that side and the given path. Contacts on the starting and ending rims can also be ordered along those rims. Consequently all cells strictly above and all cells in the added strip are unbiased, with deterministic cells unchanged. This argument works with either color and after reflection.

Let $z$ be the west endpoint of $L$. With arbitrarily small error we may restrict it to a portion away from both limiting west corners, uniformly for small $d$: a crossing visiting a sufficiently small neighborhood of a corner requires a one-arm event from there to a fixed distance. Fix that exclusion first. There is a short simple arc in the added strip from $z$ to the external west edge with diameter at most $e(d)$, where $e(d)\to0$. For example take the image of a horizontal line through the chart height of $z$, continued a little on both ends, and its portion crossing the strip between the two approximating edges. The end on the inset edge can be joined to $z$ just inside the strip along that edge, since both lie within $o(d)$ of the same chart point and the approximations track the successive arcs. Erase loops. This bridge continued by $L$ is a crosscut of the combined disk. Its upper side consists of the part above $L$ in the original right-hand disk and the upper part of the added strip. In particular it needs no lower-side bits. The upper and lower edges and external east edge are a distance at least $h_0>0$ from $z$, uniformly by the corner exclusion and compactness.

Sample open circuits enclosing $z$ in two separated annular ranges between radii $2e(d)$ and $h_0/3$ (increase $e(d)$ slightly if necessary, before taking the mesh limit). Each succeeds with probability tending to one by independent RSW attempts on geometrically spaced subannuli; the two ranges can for instance split the available logarithmic interval into thirds and use the first and last thirds. Make the trials using the actual unbiased cells above the crosscut and auxiliary independent colors elsewhere, retaining deterministic cells. Each successful circuit gives an open arc from $L$ to the external west edge on the upper side of the crosscut. Indeed the short bridge and its endpoints are inside the circuit. The rest of the upper boundary of the combined region, away from $L$ and the external west edge, is outside the circuit. Thus the circuit has a portion in the upper region joining its two flanks: equivalently it separates the bridge from the far upper arc in that topological quadrilateral. This is the elementary crossing alternative for a separating curve in a disk, or follows by tracing a simple polygonal circuit. Up to first hitting $L$ all its interior cells there are unbiased; hitting an open cell of $L$ early is enough. More precisely, use circuits in the planar center graph, whose consecutive edges run between cell centers through the midpoint of their common edge. A crossing of a tile-cycle boundary enters via a boundary cell; an intersection with the embedded $L$ in the interior entails a common open vertex, or a common edge with open endpoints. Truncate on first such contact. Thus no open trial value for an actually exposed, unfavorable bit is used. The two arcs are separated by much more than the mesh. Each yields, by following $L$ to the extended east side, a crossing of $Q$, because the combined disk is inset from north and south and extends past both west and east. The portions on $L$ cannot cost a west-collar bit: the entire right-hand disk is at positive distance from the actual west side for fixed $d$. Outside $L$ the two added arcs use disjoint tiles, also after conversion back from the trivalent drawing. Therefore no bit in a sufficiently thin fixed west collar is pivotal.

Reflect for the east side. On the other sign repeat with closed crossings, using the comparison above and interchanging the two coordinate directions. A bit preserved by at least one of the two certifying crossings cannot be pivotal. Taking the small errors in the indicated order and then a common sufficiently thin collar for the finitely many arguments proves (5).
