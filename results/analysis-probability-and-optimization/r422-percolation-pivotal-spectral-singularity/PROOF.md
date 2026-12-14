# Separating pivotal and spectral laws by annular gaps

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r422.md). This is not peer review or formal verification.

We prove singularity of the **continuum** square-crossing laws for triangular percolation, and asymptotic singularity for **square-lattice bonds** in the discrete problem. The continuum argument uses only observations at positive scales, not a microscopic forbidden pattern.

## 1. Results and distinction from prior work

We use the notation of [CAPACITY](../r414-percolation-polar-sets/CAPACITY.md) and [POLARS](../r414-percolation-polar-sets/PROOF.md), for the sign $f=f_{RQ}$ of a crossing of a fixed quad $Q$ on a lattice of unit spacing. All statements below suffice for the unit square with its west and east sides as target arcs; the arguments with the nonempty spectrum distinguished work for fixed polygonal quads as well. The random sets $P,S$ are the pivotals and the spectral sample, respectively. Distances in the limit are in fixed coordinates (divide by $R$).

[Garban–Pete–Schramm (GPS), §11 Question 5 and Remark 4.6](https://arxiv.org/pdf/0803.3750#page=91) suggest singularity and the different behavior of six arms versus two four-arm costs. [Shmalo, arXiv:2609.15388, p.1 and Theorem 1.3](https://arxiv.org/pdf/2609.15388#page=1) proves the discrete triangular-site square case by elementary triangular faces, and explicitly separates the continuum and square-bond problems. We credit the forbidden-pattern strategy in our discrete bond application below. We do not claim the first discrete triangular result.

**Theorem.**

* For critical triangular sites, let $\mathscr S$ have the GPS continuum spectral law and let $\mathscr P$ have **any** subsequential weak limit law of the rescaled pivotal sets as random closed sets. There is a single Borel set of **nonempty** compact sets carrying all the nonempty mass of $\mathscr S$ and zero mass of every such $\mathscr P$. In particular the two full laws for the unit square are mutually singular.
* For critical square bonds let $D_R$ be the event that a set of bits contains all four boundary edges of some elementary plaquette at distance greater than 10 from $\partial(RQ)$ inside the quad. Then $\mathbb P(D_R(P))=0$ and
$$
              \mathbb P(S\ne\varnothing,\ D_R(S)^c)\longrightarrow0.
$$
In particular the total variation distance tends to one for the square.

Indeed, $\mathbb P(S=\varnothing)=(\mathbb E f)^2\to0$ for squares, by critical crossing symmetry in the limit (see [GPS §1.3](https://arxiv.org/pdf/0803.3750#page=6); for bonds use self-duality with the bounded lattice boundary shift, negligible by crossing stability). The empty set is an isolated point in the closed-set topology on a bounded compact window. We do **not** need $\mathbb P(P=\varnothing)$ to vanish; two disjoint open crossings already explain why one should not discard this atom casually. No continuum singularity is claimed for square bonds.

## 2. Local one-bit responses

Write $a(r)=\alpha_4(r)$ and $m(r)=r^2 a(r)$ as in the companion notes. Use the trivalent tiling and disks $H_r(z)$ from CAPACITY §§2–3, suppressing the center. Fix a large $L$ and consider an annulus $H_{Lr}\setminus H_r$ with its colors **fully specified**. All bits in $H_r$ are still free. If there are exactly four through interfaces, the influence of $H_r$ on an exterior crossing factors through a single monotone sign $g$ of its inside bits: the open versus closed terminal-pair state of CAPACITY §3 with the given annulus filled in. More explicitly, trace the four through curves inward, cut off the returning caps, use the four exposed chains as terminals, and leave every already specified annular cell at its observed value. Even if there are many additional connections within this annulus, only the one opposite-pair choice can vary as seen from its outside. It may be constant. For any collection of disjoint such patches, the crossing is a function of these signs and the remaining exterior data.

Let $B$ denote the bits in $H_{r/8}$. Call the annulus *eligible* if it has exactly four through curves and
$$
       \ell=\mathbb P(\Lambda_B(g))\ge h,                            \tag{18}
$$
where $h>0$ is fixed, the probability uses the free bits of $H_r$, and $\Lambda_B(g)$ means both values of $g$ are possible by changing bits in $B$. Eligibility depends only on the **annulus outside $H_r$**, not on the values of the free bits.

We need the following bulk estimates, uniform over eligible annuli. For $x,y$ within distance $r/100$ of the center,
$$
 \mathbb P(x\in P_g)\ge c_h a(r),\qquad
 \mathbb P(x,y\in P_g)\le C a(|x-y|) a(r),                           \tag{19}
$$
where $P_g$ denotes the pivotal bits for $g$. The upper bound is just the disjoint annuli inside the free disk, as for (6) of CAPACITY. For the lower bound, continue the inward exploration through the free annulus to $H_{r/3}$. On $\Lambda_B(g)$ the four interfaces from the outer annulus must continue through to $H_{r/3}$. Indeed each of the four alternating terminals must have access into the smaller disk: the two possible completions have opposite-color connections, and a connection entirely in the unchanged part would forbid one completion. Truncating the four arms at first access gives the four through interfaces between them. There cannot be more than four coming from the outer rim. The probability of poorly separated new tips, in the presence of four, is less than $h/2$ for a suitably small fixed separation threshold, by using only the fresh subannulus from $H_{r/2}$ to $H_{r/3}$ and the estimate in CAPACITY §3. Thus with probability at least $h/2$ the exploration itself gives four separated channels, without conditioning further on $\Lambda_B(g)$.

Now use the inward strip hookup of CAPACITY §3 on the terminal side of the exploration. It uses only the fresh region around $H_{r/3}$ and its exposed banks, well inside $H_r$. The four continued chains attach to the original terminals, since the inherited through curves have not paired off. Both bit states at $x$ can consequently be tested by the usual four alternating arms from $x$, with four prescribed straight end strips, at cost at most a fixed factor beyond $a(r)$. This gives (19). The same proof allows a fixed lattice-size central gadget near $x$ in place of a single pivotal bit, provided its four alternating exits admit the ordinary separated arm continuation at a fixed scale. No uniform separation assertion for arbitrary **fully exposed** boundary sites is needed here; (18) is what pays for the new inward exploration.

## 3. A hole in the spectrum of an eligible response

Let $s=r/\lambda$, $\lambda$ a sufficiently large fixed constant, with $s$ also sufficiently large. Under the spectral law of the **centered, variance-one** response $g^\circ=(g-\mathbb E g)/\sqrt{\operatorname{Var}g}$, we claim
$$
    \mathbb P(\varnothing\ne S_{g^\circ}\subset H_s)
                            \ge c_h \alpha_4(s,r)^2.                \tag{20}
$$
Constants throughout this estimate may depend on the eligibility threshold; they do not deteriorate with $\lambda$. No continuum exponent is used to prove (20).

Choose a small fixed $\rho>0$ and set $u=\rho s$. By (19), the expected number of pivotals of $g$ in the central $u/100$-ball is at least $c_h u^2 a(r)$. The second moment is at most $C u^2 a(r)m(u)$ by summing the two-point estimate. Thus
$$
     \mathbb P(P_g\text{ meets that ball})\ge c_h'\alpha_4(u,r).      \tag{21}
$$
Within $H_s$ perform the inward exploration of POLARS §4 from $H_s$ to $H_u$. A pivotal in that ball forces at least four through interfaces here and four alternating arms in the independent exterior annulus between scales $3s$ and $r/4$. The probability of six through interfaces together with those exterior arms is at most
$$
                  C \rho^{2+\theta}\alpha_4(s,r)
$$
by the six-arm estimate used in POLARS (10). This is smaller than one quarter of the lower bound in (21) for sufficiently small $\rho$, by CAPACITY (5). With this $\rho$ fixed, bad inner separation together with the exterior arms costs less than another quarter by taking the separation threshold small, using the same independence. Consequently
$$
 \mathbb P(\text{four good channels in the exploration, active for }g)
                                  \ge c_h''\alpha_4(s,r).           \tag{22}
$$
Activity means $g$ depends on the terminal-pair state, given the other bits. It is forced by the central pivotal when these channels are good.

To obtain the **square** of this gain in (20), put $b=\mathbb E[g\mid\omega_{H_s}]$. Condition within $H_s$ on the exploration data $J$, including return caps, but **not** the terminal-pair state. On good data, for every fixed completion $W$ of the bits in $H_r\setminus H_s$, the restriction of $g$ to the remaining bits is either constant or the same sign $T$ of that state. It cannot be the negative sign, by monotonicity and the fact that both states are possible. Thus on these data
$$
      b=\mathrm{constant}(J)+p(J) T,\qquad
       p(J)=\mathbb P_W(\text{active for }g\mid J).
$$
The law of $W$ is independent of the inside. Set $p=0$ for bad data. By POLARS §4 both states have conditional probability bounded below on good data, so
$$
         \operatorname{Var}(b)\ge c\mathbb E p(J)^2
                         \ge c(\mathbb E p(J))^2
                         \ge c_h\alpha_4(s,r)^2 .
$$
Parseval identifies the left side with the unnormalized spectral mass of nonempty supports inside $H_s$ for $g$. Centering and dividing by $\operatorname{Var}g\le1$ proves (20). In particular we have not conditioned the spectral sample on an adaptive exploration.

## 4. Many independent trials inside a Fourier restriction

We need trials in deterministic measured regions containing the **whole** annular gap, and conditional independence only after the correct mixture. Fix $e>0$. Take a compact bulk $K$ and $b_0>0$ so that except for probability at most $e$, on $S\ne\varnothing$ we have
$$
               S\subset RK,\qquad |S|\ge b_0 m(R).
$$
This is GPS (7.8) and Theorem 7.4, for all sufficiently large $R$. Constants in this section can depend on $e,K,Q$. Fix a large integer $n$ and use $r=R/n$; allow bounded rounding errors. Take a grid of squares of side $r/100$ covering $RK$, keeping just those that meet it. At each center place $H_r,H_{Lr}$ as before, rounding to a lattice translate. Every square lies inside its own $H_{r/8}$. Choose $n$ large compared with fixed $L$ and the bulk margin so all enlarged patches stay well in the bulk. Color the grid with $J=O(L^2)$ colors (the implied constant accommodates the small square size), making the outer patches of one color disjoint with margins. Define
$$
                         N=\frac{m(R)}{m(r)}
                            =n^2\,\frac{a(R)}{a(r)} .
$$
For **both** lattices $N\gtrsim n^\epsilon$ by (4) of POLARS. By (6) there, the sum of the squared occupancies $|S\cap I|^2$ of the grid squares has expectation at most $C m(R)m(r)$. Cauchy–Schwarz and Markov therefore show, except for a further probability $e$, that on the preceding size event at least $b_1 N$ grid squares are hit, for a fixed $b_1>0$.

For a given color let $D$ be the union of its deterministic $H_r$ bit sets, **not** including their $H_{Lr}\setminus H_r$ annuli. The following experiment gives exactly the marginal of $S\cap D$ ([GPS Lemma 2.1](https://arxiv.org/pdf/0803.3750#page=22)): sample all bits off $D$ by product measure, and use the spectral law on $D$ of the resulting restricted crossing sign. It has squared norm one. The eligible annuli are now determined. For each eligible index $i$, write $g_i^\circ$ for its standardized response. The restricted crossing depends on the corresponding interiors only through these independent signs. Expand it in the orthonormal product system with factors $1,g_i^\circ$ for each such interior, and ordinary Walsh characters on all leftover bits in $D$. Sampling squared coefficients selects a subset of participating eligible indices and a leftover support. For each participating $i$, sample independently the spectral law of $g_i^\circ$, putting no points in nonparticipating eligible interiors. This gives the exact restriction experiment: each local centered support is nonempty, so the Walsh expansions coming from different selected subsets and leftover supports have disjoint supports. This proves the independence needed for simultaneous trials, without claiming independence conditional on the exterior **spectral** set.

We must ensure many participating eligible indices. In this experiment for each grid square $I$ of the given color,
$$
 \mathbb P(I\text{ hit but patch ineligible})
     \ \le\ C\big[L^{-2-\theta}+h\alpha_4(r,Lr)\big]
                          \frac{a(R)}{a(Lr)} .                       \tag{23}
$$
Indeed a spectral hit of $I$ has probability at most the ordinary probability of possible influence of its bits: condition on all other bits of the restricted function and use the variance bound by one (or GPS Lemma 2.1 again). This applies jointly with any ineligibility event fixed by the revealed exterior. In the ordinary product experiment, influence in $I$ requires four through curves in the patch annulus and four arms beyond it to bulk distance, taking an exterior annulus disjoint from the patch. Six or more through curves cost $O(L^{-2-\theta})$. With exactly four, failure of (18) allows conditional probability less than $h$ of influence, and the four annular arms themselves cost $O(\alpha_4(r,Lr))$. This proves (23), integrating over all remaining interiors. In particular exterior arms used here need not be measurable in the initial restriction experiment.

To sum (23) across colors, augment a **single** spectral sample by drawing for each color the exterior of its restriction experiment conditionally on the observed subset $S\cap D$, using the posterior of that finite experiment. These auxiliary choices can be independent given $S$. Each color therefore has precisely the required marginal; no independence between colors is needed. There are at most $C n^2$ grid squares. By quasi-multiplicativity and (5) of CAPACITY, the expected total number of hits in ineligible squares is bounded by
$$
                         C (L^{-\theta-\epsilon}+h)N .
$$
Take first $L$ sufficiently large and next $h$ sufficiently small that, except for probability $e$, at most $b_1 N/2$ are lost. This choice precedes that of $n$. An eligible square hit entails participation. Thus except for total error $3e$, on nonemptiness some color has at least $b_2 N$ participating eligible patches, where $b_2=b_1/(2J)$.

If each such centered local spectrum has a success probability at least $q$, a binomial lower-tail estimate shows that, except for an additional probability at most
$$
                        J\exp(-c q b_2 N),                           \tag{24}
$$
on the preceding event there are at least $q b_2 N/2$ successes. Apply the estimate to each color in its own marginal, conditional on its exterior and selected subset, **not** on the grid occupation event. Then take the union bound on the event of many participants but too few successes. This is why the posterior augmentation causes no conditioning loss.

## 5. The continuum test for triangular sites

Take $s=r/\lambda$ and use (20). For fixed $n,\lambda$ and all large $R$, the arm ratio theorem [GPS, *Pivotal, cluster and interface measures*, Proposition 4.9](https://arxiv.org/pdf/1008.1378#page=57) and quasi-multiplicativity give
$$
             N\asymp n^{3/4},\qquad \alpha_4(s,r)\asymp\lambda^{-5/4} ,
$$
with the comparison constants independent of $n,\lambda$ (the lower cutoff on $R$ need not be uniform). In fixed coordinates count grid centers at which a set has a point in the disk of radius $3/(n\lambda)$ but none in the annulus between this disk and radius $1/(3n)$. Use the **unrounded** centers; call the count $Z$. End circles may be assigned either way. For fixed sufficiently large $\lambda$ and then $n$ sufficiently large, a success in (20) contributes such a center for $S/R$: the small disk contains the entire $H_s$ after rescaling, and the larger disk is strictly within the rescaled $H_r$. Thus for some $c_e>0$ independent of $\lambda,n$, by §4,
$$
 \mathbb P\left(S\ne\varnothing,\
             Z(S/R)< c_e n^{3/4}\lambda^{-5/2}\right)\le 4e            \tag{25}
$$
for sufficiently large $R$. Here $n$ can be chosen to make (24) as small as desired after fixing $\lambda$.

For comparison we give the six-arm implication for pivotals; see also GPS Remark 4.6. Suppose a counted disk contains a pivotal $x$ of an **open** crossing. Every open crossing uses $x$. In the annulus between radii $4s$ and $r/4$ about this center (lattice units), no site is pivotal. Take the open graph with $x$ removed. The portions reachable from west and from east are disjoint, for otherwise the crossing would avoid $x$. In the annulus the west-reachable subgraph has at least two vertex-disjoint crossings between its two rims: removing any single annular site still leaves an open crossing of the quad, which necessarily uses $x$ and whose portion from west before reaching $x$ supplies an annular crossing avoiding that site. Apply Menger's theorem including the first and last vertices of the annular crossing, using inner and outer vertex layers at the two radii. Equivalently add source and sink adjacent to those layers, and apply the vertex cut criterion. Use a bounded rounding margin so all such sites lie in the empty annulus. The same holds on the east side. These two subgraphs are defined by reachability in the quad, not by connectivity through its exterior. Paths suffice here: in a finite polygonal tiled quad use the adjacency graph of the pieces of cells clipped by the quad, which in the bulk is the usual site graph. After flipping $x$ a complementary closed crossing gives two disjoint closed arms, by taking a simple path through the changed site. All annular colors are unchanged by the flip. Thus there are six disjoint arms of both colors. The argument with colors interchanged applies when the crossing sign is negative.

For precision about boundary conventions in this argument, every actual failure of the open crossing in a polygonal quad has a complementary crossing through the open complement of the union of open tiles, by planar duality for a finite polygonal complex. Such a crossing blocks the open crossing. Use this strict closed-color witness when the crossing sign is negative; its reachability graph uses the connected pieces of the open complement, with edges through common-edge interiors in the bulk. On changing one nonpivotal closed bit to open there is still such a crossing, a subset of the original allowed region, and it must visit the tile of $x$ since flipping $x$ makes the open crossing possible. In the bulk the triangular-site trivalence allows routing by centers with no vertex shortcuts. These conventions only matter at the far boundary, since all counted annuli lie strictly in the bulk. The conclusion requires no specified circular color order of the six arms.

Consequently
$$
          \mathbb E Z(P/R)
               \le C_e n^{3/4}\lambda^{-35/12+o(1)}.                 \tag{26}
$$
Indeed each center requires in addition four arms from distance $r$ to a fixed bulk distance, independent of the six inner arms. Sum over $O(n^2)$ centers and use the triangular **polychromatic** six-arm exponent, as reviewed in [GPS §2.2 and Remark 4.6](https://arxiv.org/pdf/0803.3750#page=19), including comparability of color orders. The $o(1)$ in the exponent tends to zero as $\lambda\to\infty$, with scales in the lattice regime.

For each $e$ choose $\lambda$ so large that by (26) the probability for $P$ of reaching the threshold of (25) is below $e$, using $35/12>5/2$. Then choose $n$ for (25). The event of reaching the threshold is a continuity event at both limiting laws. To see this, neither law hits a fixed circle in the bulk. For either discrete sample the probability of hitting a fixed open disk of small radius $t$ there after scaling is at most $C t^{1+\epsilon}$ in the limit superior by the four-arm bound and CAPACITY (5), using (11) of CAPACITY for $S$. The same bound holds for the open disk in a weak limit by portmanteau. Cover a circle by $O(1/t)$ such disks. Off all boundary circles the hit and gap tests are locally constant in the closed-set topology. Thus (25) and the pivotal upper bound hold in the limit, uniformly over subsequential pivotal limits. Take a summable sequence of $e$ tending to zero. The Borel set of nonempty samples meeting all but finitely many of the resulting thresholds carries every nonempty spectral sample up to a null set, and has zero mass under every limiting pivotal law by Borel–Cantelli. This proves the continuum assertion.

## 6. Square bonds: an elementary plaquette

For an elementary interior square, all four boundary bonds cannot be pivotal. In the open sign all would be open and required in every open crossing, impossible because they form a cycle (any one can be bypassed). In the closed sign all would be closed, and the four dual edges would all be needed on a simple dual crossing; they form a star at the center of the face, also impossible. The strict complementary crossing convention of §5 gives the same argument near the boundary, since the tested plaquette is in the bulk and a closed crossing there routes through dual edges.

Consider an eligible response $g$ for square bonds. For any plaquette in the central $r/200$-ball, let $F$ be its four edges. We claim that
$$
                       \mathbb P(F\subset S_g)\ge c_h a(r).          \tag{27}
$$
Condition on all other edges. With probability at least $c_h' a(r)$ the four-edge restriction, with the open state as success, is exactly
$$
                    (e_1\land e_2)\lor(e_3\land e_4),
$$
where the two pairs are the two routes between opposite corners. To check the gadget, label the four vertices $A=(0,0)$, $B=(1,0)$, $C=(1,1)$, $D=(0,1)$ translated to the face. Send open horizontal leads west from $A$ and east from $C$, the latter on the row one step higher. Keep other nearby nontested edges closed. In the dual graph the neighbors north and west of the face center are joined round $D$, and the neighbors south and east are joined round $B$. Run closed dual leads from north and south vertically outward at horizontal coordinate $1/2$. If neither open route succeeds, a closed bond on each of $ADC$ and $ABC$ joins the two dual leads through the face center. Thus the four leads decide the state for **every** filling of the four bits, once connected to the respective terminal chains. In a fixed square neighborhood these four paths have separated exits and cost a fixed positive probability. Continue them as in (19), using only other bits and the unqueried annulus after the inward exploration. This proves the restriction claim. The full four-edge coefficient of the sign of this function has absolute value $1/8$, by expanding the product of the two conjunctions on $0,1$ inputs. Apply the Fourier restriction identity to $F$ to obtain (27).

There are order $r^2$ such plaquettes. For the uncentered sign the expected number of fully included plaquettes is therefore at least $c_h m(r)$. Its second moment is at most $C m(r)^2$: select for example the bottom bond of each face and apply GPS (2.12)–(2.13) and (19), summing the distance shells as in (6) of POLARS. Hence at least one occurs with probability bounded below by a positive constant depending only on the eligibility threshold. This remains true for the centered standardized spectrum since nonempty spectral probabilities are divided by $\operatorname{Var}g\le1$. Apply §4 with this success and take $n$ large enough for (24) to be below $e$. For all sufficiently large $R$ the faces tested are more than 10 from the boundary, and the probability of a nonempty spectral sample with no such face is at most $4e$. Let $e$ decrease to zero. This proves the bond assertion.
