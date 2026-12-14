# Occupancy and entropy on arbitrary quads

Research companion to [MEAN](MEAN.md), not a separate problem count. [Yitzchak Shmalo, *Entropy and singularity of spectral and pivotal sets in planar percolation*, Theorems 1.1–1.2 and §§2–6](https://arxiv.org/pdf/2609.15388#page=2) already gives the entropy and resolution conclusions for rectangles, including a broader near-critical triangular regime. We use the same refinement and guard principles. The extension here is to arbitrary fixed Jordan quads at criticality, by a block form of the rough-boundary argument in MEAN.

Use the notation and both lattices of MEAN. Write $Z_u(A)$ for the set of half-open squares of a coordinate grid of mesh $u$ containing at least one bit center of $A$; grids of successive doubled meshes are nested. For some $c_Q>0$, all sufficiently large $R$, $1\le u\le c_Q R$ and $A=S$ or $P$,
$$
                 H(Z_u(A))\asymp_Q\mathbb E|Z_u(A)|
                         \asymp_Q m(R)/m(u),
                 \qquad H(A)\asymp_Q m(R).
$$
Here $H$ denotes Shannon entropy in bits. We avoid any assertion of a uniform entropy lower bound at the coarsest resolutions.

## 1. Upper bounds

For a grid square with bit set $B$ let $\Lambda_B$ be the event that **some** two fillings of these bits with the given exterior give different crossing signs. Then
$$
 \mathbb P(P\cap B\ne\varnothing)\le\mathbb P(\Lambda_B),\qquad
 \mathbb P(S\cap B\ne\varnothing)
   =\mathbb E\,\operatorname{Var}(f\mid\omega_{B^c})\le\mathbb P(\Lambda_B).
$$
The identity is Parseval for the sign; a conditional variance is at most one and vanishes off $\Lambda_B$. No equality of a switching probability and a pivotal-hit probability is used.

We bound the **sum** of the switching probabilities. Apply the exact simultaneous polygonal approximation of MEAN §7. On $\Lambda_B$ draw the transverse open and closed crosscuts of MEAN §2 for the all-white and all-black fillings, possible by monotonicity. All their intersections, odd in total, lie within distance $2u$ in maximum norm from the square center $x$. In MEAN §§5–6 use the same dyadic assignment with $s_0$ replaced by the smallest dyadic number at least $2^9 u$.

Here are the changes in detail. First, if $s>s_0$ we need four alternating arms from radius $4u$ to $s/10$ around $x$, at cost at most $C\alpha_4(u,s)$. Indeed only squares with a bit tile meeting the disk matter, so $x$ is interior in this case. The smaller disk about $x$ is wholly inside the quad. Follow the two tails of each crosscut from their four distinct boundary ends to first contact with that smaller disk. They are disjoint outside it, with the two colors unchanged by any filling, and the order at the inner rim is alternating by the cyclic order of disjoint crossings of the doubly connected region. This gives the indicated arms, with harmless fixed-factor margins. At $s=s_0$ the trivial cost is bounded by a constant times $\alpha_4(u,s)$.

Second, all intersections lie deep in $B_{s/4}(q)$ for a nearest fine center $q$, and from each there is geometric access to the disk boundary within $3s$. The nested odd-component selection, odd passage to the artificial rim, and the prohibition of a path from $W$ to its terminal missing $B_q=B_{16s}(q)$ are unchanged. In particular all the tiles that could have changed lie inside $B_{s/4}(q)$, and the passage after its last exit from $B_{s/2}(q)$ still witnesses the exterior-to-inner-test event $G_q$ of MEAN §5. The inner arm test uses disjoint bits from $G_q$. The Harris circuit comparison there and the ordered gates of §6 apply verbatim: no changed tile can enter a gate annulus. This reasoning uses no path through the interior of the switching region in the original random filling.

Third, the number of grid squares assigned to each fine center is $O((s/u)^2)$. Thus for $As\le T$, using the constants $A=2^{20}$ and $T\asymp_Q R$ of MEAN, each dyadic $s,t$ contributes at most
$$
            C_{Q,\epsilon}(s/u)^2\alpha_4(u,s)(t/s)^\epsilon
            \le C'_{Q,\epsilon}\frac{m(s)}{m(u)}(t/s)^\epsilon.
$$
This includes the two-side case. For the remaining $s>T/A$ use the bulk arm bound and $O_Q((R/u)^2)$ squares if $s_0\le T/A$, and otherwise the number of squares is itself bounded. As in MEAN, summing with $\epsilon<\kappa$ from MEAN (1) gives $O_Q(m(R)/m(u))$; one may always use the trivial constant bound for $u$ comparable to $R$.

The entropy upper bound follows by revealing an occupancy mask at scale comparable to $R$, then paying at most four bits per occupied parent to specify its occupied children. The expectations just proved sum over those dyadic resolutions to $O_Q(m(R)/m(u))$ by MEAN (1). At unit resolution the exact occupied bits within each occupied square cost a further bounded number of bits per square.

## 2. Bulk lower bounds

Fix a positive-area square patch strictly in the bulk, as in MEAN §1. Inside it choose $\gtrsim_Q(R/u)^2$ grid cells far enough apart that each is surrounded by a disjoint guard annulus, say from radius $10u$ to $40u$ about its center, wholly inside the patch. This is possible for $u\le c_QR$ with $c_Q$ sufficiently small. For bounded $u$ we may instead select such a family of cells each containing a bit in the patch by first choosing separated lattice bits.

Each selected cell has hit probability at least $c_Q\alpha_4(u,R)$ for either sample. Indeed for $X=|A\cap B|$ the bulk estimates [CAPACITY §1](CAPACITY.md) give
$$
              \mathbb E X\gtrsim_Q u^2a(R),\qquad
              \mathbb E X^2\lesssim_Q u^2a(R)m(u).
$$
For the second estimate one sums the pair bound $Ca(R)a(d)$ at separations $d\le 2u$ by dyadic shells, using MEAN (1); the diagonal is included. The hit bound follows by Cauchy–Schwarz and quasi-multiplicativity. This proves the required lower bound for the expected number of selected hits.

For a deterministic subfamily of $k$ selected cells the probability that **all** are hit is at most $(1-c)^k$ with $c>0$. A surrounding white circuit is a guard: it makes the crossing independent of that cell's bits under all other fillings, by rerouting any passage that reaches the cell along the circuit. The guard events are independent, supported off all selected cells, and have probabilities at least $c$ by RSW. This proves the assertion for $P$. For $S$, write $E_B$ for the orthogonal projection averaging the bits in the cell. The all-hit probability is
$$
                   \left\|\prod_B(I-E_B)f\right\|_2^2 .
$$
Each projection difference commutes with multiplication by the indicator that every guard fails. The product annihilates $f$ on the complementary event, by taking a guarding cell's difference first. Its norm squared is therefore at most the squared norm of $f$ restricted to failure of all guards, proving the same assertion.

Any particular mask with $k$ selected hits thus costs at least $k\log_2(1/(1-c))$ bits of self-information. Taking expectations proves the entropy lower bound. Finally $Z_1(A)$ is determined by $A$ and $m(1)\asymp1$, completing the proof.
