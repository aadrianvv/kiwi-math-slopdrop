# The infinite-volume FA-1f relaxation constant

This proposed strengthening combines the local test of [INFINITE.md](INFINITE.md) with the finite-volume gap limit of [PROFILE.md](PROFILE.md), including the warm-start estimates from [PROOF.md](PROOF.md). The local test already suffices for [Hartarsky–Toninelli, Conjecture 4.3](https://arxiv.org/pdf/2412.13634#page=39) using the prior upper order for relaxation. Here we prove the matching **constant**, and the transient-dimension constants.

Use the infinite-volume convention of [INFINITE.md](INFINITE.md), with $d\ge2$, particle parameter $q$, and refresh rate $c_j$ given $j$ particle neighbors ($c_0=0,c_1=1,0<c_j\le j$ fixed). Put $F_q=\log(1/q)$ in dimension two and $F_q=1$ otherwise. Write $e_2=2\pi$; for $d\ge3$ let $e_d$ be the half-capacity in (P1) of [PROFILE.md](PROFILE.md). Then
$$
                  \boxed{\displaystyle
       \operatorname{gap}_{\mathbb Z^d}(q)\sim e_d\,q^2/F_q .}           \tag{C1}
$$
Thus in the ordinary planar model with unit facilitated rates,
$T_{\rm rel}\sim (2\pi)^{-1}q^{-2}\log(1/q)$. The gap upper bound is (I1) of [INFINITE.md](INFINITE.md). For the reverse inequality it matters that the comparison costs in the successive large-block limit go to **one**.

## 1. Reflecting finite rectangles

Here and below a rectangle is an axis-aligned lattice box in dimension $d$, with no wrapping. Neighbors in a finite box are **only** those inside, and we condition on a nonempty particle set. Suppose $N$ is its volume, all side lengths are comparable to $L=N^{1/d}$ with fixed comparison constants, and $qN\to c\in(0,\infty)$. Write $F_N=\log N$ in $d=2$ and 1 otherwise. We need
$$
          \frac{F_q}{q^2}\operatorname{gap}_{\rm box}(q)
                          \longrightarrow \frac{\lambda(c)}{c},         \tag{C2}
$$
where $\lambda(c)$ is the gap of (P2), the birth–death chain with rates $e_d c k$ upward and $e_d k(k-1)$ downward. We detail the extension from tori; simply making a periodic identification would not give the required lower bound.

All uses of $p=c/N$ in the two finite proofs allow $p=q$ with $Nq\to c$: the estimates take constants uniform for $Nq$ in a compact positive interval, and the fixed-sector weights use the limiting $c$. The common scaling in walk time remains $NF_N$; physical time is $NF_N/q$. For rectangular geometry the following are the changes.

### 1.1. Single-wire estimates

Until a special attempt a monomer makes a dimer along each available edge at rate one. The dimer resolves at rate $2/r$, $r=q/(1-q)$, choosing either endpoint with equal probability; its extra killing rate (additional birth attempt) is bounded by $2(2d-1)$. It is no longer constant over positions. We verify the heat and survival estimates of [PROOF.md, §2](PROOF.md) including uniformity over starts.

First ignore killing. Use operational time counting only monomer time, and run the reflecting nearest-neighbor walk with proposal rate one per available direction and acceptance $1/2$. At every proposal, including one that will return to the same site, insert an independent exponential delay of rate $2/r$ during which the corresponding dimer is present. The operational walk has generator $1/2$ times the graph Laplacian, and is the coordinatewise folding of the lattice walk: in an interval of length $a$ fold the cycle of length $2a$ onto $1,\ldots,a,a,\ldots,1$. Thus the upper bound $C((1+t)^{-d/2}+1/N)$ and lower bound $c_R/\min(t^{d/2},N)$ within distance $R\sqrt t$ for large $t$ follow from the periodic heat estimates. In detail, the covering product of cycles has bounded aspect ratios and $2^d$ lifts per site; for the lower bound choose a nearest lift. The periodic estimates follow from the same Fourier sum and local central limit theorem as in [PROOF.md, §2](PROOF.md), or from Poissonizing the ordinary simple walk, using a lazy representation to remove parity.

For $t\le C_0 N$ the total inserted delay through operational time $t$ is dominated by a sum of $\operatorname{Pois}(2dt)$ independent exponentials of rate $2/r$. Thus for a fixed sufficiently large $B$
$$
                 \mathbb P(\text{total delay}>B)
                      \le \exp(2dt-B/r)\le e^{-a_0 N}
$$
with $a_0>0$. No independence between the trace position and the proposal count is needed. For $t\ge 2B$, if this delay is at most $B$, being at $y$ in physical wire time (walk units) implies the trace visits $y$ or a neighbor in $[t-B,t]$. By the trace heat bound the probability of such a visit is at most $C_B((1+t)^{-d/2}+1/N)$: include the starting point and integrate the bounded incoming jump rates from neighbors. This gives the upper estimate, also for dimers; for bounded times enlarge constants. From an initial dimer condition on its first resolution. The probability of being a dimer at $t$ is bounded by $Cr+\exp(-2t/r)$, with no exponential term from a monomer, by the rate bound for entering a dimer.

For a lower bound require the trace at $y$ at time $t-B$, with no further proposals until $t$. This has probability at least the corresponding trace kernel times $e^{-2d B}$. Subtract the exponentially small error above; the delayed wire ends at $y$ as a monomer. On the retained event the weight for no extra killing is at least $\exp(-2(2d-1)B)$. This proves the pointwise lower estimate for the times used in (5) of [PROOF.md](PROOF.md), increasing the fixed minimum block length as needed. The same no-proposal argument summed over $y$ gives uniform terminal survival, also immediate for shorter bounded times by forbidding any move. These arguments prove all the wire estimates without conditioning on how many proposals occurred at the boundary.

### 1.2. Drift and warming at a boundary

The estimates of [PROOF.md, §§1,3–6](PROOF.md) use bounded degree, the absence of triangles, the isolated-star drop, the heat estimates, the partition into boxes and (in dimension two) short-time recurrence. The degree upper bounds and the positive conditional probabilities for a drop on a shared isolated trial remain uniform; missing directions make no changes to the definition of a trial along an available edge. The count of boxes of diameter $O(\sqrt s)$ is still $O_d(N/\min(s^{d/2},N))$, with constants for the aspect ratios. There is one additional recurrence check for §4.2 there:

In the instantaneous-resolution experiment for two monomers, add null proposals in unavailable directions, using $2d$ proposal slots per monomer. At distance two inside the rectangle there is at least one common neighbor, so the favorable merger probability per proposal has a fixed lower bound. Starting at distance three, until next reaching distance two the motions are independent reflected lazy walks, interleaving the two choices of walker uniformly. Lift their starts on the same coordinate sheet to lattice points at distance three. Folding is nonexpansive in graph distance, so the time to distance at most two in the box is bounded by that for the lattice lifts. The latter relative walk is lazy simple planar walk. Thus the logarithmic return tail used in §4.2 applies without change, and the fast holding-time and interference errors have the same upper bounds. This proves the drift estimates also in two-dimensional reflecting boxes. In particular (P14) and the warm-subprobability construction of [PROFILE.md, §6](PROFILE.md) hold, using heat times $L^2$ in $d\ge3$ and $N+1$ in $d=2$.

### 1.3. Sector convergence and absence of slow boundary modes

For (P5) choose nearest-neighbor transposition paths in fixed coordinate order. The load through any edge over all ordered site pairs is $O_d(NL)$: in the coordinate of motion there are at most $O(L^2)$ start/end choices, and in every other coordinate one endpoint coordinate is fixed. Thus the same fixed-sector variance bound holds. In (P8) restrict also to anchors farther than $2R$ from the boundary. There remain $(1-o(1))N\binom{N-1}{k-1}$ choices, so the multiplicity and sector-mean estimates in (P9) hold. All displacement cubes used there are actual lattice cubes. In the recovery test use ordinary displacements without wrapping, bounding the sums above by all lattice displacements as before. The uniform count of sites in a ball is bounded by the same constant times its radius to power $d$; the exceptional-edge and wedge estimates are unchanged. In particular no transition required for the upper estimate is gained at a face.

These are all geometric inputs to [PROFILE.md, §§2–6](PROFILE.md). They give the same scaled semigroup compression and the same **uniform** worst-start total variation limit. As in §7 there, recovery gives the gap limsup and the uniform curve at large scaled times gives the gap liminf by testing a maximizing eigenfunction. This last step rules out modes on rare configurations, for which convergence only on bounded sector functions would not suffice. We obtain $(NF_N/q)\operatorname{gap}_{\rm box}\to\lambda(c)$, which is (C2) since $qN\to c$ and $F_N/F_q\to1$.

## 2. Large mean in the count chain

We need only
$$
                         \liminf_{c\to\infty}\lambda(c)/c\ge e_d.         \tag{C3}
$$
Divide the generator by $e_d$; write $\ell_k=ck$, $d_k=k(k-1)$. Reflect at an upper ceiling $n\ge2$ by setting $\ell_n=0$. For the positive weights
$$
                   h_1=\sqrt c,\qquad h_k=\frac1{k(k-1)}\quad(k\ge2)
$$
the negative generator on first differences has the following row quotients on $h$, for $1\le k<n$:
$$
 \ell_k+d_{k+1}-\ell_{k+1}\frac{h_{k+1}}{h_k}
                         -d_k\frac{h_{k-1}}{h_k}.                       \tag{C4}
$$
Omit the absent terms. Indeed subtract the two neighboring generator equations for $f$ at $k+1,k$ and group differences $f(k+1)-f(k)$. At the edge maximizing $|f(k+1)-f(k)|/h_k$ for a nonconstant eigenfunction, its eigenvalue for the negative generator is at least this quotient. Without the upper reflection these quotients are $c+2-\sqrt c$, $c+6-4\sqrt c$, and $c-2k/(k-2)$ for $k\ge3$; reflection only increases the last applicable quotient. The finite gap is therefore at least $c-4\sqrt c-6$. Apply the finite Poincaré inequality to finitely supported functions and let the ceiling tend to infinity; the truncated reversible weights converge to $\rho$ and the energies converge. The finite-support density of [PROFILE.md, §5](PROFILE.md) proves (C3).

## 3. A high-probability constraint with cost tending to one

We give the product estimate used for the infinite-volume passage. On a line of independent blocks let $E_i$ denote averaging in block $i$, and $C_i$ the indicator of a good event of probability $1-\epsilon$ in block $i+1$ only. For a function of finitely many blocks, when $1-\epsilon-\sqrt\epsilon>0$,
$$
 \operatorname{Var}(f)
 \le \frac{1-\epsilon}{(1-\epsilon-\sqrt\epsilon)^2}
                    \sum_i\mathbb E[C_i\operatorname{Var}_i(f)].         \tag{C5}
$$
Use martingale differences $\Delta_i=E_{>i}(I-E_i)f$, with a spare block after the last relevant one. Then
$$
 E_{>i}[C_i(I-E_i)f]=(1-\epsilon)\Delta_i
                 -E_{i+1}[(1-C_i)(I-E_i)\Delta_{i+1}].
$$
This follows by expanding in the martingale differences; later terms vanish on integrating their last block. The two indicated averages have $L^2$ norms bounded respectively by $\sqrt{1-\epsilon}\|\sqrt{C_i}(I-E_i)f\|_2$ and $\sqrt\epsilon\|\Delta_{i+1}\|_2$. Apply the triangle inequality in the square sum over $i$. This proves (C5). By ordinary tensorization over parallel lines of blocks it holds also on a product grid with $i+1$ denoting the next block along a chosen axis.

## 4. Block comparison with no fixed factor loss

Fix a large mean parameter $a$, and $0<\theta<1$. Partition the lattice into disjoint cubes of side $l=\lfloor(a/q)^{1/d}\rfloor$. For each cube $B$, attach the adjacent slab $H$ of width $w=\lfloor\theta l\rfloor$ and full transverse width in the next cube in direction one. The enlarged box $D=B\cup H$ has volume $(l+w)l^{d-1}$ and the good event is a particle in $H$, with failure probability $\epsilon=(1-q)^{w l^{d-1}}\to e^{-\theta a}$. Use parameters with $\epsilon$ sufficiently small. For each finite-support observable apply (C5) on the grid. With sites outside $D$ fixed, total variance after conditioning on $D$ nonempty gives
$$
 \mathbb E_D[\mathbf1_{\{H\ne\varnothing\}}\operatorname{Var}_B(f)]
     \le \mathbb P_D(D\ne\varnothing)
                       \operatorname{Var}_D(f\mid D\ne\varnothing),    \tag{C6}
$$
where nonempty means containing particles. Indeed, conditional on a nonempty halo, the original block retains its full product law. Apply the reflecting-box Poincaré inequality on the right. Multiplication by the displayed probability cancels the conditioning in the energy, because every transition of positive rate has both configurations nonempty.

For internal sites of $D$ the resulting energy contribution is the infinite-volume site energy. At a boundary site it is bounded above by $C_*$ times the full site energy, where $C_*=\max(1,\max_{1\le i\le j\le 2d} c_i/c_j)$. In particular this comparison needs no monotonicity of the rates. Average (C5)–(C6) over the $l^d$ shifts of the grid. Each site is counted on average $1+w/l$ times, and its additional boundary multiplicity is $O_d(1/l)$. Consequently
$$
 \operatorname{gap}_{\mathbb Z^d}(q)
 \ge \frac{(1-\epsilon-\sqrt\epsilon)^2}{1-\epsilon}
          \frac{\operatorname{gap}_{D}(q)}
               {1+w/l+O_d(C_*/l)} .                                  \tag{C7}
$$
The test functions here are arbitrary local functions, not ones restricted to a single grid.

Multiply by $F_q/q^2$ and let $q\downarrow0$ at fixed $a,\theta$. The finite-box factor converges by (C2) with $c=(1+\theta)a$. Then take $a\to\infty$ with $\theta=a^{-1/2}$, so the halo failure probability tends to zero and the overlap cost tends to one. By (C3) the liminf is at least $e_d$. Together with [INFINITE.md](INFINITE.md) this proves (C1).
