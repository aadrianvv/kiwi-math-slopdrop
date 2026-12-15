# The low-density mixing profile and relaxation constant on tori

This is a proposed strengthening of the order bounds in [PROOF.md](PROOF.md). In addition to those bounds we use its drift and clock estimates. We determine a limiting worst-start total variation curve by a one-dimensional chain. In two dimensions the coefficient comes from a planar electrical capacity; the details of the two-neighbor facilitation rate disappear from its leading term.

## 1. Result and scales

Use the same torus of volume $N=L^d$, $d\ge2$, parameter $p=c/N$, $0<c<\infty$ fixed, and rates $c_j$ as in [PROOF.md](PROOF.md). Recall $c_1=1$, $0<c_j\le j$ for $j\ge2$. Let $r=p/(1-p)$ and let $F=1$ in $d\ge3$, $F=\log N$ in $d=2$. We work mostly with the continuous process, in **walk time** with birth and death rates $c_j,c_j/r$. Write $S_N(t)$ for its transition operator at walk time $t N F$. This is physical time $t N^2 F/c$.

Let $\mathcal E=\{z\in\mathbb Z^d:|z|_1\ge2\}$, $\nu(z)$ the number of common nearest neighbors of $0,z$, and $b=2c_2/(2+c_2)$. For $d\ge3$ put
$$
 2 e_d=\inf_{g=1\ \text{off a finite set}}
 \left\{\sum_{\{z,z'\}\subset\mathcal E:\,z\sim z'}(g(z)-g(z'))^2+
                       b\sum_{z\in\mathcal E}\nu(z)g(z)^2\right\}.       \tag{P1}
$$
The first sum counts unordered edges once. Set $e_2=2\pi$.

Let $S(t)$ be the continuous birth–death chain on the positive integers with generator $Q$ specified by
$$
 q(k,k+1)=e_d c k,\qquad q(k,k-1)=e_d k(k-1).                          \tag{P2}
$$
It is nonexplosive by domination of births by a linear birth process. Its reversible law is
$$
                    \rho_k=\frac{c^k}{k!(e^c-1)},\qquad k\ge1.
$$
Write $\pi_N$ for product Bernoulli($p$) on the torus conditioned nonempty. Define
$$
 D(t)=\sup_{k\ge1}\|S(t)(k,\cdot)-\rho\|_{\rm TV},\qquad
 \lambda=\operatorname{gap}(-Q).
$$

**Theorem.** For every $t>0$,
$$
 \max_A\|S_N(t)(A,\cdot)-\pi_N\|_{\rm TV}\longrightarrow D(t).           \tag{P3}
$$
For the discrete chain of Pillai and Smith ($c_j=1$ for $j\ge1$), the same holds at $\lfloor tN^3 F/c\rfloor$ steps. The curve $D$ is continuous and strictly decreasing from 1 to 0, so for any fixed $0<\epsilon<1$ the corresponding worst-start mixing times divided by $N^2F/c$ (continuous physical time) and $N^3F/c$ (discrete steps) converge to $D^{-1}(\epsilon)$. The spectral gaps multiplied by those same time scales converge to $\lambda>0$.

This is not a pathwise assertion about every microscopic birth or the unsmoothed count process. In particular numerous birth–death excursions need not survive to a single macroscopic observation.

### The coefficient in transient dimensions

For clarity, (P1) is positive and computable by finite Dirichlet problems. Impose $g=1$ outside increasing cubes. The minimizer on $\mathcal E$ is the probability of reaching the exterior before killing for the walk of unit rate to each neighbor in $\mathcal E$, killed at rate $b\nu$. This follows from the linear equations. Test the equations against $1-g$ to see that the minimized sum equals $b\sum_z\nu(z)g(z)$. The probabilities decrease to escape probabilities, since an unkilled path cannot stay in a finite box forever. The latter are positive by transience away from a finite set. This proves the assertions. Equivalently, putting $\alpha=b/2$, the same walk may have trials at rate $2\nu$ at which it dies with probability $\alpha$ and otherwise stays put. The coefficient is $\alpha$ times the sum of the resulting escape probabilities weighted by $\nu$.

## 2. Collapse of bounded observables

Define the scaled Dirichlet form $E_N$ by the generator of $S_N$. In birth-edge notation,
$$
 E_N(f)=N F \xi_N\sum_{A\ne\varnothing} r^{|A|}
            \sum_{y\notin A} c_{j(A,y)}(f(A+y)-f(A))^2,\quad
 \xi_N=\frac{(1-p)^N}{1-(1-p)^N},                                   \tag{P4}
$$
where $j(A,y)$ is the number of occupied neighbors and $A+y=A\cup\{y\}$. These are undirected edges counted on their birth side. The weights $\pi_N(|A|=k)$ converge for each $k$ to $\rho_k$.

For fixed $k$,
$$
 \operatorname{Var}_{\pi_N}(f\mid |A|=k)\le C_k \frac{L^2}{NF} E_N(f).  \tag{P5}
$$
We include details of this exclusion comparison. Under uniform $k$-sets, variance is bounded by $C_k/N$ times the sum over all site pairs $x,y$ of the mean squared change under transposition. Indeed join two independent uniform sets by matching their differences uniformly and swapping in random order. There are at most $k$ steps; conditioned on the number of changes, each intermediate set with its designated next occupied and vacant sites is uniform by permutation symmetry. Apply Cauchy–Schwarz along this path. To realize transposition of two sites use a shortest torus path and adjacent swaps down it and back (omitting the last swap on return). Choose paths by translation of one path per displacement. The length is $O(L)$ and each nearest-neighbor edge is used at most $C N L$ times over all site pairs by translation. Uniform sets stay uniform under each fixed permutation, so the variance is at most $C_k L^2$ times the sum over nearest-neighbor swaps of mean squared changes. Each nontrivial swap uses the birth of the vacant neighbor, then deletion of the old site. Both edges of (P4) have unscaled weight at least $\xi_N r^k\min_{j\ge1}c_j$, each used with bounded multiplicity. Divide by the sector mass, bounded below for fixed $k$, to obtain (P5).

A uniformly bounded sequence $f_N$ with bounded $E_N$ therefore has a subsequence converging in the following sense to some bounded $u$ on the positive integers:
$$
               \|f_N-u(|A|)\|_{L^2(\pi_N)}\longrightarrow0 .            \tag{P6}
$$
Pass to limits of the conditional means; the count tails are uniformly tight. Write $u_k=u(k)$. We prove the lower bound
$$
        \liminf E_N(f_N)\ \ge\ E(u):=
              \sum_{k\ge1}\rho_k\, c k e_d\,(u_{k+1}-u_k)^2           \tag{P7}
$$
and a matching construction for finitely supported $u$.

## 3. The two-body network: lower bound

Fix $k\ge1$; use in (P4) only birth edges with initial size $k+1$ for the following contribution. Let $R=\lfloor L/(\log N)^{1/4}\rfloor$, and use the displacement cube $\Lambda_R=[-R,R]^d\cap\mathbb Z^d$. Take a uniform choice of an anchor $x$ and $k-1$ unordered spectator sites $B$, each spectator at torus sup-distance $>5R$ from $x$ and from all other spectators. The number of choices is
$$
       T_k=(1+o(1))N\binom{N-1}{k-1}.
$$
For $z\in\mathcal E\cap\Lambda_R$ put
$$
 U(z)=\mathbb E_{x,B} f_N(B\cup\{x,x+z\}).
$$
Suppress $N,k$ on these quantities.

Moving the second member of this pair by one lattice step within $\mathcal E\cap\Lambda_R$ can be done through the intermediate state with both its old and new sites occupied, an isolated dimer. Both birth edges have $c_1=1$. Minimizing over the intermediate value costs half the squared difference. There is no loss at a translated boundary of the anchor set: we enumerate **only** the moves of the other member, fixing the anchor. Both possible movers are thereby represented by their respective anchors. In the selected configurations the active pair is identified by proximity, and the intermediate dimer identifies the mover. For an unordered displacement edge each actual two-edge path is used at most once.

For a pair $x,x+z$ with a common neighbor $y$, the state containing all three is a path of length two, a wedge. Its three birth edges come from the independent endpoints (rate $c_2$) and the two adjacent dimers (rate 1 each), always with spectators $B$. Minimizing over the triple value costs at least
$$
                       b(f_{\rm pair}-\overline f_{\rm dim})^2 ,
$$
where $\overline f_{\rm dim}$ averages the two dimer values: this is series reduction with conductances $c_2$ and 2. Such a wedge is counted at most twice, one for either endpoint as anchor. It cannot be an intermediate dimer of the preceding paragraph. Write $D_{z,v}$ for the average over $x,B$ of that mean dimer value with common neighbor $y=x+v$.

Summing with these multiplicity bounds and then using Jensen gives the contribution at least
$$
 \frac{N F \xi_N r^{k+1}T_k}{2}\left[
 \sum_{\substack{\{z,z'\}\subset\mathcal E\cap\Lambda_R\\z\sim z'}}
               (U(z)-U(z'))^2
       + b\sum_{z}\sum_{v\sim0,\,v\sim z}(U(z)-D_{z,v})^2
                                  \right].                           \tag{P8}
$$
The prefactor is $(1+o(1))F\rho_k ck/2$. In particular the two factors of two, from an intermediate dimer and from unordered pairs at a wedge, play different roles.

The boundary data satisfy
$$
 D_{z,v}\longrightarrow u_k,\qquad
 \frac1{R^d}\sum_{\mathcal E\cap\Lambda_R}|U(z)-u_{k+1}|^2\longrightarrow0. \tag{P9}
$$
Indeed each dimer value can be compared to one of its singleton precursors with spectators, of size $k$. Those birth edges in (P4) give mean squared discrepancy $O_k(1/(NF))$, by bounded multiplicity since $\xi_N r^k T_k$ is bounded below. The precursor distributions have bounded density in the $k$ sector, proving the first claim by (P6). For the second, first center by the actual $(k+1)$-sector mean. Each configuration appears a bounded number of times as $x,B,z$ vary, so Jensen and (P5) bound this centered average by
$$
            C_k\frac{N}{R^d}\frac{L^2}{NF}E_N(f_N)=o(1).
$$
Return to $u_{k+1}$ by convergence of the means.

### Dimensions at least three

In a subsequence realizing the lower limit take pointwise limits $U_\infty$ on $\mathcal E$. Its difference from $u_{k+1}$ is in $\ell^{2d/(d-2)}$. Indeed fill the boundedly many omitted sites of the cube with bounded values, adding bounded energy. The discrete Sobolev–Poincaré inequality on a cube bounds the $\ell^{2d/(d-2)}$ norm after centering by a constant times the square root of the edge energy, uniformly in the side. For example, interpolate multilinearly on each unit cube and use continuous Sobolev–Poincaré after scaling. The gradient integral is bounded by a constant times the edge energy, and the integral of the absolute power after subtracting any constant is comparable to the vertex sum by finite-dimensional norm equivalence. The mean of this interpolation tends to $u_{k+1}$ by (P9). Fatou proves the claim.

The limiting field may therefore be cut off to $u_{k+1}$ outside larger and larger cubes at vanishing energy cost. For a cutoff of gradient $O(1/M)$ on an annulus at scale $M$, the extra squared term is bounded by $C M^{-2}$ times the squared $\ell^2$ norm there, bounded in turn by the squared $\ell^{2d/(d-2)}$ tail times a constant. The gradient tail also vanishes. By (P1), (P9) and Fatou, the liminf of the bracket in (P8) is at least $2 e_d (u_{k+1}-u_k)^2$, including the trivial equal-value case.

### Dimension two

Use a unit current from the virtual shunts of (P8) to an outer annulus. Its sum of squared edge currents with resistances 1 and $1/b$ is at most
$$
                        (2\pi)^{-1}\log R+O(1).                     \tag{P10}
$$
Here is a construction fixing the constant. Take the vector field
$$
             J(x)=\chi(|x|/R)\frac{x}{2\pi |x|^2}
$$
in the plane (Euclidean radius), with $\chi$ smooth nonincreasing, 1 through $1/2$, zero from $3/4$. Across each side between unit squares centered at lattice sites use its integrated normal flux. Divergence gives a unit source at 0 and nonnegative sinks of individual mass $O(R^{-2})$ in the cutoff annulus, totaling one. Remove the five cells at $\ell^1$ distance at most one from 0. Each face pointing out of these cells to $z\in\mathcal E$ corresponds to one common neighbor $v$ in the shunt sum. Use its outward current on that shunt. These currents sum to one and cost $O(1)$. Elsewhere the flux on a positive coordinate edge based at $z$ is the corresponding component of $J(z)$ up to $O(|z|^{-2})$ outside a fixed disk. The resulting error after squaring and summing is bounded. Comparing $\sum |J(z)|^2$ with its integral outside that disk also costs $O(1)$ by the derivative bound, proving (P10).

By summation against the voltage differences the current evaluates to the sink average of $U$ minus the source average of the $D_{z,v}$, up to overall sign. This tends to $u_{k+1}-u_k$ by (P9) and the sink mass bound. Cauchy–Schwarz and (P10) show that the bracket of (P8) times $F=\log N$ has liminf at least $4\pi(u_{k+1}-u_k)^2$, since $\log R\sim\frac12\log N$. This gives exactly $e_2=2\pi$ in (P7). Finally the selected birth-edge sets for different $k$ have different initial cardinalities. Sum over any finite range of $k$, then enlarge it.

## 4. Matching upper bound

Let $u$ be finitely supported. For this direction choose a **smaller** cutoff $M=\lfloor L/(\log N)^2\rfloor$, so $F M^d/N=o(1)$. Use an even profile $0\le g\le1$ on $\mathcal E$, equal to 1 beyond sup-distance $M$, for which
$$
 F\left(\sum_{\{z,z'\}\subset\mathcal E:\,z\sim z'}(g(z)-g(z'))^2+
                       b\sum_z\nu(z)g(z)^2\right)\ \to\ 2e_d .         \tag{P11}
$$
For $d\ge3$ use the cube minimizers in (P1). For $d=2$ use $g(z)=\min(1,\log|z|/\log M)$ in Euclidean distance. The shunt contribution is $O(1/\log^2 M)$. For $\log|z|$ each positive-coordinate difference equals the corresponding derivative up to $O(|z|^{-2})$ away from a fixed disk; the squared sum up to $M$ equals $2\pi\log M+O(1)$ by the same integral comparison as above. Truncating at the last layer costs $O(1)$ before division by $\log^2 M$. This proves (P11). Set $h=1-g$ with the obvious periodic interpretation for relative displacements on the torus.

Define $f_N$ by the following rules, taking unmentioned components to be isolated sites throughout the first four cases.

* For an independent set $A$ of size $n$ use
$$
           u_n+(u_{n-1}-u_n)\sum_{\{x,y\}\subset A}h(y-x).
$$
For $n=1$ just use $u_1$.
* For a single adjacent dimer use the mean of the two values upon deleting one endpoint.
* For a connected three-site path with endpoints of displacement $z$ and $k-1$ additional isolated sites, use
$$
       \frac{c_2 [u_k+(u_{k+1}-u_k)g(z)]+2u_k}{c_2+2}.
$$
* For two dimer components and total size $n$ use $u_{n-2}$.
* Otherwise use zero.

These are uniformly bounded functions, vanishing above some fixed cardinality. Since a fixed number of uniform sites has probability $O_k(M^d/N)$ of a close pair, they converge as in (P6).

We detail the edge accounting for the upper bound. In a bounded-size sector any input having two distinct occupied adjacency edges has probability $O_k(1/N^2)$, even if they share an endpoint. Similarly a vacant target neighboring at least three particles requires two bounded relative offsets. If there is one bounded-distance pair (distance at most 2) and **a different** pair at distance at most $4M+10$, the probability is $O_k(M^d/N^2)$ by exposing the sites of the two pairs in sequence. The rate sum out of each input in (P4) is bounded at fixed cardinality. Hence all those edges together cost $O_u(F M^d/N)=o(1)$.

Consider first the edges between an independent set of size $k+1$ and a configuration with one dimer via a target with a single neighbor. Sum both edges to the dimer even when one input would have been omitted above; taking all of them gives an upper bound. The energy at that intermediate state is exactly half the squared difference of its two precursor values. This is an unrestricted nearest-neighbor move of one particle $y$ to $y'$ provided both precursor sets are independent. The difference equals
$$
 (u_k-u_{k+1})\sum_{x\ne y,\ x\in A}
                            \big(h(y'-x)-h(y-x)\big).
$$
For the size-one sector the difference is zero. The square is bounded by the sum of squares times the number of possible nonzero terms. For each chosen term anchored at $x$, this multiplier is at most 1 plus the number of additional spectators within $M+1$ of $y$ in sup-distance. On summing over spectator sets of size $k-1$ we can drop separation restrictions and bound the multiplier in average by $1+O_k(M^d/N)$, using the count of possible sites. Thus this part contributes at most
$$
 (1+o(1))\frac{NF\xi_N r^{k+1}N\binom{N-1}{k-1}}{2}
     (u_{k+1}-u_k)^2 \sum_{\{z,z'\}\subset\mathcal E:\,z\sim z'}(g(z)-g(z'))^2 .
$$
Here each term is indexed by an anchor, the **unordered** step of the other site, and spectators, so the two directions of the same exchange are not both counted.

The remaining nonexceptional transitions are wedge formations or a second remote dimer. In the latter case both values agree. At each nonexceptional wedge the independent endpoints have value $u_k+(u_{k+1}-u_k)g(z)$ and both dimer precursors have value $u_k$ (there are no other nearby particles). The chosen wedge value gives total squared cost $b(u_{k+1}-u_k)^2g(z)^2$ with the birth-rate weights. Counting the two endpoint orders and dividing by two gives the same prefactor as for simple moves, with the edge sum replaced by $b\sum_z\nu(z)g(z)^2$. To make the exceptional cutoff immaterial, one may count as exceptional all wedge triples whose spectator sites are within $2M+5$ of the triple or each other, on all three edges. Each such input has a bounded-distance pair and a distinct close pair as estimated above. Other births from a dimer extending it or creating a second dimer are covered by these cases unless there was another close pair. Thus (P11) proves $\limsup E_N(f_N)\le E(u)$.

## 5. From energies to transition laws

The form $E$ is the reversible form for (P2). We recall the domain justification. The birth–death process is nonexplosive and the finite conductance sum $\sum_k \rho_k ck e_d$ converges. Its form on finitely supported functions is the displayed sum, and those functions are dense for the norm $\|u\|_2^2+E(u)$ on the full finite-energy space: truncate the values first (the residual contraction decreases edge differences), then cut off a bounded sequence at large $k$ using summable conductances. Equivalently, the semigroup form dominates the edge sum by Fatou applied to $t^{-1}\langle u,(I-S(t))u\rangle$ in squared-difference notation, and agrees on finitely supported functions by the finite jump rates there and reversibility. Closedness and density then give equality.

For a bounded sequence $a$ on the positive integers write $a^\uparrow(A)=a_{|A|}$. Fix $\theta>0$. Minimize
$$
                 \|f-a^\uparrow\|_2^2+\theta E_N(f)
$$
on the torus. The minimizers are bounded by $\|a\|_\infty$ by truncation and have bounded energy. By (P6)–(P7) any subsequential limit has cost at least its corresponding count-space cost in the sense of the liminf inequality. The construction of §4 compares with every finitely supported sequence, hence by density every finite-energy sequence. Uniqueness of the limiting minimizer proves convergence (P6) of the resolvents to $(I-\theta Q)^{-1}a$. Iteration is allowed by $L^2$ contraction. Approximating exponentials by resolvent powers, uniformly on the nonnegative spectral axis since $(1+x/n)^{-n}\to e^{-x}$ uniformly for $x\ge0$, yields
$$
         \| S_N(t)a^\uparrow-(S(t)a)^\uparrow\|_{L^2(\pi_N)}
                               \longrightarrow0                       \tag{P12}
$$
for every $t>0$. This also holds along $t_N\to t>0$ by spectral continuity away from zero.

In particular for any fixed $k$, starting at $\pi_N$ conditioned on exactly $k$ sites gives limiting total variation distance $\|S(t)(k,\cdot)-\rho\|_{\rm TV}$ by reversibility, (P12) and convergence of sector masses. This proves the lower half of (P3). For an upper estimate used below, suppose an initial distribution has density at most $C$ with respect to $\pi_N$, with fixed $C$. Uniformly over such starts and $t_N$ in any compact positive interval, the distance at $t_N$ is at most
$$
                              D(t_N)+o(1).                           \tag{P13}
$$
Indeed pass to a subsequence $t_N\to t$, with sector means of the initial densities converging to a bounded probability density $a$ for $\rho$. Evolved densities are uniformly bounded and have bounded energy by the spectral theorem ($x e^{-2t_N x}$ is bounded). Thus they are precompact by (P5)–(P6). Test against bounded sector functions and apply reversibility and (P12) to identify every limit with $S(t)a$. Total variation then converges to the distance from stationarity of a mixture of count starts. Continuity of $D$ follows next.

For (P2) the first moment at any $s>0$ is bounded uniformly over finite starts. Indeed its derivative is $e_d[(1+c)\mathbb E k-\mathbb E k^2]$, giving the bound by scalar comparison. Moment computations from finite states are justified by birth domination. Uniform tightness at $s$ and strong continuity from each finite start give uniform continuity in total variation on later compact time intervals. At every positive time the kernels have a common positive mass at 1: use tightness halfway and irreducibility from finitely many states. Thus $D$ contracts strictly over any positive increment as long as it is positive, and tends to zero. At finite time it is positive since the self-adjoint semigroup is injective on centered $L^2(\rho)$. As $t\downarrow0$ the limit is 1 by considering arbitrarily large fixed initial states.

## 6. Arbitrary starts

For (P3) it remains essential to handle initial configurations with no density bound. We use the estimates of [PROOF.md, §§1–6](PROOF.md). In this section lengths before scaling are in walk time. Recall $K$ is the independence number of the occupied configuration, $U$ the number of nonisolated occupied sites. $J$ counts attempts at a vacant target having a nonisolated occupied neighbor; $G$ counts attempts there with at least two occupied neighbors, all isolated.

First, the expected time to inspect a configuration with $K\le B$ is at most
$$
                              C NF/(B+1)                             \tag{P14}
$$
for every sufficiently large fixed $B$ and all large $N$, with $C$ independent of $B$. Indeed repeat the state-dependent inspections of [PROOF.md, §§3,5,6](PROOF.md) using the convex function $1/(K+B)$ instead of $1/(K+1)$. Before stopping, $K+B\le2K$, so the lower bound on expected increase proportional to block length divided by $NF$ is unchanged up to an absolute factor. The function is at most $1/(B+1)$ throughout, proving (P14).

Next fix $B$. From every state with $K\le B$ there is a subevent of probability at least $\delta_B>0$ in a time
$$
              H=(M_B+1)\ell_N,\qquad
              \ell_N=\begin{cases}L^2& d\ge3,\\1+N&d=2,\end{cases}
$$
whose endpoint subprobability has density bounded by $C_B$ with respect to $\pi_N$. Here $M_B$ is fixed, so $H=o(NF)$. To see this, first suppress $J$ attempts, so $K$ cannot grow. The expected number of $G$ attempts over any horizon is at most $C B$, by the distinct decrease credit of [PROOF.md, §1](PROOF.md): after an accepted star birth a leaf still has a uniformly positive chance to die first within walk time $r$, and suppressing $J$ cannot prevent this event. The drift of $U$ is at most $C B-a U/r$. Therefore at all the grid times $j\ell_N$, $1\le j\le M_B+1$, we have $U=0$ with probability tending to one simultaneously. For $M_B$ large enough there is, with probability at least $1/2$, a grid interval after the first with monomer ends and no $G$. Return to the original process by requiring no $J$ during $[0,H]$. The integrated suppressed rate has expectation at most $C\mathbb E\int_0^H U\,dt\le C_B$ since $H=O_B(N)$. Jensen on the indicated event gives a positive lower bound on the original probability, uniform in the start.

For the endpoint domination take a union bound over the indicated intervals. From any interval start of at most $B$ monomers, trajectories with **no** special attempt are dominated on this interval by independent monomer–dimer motions, by the free-wire construction. By [PROOF.md, §2](PROOF.md), at length $\ell_N$ the probability of each prescribed monomer location is at most $C/N$. Thus for $k\le B$ initial monomers the probability of a specified unordered $k$-set of monomer endpoints on this event is at most $k!(C/N)^k\le C_B\pi_N(A)$. The rest of the evolution preserves that domination after dropping restrictions. This proves the subevent assertion. It refers only to histories up to the common endpoint $H$.

Repeat at most a fixed number $J_0$ of such attempts, each of length $H$, stopping upon success. The probability of leaving $K\le B$ **at inspection endpoints before success** is $o(1)$. In $d\ge3$ this follows from the $J$ estimate (2) of [PROOF.md](PROOF.md) over these $o(N)$ lengths. In $d=2$ use (11) there over the fixed number of $1+N$ blocks, with the bounded threshold increased to $B$ (its proof by cancellation holds for every fixed bound). These estimates apply before any conditioning on the failure of an attempt: simply bound the joint probability of failure and exit by the unrestricted exit probability. Therefore the residual failure mass is at most $(1-\delta_B)^{J_0}+o(1)$. On a successful attempt conditional on its starting state, prior history and success, its endpoint density is at most $C_B/\delta_B$.

Now fix $0<\eta<t$. By (P14), except for probability at most $2C/(\eta(B+1))$, the bounded set is reached by $\eta NF/2$. For fixed $B,J_0$, the additional attempts fit by $\eta NF$ for large $N$. Condition at the start of each successful attempt as above. The remaining scaled duration lies in $[t-\eta,t]$, so (P13) and monotonicity give
$$
 \limsup_N\max_A\|S_N(t)(A,\cdot)-\pi_N\|_{\rm TV}
            \le D(t-\eta)+\frac{2C}{\eta(B+1)}+(1-\delta_B)^{J_0}.
$$
Take $J_0\to\infty$, then $B\to\infty$, then $\eta\downarrow0$. This proves (P3) for all starts in continuous time.

## 7. The discrete curve, and relaxation

Let $P_N$ be the discrete kernel with unit facilitated update rates. Its independent Poissonization at mean $T=t N^3 F/c$ equals $S_N(t)$. We check that replacing this random time by $\lfloor T\rfloor$ costs $o(1)$ in total variation uniformly over starts. This step needs more than comparability of mixing times.

Given arbitrarily small $\epsilon>0$, choose a fixed $B$ sufficiently large so that the discrete chain hits a state of at most $B$ isolated monomers by step $T/2$ with probability at least $1-\epsilon$ uniformly for all large $N$. Indeed in continuous walk time (P14) brings it to $K\le B$ by time $t NF/4$ with arbitrarily high probability; after one further walk-time unit the estimates (2) of [PROOF.md](PROOF.md) give $U=0$ and no $J$ with probability $1-o(1)$ from such a state. Poissonization up to this deterministic upper horizon has fewer than $T/2$ steps with probability $1-o(1)$.

At any such monomer state the discrete probability of a genuine move in one step is at most $2d B p/N=O_B(N^{-2})$. The first exit wait is geometric and independent of the exit destination. Consequently for any two nonnegative integer durations $a,b$ started at the state, their endpoint laws differ by at most $C_B |a-b|/N^2$: shift the geometric wait by $|a-b|$ and use a common exit and continuation when the exit times align. The total variation between the two geometric laws is at most the mass of the first $|a-b|$ possible waits. If the exit times align after the observation both paths are still at the initial state.

Use the first discrete hitting time above, common to the comparison of the two kernels, and the strong Markov property. The independent Poisson count is below $T/2$ with probability $o(1)$, and the expected discrepancy from $\lfloor T\rfloor$ is $O(\sqrt T+1)=o(N^2)$. The uniform error is at most $\epsilon+o(1)$, proving the discrete assertion. The mixing time limits now follow by bracketing the unique level crossing of $D$ at any fixed threshold.

Finally, write $\lambda_N$ for the gap in the scaled time of $S_N$. We have $\limsup\lambda_N\le\lambda$ by the recovery sequences of §4 and the finite-support density in §5. We give the reverse bound to exclude slow modes invisible to bounded-observable convergence.

For (P2) the densities at time 1 have bounded $L^2(\rho)$ norm uniformly in the starting state. Indeed take $V(k)=(k!)^\theta$, $1/2<\theta<1$. Then
$$
 QV\le C-a V(\log V)^{3/2}
$$
since the death term divided by $V$ is negative of order $k^2$ while the birth term is $O(k^{1+\theta})$. The function $v(\log v)^{3/2}$ is convex on $[1,\infty)$ and its reciprocal is integrable at infinity. Scalar comparison after Jensen bounds $\mathbb E V(X_1)$ uniformly: apply first with births suppressed at a finite ceiling, which only improves the drift, then let the ceiling increase using nonexplosion and Fatou. Thus the squared density norm is bounded by a constant times $\sum_k (k!)^{1-2\theta} c^{-k}<\infty$. In particular $D(t)\le C e^{-\lambda(t-1)}$ for $t\ge1$. Also $\lambda>0$: the common positive atom at 1 from §5 gives exponential contraction of oscillations at integer times, hence exponential $L^2$ decay with a common exponent on bounded centered functions. By the spectral theorem and density this bounds the spectrum away from 0 on the centered subspace.

A maximizing state of a gap eigenfunction gives
$$
 e^{-t\lambda_N}\le 2\max_A\|S_N(t)(A,\cdot)-\pi_N\|_{\rm TV}.
$$
Use (P3) and then let $t\to\infty$ for $\liminf\lambda_N\ge\lambda$. For the discrete chain the gap rescales exactly because the generator is $(N^3 F/c)(P_N-I)$ on this clock and $P_N$ is positive semidefinite. This completes the proof.
