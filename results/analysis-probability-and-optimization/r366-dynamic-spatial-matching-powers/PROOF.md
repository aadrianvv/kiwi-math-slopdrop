# Power costs in fully dynamic matching on the line: all moments and the sharp start-up term

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

The harmonic-feedback policy in the balanced part of the proof is due to Yash Kanoria. The additional ingredients here are a power correction with a stopped-subtree estimate, two martingale arguments for higher transport moments, and matching lower and upper bounds on initialization loss.

## 1. Statement and comparison

In each period a uniform demand $U_t$ in $[0,1]$ is immediately matched to one of the $m$ available supplies, at $X_t$. That unit leaves. A fresh uniform supply $V_t$ then arrives. All $U_t,V_t$ are independent. The online decision precedes observation of $V_t$. Write $R_t=|U_t-X_t|$. There is no cost for keeping unused units in the pool and no requirement to choose them in any particular order. Put
$$
 L(x)=\log(2x),\qquad S_p(T)=\sum_{t=1}^T (L(t)/t)^{p/2}.
$$

**Theorem.** For each fixed real $p\ge1$ there is a deterministic online policy (depending on $p,m$ but not $T$) such that, for every initial inventory of $m\ge2$ supplies and every integer $T\ge1$,
$$
 \mathbb E\sum_{t=1}^T R_t^p
 \ \le C_p\big[T(L(m)/m)^p+ S_p(T)\big].                         \tag{1}
$$
With all $m$ initial supplies at zero, even a clairvoyant policy incurs expected total cost at least $c_p$ times the same expression. Thus (1) is sharp in worst initial state simultaneously in both parameters, including for comparison to perfect foresight. Here
$$
 S_p(T)\asymp_p
 \begin{cases}
 T^{1-p/2} L(T)^{p/2},&1\le p<2,\\
 L(T)^2,&p=2,\\
 1,&p>2 .
 \end{cases}                                                       \tag{2}
$$

With iid uniform initial supplies, or with an evenly spaced grid, the upper bound $C_p T(L(m)/m)^p$ alone holds for every $T$ under a suitable online policy. The same order per period holds in stationarity for a harmonic policy using all $m$ units. The lower bound $c_p T(L(m)/m)^p$ holds for **every** initial state once $T\ge C m^2/L(m)$, whereas the additional $S_p$ lower bound is for the worst start, not for those special starts. In particular, as an expected-average-cost statement for large horizons, the optimal order is
$$
                  \Theta_p((\log m/m)^p).                           \tag{3}
$$
For $p>2$, taking $T\ge m^2$ alone does **not** make (3) uniform over arbitrary starts; the first demand can already cost order one. For the worst start, the crossover to (3) is of order $(m/L(m))^p$ for $p>2$, $m^2$ for $p=2$, and $m^2/L(m)$ for $1\le p<2$.

The target is the fully dynamic, $d=1$ power-cost conjecture of [Kanoria, *Dynamic Spatial Matching*, version 2, December 2021](https://arxiv.org/pdf/2105.07329v2), also [version 3, §7.2, p.31](https://arxiv.org/pdf/2105.07329#page=31), with the model in §4. It asks for polylogarithmic overhead over $m^{-p}$ for $p>1$. We do not address the separate semi-dynamic conjecture there. The $\Omega(\log m/m)$ arithmetic-mean lower bound at $T\ge m^2$ is already Kanoria's Theorem 3; Jensen transfers it to every power.

[Kanoria, *Near-Clairvoyant Dynamic Two-Sided Matching on the Line*, November 2026](https://arxiv.org/pdf/2611.39087), Theorem 1.1, §4.1 (25)–(27), and Corollary 4.2, already proves sharp long-horizon first and second moments: the stated arbitrary-start sufficient horizons are $m^2$ and $m^3$ respectively, with an all-horizon second-moment upper bound for balanced starts. We use that paper's harmonic kernel and quantile implementation, not a new balanced kernel. Our all-p argument does not follow by interpolating its $L^2$ estimate with the trivial distance bound one: that would lose a power of $m$ for $p>2$. Below we first prove the worst-start lower bound and give the dynamical reduction to one balanced initial estimate, then prove that estimate.

## 2. A prefix lower bound with a vanishing-boundary dual

Use the planar Ajtai–Komlós–Tusnády matching lower bound for two independent samples of $b$ uniform points in the unit square: the expected optimal **sum** of distances is $\gtrsim\sqrt{b\log b}$ (see also Theorem 1 in *Dynamic Spatial Matching*, $d=2$, no excess). The same holds for the $\ell_1$ metric. Consequently, for $b$ sufficiently large and $\mathcal F$ the functions on the square that are 1-Lipschitz for $\ell_1$ and bounded in absolute value by 2,
$$
 \mathbb E\sup_{f\in\mathcal F}\sum_{t=1}^b
       [f(U_t,t/b)-f(V_t,t/b)]\ \gtrsim\sqrt{b L(b)}.                \tag{4}
$$
Indeed, the Kantorovich–Rubinstein formula gives the dual for independent planar samples; subtracting the value at a corner enforces the bound 2. Sort each sample by its time coordinate and replace the $t$th time by $t/b$; the total expected perturbation is $O(\sqrt b)$ by the uniform order-statistic means and variances, and the spatial coordinates are still independent uniforms. This proves (4).

Split $f=xf+(1-x)f$ where $x$ is the spatial coordinate. The expected suprema of the discrepancies for these two classes are equal by reflection. Thus (4) still holds, with half the constant, for functions $g(x,s)=xf(x,s)$, $f\in\mathcal F$. This class has
$$
 |g(x,s)|\le 2x,\qquad
 |g(x,s)-g(x,s')|\le x|s-s'|,\qquad
 |g(x,s)-g(x',s)|\le3|x-x'|.
$$

Let $I_j$ denote the inventory immediately after the first $j$ periods of a block of length $b$, and put $B_j=\sum_{x\in I_j} x$, counting multiplicities. Use local time indices within the block. First replace $U_t$ by $X_t$ inside $g$ and then telescope the inventory sums $\sum_{x\in I_j}g(x,s)$. Pathwise, the supremum for the new class is at most
$$
      3\sum_{t=1}^b R_t + 2B_0+2B_b+b^{-1}\sum_{j=1}^{b-1}B_j.   \tag{5}
$$
Indeed $g(X_t,t/b)-g(V_t,t/b)$ equals the inventory sum before the period minus the sum after, at that same time. This uses no adaptedness of the policy.

For an arbitrary starting inventory, the last three terms together are at most $5m$. Use blocks of length $b_m=\lceil K m^2/L(m)\rceil$ for a sufficiently large absolute $K$ so the right side of the lower estimate (4) for the new class exceeds $10m$. On each such block the expected total distance is $\gtrsim\sqrt{b_m L(b_m)}$. The bound on (5) is unconditional, so the inventory at the start of the block may even depend on future points. Partition $T\ge b_m$ into full blocks, ignoring a remainder of length less than $b_m$; the full blocks cover at least $T/2$. This gives the lower bound $c T L(m)/m$ on total distance and by Jensen the asserted lower bound on $p$-cost, with the powered constant.

For the all-zero start and any prefix of length $b$, $B_0=0$ and
$$
 \mathbb E B_j = \sum_{t\le j}\mathbb E[V_t-X_t]
               = \sum_{t\le j}\mathbb E[U_t-X_t]\le\sum_{t\le j}\mathbb E R_t .
$$
Thus the expected value of (5) is at most $6\sum_{t\le b}\mathbb E R_t$. Using the first demand to cover bounded $b$, we obtain
$$
 \sum_{t\le b}\mathbb E R_t\ \gtrsim \sqrt{b L(b)}
 \ \gtrsim\sum_{t\le b} d_t,\qquad d_t=\sqrt{L(t)/t}.             \tag{6}
$$
The second comparison follows by bounding $L(t)$ by $L(b)$ and summing $t^{-1/2}$. The sequence $d_t$ is nonincreasing at positive integer indices (including $d_1=d_2$). Multiply the prefix inequalities by successive differences of the nonnegative weights $d_t^{p-1}$, setting the weight at $T+1$ to zero. Summation gives
$$
 \sum_{t\le T} d_t^{p-1} \mathbb E R_t\gtrsim S_p(T).
$$
For $p>1$ Hölder and Jensen give $\mathbb E\sum_{t\le T}R_t^p\gtrsim_p S_p(T)$; for $p=1$ this is (6). In particular $p=2$ gives the full $\sum L(t)/t\asymp L(T)^2$, not merely $L(T)$. Formula (2) follows by dyadic summation. Finally when $T<b_m$, $d_T\ge d_{b_m}\gtrsim L(m)/m$, so $S_p(T)$ already dominates the other term up to constants. This proves the claimed lower bound at all horizons.

## 3. Starting an online policy from arbitrary locations

We use the following estimate, proved below.

**Balanced estimate.** Suppose $M$ supply units are distributed equally among the $n=2^D$ equal dyadic cells of $[0,1]$, $D\ge1$. With the harmonic policy of §4 and a suitable parameter depending on $p,D$,
$$
 \left(\frac1b\sum_{t=1}^b\mathbb E R_t^p\right)^{1/p}
             \le C_p (1/n+D/M) \qquad(b\ge1).                   \tag{7}
$$
Within-cell locations are arbitrary. The same holds for a stationary count law, without an equal-count or divisibility requirement.

**An iid pool.** Given $k$ iid uniform supplies we obtain expected total $p$-cost at most $C_p b (L(k)/k)^p$ on every horizon $b$. For large $k$, choose the largest dyadic $n\le k/(A_p L(k))$ and retain $\lfloor k/(2n)\rfloor$ active units per cell. A binomial lower-tail estimate and union bound give failure probability at most $n\exp(-k/(8n))\le k^{-p}$ with $A_p$ large enough. On failure use any rule; otherwise apply (7) to the $M\asymp k$ active units, replacing each matched one by the fresh arrival. All inactive units stay available but unchosen. The choice of any subset or actual supplier inside a cell can be deterministic. In a bounded range of small $k$ increase the constant and use any rule. An evenly spaced $k$-point grid allows the same retention directly, since the counts of each cell of length $1/n$ differ from $k/n$ by a bounded amount. This proves the claimed all-horizon bounds for these two starts. The stationary assertion in §1 follows from the stationary version of (7) with $M=m$, $m\le n<2m$ dyadic.

**Growing an iid pool.** Now take arbitrary locations. For $m\ge3$ let $K$ be the largest power of two with $3K\le m$. We use phases with designated pools of sizes $k=1,2,4,\dots,K$. At size one the unit can be arbitrary; this only requires a constant bound for its per-use costs. The designated pool for every subsequent phase starts as $k$ independent uniform supplies. During a phase, the iid-pool policy above runs on its designated $k$ units at certain periods, using its own internal clock. It has no access to the other supplies. The final phase $K$ uses this policy in every period.

For $k<K$ we simultaneously collect $2k$ fresh units in a waiting pool, initially empty. Before observing the demand in a period, select any parked supply $x$ outside both the designated and waiting pools, and choose a subinterval $J\subset[0,1]$ of length
$$
             \rho_k=\min(1/2,L(k)/k)
$$
containing $x$. Such a unit exists because $k+(2k-1)<m$.

* On a **hit**, $U_t\in J$, use $x$, incurring distance at most $\rho_k$, and put the new arrival in the waiting pool. The designated pool does not change.
* On a **miss**, apply the conditional CDF of the uniform distribution on $[0,1]\setminus J$ to the observed demand. This gives a virtual uniform demand $U'_t$ at distance at most $\rho_k$ from $U_t$ (deleting an interval and rescaling). Use the designated policy's chosen unit for that virtual demand to match the **actual** demand, and add the replenishment to the designated pool. Its clock advances by one.

The virtual transformation does not move any supplies. Each period matches exactly one of the $m$ units and observes just one new unit after the match. Upon the $2k$th hit, designate the waiting pool for the next phase; every other unit is now parked. In this way even a large concentration of original supplies is permissible.

To check the laws rigorously, generate each period conditionally on the past by an independent Bernoulli hit flag of parameter $\rho_k$, followed by an independent uniform within $J$ on hits or an independent uniform virtual demand with the inverse transformation on misses. Use independent uniform streams of replenishments for hits and misses. These conditional laws give exactly the stipulated joint input law even when the interval depends on the history. In particular phase lengths depend only on flags, the waiting pool at a transition is iid uniform independent of all phase-length flags, and conditional on the flags the successive virtual inputs to the designated policy are genuine independent uniforms with independent replenishments. This is a proof by representation; the online policy gets its flags from the actual demands and does not use any extra randomness.

A nonfinal phase has mean length $2k/\rho_k=O(k^2/L(k))$. Conditional on the phase-length flags, its possibly truncated run uses a deterministic number of virtual inputs. The iid-pool bound and $(u+v)^p\le 2^{p-1}(u^p+v^p)$ therefore bound its contribution up to time $T$ in expectation by
$$
             C_p \min(T,k^2/L(k))(L(k)/k)^p.
$$
This remains an upper bound if it has not yet been reached. The final phase contributes at most $C_p T(L(m)/m)^p$ because $K\asymp m$. For the other phases, put $H=\max(1,\sqrt{T L(T)})$. The sum over dyadic $k\le H$ is bounded by $C_p$ times the sum of $k^{2-p}L(k)^{p-1}$, which is $O_p(S_p(T))$: the last-scale order for $p<2$, a sum of level indices for $p=2$, and a bounded sum for $p>2$. Above $H$ it is at most $C_p T (L(H)/H)^p=O_p(S_p(T))$ by geometric decay. Bounded $m$ can be absorbed by enlarging the constant. This proves (1) subject to (7).

## 4. The balanced kernel and the power drift

Fix an integer $r\ge\max(4096,2p)$ and take
$$
                  c=10^{-4},\qquad a=2c^{-1}r^4 D .
$$
Use Kanoria's binary tree on the $n$ cells, with node length $P_v=2^{-\mathrm{depth}(v)}$, count $N_v$ and deletion probability $q_v$. At the root $o$ set $q_o=1$; define
$$
          h_v=\frac{P_v}{N_v+a/2},\qquad t_v=\frac{P_v-q_v}{a}.
$$
At a split omit the parent subscript. Label the less full child by $-$ and the fuller by $+$, so $h_-\ge h_+$. Give the children masses
$$
 q_-=(q-b)/2,\qquad q_+=(q+b)/2,\qquad
 b=\begin{cases}
 a(h_--h_+),&\text{if both children are occupied},\\
 q,&\text{otherwise}.
 \end{cases}                                                       \tag{8}
$$
The rule is symmetric even at ties. The invariant $t\le h/2$ holds, equivalently $q\ge N h$. Indeed at an occupied split $h_\pm\ge h/2$ and $t_\pm=t/2\mp(h_--h_+)/2$, so both child bounds follow. At a split with an empty child, it gets zero and the other gets $q\ge Nh\ge N h_+$, including the case of two empty children. Thus the split is feasible, every occupied leaf has positive probability and all empty leaves get zero.

Order the leaves spatially and partition the demand interval into consecutive intervals of lengths $q_i$ in that order. Match in the indicated leaf (zero-probability endpoints may use any occupied leaf). The leaf-count evolution is a finite Markov chain: the conditional deletion distribution is $(q_i)$ and the replacement is independent uniform. It is irreducible since a unit from any occupied cell may move to any cell. Its kernel is equivariant under exchanging the subtrees at any node, by (8). The unique stationary count law, and the count law at every step from balanced counts, are therefore invariant under all such exchanges. For example, a stationary spatial version can use FIFO within each leaf and independent uniform ordered locations in the leaves conditional on stationary counts: the demand chooses a cell without seeing those locations, and replenishment appends an independent conditional uniform location.

Use the concave node potential
$$
 F(k)=\sum_{j=1}^k(j+a/2)^{1-r},\qquad
 \Phi=\sum_{v\ne o} P_v^r F(N_v),\qquad
 \mathcal D=\sum_{v\ne o} P_v t_v h_v^{r-1}.
$$
An increment at a node occurs with probability $P(1-q)$ and a decrement with probability $q(1-P)$. Since $(k+a/2)^{1-r}-(k+1+a/2)^{1-r}\le(r-1)(k+a/2)^{-r}$,
$$
 \mathbb E[\Delta\Phi\mid\text{inventory}]
         \ge a\mathcal D-(r-1)\sum_{j=1}^D\sum_{v:\,\mathrm{depth}(v)=j} P_v h_v^r.    \tag{9}
$$
This holds also at empty nodes. We next show why the signed quantity $\mathcal D$ controls all the inverse moments in (9).

## 5. A power correction, stopped at the first forced split

For the estimates only, stop descending each path at its first internal node with an empty child, or at the terminal leaf. The kernel itself continues by (8). Call the internal nodes strictly before stopping ordinary, and the internal stopping nodes forced. Put
$$
 B(h,t)=-\frac{(h-t)^r+(-t)_+^r}{r},\qquad u_+=\max(u,0).
$$
Here positive parts on scalar expressions are indicated by parentheses or explicitly; child signs are subscripts on node variables. Define
$$
 \mathcal E=
 \sum_{v\ {\rm ordinary}} P_v(h_--h_+)^2 h_-^{r-2}
       +\sum_{v\ {\rm forced}} P_v(P_v/a)^r,                       \tag{10}
$$
where child quantities in the first sum belong to $v$.

**Ordinary split.** Write $E'$ for the equal average over the two children. We claim
$$
 R=E'[t'(h')^{r-1}+B(h',t')]-B(h,t)
       \ \ge\ \frac{c}{r}(h_--h_+)^2 h_-^{r-2}.                    \tag{11}
$$
All terms are homogeneous of degree $r$. Normalize $h_-=1$, write $h_+=x\in[0,1]$, $z=1-x$, $u=t_-\le1/2$, $y=1-u$, $s=r-1$. Then
$$
 t_+=u-z,\quad t=2u-z,\qquad h_--t_-=h_+-t_+=y.
$$
The harmonic mean of the child inverses, in the unscaled coordinates, is $P/(N+a)\le h$. Consequently, in normalized coordinates,
$$
 h-t\ge 2x/(1+x)-2u+z=1-2u+J,\qquad J=xz/(1+x).
$$
In particular all bases raised to powers here are nonnegative. Substitution yields
$$
 rR\ge \frac r2[u+(u-z)x^s]+(1-2u+J)^r-y^r+A,\qquad
 A=(z-2u)_+^r-\tfrac12[(z-u)_+^r+(-u)_+^r].                      \tag{12}
$$
Taking the tangent of the power at $y$, and using $2J=z-z^2/(1+x)$, gives
$$
 rR\ge \frac r2\left[u(1-y^s)+(z-u)(y^s-x^s)
                      -\frac{z^2}{1+x}y^s\right]+A.               \tag{13}
$$

We verify the uniform lower bound $rR\ge c z^2$ in four ranges.

* If $u\le0$, then $y\ge1$, the first term in the bracket is nonnegative, and the second is at least $z^2(1+x)y^s$ because $1-x^s\ge z(1+x)$. Also $A\ge z^r/2$, since $(z-u)^r\ge z^r+(-u)^r$. If $x\ge6/r$, the bracket is at least $xz^2$; otherwise $z^r\ge(1-6/r)^r\ge e^{-7}$. This suffices.
* If $u\ge z$, then $x\ge1/2$, the first term is at least $u^2$, the second is nonnegative, $A=0$, and the negative term costs at most $2z^2/3$.
* Suppose $0\le u\le z$. If $u\ge 2/r$, (12) gives
$$
 rR\ge 1-\tfrac r2 z(1-z)^{r-1}-\tfrac32 e^{-2}\ge\tfrac12-\tfrac32e^{-2};
$$
use $z-u\le y$ and $\max_{0\le z\le1}r z(1-z)^{r-1}\le1$. If $u\le 2/r$ and $x\ge6/r$, use (13). The first term in the bracket is at least $s u^2 y^{s-1}$. The second is at least $(z-u)^2(1+x)y^{s-1}$ by retaining the first two terms of the geometric sum, since $x\le y\le1$. Absorb $A\ge-(z-u)^r/2$ using $z-u\le y$. Thus with $d=1+x-1/r$,
$$
 rR\ge \tfrac r2 y^{s-1}\left[s u^2+d(z-u)^2-z^2/(1+x)\right].
$$
The sum of the first two terms in brackets is at least $s d z^2/(s+d)$. Here $sd/(s+d)\ge d-4/(r-1)\ge1+1/(2r)$, and $y^{s-1}\ge (1-2/r)^{r-2}\ge e^{-2}$. This gives the claim.
* It remains that $0\le u\le\min(z,2/r)$ and $x\le6/r$. Put $v=r u\in[0,2]$. In (12), combine the two positive powers $(1-2u+J)^r$ and $(z-2u)_+^r$ by convexity. Their average is at least $(1-2u-x^2/(1+x))^r$. Thus
$$
 rR\ge v/2-\tfrac r2 x^s+2(1-2v/r-36/r^2)^r-\tfrac32 e^{-v}
     \ge v/2-0.001+1.9e^{-2v}-1.5e^{-v}.
$$
Indeed $r(6/r)^s/2<0.001$ and $\log(1-w)\ge-w-w^2$ for $0\le w\le1/2$ with $w=2v/r+36/r^2\le5/r$ gives the latter power at least $\exp(-2v-61/r)$. For $Y=e^{-v}$, $v\ge1-Y+(1-Y)^2/2$. The final expression is at least $0.75-2.5Y+2.15Y^2-0.001>0.02$ by completing the square.

This completes (11).

**Forced split.** Applying (11) locally at a forced split would be unjustified. Instead, if $v$ is forced, we claim the entire strict descendant sum satisfies
$$
 \sum_{w\text{ strictly below }v}\frac{P_w}{P_v}t_w h_w^{r-1}
       -B(h_v,t_v) \ \ge\ \frac{c}{r}(P_v/a)^r .                 \tag{14}
$$
Normalize all $h,t$ by $P_v/a$ and write $h=2x$, $t=u$, so $0\le x\le1$, $u\le x$. The empty child has $(h_-,t_-)=(1,1/2)$ and the other $(h_+,t_+)=(x,u-1/2)$. The contribution at the first level below $v$ is $1/4+(u/2-1/4)x^{r-1}$. At depth $j\ge2$ below $v$, normalized $h_w\le 2^{1-j}$ and normalized $t_w\ge -q_w/P_v$. Because the masses there sum to $q_v=P_v(1-u)$, the remaining levels contribute at least
$$
 -(1-u)\sum_{j\ge2}2^{-j}2^{(1-j)(r-1)}=-\eta(1-u),\qquad
 \eta=\frac{1}{2(2^r-1)} .
$$
Set $s_0=2x-u\ge0$. Including $-B$, using $s_0x^{r-1}\le [s_0^r+(r-1)x^r]/r$ and dropping a nonnegative term, the normalized left side of (14) is at least
$$
 \tfrac14+(x/2-1/4)x^{r-1}+\frac{s_0^r}{2r}-\eta(1+s_0).
$$
The middle signed term is at least $-2^{-r-1}$ and $1+s_0\le2+s_0^r$. The result exceeds $1/8$, proving (14).

**Summation.** Multiply (11) and (14) by the parent lengths and sum over ordinary and forced nodes, respectively. All correction terms telescope except $-B(h_o,0)=h_o^r/r$ and terminal leaf terms $P_v B(h_v,t_v)\le0$ on paths without forced nodes. Every drift term in $\mathcal D$ occurs once. Hence
$$
 \mathcal D\ge (c/r)\mathcal E-h_o^r/r.                           \tag{15}
$$
For each depth $j$,
$$
                  \sum_{v:\,\mathrm{depth}(v)=j} P_v h_v^r
                     \le h_o^r+r^2\mathcal E.                    \tag{16}
$$
In fact, at an ordinary split the arithmetic mean $H=(h_-+h_+)/2$ exceeds the harmonic mean by $(h_--h_+)^2/[2(h_-+h_+)]$. Taylor expansion about $H$ and $h\ge P/(N+a)$ give
$$
 E'(h')^r-h^r\le
 \big(r(r-1)/8+r/2\big) h_-^{r-2}(h_--h_+)^2 .
$$
Telescope this bound through the ordinary splits to depth $j$ or earlier stopping. In each forced subtree strictly below its stop, all the inverses are at most $P_v/a$ with $v$ the stop. Replacing the stopped contribution by that of its depth-$j$ descendants costs at most $P_v(P_v/a)^r$. This proves (16).

Combining (9), (15), (16) and $a=2c^{-1}r^4 D$ yields
$$
       \frac1a\mathbb E[\Delta\Phi\mid\text{inventory}]
          \ge \frac{c}{2r}\mathcal E-\frac2r h_o^r.              \tag{17}
$$
Equal counts maximize the concave potential at every level. Thus from such a start the total expected increase over any horizon is nonpositive; in stationarity it is zero. At an independent uniform period among the first $b$ periods, taking the inventory just before the demand, (17) gives
$$
 \mathbb E\mathcal E\le4c^{-1} M^{-r},\qquad
 \mathbb E\sum_{v:\,\mathrm{depth}(v)=j}P_v h_v^r\le C_r M^{-r}
               \quad (0\le j\le D).                              \tag{18}
$$
Here $h_o=1/(M+a/2)$. No long-time limit or mixing-time estimate was used.

## 6. From inverse moments to transport: two filtrations

Throughout, sample the count tree at the independent uniform period of (18). Take an independent uniform spatial point $Z$, and denote its path by $v_0,\dots,v_D$. We will bound the $L^p$ transport by first obtaining $L^q$ estimates for $q=\max(p,2)$, so $2q\le r$. In this section the unsubscripted $q$ is a moment order; $q_v$ remains the deletion probability.

**Descent in a fixed tree.** Include the entire count tree in the initial sigma field and reveal successively the left/right bits of $Z$. Write $h_j=h_{v_j}$ and at $v_j$ for $j<D$ set
$$
 H_j=\frac{h_-+h_+}{2},\qquad w_j=\frac{h_--h_+}{2},\qquad
 K_j=\frac{P_{v_j}}{N_{v_j}+a},\qquad e_j=h_j-K_j\ge0 .
$$
Here $K_j$ is again the harmonic mean of the child inverses, and $H_j\ge K_j$. Equation (18) gives $\|h_j\|_r\le C_r/M$. The two deterministic bounds $e_j\le a h_j^2/(2P_{v_j})$ and $e_j\le h_j\le2P_{v_j}/a$ yield
$$
 \sum_{j<D}\|e_j\|_q
 \le C_r\sum_{j<D}\min(a2^j/M^2,2^{-j}/a)\le C_r'/M             \tag{19}
$$
by summing the geometric series on either side of $2^{-j}=a/M$.

Then $Y_j=h_j+\sum_{i<j}e_i$ is a nonnegative submartingale with predictable increasing part $A_j=\sum_{i<j}(H_i-K_i)$ and $\|Y_D\|_q\le C_r/M$. Doob's inequality bounds $\|\max_j h_j\|_q$ by $C_r/M$. Also $\|A_D\|_q\le q\|Y_D\|_q$: indeed
$$
 \mathbb E A_D^q\le q\,\mathbb E\sum_{j<D} A_{j+1}^{q-1}(A_{j+1}-A_j)
 = q\,\mathbb E\sum_{j<D} A_{j+1}^{q-1}(Y_{j+1}-Y_j)
 \le q\,\mathbb E[A_D^{q-1}Y_D]
$$
by predictability and summation by parts using $Y_j\ge0$. The martingale $Y-A$ has increments $h_{j+1}-H_j=\pm w_j$. The discrete martingale square-function inequality (Burkholder–Davis–Gundy, with Doob's inequality) now gives
$$
 \left\|\max_j h_j\right\|_q+
 \left\|\left(\sum_{j<D} w_j^2\right)^{1/2}\right\|_q
                              \le C_r/M.                        \tag{20}
$$
These are joint norms over tree and path, not bounds on every individual tree.

**Signed biases along a fixed spatial path.** Spread each leaf's deletion mass uniformly on its cell, giving a distribution with continuous piecewise linear CDF $F_Q$. Write $G(z)=F_Q(z)-z$. For any internal node $v$ let $\beta_v=q_{v,\mathrm{left}}-q_{v,\mathrm{right}}$ in spatial order, so $|\beta_v|=b_v$ from (8). When we refine the linear interpolation of $G$ on an interval to also interpolate its midpoint, the increment at $z$ is $\beta_v\Lambda_v(z)$, where $\Lambda_v$ is the piecewise linear tent zero at both endpoints and $1/2$ at the midpoint. This follows by comparing the left child's mass with half the parent mass.

Stop interpolation on the path of $Z$ at the first forced node, or at the terminal leaf; call this depth $\tau$. The sum through the ordinary splits is
$$
              \sum_{j<D}{\bf1}_{j<\tau}\,\beta_{v_j}\Lambda_{v_j}(Z).           \tag{21}
$$
For its martingale argument use a **different** filtration. Fix $Z$ initially, and reveal successively the child counts at each node on its path. Given all prior reveals, swapping the two subtrees of the current node preserves their information and reverses the signed bias. The tree law is invariant, and the event that the current split is ordinary and no earlier split was forced is preserved by this swap. Thus each summand in (21) has conditional mean zero, even though deciding if the current split is forced uses the current reveal. Its square is at most $a^2 w_j^2$. The other direction of the discrete martingale square-function inequality and (20) bound the $L^q$ norm of (21) by $C_r a/M$.

At a leaf the interpolation is exact. If $\tau<D$, the error of linear interpolation at $Z$ is at most $q_{v_\tau}$ by monotonicity of $F_Q$ on that interval. One child there is empty, with inverse $P_{v_\tau}/a$, so
$$
  P_{v_\tau}/a\le h_{\tau+1}+2w_\tau .
$$
Before stopping we have $t_{v_{j+1}}=t_{v_j}/2\pm w_j$ and $t_o=0$, so $|t_{v_\tau}|\le2\max_{j<D}w_j$. Hence
$$
 q_{v_\tau}\le a(\max_j h_j+4\max_{j<D}w_j).
$$
This avoids any loss proportional to the number of levels below a forced split. We have proved
$$
                           \|G(Z)\|_q\le C_r a/M .                \tag{22}
$$

Finally let $U$ be the demand in the sampled period. Conditional on the count tree, $U$ is uniform, and the proxy match $Y=F_Q^{-1}(U)$ lies in the actual matched cell almost surely. For any power $p\ge1$,
$$
 \mathbb E[|U-Y|^p\mid\text{tree}]
   =\int_0^1|G(z)|^p\,dF_Q(z)=\int_0^1 |G(z)|^p\,dz .
$$
Indeed $F_Q(Y)=U$ almost surely by continuity. In the last identity $dF_Q=dz+dG$, and $\int |G|^p\,dG=0$ by the endpoint values $G(0)=G(1)=0$ and absolute continuity. This also covers zero-mass intervals. The actual match is within $1/n$ of the proxy. The triangle inequality, (22), and $a=O_p(D)$ prove (7), finishing the proof of (1)–(3).

## 7. Scope of the bounds

For a uniform independent period $J$ in $1,\dots,T$, (1) also gives the tail bound
$$
 \Pr(R_J>u)\le \min\{1,\ C_p u^{-p}[(L(m)/m)^p+S_p(T)/T]\}
 \qquad(u>0).
$$
The second term in brackets can be deleted under the iid, grid or stationary policies above. The policy's parameter may depend on the chosen power. This is not a claim about a common constant over all moments, about the maximum over an infinite horizon, or about a pointwise stationary lower bound for each specified initial state. For $T\ll m$ the arbitrary-start behavior is governed by (2), and for a fixed $m$ the start-up contribution to the average vanishes as $T\to\infty$.
