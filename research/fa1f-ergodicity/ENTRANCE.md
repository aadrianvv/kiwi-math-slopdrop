# Entrance from arbitrary compact initial sets in the FA-1f scaling limit

Research draft. Companion to [NET.md](NET.md) and [PAIR.md](PAIR.md). In particular this removes the distinctness and bounded-cardinality conditions from the deterministic case of (N1).

**Theorem.** In the ordinary one-dimensional FA-1f model, let the initial infection sets $A_0=A_0(q)$ be deterministic, finite and nonempty. Suppose $q A_0$ converges in Hausdorff distance to a nonempty compact subset $K$ of the line. As $q\downarrow0$,
$$
                  (q A_{t/q^3})_{0\le t\le T}
                        \ \Longrightarrow\ (\xi^K_t)_{0\le t\le T}  \tag{E1}
$$
for each fixed $T$, with the same Brownian-net point-set limit as in [NET.md](NET.md), and even in the Skorokhod topology for nonempty compact sets with the usual Hausdorff distance. For example one can fill every site of a bounded macroscopic interval initially. No initial spacing, density or entropy assumption is needed. This is not a claim of convergence of the full net of paths.

Use the notation of [PAIR.md](PAIR.md); $N=|A|$, $D=\max A-\min A$ is the span, and $\mathcal A$ is the generator in original time with infection probability $q$, $p=1-q$. Throughout suppose $q(D_0+1)\le K_0$ for a fixed bound $K_0$. Constants may depend on this bound. The estimated times in §§1–3 are **unscaled** unless otherwise indicated.

## 1. Cost of microscopic clusters

Let $P,B,U$ count the occurrences of the words $11,101,111$, respectively, allowing overlaps and writing one for an infection. The following inequalities hold:
$$
             \mathcal A P\le4qN-2pP,\qquad
             \mathcal A U\le q(B+2P)-3pU.                         \tag{E2}
$$
For the first, each birth can create at most two pairs and every pair can lose either endpoint. For the second, a missing middle of a triple requires a $101$, a missing end requires a pair, and each of the three members can heal.

For each maximal run of consecutive infections of length $k$ assign weight $\psi(1)=1$, $\psi(k)=(k+1)/3$ for $k\ge2$. Write $\Psi$ for the sum. The death part of its generator is identically zero. For instance in the pure death system the eventual survivors are exactly the strict local maxima of the independent first ring times in each run, using only initially infected neighbors. An earlier ring at a neighbor removes that neighbor since the site in question is still infected; a later one forces removal of the site itself. Hence the expected eventual count is $\psi(k)$ (endpoints of nonsingleton runs contribute $1/2$, interior sites $1/3$), and harmonicity follows. Extending a nonsingleton by one increases the weight by $1/3$; extending a singleton leaves it unchanged. Joining two runs by a birth decreases the weight by $1/3$ per singleton among the two, and has zero effect if neither is a singleton. The number of joining locations touching a nonsingleton is at most $2P$. Thus
$$
                      \mathcal A\Psi\le C q P-\tfrac13 q B .
$$
In particular for $0\le s<t$ and small $q$, Dynkin's formula and (E2) give
$$
 \begin{aligned}
   E\int_s^t P\,du&\le C\left(E N_s+ q E\int_s^t N\,du\right),\\
   E\int_s^t (U+q B)\,du&\le C\left(E N_s+ q^2 E\int_s^t N\,du\right).
                                                                    \tag{E3}
 \end{aligned}
$$
Here $P,U,\Psi\le N$. The integrated bounds and subsequent generator calculations can be localized and passed to the limit: on each bounded interval of original time the largest span is dominated by the initial span plus the number of exterior births, of total rate $2q$. In fact the corrected front drifts (B3) in [PAIR.md](PAIR.md) give the stronger mean estimate
$$
                             E D_t\le D_0+1+2q^2t.                 \tag{E4}
$$

## 2. Coming down to bounded mean count at a random positive scaled time

Track every positive finite gap (maximal healthy run between infections). They never split or merge; a new one is born of length one by healing the middle of a $111$. Write $\ell$ for its length, and $Y_1,Y_2,\ldots$ at either tip for the infection indicators behind that infection, **away** from the gap. Let
$$
                 Z=\ell+\tfrac p2(Y_1^{\rm left}+Y_1^{\rm right}).
$$
While $\ell\ge2$, each tip has the same local rates for advancing, retreating and updating its exterior neighbor as a front with an empty half-line ahead. The two inward birth sites are distinct. By (B3) the instantaneous drift of $Z$ is
$$
                    -2q^2+\tfrac{p^2}2
                              \sum_{\rm tips}Y_1Y_2 .               \tag{E5}
$$
All jumps of $Z$ have size at most one, and each inward birth decreases it by at least $1/2$. These formulas for a step from length at least two include a step ending at length one. At length one, ignoring the closing birth, the drift contribution per tip is
$$
          pY_1(1-p/2+pY_2/2)+(p/2)(q-Y_1)
                              \le C q+C Y_1Y_2 ,
$$
from retreats and first-site refreshes. The closing birth counts as loss of the gap, not two separate advances.

For an integer $M\ge6$ put $f_M(z)=\int_0^z(1-u/(2M))_+\,du$ and sum $f_M(Z)$ over the finite gaps to get $F_M$. It is nonnegative and at most $D+N$. Let $S_M$ count gaps with $2\le\ell\le M$. Concavity, (E5), and the preceding length-one bound imply
$$
              \mathcal A F_M\le-\frac{q}{8M} S_M+C(U+qB).           \tag{E6}
$$
Indeed in the indicated length range the function is quadratic throughout every jump, subtracting the squared jump divided by $4M$ from the tangent; use the two inward births. Elsewhere use the tangent bound and $0\le f'_M\le1$. Length-one gaps are counted by $B$, and the sum of the products $Y_1Y_2$ over tips is at most $2U$. A closing birth removes a nonnegative term; each newly created gap costs at most two, at total rate $p U$. The argument sums generator contributions, so shared exterior sites between different gaps need no independence.

Each consecutive pair of infections is adjacent, bounds a length-one gap, contributes to $S_M$, or delimits a gap longer than $M$. Hence
$$
                        N\le1+P+B+S_M+D/M .
$$
Integrate, apply (E3), (E4), (E6) and put $I(t)=E\int_0^t N\,du$. This gives
$$
 I(t)\le C\left[\frac Mq(D_0+N_0+1)
       +t\left(1+\frac{D_0+1+2q^2t}{M}\right)\right]+C(q+Mq) I(t).
$$
In particular, with a sufficiently small absolute $\delta_0>0$ and
$q^{-3/2}\le t\le\delta_0 q^{-3}$, choose $M=\lceil\sqrt{qt}\rceil$. Absorbing the last term gives
$$
                   I(t)\le C_{K_0}\sqrt{t}\,q^{-3/2}.              \tag{E7}
$$
For an independent uniform scaled time $V\in[\delta,2\delta]$, $0<2\delta\le\delta_0$, it follows that
$$
                         E N_{V/q^3}\le C_{K_0}/\sqrt\delta          \tag{E8}
$$
for $q$ sufficiently small at fixed $\delta$. This is a random-time bound, not a monotonicity assertion about the count.

## 3. Small-time control in both directions

We prove that for every $\epsilon>0$,
$$
 \lim_{\delta\downarrow0}\limsup_{q\downarrow0}
 \sup_{q(D_0+1)\le K_0}
 \mathbb P\!\left(\sup_{0\le s\le\delta/q^3}
             d_{\rm H}(q A_s,q A_0)>\epsilon\right)=0 .             \tag{E9}
$$
The reverse direction of Hausdorff distance matters: bounds on the two outer fronts alone would not establish this.

In a time slab, track each of the two exterior fronts and every tip of every finite gap during each excursion with $\ell\ge2$. An excursion begins at the start of the slab if applicable, otherwise upon reaching length two, and is stopped at its next drop to length one or at the slab end. A tip has inward position $X$ in oriented coordinates (the exterior fronts are oriented outward from the set). The corrected position $X-pY_1/2$ has drift $q^2-p^2Y_1Y_2/2$, bounded jumps, and predictable bracket rate at most $C(q+Y_1)$ by (B3)–(B4). These identities apply up to and including each stopping jump.

First choose a deterministic $s_0$ between $q^{-3/2}/2$ and $q^{-3/2}$ with $E N_{s_0}\le C_{K_0} q^{-3/4}$ by (E7) at $q^{-3/2}$. On the early slab $[0,s_0]$ we claim that with probability tending to one every tracked tip throughout its excursion moves by at most $\epsilon/q$ in absolute displacement from its starting location. To see this, during an excursion the product $W=Y_1Y_2$ has generator
$$
               \mathcal A W=qY_2+2qY_1+pY_1Y_2Y_3-3W
                                         \le 3q-2W .
$$
Indeed when $Y_1=1$ site 2 is facilitated, and the shifts have the usual local form. Hence $\int W$ during an excursion is at most $(1+3q s_0+\sup|M_W|)/2$ for its stopped Dynkin martingale. This bounds also the integrated absolute drift of the corrected position up to fixed factors and the cost $q^2s_0$. Both the position and $W$ martingales have bounded jumps and bounded relevant rates. Conditional on any start, a deviation of order $\epsilon/q$ of either martingale maximum therefore has probability at most $C_\epsilon e^{-c_\epsilon q^{-1/2}}$: use the exponential martingale with parameter a small multiple of $\epsilon\sqrt q$ and time at most $q^{-3/2}$. The deterministic terms are $o(1/q)$. The expected number of excursions starting in the slab is polynomially bounded in $1/q$ since it is at most a constant times the initial count plus the number of flips and the latter has rate bounded by $C N$. Summing the conditional estimates at the start stopping times proves the claim.

Next take the slab $[s_0,t]$, $t=\delta/q^3$ for small fixed $\delta$. Restart all excursion records at $s_0$. At every instant there are at most $2N+2$ tracked tips, the sum of their $Y_1$'s is at most $2P$ and that of their $Y_1Y_2$'s at most $2U$. Thus the expected **sum** of their integrated absolute drifts, multiplied by $q$, is bounded by
$$
           C q\left(q^2 I(t)+E N_{s_0}\right)
                            \le C_{K_0}(\sqrt\delta+q^{1/4})
$$
by (E3), (E7). Similarly the expected sum of squared martingale maxima multiplied by $q^2$ is at most
$$
           C q^2\left(q I(t)+E N_{s_0}\right)
                            \le C_{K_0}(\sqrt\delta+q^{5/4}).
$$
Here use Doob's inequality for each excursion from its start, then sum the expected brackets; the number of starts is almost surely finite, or one may truncate and pass by monotone convergence. Hence the probability of any displacement through an excursion exceeding $\epsilon/q$ has vanishing iterated limit, by Markov's inequality and bounded position corrections.

Finally suppose the displacements on one slab are bounded by $r$ in lattice units. Any initial gap of length greater than $2r+3$ retains its middle beyond distance $r+1$ from its two initial endpoints: it cannot have dropped to length one. The two exterior fronts also stay within $r$ of their starting positions. Thus each current infection lies within $r+2$ of some initial infection. Conversely, for an initial infection now in a gap, if the current excursion began when the gap reached length two during the slab, the gap has length at most $2+2r$. If it was already an excursion at the slab start, the initial infection was outside its initial open interval, and at least one endpoint remains within $r$ of that site if the gap now covers it. Length-one gaps and the exterior regions satisfy the same bound $r+2$ by inspection. This proves both directions on each slab. Combine by the triangle inequality, using a smaller $\epsilon$ for the displacement estimates, to prove (E9).


## 4. Removing all cardinality and separation hypotheses

Fix $T>0$ and a bounded Lipschitz test on the indicated Skorokhod path space. For a deterministic rescaled starting set $F$ and $0\le v\le T$, let $J_q(v,F)$ be the expected test value for the process started at lattice set $F/q$, read at scaled times $(t-v)_+$; thus the path is held constant through time $v$. Write $J(v,F)$ for the corresponding Brownian-net expectation.

The latter function is continuous in $v,F$ on nonempty compact sets. Indeed [Sun–Swart, Lemma 8.2 and proof of Theorem 1.11, especially (8.12)](https://arxiv.org/pdf/math/0610625#page=50) give almost sure convergence of the compact families of paths for a deterministic converging sequence of starting sets, with the same starting time. This gives uniform Hausdorff convergence of the time slices in the compactified line over the given horizon. The limiting family stays bounded in ordinary space on this horizon: its extreme paths are Brownian motions with drift. Thus convergence also holds in ordinary Hausdorff distance, and time shifts are continuous at the continuous limiting path. For the same topology, [NET.md, (N1)](NET.md) for finitely many distinct limiting positions continues to hold, by the outward bound (N10) for both extremes. Indeed the discrete paths stay in a fixed bounded interval with arbitrarily high probability uniformly as $q\to0$ by enlarging the interval, and on nonempty closed subsets of such an interval the ordinary Hausdorff and local Fell topologies coincide. Equivalently use the almost sure representation of convergence to a continuous path in the latter compact state space and restrict the comparison to paths confined in a common bounded interval.

It follows by subsequential compactness that
$$
                 \sup_{v,F}|J_q(v,F)-J(v,F)|\longrightarrow0          \tag{E10}
$$
for $F$ on the rescaled lattice in a fixed bounded closed interval, of fixed finite cardinality, with any fixed positive minimum separation (vacuous for a singleton), and $v\in[0,T]$.

### 4.1. Boundedly many seeds which may coalesce macroscopically

First consider a sequence of starting sets as in (E1) with uniformly bounded cardinality. Pass to a subsequence where the cardinality is fixed and each scaled position converges. Group the sites by common limiting point $z\in K$. For the short interval up to scaled time $2\delta<T$, one may replace the process by independent copies from the separate groups with error probability tending to zero as $\delta\downarrow0$ after the limsup in $q$. Indeed take disjoint fixed neighborhoods of the finitely many $z$, with positive separation. Until the groups leave their neighborhoods the separate processes use disjoint clocks and their union evolves by the correct rule, by the argument of [NET.md, §6.3](NET.md). The exit probabilities are controlled by (E9).

Take the common independent time $V$ of (E8). With probability tending to one in this iterated limit, each of the separate processes is **a microscopic singleton** at $V/q^3$. To see this for any one group, use the convergence of the scaled singleton occupation in [PAIR.md, (B10) and §6](PAIR.md), valid for the bounded initial counts here, with the limiting two extremes both starting at $z$. Thus the probability of being nonsingleton at that time converges at fixed $\delta$ to
$$
                       \frac1\delta E\int_\delta^{2\delta}
                                          \mathbf1_{\{D^*_t>0\}}\,dt ,
$$
where $D^*$ is the limiting span. This follows from the occupation convergence, not just from convergence of the span. By (B2), $D^*_t=t+M_t\ge0$ for a continuous martingale with bracket $2\int_0^t\mathbf1_{\{D^*_s>0\}}\,ds$. Hence $E D^*_t=t$ and $E(D^*_t)^4=O(t^2)$ at small $t$ by the martingale moment inequality. Hölder gives
$$
       2 E\int_0^t\mathbf1_{\{D^*_s>0\}}\,ds
                    \le E(D^*_t)^2
                    \le (E D^*_t)^{2/3}(E(D^*_t)^4)^{1/3}
                    =O(t^{4/3}) ,
$$
which proves the assertion by a finite union bound.

Now replace the scaled path through $V$ by its value $F=q A_{V/q^3}$ there. This changes the expected test by an amount tending to zero in the iterated limit by (E9). The expectation on the modified path is exactly $E J_q(V,F)$ by the Markov property, conditioning on the independent time and the state. By the preceding arguments $F$ has one site in each chosen neighborhood and no others with probability tending to one, so (E10) permits replacement by $E J(V,F)$ with vanishing error. No conditioning on the future success of a coupling is involved. Since $F$ approaches $K$ in probability in the iterated limit by (E9), continuity gives $J(0,K)$ in the limit. This argument works on every such subsequence, proving (E1) for uniformly bounded counts.

### 4.2. Arbitrary compact starts

By this last conclusion and the same subsequential compactness argument, (E10) now holds for all nonempty rescaled lattice sets in a fixed bounded closed interval with cardinality at most any fixed $m$, without separation. Indeed a limit may have fewer points; §4.1 is exactly the convergence needed in this case.

Apply the same independent-time restart to a general start in (E1). Again the initial-path error vanishes by (E9), and $F=q A_{V/q^3}$ approaches $K$ in probability in the iterated limit. The probability of leaving a fixed bounded interval containing a neighborhood of $K$ thus becomes negligible. At fixed $\delta$ the probability that $|F|>m$ is at most $C_{K_0}/(m\sqrt\delta)$ for sufficiently small $q$ by (E8). On the bounded interval and count event apply the upgraded (E10), first taking $q\to0$ at fixed $\delta,m$, then $m\to\infty$. Finally let $\delta\downarrow0$ and use continuity of $J$ as before. This proves (E1).
