# FA-1f: Brownian-net convergence from every initial closed set

Research draft. This extends [ENTRANCE.md](ENTRANCE.md). The extra difficulty is localization in a nonattractive model: an arbitrary initial set need not have even one empty site. We first obtain sparse regions at a random time using weighted estimates, then show that at least one out of many candidate barriers persists simultaneously in two copies. Independence of the barriers is neither assumed nor necessary.

## 1. Statement

Use the standard one-dimensional FA-1f refresh dynamics and the notation in [NET.md](NET.md). Let $\mathcal F$ denote the space of closed subsets of the line, including the empty set, with the local Fell topology. One compatible compact metric is given by a summable weighted sum of absolute differences of $1\wedge\mathrm{dist}(z,\cdot)$ over a countable dense set of real $z$, with distance to the empty set infinite. Let $K\in\mathcal F$, and let $\xi^K$ be the Brownian-net point-set process with diffusion variance one and extreme drifts $\pm1/2$, using the empty process for an empty start.

**Theorem.** Suppose the initial infection sets $A_0(q)\subseteq\mathbb Z$ are deterministic and $q A_0(q)\to K$ in $\mathcal F$. Then for every $T<\infty$,
$$
                (q A_{t/q^3})_{0\le t\le T}
                      \ \Longrightarrow\ (\xi^K_t)_{0\le t\le T}
                     \quad\text{in }D([0,T],\mathcal F).           \tag{L1}
$$
This includes filling the entire line initially. No density, count, spacing, entropy or tail assumption is imposed. The conclusion is about the infection sets as paths, not their microscopic multiplicities or the net of individual ancestral paths. It also holds for convergence in law of the initial closed sets, taking the Brownian net independent of the random start, as shown at the end.

The proof uses $p=1-q$ and the generator $\mathcal A$ in original, unscaled time. All positions of sites are in lattice units unless multiplied by $q$. We use the usual graphical construction with common rate-one clocks and independent Bernoulli$(q)$ outcomes. In particular any prescribed bounded region in scaled space through time $T/q^3$ may, with probability tending to one, be treated using the initial configuration restricted to $[-q^{-4},q^{-4}]$ in lattice units. This follows by the ordered nearest-neighbor clock path bound: to influence the region from outside requires a path of at least $\lfloor q^{-4}/2\rfloor$ successive rings. For length $n$ the probability is bounded by summing the expected number of paths, at most $O(q^{-1})2^n(T/q^3)^n/n!$ when counted backwards from the region (ignore any intervening same-site dependencies). This also gives the standard local construction from infinite configurations. This crude bound is used only for estimates on a fixed scaled window, **not** for a reduction to starts in a fixed compact set.

## 2. Local sparsity at a random time

For a real center $z$, put
$$
               w(u)=e^{-\sqrt{1+u^2}},\qquad w_i=w(q i-z).
$$
Both first and second derivatives are bounded by $Cw$, and weights at bounded scaled distances are comparable. We show the following estimates with absolute constants for small $q$, uniformly in the initial configuration and $z$:
$$
 \begin{split}
 I_w(t):=E\int_0^t N_w(s)\,ds &\le C\sqrt t\,q^{-3/2},
                 \qquad q^{-3/2}\le t\le\delta_0 q^{-3},\\
 E N_w(V/q^3)&\le C/\sqrt\delta,\qquad
                        V\ \text{uniform on }[\delta,2\delta].
 \end{split}                                                       \tag{L2}
$$
Here $N_w=\sum_{i\in A} w_i$, $\delta_0>0$ is absolute, $0<2\delta\le\delta_0$, and the **scaled** time $V$ is independent with $\delta$ fixed in the second assertion. We first use finite configurations, without any bound on their diameter. The same estimates then follow for any start by the graphical approximation and Fatou's lemma.

Weight each occurrence in the counts $P,B,U$ of $11,101,111$ by its leftmost weight, writing $P_w,B_w,U_w$. Then
$$
 \begin{aligned}
 E\int_s^t P_w\,du&\le C\Big(E N_w(s)+ q E\int_s^t N_w\,du\Big),\\
 E\int_s^t (U_w+qB_w)\,du&\le C\Big(E N_w(s)+q^2 E\int_s^t N_w\,du\Big).
 \end{aligned}                                                      \tag{L3}
$$
Indeed (E2) of [ENTRANCE.md](ENTRANCE.md) is unchanged up to constants on the positive terms. The death-harmonic potential is now
$$
            \Psi_w=\sum_{i\in A}
                       \frac{w_i}{1+\mathbf1_{\{i-1\in A\}}+\mathbf1_{\{i+1\in A\}}}.
$$
It is again the expected final weight under deaths alone by the local-maxima description. Extending a singleton to an adjacent pair changes this by at most $Cq w_i$ in absolute value. A joining birth between two singletons decreases the value by at least a fixed multiple of its site weight for small $q$. All other possible births touch a nonsingleton and have total positive cost at most $CqP_w$ per unit time. Thus
$\mathcal A\Psi_w\le Cq^2 N_w+CqP_w-cq B_w$, which gives (L3) on integration as for (E3).

For each finite gap, use $\ell,Z,Y_1,Y_2$ and the function $f_M$ of [ENTRANCE.md, §2](ENTRANCE.md). In particular $Z=\ell+p(Y_1^{\rm left}+Y_1^{\rm right})/2$. For the left tip $x$, put
$$
             X=x-\tfrac p2 Y_1^{\rm left},\qquad W=w(q X-z).
$$
Use the *corrected* position for the weight. Sum $W f_M(Z)$ over gaps to form $F_{M,w}$, with $M\ge6$, $qM\le1$. Since $f_M(Z)\le \min(M,\ell+1)$ and the first $\min(M,\ell)$ sites in different gaps are disjoint with weights comparable to $W$, we have $F_{M,w}\le C/q$. Let $S_{M,w}$ be the sum of $W$ over gaps with $2\le\ell\le M$. We claim
$$
 \mathcal A F_{M,w}
       \le -\frac{q}{8M} S_{M,w}
            +C(U_w+q B_w+q P_w+q^2 N_w).                           \tag{L4}
$$

To check this, for a gap of length at least two the weighted $W\mathcal A f_M$ term is bounded as in (E6). Only gaps of length at most $2M+1$ need be charged for this term, since $f_M$ remains constant through any jump from a larger length. Thus even right-tip costs use comparable weights. For the term from moving the weight, (B3)–(B4) of [PAIR.md](PAIR.md) and Taylor's inequality give, using the left-tip bits,
$$
 |\mathcal A W|
        \le C W \big(q^3+qY_1Y_2+q^2Y_1\big).
$$
This is multiplied by at most $M\le1/q$. The cross term from products of jumps is at most $C W q(q+Y_1)$ per unit time because only weight-changing jumps matter and $f_M$ is 1-Lipschitz. Each tip contributes a $Y_1$ only next to a pair and $Y_1Y_2$ only next to a triple. For length one discard the nonpositive closing term, retain the length-one estimate for $f_M$, and bound all additional weight changes, including cross terms, by $C W q(q+Y_1)$ since $f_M$ here is bounded. A newly created gap costs at most a constant times the weight of a healing middle of $111$. Summing proves (L4).

Finally
$$
           N_w\le C\big(1+ P_w+B_w+S_{M,w}+1/(qM)\big)
$$
by counting from each infection to its right neighbor in the ordered set, charging long gaps to the first $M$ healthy sites and allowing for a last infection. Integrate and use (L3)–(L4), $N_w(0)\le C/q$, to get
$$
      I_w(t)\le C\left(\frac M{q^2}
                          +t(1+1/(qM))\right)+C(q+Mq)I_w(t).
$$
Take $M=\lceil\sqrt{qt}\rceil$ and $\delta_0$ sufficiently small. Absorption gives both parts of (L2). In particular for $R\ge1$,
$$
        E\, |q A_{V/q^3}\cap[-R,R]|\le C(R+1)/\sqrt\delta,          \tag{L5}
$$
by covering with bounded intervals and translating the weight. The proof did not use spatial averaging of the initial configurations.

## 3. Small-time control in a fixed window

For any compatible metric $d$ on $\mathcal F$,
$$
 \lim_{\delta\downarrow0}\limsup_{q\downarrow0}\sup_{A_0}
        \mathbb P\left(\sup_{s\le\delta/q^3}d(qA_s,qA_0)>\epsilon\right)=0
                 \qquad(\epsilon>0).                                \tag{L6}
$$
It suffices to control the truncated distances on each fixed $[-R,R]$. Thus, by §1, work with finite nonempty starting sets in $[-q^{-4},q^{-4}]$; the empty case is constant. Choose the weight at center zero and $s_0\in[q^{-3/2}/2,q^{-3/2}]$ with $E N_w(s_0)\le C q^{-3/4}$ by (L2).

As in [ENTRANCE.md, §3](ENTRANCE.md), track each exterior front and each tip of a finite gap on each excursion with $\ell\ge2$, including the last jump down to length one. Restart the records at slab boundaries. On the early slab $[0,s_0]$, use exactly the martingale maximum estimate there, which is uniform in the starting configuration of any excursion. Its exceptional probability per start is at most $C_\epsilon e^{-c_\epsilon q^{-1/2}}$ for displacement $\epsilon/q$. The expected number of starts is still polynomial in $1/q$: there are only polynomially many sites in the initial span and total exterior birth rate $2q$, and the total flip rate is at most a constant times one plus the span. Hence all early displacements are controlled simultaneously.

In the later slab $[s_0,t]$, $t=\delta/q^3$, use a bounded smooth nondecreasing odd function $h$ equal to the identity on $[-R-2,R+2]$, constant outside $[-R-3,R+3]$. For the oriented tip position $x$ and $X=x-pY_1/2$, track $h(qX)$. In oriented coordinates both exterior fronts advance out of the set; gap tips advance into the gap. Taylor's inequality, (B3)–(B4), and constancy outside a bounded window give the following absolute drift bound and bracket-rate bound respectively:
$$
 \begin{aligned}
              & C_R w(q x)\big(q^3+q^2Y_1+qY_1Y_2\big),\\
              & C_R w(q x)\big(q^3+q^2Y_1\big).
 \end{aligned}
$$
The weight is even. As in (E9), sum over all active tips, charge pairs and triples with comparable weights, then sum the expected time integrals over excursions. By (L2)–(L3) the expected total integrated absolute drift is at most
$C_R(q^3 I_w(t)+q E N_w(s_0))\le C_R(\sqrt\delta+q^{1/4})$,
and the expected sum of squared martingale maxima, by Doob's inequality, is at most $C_R(q^3 I_w(t)+q^2 E N_w(s_0))$. Thus with probability tending to one in the iterated limit, all excursion displacements measured by $h$ are at most any given $r>0$, including the uniformly vanishing position corrections.

For specificity, clip scaled coordinates at $\pm(R+2)$; this is a 1-Lipschitz postcomposition of $h$. If all clipped tip displacements are bounded by $0<r<1/4$ in a slab, then each current infection in $[-R-1,R+1]$ is within $r+2q$ of some infection at slab start. Otherwise it was in an initial gap whose clipped endpoints (or only endpoint for an exterior gap) were farther than $r+2q$ away. This gap could neither have released that site nor dropped to length one. Conversely if an initial infection in the window is now in a gap, then either the gap has length one, a clipped endpoint moved across the site from its initial side by at most $r$, or the current excursion began at length two during the slab. In the last case its clipped endpoints are at most $2r+3q$ apart, so the nearer is within $r+2q$. Any clipped endpoint this close to the window site is an actual endpoint. Exterior gaps use the single tracked front. Thus truncated distances on $[-R,R]$ differ from their values at slab start by at most $r+2q$. The two slabs and arbitrary small $r$ prove (L6).

## 4. Common barriers under the basic coupling

Fix $\rho>0$, $T<\infty$. Start two copies, with the same clocks and outcomes, from **any** two configurations sharing $m$ empty intervals
$$
                   [b_i-\rho,b_i+\rho],\qquad 1\le i\le m,
$$
in scaled space, with centers mutually at least $4\rho$ apart. They need not agree anywhere else. We claim that except with probability at most
$$
                            C_{\rho,T}\left(\frac1m+q^2\right),       \tag{L7}
$$
for sufficiently small $q$, at least one of the middle intervals $[b_i-\rho/3,b_i+\rho/3]$ remains empty in both copies through time $T/q^3$. First prove this for finite configurations. The bound transfers to arbitrary starts by taking larger and larger finite restrictions at fixed $q$ and using the graphical construction on the given finite windows.

### 4.1. A killed subsolution

For a center $b$ track up to four tips: on each side in each copy use the nearest infection to the center. If there is none on one side, omit that term; while the middle is empty such a side stays empty. The tips point toward $b$. Write $e=+1$ on the left and $-1$ on the right, $x$ for the oriented position (physical site index multiplied by $e$), $X=x-pY_1/2$. Put
$$
  g(u)=4(1+u/\rho)_+^2,\qquad
  \Phi=\sum_{\rm tips}\big[g(qX-eb)+D_\rho q^2Y_1\big],
                 \qquad H=(1-\Phi)_+^2 .
$$
Here $D_\rho$ is a fixed positive constant chosen below. Kill $H$ permanently upon first reaching $\Phi\ge1$. Initially $\Phi\le4D_\rho q^2$; while alive each actual tip is at distance at least $\rho/2-q$ from the center in scaled coordinates. These facts justify use of the single-front identities up to and including the killing jump, and the middle stays empty while $H>0$.

At an alive state, (B3) gives $\mathcal A Y_1=2(q-Y_1)+pY_1Y_2\le 2q-Y_1$. The first derivative of $g$ is nonnegative and bounded on the relevant range, with Lipschitz constant depending only on $\rho$. Thus the generator of each $g$ term is bounded above by $C_\rho(q^3+q^2 Y_1)$ using the drift upper bound $q^2$ of $X$ and the bracket-rate bound $C(q+Y_1)$. Choose $D_\rho$ large enough. By linearity, for the coupled generator, including the proposed change of $\Phi$ at a killing jump,
$$
                             \mathcal A\Phi\le C_\rho q^3.            \tag{L8}
$$

We need a bound proportional to $H$ right up to the cutoff. If $1/2\le\Phi<1$, some tip has $g\ge1/10$ for sufficiently small $q$. Among tips of that orientation choose one with largest **actual** inward coordinate $x$, retaining the lower bound $g\ge1/20$ since the position correction is at most $q/2$ in scaled units. At rate $q$ the site just ahead receives an infection mark. It is healthy and facilitated; $X$ increases by at least $1/2$, and $Y_1$ becomes one. The other copy cannot cancel the increase: for a tied tip it advances too, for a strictly trailing one the mark is ahead of its first possible birth site, and the opposite tips are far away. Thus at rate at least $q$ we have $\Delta\Phi\ge c_\rho q$. This argument also applies with missing tips.

Write $d_0=1-\Phi>0$. Convexity gives a nonnegative tangent remainder for $H$ at every jump, and for $\Delta\Phi=u>0$ that remainder is at least $\min(u^2,d_0 u)$. By (L8), near the cutoff
$$
             \mathcal A H\ge -C_\rho q^3 d_0
                            +c_\rho q^2\min(q,d_0).
$$
The positive term dominates for all sufficiently small $d_0$ and small $q$. For $d_0$ bounded below we use just (L8) and the tangent inequality. Consequently for some $C_\rho$ throughout the killed process,
$$
                         \mathcal A H\ge -C_\rho q^3 H.              \tag{L9}
$$
All increments here are those before killing or to the killed value zero; no generator evaluation after killing requires a tracked tip.

### 4.2. Many barriers, possibly tracking identical infections

The process $e^{C_\rho q^3s}\sum_{i=1}^m H_i(s)$ is a submartingale, with initial value at least $m/2$ for small $q$. We bound the expected bracket of its martingale part through time $T/q^3$ by $C_{\rho,T}(m+m^2 q^2)$. For any tracked tip through its corresponding kill or horizon $\tau$, integration of $\mathcal A Y_1\le2q-Y_1$ gives
$$
                             E\int_0^\tau Y_1\,ds\le1+2T/q^2 .
$$
Its relevant jump rate is bounded by $C(q+Y_1)$ and each $g$ change is $O_\rho(q)$. Thus its expected sum of squared $g$ changes is $O_{\rho,T}(1)$ and for the $D_\rho q^2Y_1$ correction it is $O_{\rho,T}(q^2)$.

At a single clock mark, the $g$ terms can change for at most one center: a changing tip must be within $\rho+O(q)$ of its center and the mark within one site of the tip. For this center there are at most four terms. In contrast the small correction terms might change at all $m$ centers, for instance if several empty intervals belong to a single long gap. Bound the square of that sum by $4m$ times the sum of their squares. Since $(1-u)_+^2$ is 2-Lipschitz on $u\ge0$, these two estimates give the asserted bracket bound, with the exponential factor bounded by $e^{C_\rho T}$. The estimates include killing jumps. If every barrier dies the submartingale ends at zero and its martingale part has fallen by at least $m/2$. Chebyshev's inequality gives (L7).

## 5. A compact restart and the limit

Take the random time $V$ of (L2), with $0<2\delta<\min(T,\delta_0)$. At time $V/q^3$ start a second process from the restriction of the state to $[-R,R]$ in scaled space. Use the same future clocks in both processes. For each fixed $B<\infty$,
$$
 \lim_{R\to\infty}\limsup_{q\downarrow0}
 \mathbb P\big(\text{the two processes differ on }[-B,B]
                         \text{ at some scaled time in }[V,T]\big)=0.
                                                                     \tag{L10}
$$
Here $\delta$ is fixed. In each of the strips $[R/2,R]$ and $[-R,-R/2]$ choose $\asymp R/\rho$ deterministic candidate intervals of radius $\rho$, centers separated by at least $4\rho$, all contained in the strip. Each candidate not empty at the restart uses at least one distinct infection. By (L5), with probability at least $1-C\rho/\sqrt\delta$ at least half the candidates on each side are empty, for $R$ sufficiently large and $q$ small. Condition on $V$ and the restart configuration and apply (L7) on each side to the empty candidates, with the same horizons bounded by $T$. The conditional probability of failure is at most $C_{\rho,T}(\rho/R+q^2)$. Two surviving middle intervals contain common permanently healthy sites for all these times. Between them the copies started equal and evolve identically by the local rule and common clocks. This reasoning is pathwise: it does not condition the interior dynamics on which barriers survive. Taking $q\to0$, then $R\to\infty$, then $\rho\downarrow0$ proves (L10). No lower density or uniform distribution of the occupied sites in the strips is needed.

Fix a bounded Lipschitz test on $D([0,T],\mathcal F)$, and again write $J_q(v,F)$ for the expected test of the process with rescaled initial set $F$ evaluated at scaled times $(t-v)_+$, and $J(v,F)$ for its Brownian-net counterpart. The latter is continuous on $[0,T]\times\mathcal F$. Indeed embed $\mathcal F$ as the compact subsets of the compactified line containing both spatial infinities by adjoining them. This gives the local Fell topology (via hits of open sets and misses of compact sets in the line). Apply [Sun–Swart, Lemma 8.2](https://arxiv.org/pdf/math/0610625#page=50) to the corresponding deterministic convergent starting sets at time zero. As in [NET.md, §6.2](NET.md), almost sure Hausdorff convergence of path families gives uniform convergence of their time slices on bounded time intervals in the compactified space. Paths from the added infinities are trivial; the limiting closed-set paths are continuous, so varying the time shift also preserves convergence. This proves continuity of $J$, hence uniform continuity.

For each fixed $R$,
$$
           \sup_{v\in[0,T],\ F\subset q\mathbb Z\cap[-R,R]}
                        |J_q(v,F)-J(v,F)|\longrightarrow0           \tag{L11}
$$
by [ENTRANCE.md, (E1)](ENTRANCE.md) and subsequential compactness. On nonempty closed subsets of the fixed interval the Hausdorff and local Fell topologies agree, and the empty set is isolated among the subsets of this interval. The time shifts pass to the continuous limit as in (E10).

Now replace the initial segment through $V$ by the state $F=q A_{V/q^3}$ there. The error in the expected test vanishes as $\delta\downarrow0$ after the limsup in $q$ by (L6). The expectation on the modified path is $E J_q(V,F)$ by the Markov property at the independent time. At fixed $\delta$, replace $F$ by $F_R=F\cap[-R,R]$ with error tending to zero as $R\to\infty$ after the limsup in $q$, by (L10) and the summable tail in the metric. For fixed $R$ apply (L11) to obtain $E J(V,F_R)$ up to $o(1)$. This can be replaced by $E J(V,F)$ with error tending to zero uniformly as $R\to\infty$, by uniform continuity and the uniform local-Fell closeness of a set to its truncation. Finally $V\le2\delta$ and $F$ approaches $K$ in probability in the iterated limit by (L6) and convergence of the initial states. Thus the limiting expectation is $J(0,K)$. This proves (L1).

For random initial laws converging weakly in $\mathcal F$, use an almost surely convergent representation of those initial states and apply the deterministic conclusion to the conditional expectations of the tests, then bounded convergence. As usual the future clocks are independent of the initial state.
