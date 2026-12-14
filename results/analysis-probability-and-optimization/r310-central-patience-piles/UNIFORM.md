# A uniform shape theorem for all patience piles

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r310.md)

This is a companion to [the mean and variance argument](PROOF.md), using only the classical law of large numbers for longest increasing subsequences and elementary concentration and Poisson-process arguments.

Given iid continuous uniform labels read in order, place each label on the first pile whose top is larger, creating a new pile if necessary. Let $S_m(j)$ be the number of placements in pile $j\ge1$ through the first $m$ labels. Define
$$
 \Phi(\alpha,t)=
 \begin{cases}
 \alpha\log(2\sqrt t/\alpha),&0<\alpha<2\sqrt t,\\
 0,&\text{otherwise}
 \end{cases}
 \qquad (\alpha,t\ge0).
$$
This is continuous, including at the axes.

**Theorem.** For every $\varepsilon>0$ there are $c,C>0$ such that
$$
 \Pr\left\{
 \sup_{0\le t\le1,\ j\ge1}
 \left|\frac{S_{\lfloor nt\rfloor}(j)}{\sqrt n}
          -\Phi(j/\sqrt n,t)\right|>\varepsilon
 \right\}\le C e^{-c\sqrt n}.
 \tag{1}
$$
In particular the supremum tends to zero almost surely and in every finite $L^p$ (the supremum is bounded by $\sqrt n+O(1)$). The probability bound needs no coupling across $n$, hence the almost-sure assertion holds under any such coupling.

This strengthens the local shape conjecture [Aldous and Diaconis, 1993, Conjecture 16](https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf#page=23) and implies the mean part of [their published Conjecture 11, 1999](https://www.stat.berkeley.edu/~aldous/Papers/me86.pdf#page=15). It does not imply the variance scale printed there: the [companion variance proof](PROOF.md) gives a contrary lower bound. We also obtain a within-Pareto-front ranking limit at the end.

## 1. Macroscopic tops and concentration

Use a Poisson input of unit intensity on labels $[0,R]$ and times $[0,\infty)$, where $R\to\infty$. Write $B_j(s)$ for the pile tops, with $B_0=0$ and all absent tops set to $R$, and $A_j(s)$ for the counts. Almost surely there are no ties. A pile top equals the smallest possible last label of an increasing subsequence of that length, with the absent convention; this follows by induction from the first-larger-top update. Thus for $0<x<R$, $B_j(s)\le x$ precisely when the input rectangle $[0,x]\times[0,s]$ contains an increasing chain of length at least $j$.

Throughout this proof, convergence with exponential tails means that for each fixed positive tolerance the probability of exceeding it is at most $C e^{-cR}$ for some positive constants allowed to depend on the tolerance and fixed parameters. A finite list of such convergences may always be used together. For any fixed rectangle of side lengths $aR,bR$, both the increasing and the decreasing longest chain length, divided by $R$, tend to $2\sqrt{ab}$ with exponential tails.

Here are details of the concentration fact. Given a deterministic sample size $m$ use $m$ independent uniform points. The longest increasing chain length $L$ has the law of the longest increasing subsequence of a uniform permutation. The classical law of large numbers gives $L/\sqrt m\to2$ in probability (see [Aldous–Diaconis, Theorem 2](https://www.stat.berkeley.edu/~aldous/Papers/me86.pdf)); the elementary bound $\Pr(L\ge k)\le\binom mk/k!$ gives uniform integrability. For the deletion values $L^{(r)}$ removing point $r$, the differences $d_r=L-L^{(r)}$ are 0 or 1, and $\sum d_r\le L$ since every indispensable point lies on any one longest chain. The elementary self-bounding estimate is
$$
 \log\mathbb E e^{\lambda L}\le(e^\lambda-1)\mathbb E L,\qquad \lambda\in\mathbb R .
$$
Indeed, for $Z=e^{\lambda L}$ entropy tensorization gives
$$
 \operatorname{Ent}(Z)\le \sum_r\mathbb E\big[Z(\lambda d_r-1+e^{-\lambda d_r})\big]
 \le(\lambda-1+e^{-\lambda})\mathbb E[LZ].
$$
Here $\operatorname{Ent}(Z)=\mathbb E[Z\log Z]-\mathbb E Z\log\mathbb E Z$. The tensorization inequality $\operatorname{Ent}(Z)\le\sum_r\mathbb E\operatorname{Ent}_r(Z)$ follows by successive conditioning and convexity of entropy (the log-sum inequality). Each conditional entropy is bounded using $b=e^{\lambda L^{(r)}}$ in $\mathbb E_r[Z\log(Z/b)-Z+b]$, minimized at $b=\mathbb E_r Z$. For $\psi(\lambda)=\log\mathbb E Z$ we get $(1-e^{-\lambda})\psi'\le\psi$, so $\psi/(e^\lambda-1)$ is nonincreasing with value $\mathbb E L$ at zero by continuity. This proves the estimate for both signs of $\lambda$. Fixed relative deviations from $2\sqrt m$ now have probability exponentially small in $\sqrt m$ by Chernoff's inequality. Poisson sample sizes of mean $abR^2$ are bracketed by $(ab\pm\delta)R^2$ with exponentially small error for fixed small $\delta>0$; use monotonicity in sample size. Reflection handles decreasing chains. Rectangles of zero area are immediate.

Consequently, whenever $j/R\to\alpha\ge0$, at every fixed $t>0$
$$
 B_j(Rt)/R\ \longrightarrow\ \min(1,\alpha^2/(4t))
 \quad\text{with exponential tails}.
 \tag{2}
$$
To verify this compare the increasing chain at a label fraction strictly to either side of the proposed limit, on whichever sides are inside $(0,1)$.

## 2. Coupling to an equilibrium chain

Let $g_j=B_j-B_{j-1}$. A label falling above $B_{j-1}$ by $v\in(0,g_j)$ resets $g_j$ to $v$ and transfers $g_j-v$ to $g_{j+1}$. Equivalently, on any finite prefix use independent unit-rate Poisson drivers at the sites with marks $(v,s)\in(0,\infty)^2$. At a mark the outgoing mass and new value are
$$
 (g_j-v)_+,\qquad \min(g_j,v),
 \tag{3}
$$
and a positive transfer counts as one placement. The transfer goes to the next site, leaving the prefix at the end. This is the same process in law because the conditional rates and jump laws are identical; its total rate is bounded by $R$. The initial gaps are $(R,0,0,\ldots)$. In particular the total mass transferred out of site $j$ by time $s$ is
$$
 W_j(s)=R-B_j(s).
 \tag{4}
$$
This follows by summing the first $j$ masses, since there is no external input.

Fix a mean $m>0$ and a prefix ending at $j$. Compare with a process $h$ driven by the **same** site marks, initially iid exponential of mean $m$, with an additional independent Poisson inflow to site 1 of amounts $a>0$ at intensity $e^{-a/m}\,da\,ds$. This process is stationary. Its outflow through site $j$ is a Poisson measure of the same intensity; in particular its number of departures $A^m_j$ has rate $m$, and its total outgoing mass $W^m_j$ has mean rate $m^2$.

For verification, the product density is $m^{-j}e^{-\sum h_\ell/m}$. An interior transfer of amount $a$ from one site to the next has intensity $da$ up to the sending mass. The transfer preserves the density and has Jacobian one at fixed $a$, so the reverse transfer has the same rule with the orientation reversed. Input and output are reversed into one another because the density ratio upon adding $a$ is $e^{-a/m}$. The total exit rate in either orientation at each state is $m+\sum h_\ell$. Thus the path densities, including holding factors, agree after reversal with those of the opposite-orientation chain started from the same product density. This applies on every finite horizon: total mass is bounded there by initial mass plus the finite input, so there is no explosion. The reversed input identifies the output process, proving the claims.

For fixed times $0\le u<v$,
$$
 \frac{A^m_j(Rv)-A^m_j(Ru)}{R}\ \longrightarrow\ m(v-u),
 \qquad W^m_j(Rv)/R\ \longrightarrow\ m^2 v
 \tag{5}
$$
with exponential tails by the Poisson and compound Poisson exponential moment formulas. These statements are independent of prefix length. No independence of the compared processes is asserted.

## 3. The sign lemma

At a mark of site $\ell$ let $D$ be its outgoing mass in the physical system minus that in equilibrium. By (3), a nonzero $D$ has the pre-mark sign of $g_\ell-h_\ell$, and the post-mark difference at that site may keep its sign or become zero but can never reverse it. At site $\ell+1$ the same mark adds $D$ to the difference. Marks with identical zero outflows have no effect.

**Lemma.** At every site, the sequence of signs of the nonzero outgoing differences has the form
$$
 (-)^*(+)^*(-)^* ,
$$
where any one of the three runs can be empty. In particular there is no subsequence of signs $+,-,+$.

**Proof.** At the first site external input can only decrease the difference, and own marks cannot reverse its sign. A positive phase can therefore occur only initially. For each later site the initial difference is nonpositive. By the preceding site's assertion its incoming differences have at most an initial negative run, one positive run and a final negative run. Until the positive run the site's difference cannot be positive. During the positive run, once nonnegative it cannot become negative. In the last run, once nonpositive it cannot again be positive. Its own marks preserve these assertions, including at zero. Since a nonzero outgoing difference has the pre-mark sign, the induction is complete. All arguments can be made on any finite horizon, where only finitely many relevant marks occur. $\square$

Write $\Delta=W_j-W^m_j$. A strict increase between two times forces some positive outgoing difference between them, and a strict decrease forces a negative one. Hence:

* If $\Delta$ has a strict net increase on a time interval before a test window and another on an interval after it, every outgoing difference in the test window is nonnegative.
* If $\Delta$ has a strict net increase followed by a strict net decrease on two ordered intervals before the window, every outgoing difference in the window is nonpositive.

These are pathwise statements about **every** mark, not comparisons of net flux in the window. A mark accepted only by the physical system has strictly positive difference; one accepted only in equilibrium has strictly negative difference. Thus in the first situation the physical count over the window is at least the equilibrium count, and in the second it is at most that count.

## 4. Local comparison and the whole profile

Fix a sequence $j/R\to\alpha>0$ and put $a=\alpha^2/4$. For each fixed $t>a$, (2), (4) and (5) give
$$
 \frac{\Delta(Rt)}R\longrightarrow
       f_m(t)=1-\frac{\alpha^2}{4t}-m^2t
 \quad\text{with exponential tails}.
$$
The derivative changes sign from positive to negative at $t_*=\alpha/(2m)$ whenever that point exceeds $a$.

Consider a window $[Ru,Rv]$ with $a<u<v$. Take any fixed
$$
 0<m_-<\frac{\alpha}{2v},\qquad
 \frac{\alpha}{2u}<m_+<\frac{\alpha}{2a}.
$$
For $m_-$ one has $t_*>v$. Choose one nonempty closed interval strictly inside $(a,u)$ and one strictly inside $(v,t_*)$. On both $f_{m_-}$ increases strictly. The same strict net increases hold for the scaled discrepancy except with exponentially small probability, by convergence at the four endpoints. The comparison may use input beyond the observation horizon, since the processes are defined for all times. For $m_+$ one has $a<t_*<u$. Choose two nonempty intervals strictly inside $(a,t_*)$ and $(t_*,u)$, respectively, on which $f_{m_+}$ increases and then decreases. The sign lemma and (5) therefore imply that for any $\zeta>0$, except with exponentially small probability,
$$
 m_-(v-u)-\zeta
 \ \le\ \frac{A_j(Rv)-A_j(Ru)}R
 \ \le\ m_+(v-u)+\zeta .
 \tag{6}
$$
We may couple to the different means separately and combine the marginal error estimates by a union bound.

Partition any fixed $[s,T]\subset(a,\infty)$ finely, take the auxiliary means close enough to the indicated endpoint values and use sufficiently small $\zeta$ in each of (6). Upper and lower Riemann sums give
$$
 \frac{A_j(RT)-A_j(Rs)}R
 \longrightarrow \int_s^T\frac{\alpha}{2t}\,dt
 \quad\text{with exponential tails}.
 \tag{7}
$$
The number of windows and comparison times for a given accuracy is fixed independently of $R$.

Suppose $a<T$. For fixed small $\delta>0$ the pile is absent through $(a-\delta)R$ except with exponentially small probability, by the longest-chain bound on the full label interval. Between $(a-\delta)R$ and $(a+\delta)R$ the pile receives a decreasing subsequence, so its count divided by $R$ is at most $3\sqrt{2\delta}$ except with exponentially small probability. Use (7) from $a+\delta$ and choose $\delta$ small. The result is
$$
 A_j(RT)/R\longrightarrow\int_a^T\frac{\alpha}{2t}\,dt=\Phi(\alpha,T)
 \quad\text{with exponential tails}.
 \tag{8}
$$

For $\alpha\ge2\sqrt T$ and $T>0$, pile $j$ is absent until $(T-\delta)R$ except with exponentially small probability, and the final short interval is handled by the same decreasing-chain bound. For $\alpha=0$, use decreasing chains through $\delta R$, then (2) to ensure $B_j(\delta R)\le\delta R$ except with exponentially small probability. All later entries in pile $j$ then belong to a decreasing chain in the strip of labels at most $\delta R$, of area at most $\delta T R^2$. Both contributions divided by $R$ become arbitrarily small with $\delta$. This proves (8) at the boundaries as well; $T=0$ is immediate.

## 5. Uniformity and fixed size

For a fixed $T\ge0$, the convergence in (8) to $\Phi(j/R,T)$ holds with common exponential constants over all $j/R$ in a fixed bounded range, at any fixed tolerance. Otherwise for increasing $R_\ell\to\infty$ we could choose indices whose failure probabilities exceed $e^{-R_\ell/\ell}$. Taking a subsequence with convergent $j/R_\ell$ contradicts (8) and continuity of $\Phi$. A union bound over $O(R)$ indices preserves the exponential estimate. Larger ranks, say $j>(2\sqrt T+1)R$, are all absent except with exponentially small probability by the longest-chain bound.

Use a finite time grid on $[0,1]$ and monotonicity of the counts in time. Uniform continuity of $\Phi$ on the relevant compact set, and the bound on all ranks at time 1, now give
$$
 \sup_{0\le t\le1,\ j\ge1}
 \left| A_j(Rt)/R-\Phi(j/R,t)\right|\longrightarrow0
 \quad\text{with exponential tails}.
 \tag{9}
$$
In this argument “with exponential tails” applies to the probability of exceeding each fixed tolerance, not to an $R$-dependent rate of the error.

Put $R=\sqrt n$ and condition on exactly $n$ input points in $[0,R]^2$. This event has probability asymptotic to $1/\sqrt{2\pi n}$ by Stirling's formula, so (9) holds with exponential tails under this conditioning too. The chronological label stream divided by $R$ is iid uniform. The rescaled arrival times are the order statistics of $n$ other iid uniforms. Except with probability exponentially small in $n$, at every rank $1\le r\le n$ the normalized arrival time differs from $r/n$ by at most any prescribed fixed positive tolerance; this follows from binomial tails and a union bound. Apply (9) at these arrival times and use uniform continuity, including the trivial rank zero case. This proves (1).

## 6. Consequence for positions within Pareto fronts

For iid uniform points $(x,y)$ in the unit square, form fronts by successively removing the coordinatewise minima. Within each front order points by increasing $x$. If $V_n(x,y)$ is a sample point's one-based rank within its own front, then
$$
 \max_{(x,y)\text{ in sample}}
 \left| V_n(x,y)/\sqrt n+\sqrt{xy}\log y\right|\longrightarrow0
 \quad\text{almost surely},
$$
again with exponential tails as in (1). This is the uniform-square case of the within-front continuum prediction in [Abbasi, Calder and Oberman, equations (5)–(8)](https://arxiv.org/pdf/1608.04348#page=7), not an assertion about their general density setting or their additional normalization.

Indeed, order by $x$ and read the $y$-labels as cards. A point's front number $j$ is the longest increasing chain length ending there, hence its pile number. The value $V_n(x,y)$ is the number of placements in that pile through time $x$ in normalized square coordinates. By (9), after conditioning as in §5, it is $\sqrt n\,(\Phi(j/\sqrt n,x)+o(1))$ uniformly. Also $j/\sqrt n=2\sqrt{xy}+o(1)$ uniformly: at a sample point the longest chain in the lower rectangle ends at that point, and the uniform rectangle estimate follows by a finite grid, monotonicity, the fixed-rectangle concentration in §1 and the same conditioning. Use uniform continuity and $\Phi(2\sqrt{xy},x)=-\sqrt{xy}\log y$, then Borel–Cantelli. Coordinatewise increasing changes of variable give the corresponding result in marginal distribution coordinates for independent continuous marginals.

## Finite stress checks

[`python check.py`](check.py) enumerates a bounded discrete sign model and paired five-mark configurations. The main proofs do not rely on these tests.
