# Relative ranks recover full information in the random-walk Robbins problem

Let $S_0=0$ and let $S_i$ be the successive sums of i.i.d. atomless increments of mean zero and finite positive variance. Define
$$
 R_i^{(n)}=\sum_{j=0}^n {\bf1}_{\{S_j\ge S_i\}} .
$$
Write $V_n$ for the minimum of $\mathbb E R_\tau^{(n)}$ over stopping times in $\{0,\dots,n\}$ observing the walk, and $U_n$ for the minimum when only $R_i^{(i)}$ is revealed at time $i$. Successively inserting each observation at its current rank recovers the complete order of the observed prefix almost surely.

**Theorem.** For standard Brownian motion $B$ and stopping times of its natural filtration define
$$
 v=\inf_{0\le\tau\le1}\mathbb E\int_0^1{\bf1}_{\{B_s\ge B_\tau\}}\,ds .
$$
Then $V_n/n\to v$ and $U_n/n\to v$. For each $\epsilon>0$ a **single finite rank rule** applied at fixed fractions of the horizon achieves limiting normalized cost at most $v+\epsilon$ for every such law. There is a terminating algorithm to construct it and enclose $v$ within error $\epsilon$.

This addresses the large-horizon direction proposed in [Allaart and Allen, §5](https://arxiv.org/abs/1811.07096) under finite variance. Their increments are symmetric, while only centering is needed here. See [source notes](PRIOR.md) for Allen’s earlier Gaussian full-information statement and one-sided comparison.

## 1. Discretizing the objective

Write $F_T(x)=\int_0^T{\bf1}_{\{B_s\le x\}}ds$ and let $L_T(x)$ be the jointly continuous Brownian local time, so $F_T'=L_T$. For fixed $T>0$, almost surely $L_T(x)>0$ for Lebesgue almost every $x$ strictly between the running minimum and maximum. Indeed, at each fixed $x$, conditional on hitting it before $T$, the local time there is positive by the strong Markov property and Lévy's identity. Apply Fubini. In particular $F_T$ is strictly increasing on the range.

For any bounded measurable path $w$ define $\omega_w(h)=\sup_{|s-t|\le h}|w_s-w_t|$ and
$$
 D_m(w)=\sup_x\int_0^1 {\bf1}_{\{|w_s-x|\le 2\omega_w(2/m)\}}ds .
$$
At times $t_i=\lfloor in/m\rfloor/n$ for $0\le i\le m$, take coarse cost
$$
 A_i=\frac1m\sum_{j=0}^{m-1}{\bf1}_{\{w(t_j)\ge w(t_i)\}} .
$$
If $t$ rounds up to $t_i$, the difference between $A_i$ and the continuum cost at $t$ is at most $D_m(w)$ for $n\ge m$. Indeed compare each $s$ with $t_{\lfloor ms\rfloor}$. Both endpoints of the comparison move by at most $2/m$. For $w(s)=S_{\lfloor ns\rfloor}/(\sigma\sqrt n)$ with increment standard deviation $\sigma$, its continuum cost at a walk time differs from normalized rank by at most $1/n$.

Donsker's theorem and Skorokhod representation give almost sure uniform convergence to Brownian motion in a coupling. Thus for fixed $m$,
$$
                 \limsup_n \mathbb E D_m(w)\le \mathbb E D_m(B)
$$
by upper semicontinuity under uniform convergence (take a convergent subsequence of approximately maximizing centers). The right side tends to zero by absolute continuity of occupation measure.

Let $a_m$ be the full-information minimum for $A_i$ on the regular Brownian grid $i/m$. Extra past observations between grid points cannot improve it, since future increments are independent and the coarse costs involve only grid values. Rounding stopping times up and comparing costs in both directions gives
$$
                     |v-a_m|\le\mathbb E D_m(B).
$$
The full-information walk minimum for the coarse costs converges to $a_m$ for fixed $m$. Indeed the independent grid increments converge jointly to the Brownian ones, and can be coupled coordinate by coordinate by inverse distribution functions on independent uniforms. The filtration of these uniforms at grid times gives exactly the same optimal values as observing the increments, since extra past information does not affect the future. The two cost vectors converge almost surely in this coupling because the Brownian grid values have no ties. The difference of minima is bounded by the expected maximum cost difference. As in the Brownian case observations between grid times cannot help. Rounding up arbitrary walk stopping times now bounds $\limsup_n |V_n/n-a_m|$ by $\mathbb E D_m(B)$. Letting $m\to\infty$ yields $V_n/n\to v$.

## 2. Why ranks suffice

For fixed $T>0$ the order on a countable dense dyadic subdivision of $[0,T]$ determines the entire Brownian prefix almost surely. First it determines the path $Y_s=F_T(B_s)$ on that set by Riemann sums of comparisons, hence everywhere by continuity. There are no positive-measure level sets. Along dyadic subdivisions the quadratic variation of $Y$ up to each subdivision point $t$ is
$$
                       \int_0^t L_T(B_s)^2 ds .
$$
This is pathwise even though $F_T$ depends on the prefix. Brownian squared-increment measures converge weakly almost surely to Lebesgue measure by the elementary dyadic quadratic variation theorem. The mean value theorem and uniform continuity allow weighting by $L_T(B_s)^2$. Differentiation therefore recovers $\ell_s=L_T(B_s)$ for all $s$.

For $B_a<B_b$, occupation density gives
$$
 B_b-B_a=\lim_{h\downarrow0}\int_0^T
   \frac{{\bf1}_{\{Y_a< Y_s\le Y_b\}}}{\max(h,\ell_s)}\,ds .
$$
Indeed the right side is the length of the portion of $(B_a,B_b]$ on which $L_T>0$. Reversing endpoints when needed and taking $a=0$ gives all values. These operations are measurable using countable limits. Thus the completed filtration of orders equals the Brownian filtration at each time.

Let $b_m$ denote the minimum of the same regular-grid costs $A_i$ for rules observing grid orders. Along dyadic $m$ we have $b_m\to v$. For any fixed dyadic coarse grid, take an optimal full-information rule on it. At each decision time its stopping event can be approximated arbitrarily closely in probability by an event using the prefix order on a sufficiently fine regular dyadic grid, by the filtration identity and martingale convergence. Indeed for dyadic $T$ each finite dyadic subdivision of its prefix is included in some regular dyadic grid. Stop at the first positive decision, forcing the final decision. A union bound controls the total error, and changing the two grid costs to the continuum costs has errors bounded by their respective expected $D$ terms. Let the coarse grid itself tend to zero in mesh. This proves the upper bound, and $b_m\ge a_m$ gives the lower bound.

Use one such fine-grid rank rule on the walk by rounding the observation indices down. Donsker coupling gives convergence of its normalized expected rank to its Brownian continuum cost. Indeed all finitely many comparisons converge, and the selected level has zero occupation mass. This proves the claim about a common finite rule and the limit for $U_n/n$.

## 3. Certified approximation

For $m\ge2$ an explicit upper bound on $\mathbb E D_m(B)$ is
$$
             e_m=4m\exp(-r^2 m/32)
                     +\sqrt{64r/(3\sqrt{2\pi})},\qquad r=m^{-1/4}.
$$
Any pair of times within $2/m$ lies in one of $m$ intervals of length at most $4/m$ starting at grid points, so reflection bounds the chance of oscillation exceeding $r$ by the first term. Otherwise the squared occupation mass of any interval of radius $2r$ is bounded by the double integral of the indicator of $|B_s-B_t|\le4r$. Taking expectation uses the Gaussian density bound and $\int_0^1\int_0^1|s-t|^{-1/2}ds\,dt=8/3$.

Compute $a_m,b_m$ to any prescribed accuracy by quantizing independent Gaussian increments on a bounded box. For the full value use backward induction on the quantized increments. The expected maximum error in costs is bounded by the probability of a tail increment or of a pair of partial sums closer than $2m$ times the quantization width, using the same-filtration argument of §1. Both have explicit vanishing Gaussian bounds. For rank rules use the same error probability for disagreement in any comparison, uniformly over the finite list of all policies, breaking quantized ties deterministically. Gaussian cell probabilities can be enclosed by ordinary integration with rigorous error bounds. Consequently
$$
                         a_m-e_m\ \le v\le\ b_m+e_m
$$
gives a terminating approximation on doubling $m$ and refining numerical accuracies to zero. Retain the best computed rank policy including the evaluation error in its upper bound. This construction guarantees termination without an efficiency claim.

## 4. Ties and other Brownian scalings

In fact the limits and the common finite rule still apply whenever deterministic positive scales $c_n$ give $S_{\lfloor n\cdot\rfloor}/c_n\Rightarrow B$ in the functional central limit theorem. The increments are still assumed i.i.d. No atomlessness is needed. Inserting a new observation at rank $R_i^{(i)}$ breaks ties in favor of the earlier observation and thereby recovers a total order. For fixed sampled times the probability of any tie tends to zero, by convergence to the continuous joint Gaussian grid law (with deterministic initial zero). Thus this convention suffices in §2. Section 1 uses the true weak inequality in the cost and remains valid with $c_n$ as normalizer. This includes simple symmetric walk.
