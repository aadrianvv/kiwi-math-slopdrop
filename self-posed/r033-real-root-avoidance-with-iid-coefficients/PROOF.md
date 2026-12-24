# A leading constant for real-root avoidance with non-Gaussian Kac coefficients

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r033.md)

Let $a_j$ be real iid variables with mean zero and variance one. Suppose that for some $\gamma>3$,
$$
                  \mathbf E\,a_0^2\log^\gamma(2+|a_0|)<\infty .
$$
For $P_n(x)=\sum_{j=0}^n a_j x^j$ we propose
$$
          \Pr(P_n\text{ has no real root})\sim C n^{-3/4}
          \quad(n\to\infty,\ n\text{ even}),\qquad 0<C<\infty .
$$
If the mean is nonzero instead, with variance one and the same log moment, we propose the same assertion with $3/4$ replaced by $3/8$.

This includes any finite $2+\delta$ moment, as well as Bernoulli laws. (The event of having no real root is invariant under multiplying all coefficients by a positive constant, so the normalization to variance one is no restriction: Rademacher coefficients fall under the first assertion and $\{0,1\}$ Bernoulli coefficients under the second.) The leading constant can depend on the law. Neither a density nor the exclusion of atoms at zero is required. We use the [Gaussian endpoint theorem](../r031-finite-gaussian-kac-polynomials/blocks.md) and the known exponent $b=3/16$ for correlation $\operatorname{sech}(t/2)$. See [prior work](PRIOR.md).

In §§1–6 take mean zero. First require $a_n>0$ and $P_n>0$ everywhere. We prove an equivalent with a strictly positive constant for this event $B$. We retain strict inequalities, including at the reciprocal origin. Throughout, $n$ is even.

## 1. Reference tests and two estimates for conditioning

Set $m=\lfloor n/4\rfloor$, $R=2m+2$, $T=\log(R/2)$ and $h=2e^t$. Use the four tests of [the Gaussian polynomial proof](../r031-finite-gaussian-kac-polynomials/PROOF.md), with unit weights. In each of the two orderings $c_j=a_j$ or $c_j=a_{n-j}$ test both signs
$$
     h^{-1/2}\sum_{j=0}^n c_j \epsilon^j e^{-j/h},\quad
     0\le t\le T,\quad \epsilon=\pm1 .
$$
At the small end continue the argument $e^{-1/h}$ down to zero, fixing the normalization at $h=2$. At the large end replace $1/h$ by $w/R$, $0\le w\le1$, retaining the normalization at $h=R$. These tests cover $B$.

For each ordering and sign take independent white noise on $[2,R]$ in $y$, and use as reference on $[0,T]$
$$
           X(t)=h^{-1/2}\int_2^R e^{-y/h}\,dW(y).
$$
The change $s=\log(y/2)$ gives kernel $g(s-t)=\exp((s-t)/2-e^{s-t})$. Write $A(u)$ for simultaneous reference survival above $-u(t)$, where $u$ is continuous nonnegative and may differ between channels. Put $Z=\Pr(A(0))\sim c e^{-4bT}$ by the endpoint theorem. We use its §1 for arbitrary such barriers, including the uniform conditional moment estimates, the $O(\epsilon)$ bound for approaching the barrier within $\epsilon$ on any unit time interval, and
$$
   \log(\Pr(A(u))/Z)\le C\sum\sup u ,
$$
summed over unit intervals and channels. The same comparison applies between ordered barriers, using their difference.

**Deletion estimate.** Removing tests on an interval of length $L$ on one channel costs at most $C e^{bL}$ in probability ratio, uniformly in its position and the barriers. Indeed, by association it suffices to lower bound survival at zero on that interval. For $L\ge2$ restrict the noise in log coordinates to the same interval. Its survival costs probability $\gg e^{-bL}$. The independent external contributions are bounded below by
$-D(e^{-a d_1}+e^{-a d_2})$ with probability at least $1/2$ for some fixed $D$ and $0<a<1/2$, with $d_1,d_2$ distances to the two ends. This follows by the unit sup estimates in §1 of the endpoint theorem and a geometric sum. Shift the internal noise up by a constant multiple of that envelope in the noise coordinate. The induced output dominates the envelope by positivity of $g$ on $[-2,2]$, and the sum of local $L^2$ norms is bounded. The Gaussian translation formula and the conditional first moment bound of that theorem give a fixed positive fraction of the restricted survival probability by Jensen's inequality. For shorter intervals use the uniform unit probability and association.

**Local domination.** Split each ordering's two noises into blocks $[q_i,2q_i]$ in $y$, $q_i=2^{i+1}$, $i\ge0$, with $q_i<R$. Complete the final block with independent noise if necessary. A block comprises both signs and may carry extra randomness sampled by any fixed conditional kernel given its noises, independently across blocks. Define
$$
 H_i=q_i^{-1/2}\max_\epsilon\sup_{q_i\le z\le 2q_i}
                      |W_\epsilon([q_i,z])|,\qquad s_i=i\log 2 .
$$
Indices include the ordering when needed. Under $A(u)$ the law on any selection $I$ of blocks is dominated relative to the ordinary product law by
$$
                         \prod_{i\in I} C(1+H_i)^C.                   \tag{1}
$$
In fact the contribution of a prescribed block to each of its tests is bounded by $C H_i e^{-a|t-s_i|}$ by integration by parts. Generate fresh independent blocks in its place and restrict each to $H'_i\le D$, of ordinary probability bounded below. If the prescribed paths survived, these new paths survive with barriers lowered by the sum of $C(H_i+D)e^{-a|t-s_i|}$. To bound this relaxed probability, delete the intervals $|t-s_i|\le C_0\log(2+H_i)$ and compare the remaining barriers. More explicitly, cap each added function at one, then delete those intervals, choosing $C_0$ large enough that capping is inactive outside. Each capped function has sum of unit suprema $O(\log(2+H_i))$. Applying barrier comparison and deletion proves (1), including the probability cost of the fresh restrictions. In particular every single block observable has conditional first moment bounded by a constant times its ordinary $L^2$ norm. This uses the Gaussian tail of $H_i$.

We also need a sharper bound on a long prefix of **one** ordering. Let $Q=2^{k+1}\le R$ and use the two noises on $[2,Q]$, with their extra randomness. On restricting their normalized primitive supremum (as for $H_i$, with left endpoint 2 and normalization $Q^{-1/2}$) to be at most $D$, the conditional law is bounded by
$$
                           C_D Q^{2b}                               \tag{2}
$$
times the ordinary law. Indeed delete the first $\log(Q/2)$ units on both signs and repeat the fresh comparison. On the remaining times the barrier loss is at most $C(D+1)e^{-(t-\log(Q/2))/2}$, extendible to the left with bounded total unit sum by exponential decay. This gives (2). The removed supremum restriction fails with conditional probability $O(1/D)$ by (1) and summing $\sqrt{q_i/Q}$.

## 2. Coupling in blocks

Use the first $2m$ coefficients in each ordering, leaving at most three independent middle coefficients. In block $i$ place coefficients at $y=j+2$ for $q_i\le y<2q_i$, cutting off at $R$ only after making the coupling on the full block. For each sign compare the signed atomic measure with masses $c_j\epsilon^j$ there to $dW_\epsilon$. Write $D_i$ for the maximum over the signs of the supremum of the absolute cumulative differences from the left endpoint divided by $\sqrt{q_i}$, including either convention at jumps. We can make independent couplings with
$$
                      \|D_i\|_2 \le C(1+i)^{-\gamma/2} .             \tag{3}
$$
Here and in ordinary moment estimates the subscript $2$ refers to the unconditioned law.

Here are details. On each cell of length two the two signed noise increments give independent standard normals by taking their sum and difference divided by two. They are assigned to the even and odd sites respectively. Couple each parity separately to its iid coefficients. It suffices to control the maximal partial sum error in each parity, since within-cell Brownian oscillations and the maximum of individual Gaussian increments contribute $O(\sqrt{\log(2q_i)/q_i})$ in normalized $L^2$. The comparison at an individual jump also follows by subtracting consecutive partial sum errors.

Write $q=q_i$. Truncate the variables at $|a|\le q^{1/8}$, center and standardize them (for large $q$). The original minus modified variables are centered with $L^2$ norm $O((1+i)^{-\gamma/2})$, giving the required normalized maximal bound by Doob. Split the $q/2$ modified variables into equal groups of size $l$ a power of two comparable with $\sqrt q$. A standardized group sum has Kolmogorov distance $O(q^{1/8}/\sqrt l)=O(q^{-1/8})$ from a normal by Berry–Esseen, and fourth moment $O(1+q^{1/4}/l)=O(1)$. Its quantile coupling to a normal therefore has $L^2$ error $O(q^{-c})$ for some $c>0$. Indeed the $L^1$ error is the integral of the absolute distribution function difference, bounded by $O(q^{1/32}q^{-1/8}+q^{-3/32})$ by cutting at $q^{1/32}$ and using fourth moments. Interpolate with $L^4$. Couple the sums independently and complete both vectors conditionally. Doob gives $O(q^{-c})$ normalized $L^2$ error at group boundaries. Within groups the fourth moment of each maximal partial sum is $O(l^2)$ by Doob for either vector. Taking the maximum over $O(q/l)$ groups costs $O((l/q)^{1/4})$ in normalized $L^2$. This proves (3). All constructions can be realized as conditional kernels from the reference noises, fixed once for each block.

Define
$$
      E_i=D_i+q_i^{-1}H_i+\sqrt{q_i/R}\,H_i,\qquad
      K_i(t)=
      \begin{cases}
           e^{-(t-s_i)/2}&t\ge s_i,\\
           e^{-2(s_i-t)}&t<s_i .
      \end{cases}
$$
On one of its own channels block $i$ contributes at most $C E_i K_i(t)$ to the absolute target minus reference discrepancy. On the other ordering's channels its contribution is at most $C E_i e^{-2(T-t)}$. In fact integration by parts on its own ordering gives the bound
$C\sqrt{q_i/h}(D_i+h^{-1}H_i)e^{-q_i/h}$
using $e^{2/h}$ for the offset in $y$. On the opposite ordering the exponential weights are increasing and the distances from that end are at least $n/2$, giving
$C\sqrt{q_i/h}(D_i+H_i)e^{-n/(2h)}$.
Both imply the asserted bounds. Treat the independent middle group as one more block with $E_* = R^{-1/2}\sum_{\rm middle}|a_j|$, profile $C e^{-2(T-t)}$ on all channels, $H_*=0$. Thus
$$
               \|E_i\|_2\le C((1+i)^{-\gamma/2}
                                +e^{-(T-s_i)/2}),                   \tag{4}
$$
with $s_*=T$ and the middle term bounded by $O(R^{-1/2})$. The same bounds hold for conditional first moments by (1).

## 3. Preventing loss of mass outside the reference events

Write $d(t)=\min(t,T-t)$, and fix $1<p<(\gamma-1)/2$. For ordinary blocks let
$$
     v_i=(1+i)^{-p}+e^{-(T-s_i)/4},\qquad v_*=1 .
$$
We show that, uniformly for large $T$,
$$
       \Pr\big(B\setminus A(L(1+d)^{-p})\big)/Z
                           \longrightarrow0\quad(L\to\infty).        \tag{5}
$$
Indeed the summed discrepancy profiles with $E_i$ replaced by $v_i$ are bounded by $C(1+d)^{-p}$, by convolution with the two exponential tails and $\sum v_i=O(1)$. Group blocks with $E_i>v_i$ into levels $2^{k_i}v_i<E_i\le2^{k_i+1}v_i$, $k_i\ge0$. For any specified nonempty set $I$ of all such blocks with their levels, the event $B$ on this configuration implies $A(u)$ with $u$ equal to the baseline $C(1+d)^{-p}$ plus the discrepancy profiles for the specified blocks with amplitudes $z_i=2^{k_i+1}v_i$.

For this fixed baseline we have
$$
                       \Pr(A(u))/Z
                     \le C\prod_{i\in I} C(1+z_i)^{9/8}.             \tag{6}
$$
To see this, on each own channel delete from $s_i-\frac12\log(1+z_i)$ to $s_i+2\log(1+z_i)$, clipped to the time range. On each opposite channel delete the final $\frac12\log(1+z_i)$ units. The total length across channels is at most $6\log(1+z_i)$, also sufficient for the middle group. Outside these intervals each residual profile is bounded by an exponential of the distance from the interval times a fixed constant. Extend it across the deleted interval by the sum of exponentials decaying from its two endpoints (use the original endpoints before clipping). This gives a continuous majorant on the retained times with bounded unit sum per marked block. Compare these barriers first and then delete, using §1. Since $6b=9/8$, this proves (6).

Under $A(u)$, by (1), independence in the ordinary law and Hölder, the probability of the indicated levels is at most
$$
                \prod_{i\in I} C_r
                \left(\frac{\|E_i\|_2}{2^{k_i}v_i}\right)^{2r}
$$
for any fixed $r<1$ sufficiently close to one. Choose $2r>9/8$ and $r(\gamma-2p)>1$. After including (6) the factors are at most
$$
                 C\,2^{-k_i(2r-9/8)}
                         (\|E_i\|_2/v_i)^{2r}.
$$
Their sum over blocks and levels is uniformly bounded by (4), since $\|E_i\|_2/v_i\ll (1+i)^{p-\gamma/2}+e^{-(T-s_i)/4}$ for ordinary blocks, and the sum over levels above $K$ tends uniformly to zero. Expanding the product of one plus each block's sum bounds all configurations, and those containing some level above $K$ have total bound tending to zero by marking such a factor. With all levels bounded by $K$, the full discrepancy is at most $C2^{K+1}(1+d)^{-p}$. This proves (5).

For any fixed $0<\eta<1/2$ let $A_\lambda=A(\lambda e^{-\eta d})$. Then
$$
                         \lim_{\lambda\to\infty}\limsup_{n\to\infty}
                \Pr(B\setminus A_\lambda)/Z=0.                           \tag{7}
$$
Indeed first fix $L$ in (5). Intersecting its reference event with $A_\lambda$ changes the barrier by a function whose sum of unit suprema tends uniformly to zero as $\lambda\to\infty$, since $p>1$. Apply barrier comparison and $\Pr(A(L(1+d)^{-p}))/Z\le e^{CL}$.

## 4. Conditional limits, including discrete small ends

Fix $\lambda\ge0$. The endpoint theorem supplies the limits of $\Pr(A_\lambda)/Z$ and of the conditioned reference noises. By (1), every conditional $L^{2r}$ norm of $E_i$ is bounded by $C_r\|E_i\|_2$ for the $r$ in §3. Summing the profiles on a unit interval at distance $l$ from the nearer endpoint gives conditional $L^{2r}$ discrepancy at most $C(1+l)^{-\gamma/2}$ by (4). Here the opposite terms sum since $\gamma/2>1$. The conditional probability of any target failure at $d\ge J$ therefore tends to zero uniformly as $J\to\infty$. Use the margin bound at scale $\lambda e^{-\eta l}+(1+l)^{-p}$ and Markov at $(1+l)^{-p}$, then sum, using $r(\gamma-2p)>1$.

For compact pieces at the two ends we claim joint convergence under $A_\lambda$.

* At the small end the limit in each ordering is the corresponding coefficient series on compact subintervals of $(-1,1)$, with the same normalizations. Use the limiting conditioned left noises and the same conditional coupling kernels for each block. This is legitimate even for measurable kernels. On any fixed set of initial blocks, (1) gives a common integrable density bound relative to ordinary noise. Bounded measurable functions of these noises can therefore be approximated in expectation uniformly by bounded continuous functions, also in the limit by measure domination. This proves joint convergence with compact right noise observations, first on products of test functions, and allows any bounded measurable test of finitely many coefficients. In particular include the indicators $c_0>0$ from each ordering. Tails are uniformly negligible in conditional mean on compact subintervals by (1), which bounds each coefficient's conditional absolute first moment uniformly. This moment bound holds in the limiting series as well.

* At the large end put $w=R/h$ including the extension to $w=0$, and $D(w)=\max(1,w)$. In the reversed log coordinate $u=T-s$ put $v=e^{-u}$. For each sign the limiting output is the sum of the two limiting right noises integrated against
$$
              \sqrt{D(w)v}\,e^{-wv},\qquad
              \sqrt{D(w)v}\,e^{-w(2-v)}
$$
on the own and opposite orderings respectively. This uses even degree, so reversal preserves the sign weights. On bounded $w$ intervals replacing signed atoms in both orderings by their matching noises costs in conditional mean supremum at most
$C\sum_i\sqrt{q_i/R}(1+i)^{-\gamma/2}+O(R^{-1/2})=o(1)$
by (3), (1), and integration by parts. The offset by two and $n/R=2+O(R^{-1})$ cost $O(R^{-1})$ by the same calculation with $H_i$. The noise kernels on $u>J$ cost $O(e^{-J/2})$ by the unit estimates of the endpoint theorem. This gives the asserted convergence by truncation. Each compact minimum in this limit is atomless by the conditional prefix absolute continuity of §2 of that theorem, since adding equal positive constants to all four noises on $[0,1]$ increases every output by a uniformly positive amount on the compact piece.

It remains to justify the sign decision for the limiting series. On $c_0>0$ it suffices to exclude a zero minimum on either sign interval $[d_0,\rho]$ with $0<d_0<\rho<1$, using countably many $d_0\downarrow0$. Fix such an interval, drop the positive normalization and truncate to the first $N=Q-2$ coefficients as in (2). The uniform tail exceeds $\rho^{N/2}$ with probability tending to zero by the first moment bound. Under the **ordinary** law the probability that the truncated minimum lies in $[-\rho^{N/2},\rho^{N/2}]$ is $O(N^{-1/2})$. Indeed take even sites $j\le c N$ for small $c>0$ with $d_0^{c}>\sqrt\rho$. The coefficient law contains a mixture component of positive weight formed by an equal mixture of two laws separated by a positive gap (restrict to two separated sets of positive mass). Expose component membership independently, and both potential values on selected sites. Except with exponentially small probability there are linearly many selected sites. Each fair-bit increase raises the entire polynomial by more than $2\rho^{N/2}$ for large $N$. The possible bit strings are an antichain, giving the bound by Sperner's theorem. Bound (2) transfers this probability to at most
$$
                       C_D Q^{3/8} O(N^{-1/2})+O(1/D)
$$
in the limit, by finite-block measurable convergence. Send $Q$ and then $D$ to infinity. Thus the sign decision on compact pieces is almost surely continuous after including the indicators at zero. This argument also covers an atom at zero in the law.

It follows by compact convergence and the interior estimate that $\Pr(B\mid A_\lambda)$ converges. Together with (7) and the reference probability ratios, this gives a finite limit for $\Pr(B)/Z$.

## 5. Positivity of the limit

We first show that under $A_0$, the probability of passing all tests with $h\ge H$ including the large extension is bounded below by a fixed $p_0>0$ for all sufficiently large fixed $H$ and then large $n$.

In the limiting right noises let $Y$ denote the large-end outputs just computed for all $w\ge0$. For $w=e^\tau\ge1$ the first summand is exactly the limiting reference process at reversed time $\tau$. The second has expected absolute supremum on $j\le\tau\le j+1$ bounded by $C e^{-c e^j}$ by the displayed kernel and its derivative and the local moment estimates. The reference process is positive with the limiting margin bound. Thus with probability at least $1/2$ all $Y$ are strictly positive for $\tau$ beyond a fixed large $J$, by summing the margin and error estimates. On a positive probability subset the remaining compact pieces have a common finite lower bound. Translate all four limiting noises up by the same sufficiently large constant on $[0,1]$. This enforces strict positivity there and preserves all other inequalities. The translated law is absolutely continuous relative to the original conditioned half-line law. Indeed given the suffix past 2, the prefix law is Gaussian restricted to survival by §2 of the endpoint theorem, and the positive translation preserves that set. Thus the limiting probability of positivity for all $w$ is positive. Compact convergence followed by the interior bound of §4 proves the assertion about $p_0$.

We now resample the first $H$ coefficients of each ordering for a large fixed even $H=Q-2$ as in (2). We give details to ensure positivity even when the law has highly asymmetric bounded support.

Choose support points $a>0$ and $-b'<0$. There is a deterministic length $H=2L$ string of these values, for all sufficiently large $L$, with even entries $a$, bounded odd partial sums independent of $L$, and
$$
              \sum_{j<H} c_j(\pm x)^j\ge c\sum_{j<L} x^{2j},
                       \qquad 0\le x\le1,                           \tag{8}
$$
where $c>0$ is fixed. Take the first $K$ odd entries equal to $a$ and choose subsequent odd values to keep their own partial sums bounded by $B_0=a+b'$ by stepping toward zero. For $x$ sufficiently close to one and $L-K$ sufficiently large, $a\sum_{j<L-K}x^{2j}\ge 2B_0$. Thus the part after the first $K$ pairs contributes at least half its even sum by summation by parts. The first $K$ pairs contribute at least $a(1-x^{2K})/(1+x)\ge0$. For $L\ge 2K$ and $x$ in this near-one region the even tail is a fixed positive fraction of the full even sum, since the first $K$ terms can be matched with the next $K$ at factor $x^{2K}$. Away from one choose $K$ large enough that the possible loss $B_0x^{2K}$ is smaller than half the first-pairs lower bound. This proves (8). Small fixed neighborhoods of these entries retain (8) with a reduced constant. Moreover, for $h\ge H$ (allow $h=\infty$), the sums of this string with weights $e^{\pm j/h}$ and either sign pattern are at least $c' H$ for large $H$. Indeed the even contribution is linear in $H$ while the odd one is bounded by summation by parts before perturbation. Shrink the neighborhoods if necessary.

Under $A_0$ the maxima of the original signed partial sums of both prefixes have expectation $O(\sqrt H)$ by (1), (3) and geometric summation. Thus except with probability $O(H^{-1/2})$, all their weighted sums for $h\ge H$ with either direction of the exponential are below $c'H$ in absolute value by summation by parts. Replacing the two strings by the prescribed neighborhoods then increases all tests at $h\ge H$, including the large extension. For a prefix viewed from the opposite ordering the weights are $e^{-n/h}e^{j/h}$ and signs are unchanged. In these weight formulas on the large extension take $h=R/w$, retaining $R$ in the normalization.

For $0\le x\le e^{-1/H}$ in each ordering, let $f(x)$ be the signed sum from sites $H\le j\le n-H$, with either sign. Under $A_0$,
$$
             \mathbf E_{A_0}\sup_{0\le x\le e^{-1/H}}
                      |f(x)|/\sum_{j<L}x^{2j}=O(H^{-1/2}).
$$
Indeed the denominator is $\gg (1-x)^{-1}$ in this range. Each whole or partial block of length at most $q_i$ has expected maximum absolute signed partial sum $O(\sqrt{q_i})$ in either direction by (1) and (3). A block starting at distance $j_0$ from the chosen end therefore costs $O(\sqrt{q_i}\sup_x (1-x)x^{j_0})=O(\sqrt{q_i}/j_0)$ by summation by parts. For blocks from the chosen ordering sum over $q_i\ge H+2$ with $j_0=q_i-2$ and on the opposite side use $j_0\ge n/2$, treating the finitely many middle sites separately. The newly prescribed opposite prefix contributes at most $O(H e^{-(n-H)/H})$ here for fixed $H$. Thus (8) enforces all the remaining tests outside a set of conditional probability $O(H^{-1/2})$ for large $n$.

Choose $H$ so that the exceptional probabilities sum to less than $p_0/2$. In the ordinary joint coupling, draw the replacements independently from the original law, ignoring the reference conditions after replacement. Their probability $p_H$ of lying in the prescribed neighborhoods is strictly positive. The resulting polynomial still has the ordinary iid law, and the successful subset just constructed has probability at least $Zp_H p_0/2$. This proves positivity.

## 6. Degree drops and the two signs

Write $b_n^+$ for $\Pr(B)$ and $b_n^-$ for the same probability with coefficients negated. Since $T=\log n-\log4+o(1)$, the proof gives $b_n^\pm\sim C_\pm n^{-3/4}$ through even $n$, with both constants positive and finite. For $\pi=\Pr(a_0=0)$ the desired probability is exactly
$$
                     \sum_{0\le j\le n/2}
                         \pi^{2j}(b_{n-2j}^++b_{n-2j}^-).
$$
Indeed a nonzero polynomial of odd actual degree has a real root and the identically zero polynomial is excluded. Terms with $j>n/4$ are exponentially negligible, and dominated convergence on the rest gives $C=(C_++C_-)/(1-\pi^2)$.

## 7. Nonzero mean

For the second assertion, negate all coefficients if necessary so that $\mu=\mathbf E a_0>0$. The probability of a strictly negative polynomial is $O(n^{-1})$ by Chebyshev at 1. We prove the positive equivalent, first requiring $a_n>0$.

Couple the centered variables $a_j-\mu$ as before, conditioning only on the two reference tests with $\epsilon=-1$. Thus $Z\sim c e^{-2bT}$. The unused noises are ordinary, and all upper bounds (1), (2), (6) remain valid since fewer tests need deleting. The deterministic contribution to the negative-argument tests is nonnegative, bounded by $\mu h^{-1/2}$ by the alternating sum formula, also on the large extension with $h=R$. For inclusion in the relaxed reference events of §3 add this envelope to the baseline. Its unit sum is bounded and it vanishes at the large end. Hence (7), the interior bound and the large-end limit for the negative-argument tests all follow as before.

For positive arguments the deterministic contribution is at least $c_\mu\sqrt h$ throughout $2\le h\le R$ and on the large extension. The conditional expected supremum of the normalized centered part is uniformly bounded on each unit time interval by (4), the profiles and the ordinary reference moment bound on the unused channel. It is also bounded on the large extension by the kernel argument of §4. Consequently the conditional probability of failure anywhere at $h\ge H$ is $O_\mu(H^{-1/2})$ by a geometric sum. Small-end convergence and the antichain argument apply verbatim with the actual coefficients, so the probability ratio again has a finite limit.

To see strict positivity use the first part of §5 on the two negative-argument tests. For the prescribed strings, if a negative support point exists, use the same construction. Otherwise take an even-site support value $a>0$ and a smaller odd-site support value $b'\ge0$. This gives (8) immediately, and for $h\ge H$ each consecutive pair contributes a fixed positive lower bound with either weight direction and sign, since $b'e^{1/H}<a$ for large $H$. This remains true in small neighborhoods. For the negative-argument tests at $h\ge H$ the original prefixes still have expected maximal weighted sums in absolute value $O_\mu(\sqrt H)$ because the deterministic alternating partial sums are bounded. At $h\le H$ in the small-argument range the untouched sites $H\le j\le n-H$ have nonnegative mean contribution for both sign patterns since both indices are even. Apply the estimate for $f$ in §5 to their centered part.

Finally for positive arguments at $h\ge H$, the prescribed prefixes together with the mean on the untouched sites give an unnormalized lower bound $c h$, also for the extension with $h=R$. Indeed the own prefix contributes at least $c'H$ and the opposite one contributes nonnegatively. When $h\ge 4H$, the untouched sites up to $\lfloor h\rfloor$ give a further lower bound proportional to $h$. The centered contribution on the untouched sites has expected normalized supremum $O(1)$ per unit interval and on the extension by subtracting the two centered prefixes from the previously bounded full centered process, using $O(\sqrt H)$ before normalization for the prefixes. Thus the additional conditional exceptional probability is $O(H^{-1/2})$. The same independent replacement argument proves a strictly positive limit. Accounting for degree drops as in §6 finishes the proof.

## Prior work and what is new

*Added in the verification campaign (2026-12); details and sources in [PRIOR.md](PRIOR.md) and the [review report](../../review/reports/r033.md).*

- **Source question.** [Poonen and Stoll (1999), §9.1, p. 1128](https://arxiv.org/pdf/math/9911267#page=19) conjecture $q_n=n^{-\alpha+o(1)}$ for uniform coefficients on $[-1,1]$, with $\alpha$ unchanged for mean-zero laws in the normal domain of attraction. No source found poses the prefactor question; the statement here strengthens that prediction within the stated moment range.
- **Known exponents.** [Dembo, Poonen, Shao and Zeitouni, Theorem 1.1](https://arxiv.org/pdf/math/0006113#page=2) prove $\log\Pr/\log n\to-b$ (mean zero) and $-b/2$ (nonzero mean) for iid coefficients with all moments finite, by strong (KMT) approximation by Gaussians. [FitzGerald, Tribe and Zaboronski, Proposition 5 and (19)–(21)](https://arxiv.org/pdf/2107.14504#page=13) show $b=3/4$, i.e. stationary rate $3/16$ for correlation $\mathrm{sech}(t/2)$, first identified by [Poplavskyi and Schehr](https://arxiv.org/abs/1806.11275). [Ghosal and Mukherjee, Theorem 1.1](https://arxiv.org/pdf/2410.20714#page=2) prove the mean-zero logarithmic exponent under finite variance only. All of these are at the level $n^{-b+o(1)}$.
- **Ingredients used as tools.** The [Gaussian endpoint theorem](../r031-finite-gaussian-kac-polynomials/blocks.md) of this collection (R031, itself under review) supplies $Z\sim ce^{-4bT}$, the barrier-comparison and margin estimates and the half-line limits. Standard tools: Gaussian association, the Cameron–Martin translation formula, Berry–Esseen and quantile coupling in dyadic blocks, Doob's maximal inequality, and Erdős's Sperner-antichain form of the Littlewood–Offord bound (Bull. AMS 51 (1945) 898–902) for the atomless sign decision.
- **What this writeup adds.** Convergence of $n^{3/4}\Pr(\text{no real root})$ (even $n$, mean zero) and of $n^{3/8}\Pr(\text{no real root})$ (nonzero mean) to finite strictly positive limits for general iid laws, atoms and lattice laws included, under $\mathbf E a^2\log^\gamma(2+|a|)<\infty$ with $\gamma>3$. The new steps are the block domination (1)–(2) under survival conditioning, the summable accounting of coupling errors in §3, the antichain control of compact minima in §4, the explicit-string replacement argument for positivity in §5, and the degree-drop sum in §6. No earlier proof of a prefactor for any non-Gaussian coefficient law was found (search limited; see the report).
