# A limiting law at every sign bias

> **Verification campaign (2026-12):** VERIFIED (targeted read; §§1–4 here and §§1–4 of the [almost sure supplement](supporting/ultra/coupling.md) read in full; the continuity of the divergence time in §2 checked as sketched; the [fair-sign supplement](supporting/ultra/fair.md) read for coherence only) — [report](../../review/reports/r013.md)

Fix $0<p<1$. Use the [recursive separable model](p5f-ultra-fat-tails.md) with positive sign probability $p$, score $L_n$ and exponent $\beta=\beta(p)$. In particular $p=1/2$ gives the relative order of the Pemantle–Peres ultra-fat-tailed walk.

**Proposed theorem.** There is a strictly positive nonconstant random variable $D_p$ such that
$$
 n^{-\beta} L_n\ \longrightarrow\ D_p
$$
in distribution and in all positive moments. In particular $\mathbf E L_n\sim (\mathbf E D_p)n^\beta$. For a [shared almost sure limit](supporting/ultra/coupling.md) at every bias in the growing tree and its sampled limiting permuton, see the supplement. The proof does not identify a closed form for the leading constant.

*Conventions.* Here $L_n$ is the length of the longest increasing subsequence of the random recursive separable permutation $\sigma^{(n),p}$ of [Féray and Rivera-Lopez](https://arxiv.org/abs/2306.04278) (§1.1 there): start from the permutation $1$ and, $n-1$ times, replace a uniformly chosen point by two adjacent points, in increasing order with probability $p$ and in decreasing order otherwise. By [Féray–Rivera-Lopez, Proposition 1.7](https://arxiv.org/pdf/2306.04278#page=6) this is also the law of $n$ iid points sampled from their random recursive separable permuton. The exponent $\beta(p)\in(0,1]$ is the limit of $\log\mathbf E L_n/\log n$, which exists with $\mathbf E L_n\asymp n^\beta$ by §2 of the [exponent proof](p5f-ultra-fat-tails.md). The theorem is not asked in the sources: [Pemantle and Peres, §7](https://arxiv.org/pdf/1602.02207#page=11) ask only for existence of the exponent, and [Adhikari, Borga, Budzinski, Da Silva and Sénizergues, §1.3, p.8](https://arxiv.org/pdf/2506.19123#page=8) suggest studying the longest increasing subsequence of this model.

The idea is to compare possible limiting laws via increasing convex order. Strict improvement at fixed thresholds comes from the sum and maximum operations. Uniform improvement at large thresholds comes from comparing the times at which exponential moments diverge.

## 1. Weighted evolution

For a nonnegative integrable input $X$, let $T_t X$ denote the score at time $t$ of the rate-one binary Yule tree with independent copies of $X$ on the leaves. Use independent choices at internal nodes, adding the two child scores with probability $p$ and taking their maximum otherwise. Throughout, applying an operator to a random variable means applying it to its law. Branching and homogeneity make $U_t=e^{-\beta t}T_t$ a semigroup. Its orbit from the constant one has mean bounded above and away from zero and uniformly exponentially decaying upper tails, by §§1–3 of the [exponent proof](p5f-ultra-fat-tails.md), using its geometric horizon and the same stopping argument at any bias. Here $0<\beta\le1$ by (1) there and $L_n\le n$.

Let $\mathcal C$ be the set of all weak limits of $U_t1$ along times tending to infinity. It is nonempty and compact, with the same moment and tail bounds. For each fixed $t$, evolution is weakly continuous by conditioning on the finite tree. Thus $U_t\mathcal C=\mathcal C$, using limits at times shifted forward or backward by $t$.

Each element of $\mathcal C$ has full support on $(0,\infty)$. Indeed fixed $0<a<b<\infty$ can be chosen so every element puts mass at least $c>0$ in $[a,b]$. For any $Y\in\mathcal C$ write $Y=U_s Z$ with $Z\in\mathcal C$. For any given open subinterval of $(0,\infty)$ take $s$ so large that for any support point $z\in[a,b]$ of $Z$ some positive integer multiple of $e^{-\beta s}z$ lies inside the interval. Require that many leaves, positive signs throughout and all input values sufficiently close to $z$. This event has positive probability.

There are also constants $c_1,c_2>0$ such that
$$
 \Pr(Y>x)\ge c_1 e^{-c_2 x}\qquad(x\ge0,\ Y\in\mathcal C).
$$
Use $s=1$, exactly $\lfloor e^\beta x/a\rfloor+1$ leaves, all signs positive and all weights at least $a$. The geometric size distribution gives the claim.

For nonnegative inputs with an exponential tail, define the scale functional
$$
 J(X)=\limsup_{t\to\infty}\mathbf E U_t X.
$$
It is homogeneous, order preserving for stochastic domination, and constant and strictly positive on $\mathcal C$. To see constancy, for coupled nonnegative inputs $X,Y$, couple their leaf pairs independently on the same tree. The score is a maximum of sums over allowed leaf subsets. Its change is bounded by the score with weights $|X-Y|$. Integrating over thresholds as in §2 of the exponent proof gives
$$
 |\mathbf E U_t X-\mathbf E U_t Y|
 \le C_p\int_0^\infty \Pr(|X-Y|>z)^\beta\,dz .
$$
Indeed at tree size $n$ the set of leaves above each threshold is uniform given its size $k$, independently of the tree. The restricted unweighted score has mean $O(k^\beta)$ by sampling consistency. Apply Jensen and average the geometric size. For weakly convergent inputs with a uniform exponential tail, couple by quantiles and use dominated convergence. Thus $J$ is continuous along such sequences. Since $J(U_s1)=J(1)$ for every $s$, the assertion follows.

## 2. Comparing moment blow-up times

Write $X\preceq Y$ if $\mathbf E(X-z)_+\le\mathbf E(Y-z)_+$ for all $z\ge0$. This is increasing convex order on nonnegative integrable laws, by approximation with piecewise linear convex functions. The operations used in $T_t$ preserve this order by replacing one independent leaf at a time. If $X\preceq Y$ are different and $Y$ has full support on $(0,\infty)$, then for every $t>0$
$$
 \mathbf E(T_t X-z)_+<\mathbf E(T_t Y-z)_+\qquad(z\ge0).             \tag{1}
$$
Indeed the original inequality is strict on some open interval of thresholds. Condition on exactly two leaves and make the last replacement with the other leaf already of law $Y$. For a sum the effective threshold is $z-Y$ and for a maximum it is $\max(z,Y)$, up to additive terms independent of the leaf being replaced. At least one of these events places the effective threshold in that open interval with positive probability. Both signs have positive probability.

For $r>0$ let $M_X(t,r)=\mathbf E e^{r T_t X}$ and let $\tau_X(r)$ be its time of divergence. Suppose $1<M_X(0,r)<\infty$. Up to divergence write $M=M_X(t,r)$. Then
$$
 M'=pM^2+(1-2p)M-(1-p)\mathbf E e^{r\min(V,V')},\qquad V,V'\text{ iid of law }T_t X .
                                                                    \tag{2}
$$
This follows by conditioning on the first split as in the exponent proof. Indeed the exponential of a maximum is the sum of the exponentials minus their minimum. On intervals with bounded moment the integral equation first gives continuity and then differentiation, or one may differentiate almost everywhere. The moment is nondecreasing by extending the tree with nonnegative weights. It stays finite for a positive time since the score is bounded by the sum of a geometric number of independent weights. Restarting from any time gives the same assertion, uniformly if the moment there is bounded. In particular, as
$$
 pM(M-1)\le M'\le pM^2+M ,
$$
the divergence time is finite and $M\to\infty$ there. Integration of $(1/M)'=-p+O(1/M)$ gives
$$
 M_X(t,r)\sim\frac1{p(\tau_X(r)-t)}.                                \tag{3}
$$

We record the continuity needed below. On any family of inputs with $\sup\mathbf E e^{r_0 X}<\infty$, for $0<r<r_0$ and positive input mean, the divergence time is continuous jointly in $r$ and the weak law of the input. The moment itself is continuous in these parameters at fixed times before divergence. Indeed the initial exponential moments converge by uniform integrability. This convergence propagates for a small fixed time step $s$ whenever the starting moments are bounded by $B$ and $(1-e^{-s})B<1$. Condition on bounded tree sizes first, using independence and uniform integrability of the products of the exponentials for each fixed size. The remaining terms are uniformly bounded by a geometric series tail. For any time strictly before divergence iterate with a bound larger than the largest limiting moment up to that time. This gives lower semicontinuity of the divergence time. For upper semicontinuity take a time just before divergence with very large limiting moment. The lower differential bound forces the remaining lifetime to be uniformly small. This proves continuity.

If $X\preceq Y$ are different with these moment hypotheses, then
$$
                         \tau_X(r)>\tau_Y(r).                        \tag{4}
$$
The initial exponential moment gap is strictly positive by integration of the positive-part tests with strictly positive density $r^2e^{rz}$ and the nonnegative difference of means. On the common interval of finiteness the gap $\Delta=M_Y-M_X$ satisfies
$$
 \Delta'\ge [p(M_Y+M_X)-1]\Delta.
$$
Use the original sum and maximum recursion for (2), dropping the nonnegative difference for the exponential of the maximum by increasing convex order. If the divergence times agreed at $\tau$, (3) would give $\Delta'\ge 3\Delta/(2(\tau-t))$ near $\tau$. The resulting growth contradicts $\Delta\le M_Y=O(1/(\tau-t))$. The other ordering of times is excluded by domination, proving (4).

## 3. Strict improvement of the scale

Let $c\ge1$ be the least number such that
$$
                       X\preceq cY\quad(X,Y\in\mathcal C).
$$
It exists by the uniform upper and lower exponential tail estimates, integrating the tails to compare all positive-part tests for sufficiently large $c$, then using closedness. Suppose $c>1$. No pair has $X$ equal in law to $cY$, since $J$ is positive, homogeneous and constant on $\mathcal C$.

Choose $r_0>0$ small enough that the exponential moments of all $X$ and $cY$ at $r_0$ are bounded uniformly. Fix $s$ larger than the maximum of $\tau_{cY}(r_0/2)$ over $\mathcal C$, finite by continuity and compactness. For each fixed pair $(X,Y)$ choose $r_*\in(0,r_0/2)$ with $\tau_{cY}(r_*)=s$. Existence follows from continuity and divergence of the lifetimes as $r\downarrow0$, since at each fixed time the sum over a geometric number of leaves has some exponential moment. By (4) we have $\tau_X(r_*)>s$.

We show that in a neighborhood of this pair we can reduce $c$ by a fixed positive amount after evolving both inputs for time $s$. Choose $r_*<r_1<r_2<r_0$ sufficiently close to $r_*$ that $\tau_X(r_2)>s$ by continuity. The lifetime of $cY$ decreases strictly in the argument by (4) applied to a strict dilation, so $\tau_{cY}(r_1)<s$. Thus for some $0<\delta<s$ we have
$$
 M_X(s,r_2)<\infty,\qquad M_{cY}(s-\delta,r_1)=\infty .
$$
The first quantity stays bounded for all nearby inputs $X'$ in $\mathcal C$. We give the remaining details to avoid assuming uniform tail equivalence from mere weak convergence.

Choose $r_1<r_3<r_4<r_2$. There are arbitrarily large $b$ with
$$
 \Pr(T_{s-\delta}(cY)>b)>e^{-r_3 b},
$$
else the $r_1$ moment would be finite. Choose one large enough that
$r_3-b^{-1}\log(p(1-e^{-\delta}))<r_4$.
Since the tail test uses an open set, this same strict bound at $b$ holds with $cY$ replaced by $c'Y'$ for all $Y'$ sufficiently near $Y$ and $c'$ sufficiently near $c$. In the top tree of duration $\delta$ require exactly $\lfloor z/b\rfloor+1$ leaves, all positive signs, and each leaf input from the remaining evolution greater than $b$. It follows that
$$
 \Pr(T_s(c'Y')>z)\ge C e^{-r_4 z}\qquad(z\ge0)
$$
with a positive constant uniform on that neighborhood. Integrating this estimate and the upper tail bound $O(e^{-r_2 z})$ for $T_s X'$ proves the desired positive-part comparison uniformly for all sufficiently large thresholds. On the remaining compact interval the comparison is strict at $(X,Y,c)$ by (1). The positive-part expectations are jointly continuous there by weak continuity and uniform integrability, the latter following from the geometric sum bound at this fixed time. Shrink the neighborhood to preserve the comparison on that interval as well.

Compactness of $\mathcal C^2$ now gives a single $c'<c$ with $T_s X\preceq c'T_s Y$ for all pairs. Multiplying both sides by $e^{-\beta s}$ and using $U_s\mathcal C=\mathcal C$ contradicts minimality. Thus $c=1$ and all elements agree in law, since the positive-part tests determine a law. This proves weak convergence of $U_t1$ to a law $V$, with all positive moments converging by the uniform tails.

## 4. Fixed sizes

For each integer $k\ge1$ write $c_k=\mathbf E V^k>0$. At $z=1-e^{-t}$ the geometric mixture gives
$$
 \sum_{n\ge1}\mathbf E L_n^k z^{n-1}\sim c_k(1-z)^{-1-k\beta}.
$$
By the Hardy–Littlewood–Karamata power-series theorem, the partial sums through $n$ are asymptotic to $c_k n^{1+k\beta}/\Gamma(2+k\beta)$. Since the coefficients are nondecreasing by the growing permutation coupling, difference quotients on the ranges $[(1-\epsilon)n,n]$ and $[n,(1+\epsilon)n]$ give
$$
 \lim_n\mathbf E(L_n/n^\beta)^k=c_k/\Gamma(1+k\beta)
$$
by sending $\epsilon\downarrow0$. The fixed-size scores divided by $n^\beta$ have uniform exponential upper tails by the [exponent proof](p5f-ultra-fat-tails.md), giving tightness, moment determinacy and convergence in all positive moments. Its small-value estimate also excludes an atom at zero in the limit. The limit cannot be a positive constant. The uniform split recursion gives the distributional identity
$$
 D_p\ \overset{d}=\ \mathcal A(U^\beta D_p',(1-U)^\beta D_p''),
$$
where $U$ is uniform on $[0,1]$, the primed variables are copies, and $\mathcal A$ selects sum with probability $p$ and maximum otherwise, all independently. Indeed both child sizes tend to infinity in probability and are conditionally independent in their internal randomness given the split. For a positive constant the maximum branch would be strictly smaller with positive probability.

See also the [fair-sign coupling proof](supporting/ultra/fair.md), which gives a convergence rate in continuous time and almost sure convergence on the recursive permutation growth space and for nested iid samples of the random permuton. Its last paragraph explains why almost sure convergence fails in the original infinite walk coupling.

## Prior work and what is new

The model, its split recursion, sampling consistency and permuton are those of [Féray and Rivera-Lopez (2023)](https://arxiv.org/abs/2306.04278) (Theorem 1.2, Propositions 1.6, 1.7, 3.10, 4.2); at $p=1/2$ it is the relative order of the ultra-fat-tailed walk of [Pemantle and Peres (2017)](https://arxiv.org/abs/1602.02207), whose Proposition 4.1 is the split recursion. The existence of $\beta$ and the two-sided bound $\mathbf E L_n\asymp n^\beta$ with exponential tails are taken from the [exponent proof](p5f-ultra-fat-tails.md) (part P5f of this project). The closest published result is [Adhikari, Borga, Budzinski, Da Silva and Sénizergues (2025), Theorem 1.1](https://arxiv.org/abs/2506.19123): almost sure convergence of $\mathrm{LIS}/n^{\alpha}$ to a nondeterministic positive limit, measurable in the permuton, for the *Brownian* separable permutons, a different model (Féray–Rivera-Lopez, Proposition 1.3, show the two permuton laws are singular); they name the recursive model as a direction in their §1.3. Their proof goes through an exact determination of the exponent; the argument here does not identify $\beta$ and instead compares the possible limit laws in increasing convex order, with strictness from the moment blow-up times (2)–(4). Standard tools used: the Hardy–Littlewood–Karamata Tauberian theorem for power series (Feller, *An Introduction to Probability Theory and Its Applications* II, §XIII.5; Bingham–Goldie–Teugels, *Regular Variation*, Theorem 1.7.1), increasing convex order (Shaked–Shanthikumar, *Stochastic Orders*, §4.A) and, in the supplement, the Efron–Stein inequality and martingale convergence. No earlier statement of a limit law for $L_n/n^{\beta}$ in the recursive separable model was found (searches recorded in the verification report). What this writeup adds: convergence in law and in all moments of $L_n/n^\beta$ at every bias $0<p<1$, a positive nonconstant limit satisfying the displayed distributional fixed-point identity, and, in the [supplement](supporting/ultra/coupling.md), a common almost sure limit for the growing permutations and for nested samples of their limiting permuton.

## Reproducibility

No computation is used. The proof relies on §§1–2 of the [exponent proof](p5f-ultra-fat-tails.md), which are themselves free of computation (the integer certificate there is needed only for $\beta>5/7$, which this proof does not use; the [fair-sign supplement](supporting/ultra/fair.md) does use it).
