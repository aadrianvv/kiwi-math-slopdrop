# The Erdős–Tenenbaum limit for close coprime factors

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## Statement and width convention

Let $\mu(A)$ be the density of the positive multiples of the members of a finite set $A$. Fix $\alpha>0$ and put $A_0=1+\alpha$. Define
$$
\Delta_N^*(\alpha)=\mu\{ab:N<a\le N^{A_0},\ (a,b)=1,\ a<b\le(1+\varepsilon_N)a\},
\qquad
\Delta_N(\alpha)=\mu\{a:N<a\le N^{A_0}\}.
$$
Here $a,b$ are positive integers. In [Erdős and Tenenbaum, *Ensembles de multiples de suites finies*, Discrete Math. 200 (1999), 181–203, Theorem 2](https://tenenb.perso.math.cnrs.fr/PPP/Suites_finies.pdf#page=4) the authors bound $\Delta_N^*$ away from zero and one for
$$
\varepsilon_N=(\log N)^{1-\log3}\exp(\xi_N\sqrt{\log\log N}),\qquad \xi_N\to+\infty.
$$
On [the next page](https://tenenb.perso.math.cnrs.fr/PPP/Suites_finies.pdf#page=5) they suggest its convergence and discuss comparison with $\Delta_N$. The latter's convergence was already known. We prove convergence for the close-factor regime, and specify what happens if the parameter $\xi_N$ is allowed to grow without any upper restriction.

Write $X=\log N,\ t=\log X$ and $w_N=X^{-1}\log(1+\varepsilon_N)$. The following condition suffices:
$$
w_N>0,\qquad \frac{\log w_N+(\log 3)t}{\sqrt t}\longrightarrow+\infty. \tag{1}
$$
Indeed the displayed Erdős–Tenenbaum widths satisfy (1) by considering $\varepsilon_N\le1$ and $\varepsilon_N>1$ separately.

**Theorem.** There is a continuous strictly increasing function $L_\alpha:[0,\infty]\to(0,1)$ such that under (1)
$$
\Delta_N^*(\alpha)=L_\alpha(w_N)+o(1),\qquad
\Delta_N(\alpha)\longrightarrow L_\alpha(\infty). \tag{2}
$$
In particular, if $\log(1+\varepsilon_N)=o(\log N)$, which includes all $\varepsilon_N\to0$ in (1), then
$$
\Delta_N^*(\alpha)\longrightarrow L_\alpha(0),\qquad
\Delta_N^*(\alpha)/\Delta_N(\alpha)\longrightarrow L_\alpha(0)/L_\alpha(\infty)\in(0,1).
$$
If the sole requirement on $\xi_N$ is divergence to $+\infty$, the exact criterion for convergence is that $w_N$ converge in $[0,\infty]$. For example the choices $\xi_N=t^{1/4}$ and $\xi_N=X/\sqrt t$ on alternating integer indices give different limits along the two subsequences. The qualifier on the width is not needed in the usual shrinking regime except for the lower size condition (1).

Here is the limiting function. On $(0,\infty)$ take a Poisson process with intensity $dx/x$. For finite $w\ge0$, $L_\alpha(w)$ is the probability that two disjoint subsets of points, with sums $u,v$, satisfy
$$
1<u<A_0,\qquad 0\le v-u\le w. \tag{3}
$$
Infinite subsets are allowed; all relevant points are at most $A_0+w$ and their total is almost surely finite. In particular $L_\alpha(0)$ concerns **exact equality** of the two sums. At infinity $L_\alpha(\infty)$ is the probability of just one subset sum in $(1,A_0)$. The limiting expressions are probabilistic formulas, not numerical evaluations.

## 1. A local approximation lemma

We state a slightly general form to separate the probabilistic issue from its arithmetic applications. Take a finite number of independent Poisson processes of intensity $dx/x$ on $(0,R]$, one per type $j$. With each point of type $j$ allow a fixed finite set $\mathcal D_j$ of distinct integer digits including zero. Put
$$
H=\sum_j\log|\mathcal D_j|>1.
$$
Split the interval into shells $(R e^{-\ell-1},R e^{-\ell}]$, $\ell\ge0$. The counts $Z_{\ell,j}$ are independent mean-one Poisson variables. Given them, labels in each shell are independent with density $1/x$ on the shell; order within shells is sampling order, not size. Write
$$
U_m=\sum_{\ell<m,j} Z_{\ell,j}\log|\mathcal D_j|.
$$
Use independent uniform digits on the points. For a fixed realization of the labels, let $S_m$ be the resulting random digit sum through the first $m$ shells and $S_\infty$ the infinite sum. The sums converge absolutely since the expected sum of the point sizes is finite. The conditional distribution of $S_\infty$ has compact support $K$, exactly the set of all possible digit sums, by uniform convergence over digit assignments and positive probability of each finite digit prescription.

We claim:

* Almost surely the conditional distribution has an $L^2$ density $f$ which is positive at Lebesgue-almost every point of $K$.
* For deterministic $m\to\infty$ and $h\downarrow0$ (not necessarily monotonically) such that $h\exp(U_m)\to\infty$ in probability,
$$
F_{m,h}(z)=\frac2h\,\Pr_{\rm digits}\{h/4<S_m-z\le3h/4\}
\quad\longrightarrow\quad f(z)
\quad\text{in probability in }L^2(dz). \tag{4}
$$
These assertions apply unchanged after deleting a fixed number of initial shells, using the remaining counts. The factor $2/h$ normalizes the inner half-interval; the margins permit small perturbations of the point labels.

### Conditional second moments

For almost every count sequence $U_m/m\to H$. Fix such counts. For two finite or infinite truncations $(m,h),(n,h')$ expand the integral of the two functions $F_{m,h},F_{n,h'}$ multiplied together, using independent digit assignments on the same point labels. For $m=\infty$ use $S_\infty$ in the definition. The integrated product is the expectation over digits of a kernel at the difference of the sums: this is a convolution of one normalized interval indicator with the reflection of the other. It is nonnegative, has integral one, is supported within $[-h-h',h+h']$ and has height at most $2/\max(h,h')$.

Now also average over the point labels given the counts. If the first differing digit in the common part is in shell $\ell$, condition on the digit assignments and all other labels. Its coefficient has absolute value at least one, so the conditional density of the difference is bounded by $e^{\ell+1}/R$. The probability of reaching that shell without a difference is $e^{-U_\ell}$. Thus these bounds are summable in $\ell$ since $H>1$. Moreover for each fixed first differing label the conditional kernel integral has a common limit as $m,n\to\infty$ and $h,h'\to0$. Indeed the offset from the other labels converges by absolute summability. The density of the scaled differing label is continuous away from its two endpoints. The limiting evaluation avoids both endpoints almost surely since the independent assignments differ at infinitely many later labels and one such other label already gives an atomless offset. This proves the asserted convergence by dominated convergence, with the summable bound also allowing the sum over shells.

If the digits agree in all common shells the contribution is at most
$$
2e^{-U_{\min(m,n)}}/\max(h,h'),
$$
with value zero for two infinite truncations. First use two infinite truncations to conclude by the squared difference identity that $F_{\infty,h}$ is Cauchy in $L^2$ of the conditional labels and $dz$. Its limit is a density $f$ of the infinite digit sum: along a subsequence we have $L^2(dz)$ convergence for almost every label realization, while the smoothed measures tend weakly to the actual sum law. Here the supports for fixed labels and small widths are bounded. One can use the usual Lebesgue differentiation version of the density for measurability. The same second moment argument with finite truncations gives convergence to $f$ in the conditional $L^2$ space whenever $h e^{U_m}\to\infty$ for the given counts. For the in-probability hypothesis in (4), any subsequence has a further one for which this condition on counts holds almost surely. Conditional convergence in probability then integrates to unconditional convergence in probability, proving (4).

### Positivity on the support

The preceding argument alone gives absolute continuity, not the asserted positivity. Rescale the tail after $m$ shells by $e^m$; it has the original law. With positive probability its digit support lies in $[-C,C]$ and its density is positive on a set of length at least $c$, for some fixed $C,c>0$, since it is a compactly supported probability density. Almost surely this occurs infinitely often: the limsup has positive probability by the tail-union bound from below and is a tail event of independent shells.

Fix such a realization with all tail densities defined. Every $z\in K$ has a digit expansion. On each qualifying scale, the prefix of this expansion fixes a translate of the tail support lying within $2Ce^{-m}$ of $z$. The full distribution puts positive weight on this prefix, so its density is positive on a subset there of length at least $ce^{-m}$, up to null sets. This holds for every prefix simultaneously since there are countably many finite prescriptions. Consequently no point of $K$ is a Lebesgue density point of $K\cap\{f=0\}$. The density theorem proves positivity almost everywhere on $K$.

## 2. Compact-set boundaries

Use the single process on $(0,R]$ with $R>A_0$ fixed. All possible pairs of sums of disjoint subsets form a compact set, by taking digits $(0,0),(1,0),(0,1)$ with uniformly summable tails. All relevant hitting events are measurable by compactness, using countable interior approximations for strict endpoints.

Almost surely no ordinary subset sum equals either fixed endpoint $1,A_0$. Indeed the ordinary subset-sum set of any tail has Lebesgue measure zero. Through shell $m-1$ there are $\exp((\log2+o(1))m)$ possible prefixes almost surely, while the remaining total is at most $O(m^2 e^{-m})$ eventually by Markov and Borel–Cantelli. Cover by the corresponding intervals. To exclude a prescribed nonzero point, condition on the shell counts and choose any finite prefix prescription containing an included label. Given every other label, the selected one has a density and would need to lie in a translate of a null tail set. Take the countable union over such choices.

We record a useful prefix reduction. Any witness to (3) has a point used by the $v$-subset, and the $u$-sum is strictly interior. Cut at a sufficiently late shell so that the prefix already contains such a point and the initial $u$-sum lies in $(1,A_0)$ with enough upper margin to absorb the entire remaining tail. This margin is a condition independent of the chosen $v$-label. For a fixed prefix prescription of the disjoint assignments, the remaining choices allow any signed sum of the tail as the rest of $v-u$, by digits $\{-1,0,1\}$. Write $z$ for the negative of the prefix difference $v-u$.

For any fixed $w>0$, when $R>A_0+w$, the event (3) is unchanged up to null sets if one asks for $0<v-u<w$. In the above reduction, a failure of this replacement requires the translated compact tail support to meet $[0,w]$ but miss $(0,w)$. Such a translation aligns an endpoint of a complementary interval of the support with $0$ or $w$; there are only countably many such endpoints. Given the counts and the other labels, the chosen prefix point has a continuous law, hence such alignment has probability zero. Take the countable union over prefixes.

For $w=0$, use Section 1 with ternary digits. The target $z$ of any qualifying fixed prefix has a conditional density given the counts and all labels except one chosen prefix $v$-point. Thus almost surely, simultaneously for these prefixes,
$$
z\text{ in the signed tail support}\quad\Longrightarrow\quad f_{\rm tail}(z)>0. \tag{5}
$$
It is important here that the density is positive almost everywhere **on the support** rather than merely that it exists.

## 3. Coupling to available primes

For a fixed $N$ use independent geometric prime exponents $V_p$ with $\Pr(V_p\ge j)=p^{-j}$. An integer is available when its exponents are bounded by the $V_p$. The probability that some member of a finite set is available is exactly the density of its multiples, by CRT. Thus $\Delta_N^*$ is the probability of having available $ab$ as in the statement. At each prime we may use up to its available exponent in one factor but not in both, by coprimality.

For now suppose $w_N$ is bounded and choose fixed $R>A_0+\sup w_N$. No prime with log exceeding $RX$ is needed. Set $m=\lfloor\log(RX/t^4)\rfloor$, so
$$
t^4\le RX e^{-m}<e t^4.
$$
Couple the available primes in $RX e^{-m}<\log p\le RX$ to the first $m$ shells of the process on $(0,R]$. With probability tending to one each such available prime occurs to exponent one and there is a bijection to the points matching $(\log p)/X$ to $x$ with error $\le X^{-4}$ per point.

Indeed realize availability at a prime by positivity of its Poisson count of mean $-\log(1-1/p)$, then complete the exponent conditionally. The probability of any count or exponent at least two in this range is $O(\sum_{p>\exp(t^4)}p^{-2})=o(1)$. Partition the normalized range into cells of length at most $X^{-4}$ using $O_R(X^4)$ cells. By the prime number theorem with de la Vallée Poussin remainder and partial summation,
$$
\sum_{\log p\le u}-\log(1-1/p)=\log u+c_0+O(\exp(-c\sqrt u)).
$$
The means in corresponding cells therefore differ by $O(e^{-ct^2})$. Couple Poisson counts in each cell by a shared component of the smaller mean and an independent excess. With probability $1-o(1)$ all counts match. Sample locations within each cell according to their respective conditional laws and pair arbitrarily. This coupling can always use one common reference process across the different $N$, since only the individual joint laws with it are needed.

The number of coupled points is $O(t)$ with probability tending to one by Poisson concentration. Thus the total normalized error over any assignment is $O(tX^{-4})=o(w_N)$ by (1). The remaining small available primes have normalized total log, with multiplicities, tending to zero in probability by
$$
\frac1X\sum_{\log p\le RX e^{-m}}\frac{\log p}{p-1}\ll t^4/X.
$$
This last error need not be small relative to $w_N$; those primes will be used only in an upper estimate with a closed macroscopic target.

## 4. The limit in each width regime

First let $w_N\to w<\infty$. If the arithmetic event occurs, the continuous compact set of pairs of sums comes within $o(1)$ in probability of the closed target $1\le u\le A_0$, $0\le v-u\le w$, by dropping the small primes and applying Section 3. More precisely, for any fixed neighborhood of that closed target the event forces a hit in the neighborhood except with probability $o(1)$. Let the neighborhoods decrease to the target and use compactness and the null endpoint result of Section 2. This gives $\limsup\Delta_N^*\le L_\alpha(w)$.

If $w>0$, almost surely each continuous hit can be witnessed with strict inequalities by Section 2. A finite prefix of this witness still works because its tails tend to zero. By the coupling it gives a qualifying arithmetic pair with probability tending to one on the hit event. Equivalently, first restrict to finitely many shells and a fixed positive margin, pass to the limit, then exhaust all the interior witnesses.

Now suppose $w=0$. Here a finite prefix alone is insufficient. For any fixed initial cut after $k$ shells use the remaining shells $k\le\ell<m$ and $h=w_N$. For the ternary process
$$
U_m=(\log3)\operatorname{Pois}(m)\quad\text{in law},\qquad
m=t-4\log t+O_R(1).
$$
Thus $\log w_N+U_m-U_k\to+\infty$ in probability by (1) and the Poisson variance. Section 1 gives (4) for these tails. For each fixed prefix prescription as in Section 2 we consequently have
$$
F_{m,w_N}^{\rm tail}(z)- f_{\rm tail}(z)\longrightarrow0\quad\text{in probability}. \tag{6}
$$
To verify this evaluation at a random point, condition on the counts and all labels except the chosen prefix point. Its bounded density (bound depending only on the fixed shell) bounds the conditional probability of a difference larger than $\eta$ by the minimum of one and a constant times the squared $L^2$ error divided by $\eta^2$. This bound tends to zero in expectation. Prescriptions can be enumerated with their finite count vectors; we use (6) on the event those counts occur.

On the exact continuous hit event, Section 2 supplies at least one qualifying prefix with $z$ in the tail support. By (5)–(6), for each such fixed prefix the probability of failing to have $F_{m,w_N}^{\rm tail}(z)>0$ on its witness event tends to zero. To see this, first require the positive limit value to be at least $\eta$, then send $\eta$ to zero. We can take a finite union of these witness events approximating their countable union in probability. The strict margins on the $u$-sum may similarly first be taken bounded below by a fixed positive number.

Positivity of the finite function gives disjoint assignments of the remaining coupled points with
$$
w_N/4<v-u\le3w_N/4 .
$$
The prefix margin keeps $u$ in its required interval for **every** tail choice. The total coupling error is $o(w_N)$ with probability tending to one, and unused small primes are not needed. Therefore the integer hit occurs with probability at least $L_\alpha(0)-o(1)$. This proves the lower bound at zero.

The ordinary density $\Delta_N$ tends to $L_\alpha(\infty)$ by the same compact upper estimate and finite-prefix lower estimate for a single subset with interior sum. Also $L_\alpha(w)\uparrow L_\alpha(\infty)$ as $w\to\infty$: a single admissible subset can be paired with a point above $A_0$, of which there are almost surely infinitely many. Thus for $w_N\to\infty$, bound $\Delta_N^*$ above by $\Delta_N$ and below by the same two-factor expression at any fixed positive normalized width. This proves the limit at infinity.

## 5. Continuity and strict comparison

Right continuity at finite $w$ follows by compactness of the pair set in a common bounded point range for decreasing widths, using the absence of subset sums at the endpoints. Left continuity at $w>0$ follows from the strict-witness property. We already treated infinity.

For $0\le w_1<w_2<\infty$ choose two numbers $x,y$ with $1<x<A_0$, $w_1<y-x<w_2$. There is positive probability that the only substantial points up to $A_0+w_2$ are one near $x$ and one near $y$, with the total of all remaining points there arbitrarily small. Indeed cut off near zero so the expectation of the smaller total is arbitrarily small, and prescribe the points in the finite-intensity region independently. With sufficiently small neighborhoods and remainder, the pair works at $w_2$, while any admissible pair has to use one substantial point per member, so cannot work at $w_1$. This proves strict increase, including comparison to infinity by inserting an intermediate finite width.

Similarly $L_\alpha(\infty)<1$ by making the total of all points up to $A_0$ less than one. For $L_\alpha(0)>0$, choose two independent point labels in a common interval strictly inside $(1,A_0)$, with no other points above a small cutoff up to $A_0$. Take the total below the cutoff less than both the margin and half the interval length, an independent event of positive probability for a sufficiently small cutoff. For almost every such tail its signed support has positive Lebesgue measure by Section 1. The difference of the two labels has density positive throughout the interior of the interval of possible differences, containing this tail support. Thus with positive probability the difference is exactly balanced by a tail assignment, giving the desired pair.

The subsequential limits already proved, together with compactness of $[0,\infty]$ and continuity, give (2). Strict increase proves the exact criterion.
