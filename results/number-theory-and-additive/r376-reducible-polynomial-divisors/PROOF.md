# The dyadic divisor limit for reducible polynomial values

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. Statement

For a nonconstant polynomial $F\in\mathbb Z[x]$ and a finite set $A$ of positive integers define
$$
\mu_F(A)=\lim_{Y\to\infty}\frac{1}{Y}
\#\{1\le n\le Y:\ \exists d\in A,\ d\mid F(n)\}.
$$
The limit exists by periodicity. We use ordinary divisibility, equivalently divisibility of $|F(n)|$; for positive leading coefficient this agrees with the positive-multiples convention. If one instead requires membership of $F(n)$ itself in positive multiples while allowing negative leading coefficient, that density is trivially zero. An interval as argument of $\mu_F$ means its integer points.

[Erdős and Tenenbaum, *Ensembles de multiples de suites finies* (1999), Theorem 3 and the conjecture just below it](https://tenenb.perso.math.cnrs.fr/PPP/Suites_finies.pdf#page=5) prove convergence for $(N,N^{1+\alpha}]$, $\alpha>0$ fixed, and conjecture a limit strictly between zero and one for $(N,2N]$ when $F$ is reducible. The latter interval does **not** follow just by letting $\alpha$ decrease in the former theorem. This note proves the conjectured limit and gives a transition for shrinking widths. We use the independent-type digit lemma in Section 1 of [*The Erdős–Tenenbaum limit for close coprime factors*](../r375-close-coprime-factor-limit/PROOF.md); no assertion about the close-factor density is needed here.

Write $F=c\prod_{j=1}^r G_j^{m_j}$, where the $G_j$ are distinct up to associates, primitive nonconstant irreducibles over $\mathbb Q$, $m_j\ge1$ and $c\ne0$. Reducibility is over $\mathbb Q$, so the case of a single proper power is included and a nonunit content alone does not count. Put
$$
H=\sum_{j=1}^r\log(m_j+1),\qquad V=\sum_{j=1}^r\log^2(m_j+1).
$$
Then $F$ is reducible exactly when $H>1$.

**Theorem.** For reducible $F$ and every fixed $\theta>1$,
$$
\lim_{N\to\infty}\mu_F((N,\theta N])=\kappa_{\mathbf m}\in(0,1), \tag{1}
$$
depending only on the multiplicities $\mathbf m=(m_1,\ldots,m_r)$. More generally, set $X=\log N,\ t=\log X$. For every $w_N>0$ tending to zero,
$$
\mu_F((N,N^{1+w_N}])
=\kappa_{\mathbf m}\,\Phi\!\left(\frac{\log w_N+Ht}{\sqrt{Vt}}\right)+o(1), \tag{2}
$$
where $\Phi$ denotes the standard normal distribution function. In (1) use $w_N=\log\theta/X$ and $H>1$. For irreducible $F$ the density tends to zero for every such $w_N$, and $\kappa_{\mathbf m}=0$.

To define $\kappa_{\mathbf m}$, take $r$ independent Poisson processes of intensity $dx/x$ on $(0,2]$, and for each point $x$ of type $j$ allow digit $d_x\in\{0,1,\ldots,m_j\}$. Let
$$
K=\left\{\sum_x d_x x:\ d_x\text{ allowed}\right\},\qquad
\kappa_{\mathbf m}=\Pr(1\in K).
$$
All sums converge absolutely since the expected total of the points is finite, and $K$ is compact. The upper cutoff $2$ could be any fixed number greater than one because the digits are nonnegative.

## 2. The exact arithmetic model

The limit in the definition of $\mu_F$ is taken **first**, separately for each $N$. This distinction allows the following exact model even for primes of size comparable to $N$, or larger. Independently at each prime take a uniform $p$-adic integer $n_p$ and let $W_p=v_p(F(n_p))$. The density for each finite set equals the probability that some member $d$ has $v_p(d)\le W_p$ for every $p$: CRT on the least common multiple of the finite set gives the identity without error. Each $W_p$ is finite almost surely since a nonzero polynomial has at most its degree many roots in $\mathbb Q_p$, and individual points have measure zero. There is no assumption on the largest prime factor of $F(n)$ with $n$ bounded by a function of $N$.

Remove a fixed finite set of primes dividing the content, leading coefficients, discriminants or pairwise resultants. At every other prime the roots of distinct $G_j$ are disjoint modulo $p$ and simple. Write $\rho_j(p)$ for the number of roots of $G_j$ modulo $p$. The probability of a mark of type $j$ is exactly $\rho_j(p)/p$, the types being mutually exclusive at a prime. A mark gives $W_p=m_j$ unless the corresponding root lifts to divisibility by $p^2$, of total probability $O_F(p^{-2})$. More precisely $\Pr(v_p(G_j(n_p))\ge a)=\rho_j(p)/p^a$ for $a\ge1$ by simple lifting.

For each $j$ the prime ideal theorem in its fixed-field form gives
$$
\sum_{\log p\le u}\frac{\rho_j(p)}p
=\log u+c_j+O_F(\exp(-c'_j\sqrt u)),\qquad c'_j>0. \tag{3}
$$
This is [Ford–Qian, *The distribution of divisors of polynomials*, Lemma 2.1](https://arxiv.org/pdf/1910.02832#page=4) applied to each irreducible factor of degree at least two; the linear case is the ordinary prime number theorem with its classical remainder. Removing finitely many primes changes only the constants for large $u$. The paper's [Theorem T2](https://arxiv.org/pdf/1910.02832#page=2) recalls earlier order estimates for reducible polynomial values, distinct from the limit asserted here.

## 3. Coupling up to the upper edge

Use shells $(2e^{-\ell-1},2e^{-\ell}]$ of the limiting processes as in the digit lemma. Set
$$
L=\lfloor\log(2X/t^4)\rfloor,\qquad y=2Xe^{-L},\qquad
U_L=\sum_{\ell<L,j}Z_{\ell,j}\log(m_j+1),
$$
where $Z_{\ell,j}$ are the independent mean-one Poisson counts. Thus $t^4\le y<et^4$ and $L=t-4\log t+O(1)$. Points in the first $L$ shells correspond to primes with $y<\log p\le2X$. Since $w_N\to0$ no larger prime can be required.

Fix an integer $B>H+3$. We can arrange a coupling such that with probability $1-o(1)$ the prime marks in this range are in bijection with the first $L$ shells, preserving types, all $W_p=m_j$ at a type $j$ mark, with $|x-\log p/X|\le X^{-B}$. Indeed at one prime the mutually exclusive marks have total variation distance $O_F(p^{-2})$ from independent Poisson counts of means $\rho_j(p)/p$: compare the probabilities of no point, one point of each specified type and the event of multiple points. Sum over primes, including also the root-lift error. For these independent Poisson counts use cells of normalized length $\le X^{-B}$, with $O(X^B)$ cells in total. By (3) the cell means for each type differ from the continuous ones by $O_F(\exp(-c t^2))$. Couple via a common Poisson part and independent excesses in each cell, then sample locations conditionally. The probability of any mismatch tends to zero. All this can be done independently of the arithmetic coordinates below the cutoff. We can use the same limiting continuous processes in comparisons for different $N$.

The number of matched points is $O_F(t)$ with probability tending to one. Thus every high-prime digit sum is approximated by its continuous counterpart within $O_F(tX^{-B})$. For the small-prime part put
$$
T_{\rm low}=\frac1X\sum_{\log p\le y}W_p\log p,\qquad
B_{\rm low}=\prod_{\log p\le y}(1+W_p).
$$
We have $T_{\rm low}\to0$ in probability and $\log B_{\rm low}\le t^{1/4}$ with probability tending to one. For the good primes use $\mathbb EW_p\ll_F1/p$ from the lifting formula; the bounds follow by Markov and the prime sums $\sum_{p\le e^y}\log p/p=O(y)$ and $\sum_{p\le e^y}1/p=O(\log y)$. The finitely many other $W_p$ are almost surely finite.

Let $E_N$ denote the arithmetic hit and $\mathcal A=\{1\in K\}$. Compactness and the preceding estimates give
$$
\Pr(E_N\setminus\mathcal A)=o(1). \tag{4}
$$
Indeed the arithmetic hit forces a continuous digit sum within a distance tending to zero in probability of one. Its small-prime terms can be dropped at cost $T_{\rm low}$, and $\Pr(0<\operatorname{dist}(1,K)\le\eta)\to0$ as $\eta\downarrow0$. This is only an upper estimate; the small-prime error may be large compared with $w_N$.

For irreducible $F$ the single binary process has null support in Lebesgue measure: through shell $k-1$ there are $\exp((\log2+o(1))k)$ possible prefixes almost surely and the remaining total is $O(k^2e^{-k})$ eventually by Markov and Borel–Cantelli. The same holds for every tail. A nonzero prescribed point such as one is almost surely missed, by conditioning on all but one nonzero-digit label of a finite prefix and using the null tail support, then taking a countable union. This and (4) prove the irreducible assertion.

## 4. The logarithmic size test

Suppose $H>1$. First work with $w=w_N\ge X^{-H-1}$, so the high-prime coupling error is $o(w)$ on its successful event with $O_F(t)$ points. Write
$$
\mathcal H_N=\{\log w+U_L\ge t^{1/3}\},\qquad
\mathcal L_N=\{\log w+U_L\le -t^{1/3}\}.
$$
The threshold comes from the $e^{U_L}$ digit assignments in the high shells.

**Small count.** We have $\Pr(E_N\cap\mathcal L_N)=o(1)$. To see this, fix an initial cutoff of $k$ shells. The total of all possible contributions after those shells, bounded by the sum of the remaining labels times their maximum digits, has expectation $O_F(e^{-k})$ in the continuous processes. Outside probability $O_F(e^{-k})+o(1)$, every arithmetic witness must therefore have a nonzero digit in the first $k$ shells: otherwise it cannot reach normalized size one, by Section 3. Condition now only on all shell counts and the low arithmetic exponents, and restrict to $\log B_{\rm low}\le t^{1/4}$. For each choice of the digits with a nonzero initial digit and each low offset, the corresponding continuous high sum must lie in a specified interval of length at most $2w$, apart from the already discarded coupling errors. Given all other labels, the selected initial label has density at most $e^k/2$, and its nonzero coefficient has magnitude at least one. Hence the union bound on $\mathcal L_N$ costs at most
$$
O_k\left(w e^{U_L+t^{1/4}}\right)
\ll_k \exp(-t^{1/3}+t^{1/4}).
$$
We do not condition the point labels on the successful coupling or on a small remaining total: those restrictions were dropped for this upper bound. Let $N\to\infty$ and then $k\to\infty$.

**Large count.** We claim
$$
\Pr(\mathcal A\cap\mathcal H_N\setminus E_N)=o(1). \tag{5}
$$
For a fixed nonzero finite prefix digit prescription on the first $k$ shells, put $z=1-$ its sum, and consider the digit law of the tail after these shells. On the event that $z$ belongs to the tail support, almost surely $f_{\rm tail}(z)>0$ by Section 1 of the companion: condition on counts and all other labels except a selected nonzero-digit prefix label, so that $z$ has a bounded density. This holds for all prescriptions and finite count vectors by countability. Some such prescription exists on $\mathcal A$ since a representation of one cannot be identically zero.

On $\mathcal H_N$, $w \exp(U_L-U_k)\ge\exp(t^{1/3}-U_k)$. Apply the conditional second moment proof of the digit lemma to shells $k\le\ell<L$, at width $w$. For almost every fixed count sequence the displayed lower bound tends to infinity along those $N$ for which $\mathcal H_N$ holds. Therefore
$$
1_{\mathcal H_N}\left\|F_{L,w}^{\rm tail}-f_{\rm tail}\right\|_2
\longrightarrow0\qquad\text{in probability},
$$
where $F^{\rm tail}_{L,w}$ uses the interior half-interval in that lemma. This follows by conditional convergence in probability on the indicated indices, taking the left side to be zero on all other indices and integrating bounded conditional probabilities. Evaluating instead at the prefix target $z$ still gives convergence of the difference in probability with the same indicator: condition as before on everything except the selected prefix label, bounding the probability of an error greater than $\eta$ by the minimum of one and a constant times the squared norm divided by $\eta^2$.

Thus on the witness event of this prefix and $\mathcal H_N$, up to an event of probability $o(1)$, the finite function at $z$ is positive. Indeed first impose $f_{\rm tail}(z)\ge\eta>0$ and then let $\eta$ decrease to zero. Positivity produces a continuous digit sum in $(1+w/4,1+3w/4]$, which the high-prime coupling alone converts into an available divisor in $(N,N^{1+w}]$. A finite union of prefix witness events can approximate their countable union $\mathcal A$ arbitrarily well in probability, proving (5).

## 5. The transition and the constant

The shell increments of $U_L$ are independent identically distributed variables of mean $H$ and variance $V$. Since $L=t+O(\log t)$,
$$
\frac{U_L-Ht}{\sqrt{Vt}}\ \Longrightarrow\ \mathcal N(0,1).
$$
The distribution functions converge uniformly since the limit is continuous. Moreover this convergence is asymptotically independent of the **fixed** event $\mathcal A$ in the reference processes. For any event on a fixed finite prefix, condition on that prefix and use the same central limit theorem for the independent remaining shells; a fixed initial count changes the normalized threshold by $o(1)$. Bounded convergence gives the claim for every sequence of thresholds. Approximate $\mathcal A$ in probability by finite-prefix events, which is possible because these generate the full sigma field.

Consequently the probability outside $\mathcal H_N\cup\mathcal L_N$ tends to zero, and
$$
\Pr(\mathcal A\cap\mathcal H_N)
=\kappa_{\mathbf m}\,\Phi\!\left(\frac{\log w+Ht}{\sqrt{Vt}}\right)+o(1).
$$
Together with (4)–(5) and the small-count bound this gives (2) when $w_N\ge X^{-H-1}$. For still smaller widths, monotonicity bounds the probability by that at $X^{-H-1}$, which tends to zero, as does the stated Gaussian expression. This completes the proof of (2).

Finally $\kappa_{\mathbf m}<1$: there is positive probability the sum of all labels times their maximum digits is less than one, by excluding points above a small cutoff and applying Markov below it. For strict positivity, require exactly one point above that cutoff among the types, in a fixed interval $(1-\delta,1)$, with digit one allowed. Independently, the smaller labels times their maximum digits have total less than $\delta$ with positive probability when the cutoff is small. Their support then lies in $[0,\delta)$ and has positive Lebesgue measure almost surely on this event, by the $L^2$ density lemma with $H>1$ (take a shell cutoff). The independent point has positive density throughout $(1-\delta,1)$, so the probability of a complement in the small support is positive. This proves $\kappa_{\mathbf m}>0$ and finishes (1).
