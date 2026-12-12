# Typical lower bounds for the discrepancy of rank-one lattices

**Scope.** This proof supplies the counting estimates for the [digital models](../../p15b-polynomial-lattices.md). We cannot rule out overlap in the real lattice case with [Illarionov](https://doi.org/10.1090/spmj/1886), whose full paper we could not inspect. See the [literature notes](sources.md). The real lattice bound is included without a separate novelty claim.

Let $D^*(a,N)$ be the normalized star discrepancy of the multiset
$$
 \left(\{na_1/N\},\ldots,\{na_d/N\}\right),\qquad 0\le n<N .
$$

**Theorem.** For fixed $d\ge2$ and $N\to\infty$,
$$
 ND^*(a,N)\gg_d (\log N)^{d-1}\log\log N
$$
for a proportion $1-o(1)$ of generators $a\in(\mathbb Z/N)^d$. This also holds if sampled uniformly among vectors with every coordinate a unit.

This gives the requested lower bound of [Larcher (2014), Open Problem 1](https://arxiv.org/abs/1407.2380) in the nontrivial dimensions, matching the scale of his Theorem 2.7. Dimension one cannot satisfy this assertion since unit generators give a regular grid, and the request is naturally asymptotic in $N$. [Illarionov (2022)](https://doi.org/10.4213/sm9697e) reports a lower bound with $1/\log\log N$ in place of $\log\log N$ for unit coordinates. Our main argument concerns $d\ge3$. The two-dimensional case follows from known continued-fraction results.

## 1. Adding sparse resonances

A frequency $k\in\mathbb Z^d$ is resonant if $k\cdot a=0\pmod N$. Suppose $k^1,\ldots,k^m$ are resonant with all coordinates nonzero. Assume that for each coordinate the absolute values, sorted in increasing order, have successive ratios at least $R=R(d)$, a sufficiently large constant. Then
$$
 D^*(a,N)\gg_d\sum_i \frac1{\prod_j |k^i_j|}. \tag{1}
$$

Indeed let $H(z)$ be the integral over side lengths $x\in[0,1]^d$ of the discrepancy of the torus box $z+[0,x)$. Its sup norm is at most $4^d D^*$ by splitting and inclusion-exclusion. Its mean is zero, and for all nonzero coordinates
$$
 \widehat H(k)=\frac{\mathbf1_{k\cdot a=0\bmod N}}{\prod_j(-2\pi i k_j)}
$$
by integrating first $\int_0^{x_j}\exp(2\pi i k_j u)\,du$ and then in $x_j$.

Order the frequencies by the first coordinate in absolute value. Test $H$ against
$$
 \prod_{i=1}^m\big(1+\cos(2\pi k^i\cdot z+\theta_i)\big)
$$
choosing phases for positive singleton contributions $w_i=(2\pi)^{-d}/\prod_j |k^i_j|$. Every nonempty signed subsum has in each coordinate magnitude at least half the largest participating magnitude by lacunarity. Thus the product has integral one. For a subset with first and last indices $i<i+h$ the absolute value of its contribution is at most $2^d R^{-h} w_i$, using the gain in the first coordinate and summing the absolute cosine coefficients. There are $2^{h-1}$ such subsets, so for large $R$ this costs in total at most half the singleton sum. This proves (1).

## 2. A pair estimate in balanced boxes

For $d\ge3$ first sample $a$ uniformly among primitive vectors modulo $N$, meaning $\gcd(a_1,\ldots,a_d,N)=1$. Write $L=\log_2 N$, $\tau=1/(100d)$, $\delta=\tau/(100d)$, $T=N^{1/d-\delta}$ and $X=N^{1/d+\delta}$. Consider dyadic boxes $Q=\prod_i[2^{b_i},2^{b_i+1})\subset[T,X]^d$ of volume $V_Q\ge N/L^d$. Use just the **eligible** vectors in each box, namely integer vectors $k$ satisfying
* $\gcd(k_1,\ldots,k_d)=1$ and $\gcd(k_1,N)\le N^\delta$,
* no triple of coordinates satisfies a nonzero integer linear relation with coefficients of magnitude at most $N^\tau$.

Their number $n_Q$ satisfies
$$
 n_Q=(1/\zeta(d)+O_d(L^{-1/2}))V_Q . \tag{2}
$$
Indeed, sieving the gcd by primes up to $P=\sqrt L$ uses modulus $\prod_{p\le P} p=N^{o(1)}$, with relative boundary error $N^{o(1)}/T$. The larger primes cost $O(\sum_{m>P}m^{-d})$ of the volume since in a positive dyadic interval of length $Y$ the number of multiples of $m$ is $O(Y/m)$ even when $m>Y$. The condition on $k_1$ loses fraction $O(N^{-\delta+o(1)})$ by the divisor bound. Excluding relations costs $O_d(N^{3\tau}/T)$ by fixing two coordinates and solving for a third.

Each eligible $k$ is resonant with probability
$$
 p_N=\frac1N\prod_{p\mid N}\frac{1-p^{1-d}}{1-p^{-d}}\asymp_d 1/N.
$$
We claim, uniformly in eligible $k$ from any such box and any other or identical box $Q$,
$$
 \sum_{\ell\in Q\ \mathrm{eligible},\ \ell\ne k}
 \Pr(k,\ell\ \mathrm{both\ resonant})
 \le (1+O_d(L^{-1/2})) n_Q p_N^2 . \tag{3}
$$

Put $g=\gcd(N,(k_i\ell_j-k_j\ell_i)_{i<j})$. The pair probability equals $N^{-2}F(g)$, where $F(g)$ is a product over $p^e\Vert N$ of factors at $s=v_p(g)$ given by
$$
 f_p(s)=
 \begin{cases}
 p^s(1-p^{2-d})/(1-p^{-d}), &s<e,\\
 p^e(1-p^{1-d})/(1-p^{-d}), &s=e .
 \end{cases}
$$
Indeed an invertible coordinate change over $\mathbb Z/p^e$ reduces the equations to $a_1=0$, $p^s a_2=0$. When $s<e$ both first coordinates vanish modulo $p$ and when $s=e$ only the first is forced. The same count for one equation gives $p_N$. All factors are increasing, so
$$
 F(g)=\sum_{h\mid g} c_h,\qquad 0\le c_h\le F(h)\le h,
$$
using finite differences at positive prime exponents and the factor $f_p(0)$ at exponent zero.

For $h\mid N$, the condition $h\mid g$ on primitive $\ell$ modulo $N$ is exactly $\ell\equiv u k\pmod h$ for a unit $u$. Its probability for uniform primitive $\ell$ modulo $N$ is
$$
 \pi_h=\frac{\varphi(h)}{h^d\prod_{p\mid h}(1-p^{-d})}.
$$
By averaging the pair probability over this model we get
$$
 \sum_{h\mid N} c_h\pi_h=N^2 p_N^2. \tag{4}
$$
In fact, for every primitive $a$, a uniform primitive $\ell$ is resonant with probability $p_N$ by symmetry.

For $h\le N^{1/(3d)}$ the number of eligible $\ell\in Q$ with $h\mid g$ is at most $(1+O_d(L^{-1/2}))n_Q\pi_h$. To see this impose the unit-multiple condition modulo $h$ and sieve the gcd by primes up to $P$ not dividing $h$. The combined modulus is at most $N^{1/(3d)+o(1)}$, so the count has relative boundary error $o(L^{-1})$. The resulting density is
$$
 \frac{\varphi(h)}{h^d}\prod_{p\le P,\ p\nmid h}(1-p^{-d})
 =\pi_h\big(1/\zeta(d)+O_d(L^{-1/2})\big).
$$
Thus the small divisors satisfy the desired upper bound by (4).

For $N^{1/(3d)}<h\le T$ there are $O_d(V_Q h^{1-d})$ candidates by counting all multiples modulo $h$. Their weighted count after multiplication by $c_h$ is at most $O_d(V_Q h^{2-d})$. For $h>T$, fix $\ell_1$, with at most $X$ choices. The multiplier $u$ then has at most $N^\delta$ choices modulo $h$ by the condition on $k_1$, and the other coordinates have at most $(1+X/T)^{d-1}$ choices together. Also $h<N^{2/d-\tau/2}$ when $\ell\ne k$. Otherwise for any triple the cross product of the two restricted vectors divided by $h$ is integral of sup norm at most $2X^2/h\le N^\tau$, and perpendicular to the corresponding triple of $k$. All these products therefore vanish. This forces proportionality and then equality by primitivity and positivity. Consequently the weighted count at each $h>T$ is
$$
 \ll_d N^{2/d-\tau/2}X N^\delta(1+X/T)^{d-1}
 \ll_d N^{3/d-\tau/2+2d\delta}.
$$
Both large-divisor ranges save a fixed power relative to $V_Q$, even summed over $N^{o(1)}$ divisors. This proves (3).

## 3. Accumulating logarithmically many scales

Use all integer layers $b$ with
$$
 N L^{1/4-(d-1)}\le 2^b\le N L^{1/3-(d-1)}
$$
and let $\mathcal Q_b$ consist of the allowed dyadic boxes with $\sum_i b_i=b$. Each layer has $\asymp_d L^{d-1}$ boxes. Indeed one can choose the first $d-1$ exponents within $\delta L/(3d)$ of $L/d$ freely, and the last is then allowed for large $L$. Prescribing any one exponent leaves $O_d(L^{d-2})$ boxes.

Let $Z_b$ count resonant eligible vectors in a layer. By (2) and (3),
$$
 \mu_b=\mathbb E Z_b\asymp_d L^{d-1}2^b/N,\qquad
 \operatorname{Var} Z_b\le \mu_b+O_d(L^{-1/2}\mu_b^2).
$$
Thus by Chebyshev and a union bound, all layers have $Z_b\ge\mu_b/2$ except on an event of probability $O_d(L^{-1/4}\log L)$. Moreover, with high probability every two distinct resonant eligible vectors across all layers have dyadic exponents differing by at least $2+\lceil\log_2 R\rceil$ in **each** coordinate. Indeed for any two layers the expected number of violating ordered pairs is $O_d(\mu_b\mu_{b'}/L)$, by (3) and the count with one exponent prescribed to lie in a bounded interval. Summing costs $O_d(L^{-1/3}(\log L)^2)$.

We can now use (1) on the whole collection. Each layer contributes $\gg_d \mu_b/2^b\gg_d L^{d-1}/N$, and there are $\asymp\log L$ layers. This gives the theorem for primitive generators, with failure probability $O_d(L^{-1/5})$. The event that every coordinate is a unit has probability $\gg_d(\log\log N)^{-d}$ by Mertens' estimate, so the result holds under that conditioning too. Finally a uniform unrestricted generator has $g=\gcd(a_1,\ldots,a_d,N)\le\sqrt N$ with probability tending to one by the divisor bound. Given $g$, the lattice is a $g$-fold repetition of one with a uniform primitive generator modulo $N/g$, and normalized discrepancy is unchanged. This proves the unrestricted case.

## 4. Two dimensions

For a uniform pair $a$ put $g_j=\gcd(a_j,N)$ and $g=\gcd(g_1,g_2)$. With probability tending to one $g_j\le N^{1/4}$ for both coordinates by the divisor bound. Given these divisors let $M=Ng/(g_1g_2)\ge\sqrt N$. The residues $A_j=a_j/g_j$ are independently uniform units modulo $M$, since $M$ divides each $N/g_j$. Thus $c=A_1/A_2\pmod M$ is a uniform unit. The same reduction applies to the all-unit model.

Write $c/M=[0;b_1,\ldots,b_s]$ using the representative $1\le c<M$, with convergents $p_i/q_i$, including $0/1$ at index zero. For $0\le i<s$ take
$$
 k^i=((g_2/g)q_i,\ (g_1/g)(Mp_i-cq_i)).
$$
These are resonant, both entries nonzero, and
$$
 \frac{N}{|k^i_1 k^i_2|}=\frac{g}{q_i|p_i-(c/M)q_i|}\ge g b_{i+1}.
$$
Both the increasing denominators and the decreasing absolute errors (in reverse order) grow by a factor at least two every two steps by the continued-fraction recursions. Separate indices into a fixed number of residue classes so each class satisfies (1), and take the class with largest total weight. Hence $ND^*\gg\sum b_i$. By [Aistleitner, Borda and Hauke (2023), Theorem 1](https://arxiv.org/abs/2210.14095), this sum is $\gg\log M\log\log M$ with probability tending to one. For a fixed proportion below one the finitely many remaining sizes with $N\ge2$ can be covered by decreasing the constant, since a finite point set has positive discrepancy. This completes the proof.

The [finite check](check.py) enumerates the pair-probability identity for a fixed first vector and all primitive second vectors at selected composite moduli in dimensions three and four.
