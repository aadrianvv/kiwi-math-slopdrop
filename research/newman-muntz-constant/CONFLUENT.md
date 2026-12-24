# Repeated exponents and a strict gap at any fixed number of terms

Companion to [the sharp uniform bound](SHARP.md), 14 December 2026. Research manuscript, not independently refereed.

**Proposition.** Let $V$ be spanned by $t^r e^{-\lambda_j t}$, $0\le r<m_j$, where the $\lambda_j>0$ are distinct and the $m_j\ge1$ are integers. Put $N=\sum_jm_j$, $S=\sum_jm_j\lambda_j$ and $U=\mathbb R+V$ on $[0,\infty)$. For every fixed $N$ there exists $\varepsilon_N>0$ such that
$$
 \|P'\|_\infty\le(4-\varepsilon_N)S\|P\|_\infty
$$
for every such spectrum with total multiplicity at most $N$. The real and complex norms agree. No value of the optimal finite-$N$ factor is asserted.

## 1. The confluent comparison

For an exponential block $p(t)e^{bt}$ of degree $r$ and leading coefficient $a\ne0$, use the $r+1$ alternating signs starting with $(-1)^r\operatorname{sgn} a$ and ending with $\operatorname{sgn} a$. Read blocks in order of increasing $b$. The number of real zeros of the sum, counted with multiplicity, is bounded by the variations in the concatenated list. The argument in [§1](SHARP.md#1-a-zero-count) works at all degrees: divide out the first exponential and differentiate. For a first block of positive degree this deletes its first sign and one variation; all later lists are unchanged because the leading coefficients acquire positive factors. For a first block of degree zero still delete the first sign. If no variation is lost, the primitive and its derivative have the same sign far to the left, so the first zero costs an additional derivative zero to its left. This proves the assertion by induction.

Differentiation preserves $V$, with trace $-S$. The alternation and endpoint extremality argument in [§2](SHARP.md#2-the-extremal-exponential-polynomial) applies using all columns of $U$ in block order and omitting the highest-degree term in the fastest-growing block for the approximation. The approximating space still has one fewer dimension, the zero bound, and the same zero bound with $\infty$ included as counting a zero if the constant coefficient vanishes. The alternating function $T$ then has $N$ simple roots of each intermediate level $y\in(-1,1)$ on the half-line.

Use the same cardinal functions $h_i\in V$ and $F_i=(T-y)/T'(x_i)-(t-x_i)h_i$ as in [§3](SHARP.md#3-a-level-set-trace-bound). Since $h_i$ has at least $N-1$ zeros, its sign list uses every one of the $N$ available signs and alternates throughout; every block has degree $m_j-1$. In $F_i$ the degree of each block increases by one and the leading coefficient changes sign. The new first sign is unchanged and the last sign is reversed. Hence no transition contributes a variation between blocks, and exactly $N$ variations occur within blocks. The zero exponent adds at most one. The prescribed zeros exhaust the count, as in the main proof. The quotient $(T-y)/h_i$ is bounded as $t\to-\infty$ because the fastest-growing block of $h_i$ has full degree. The same strict comparison $T''(x_i)/T'(x_i)>2h_i'(x_i)$ and trace integration give $|T'(0)|<4S$. Translation along the half-line then gives the derivative norm bound with a strict factor for the fixed spectrum, and rotation and taking the real part establish the complex version.

## 2. A uniform gap at fixed length

Suppose no positive $\varepsilon_N$ works. Pass to a subsequence with a fixed total positive multiplicity $n\le N$, normalize the sum of the positive exponents counted with multiplicity to one, and take real endpoint competitors $P_j$ with $\|P_j\|_\infty\le1$ and $P'_j(0)\to4$ (translate and rotate if needed). The ordered $n$-tuples of exponents have a convergent subsequence in the closed simplex. Split $P_j=F_j+G_j$: $F_j$ uses the exponents with strictly positive limits, and $G_j$ the remaining exponents and the constant. Write $s_j\to0$ for the sum of the vanishing exponents with multiplicity.

For each cluster of exponents sharing a positive limit $\gamma$, use the Newton divided differences of $\lambda\mapsto e^{-\lambda t}$ at successive prefixes of its list, with Hermite divided differences at repeats. This is a basis of the cluster's exponential space, by the triangular coefficient matrix (a repeated node introduces the next derivative there). The order-$r$ difference converges in $C^1$ on compact $t$-intervals to $(-t)^r e^{-\gamma t}/r!$. It is bounded on the whole half-line in absolute value by $t^r e^{-\delta t}/r!$ for a fixed $\delta>0$ below all fast exponents. Both statements follow from the divided-difference integral over the barycentric simplex, integrating $\partial_\lambda^r e^{-\lambda t}$; the formula at repeats follows by continuity. The limiting functions are linearly independent by the zero count. Evaluate $F_j$ at as many fixed distinct finite points as it has basis terms. The evaluation matrix has a nonsingular limit by the zero count, so its coefficient vector in this basis is bounded by $C(1+\|G_j\|_\infty)$ independently of $j$.

Choose $T_j\to\infty$ with $s_jT_j\to0$. The tail bound gives
$$
 \|F_j\|_{[T_j,\infty)}\le o(1)(1+\|G_j\|_\infty).
$$
Section 1 applied to $G_j$, or the constant case when $s_j=0$, gives $\|G'_j\|_\infty\le4s_j\|G_j\|_\infty$. Comparing values before $T_j$ with the value at $T_j$ therefore gives
$$
 \|G_j\|_\infty\le1+o(1)(1+\|G_j\|_\infty)+4s_jT_j\|G_j\|_\infty.
$$
Thus $\|G_j\|_\infty\le1+o(1)$. Pass to a subsequence in the bounded fast coefficient vectors and in $G_j(0)$. On compact intervals $G_j$ tends in $C^1$ to a constant and $F_j$ tends in $C^1$ to an exponential polynomial with the positive limiting exponents and their multiplicities. The limit $P_*$ has $\|P_*\|_\infty\le1$, sum $S=1$, and $P_*'(0)=4$, contradicting Section 1. This proves the gap.

[Protasov, *Generalized Markov–Bernstein inequalities and stability of dynamical systems*](https://arxiv.org/abs/2209.12250) treats repeated exponents and an extremal problem under a box constraint on the spectrum; the normalization here is its sum, and a constant term is allowed.

## 3. A sharp correction for separated spectra

For distinct exponents $0=\lambda_0<\lambda_1<\cdots<\lambda_n$, write
$\delta=\min_{1\le j\le n}(\lambda_j-\lambda_{j-1})$. The exact improvement
$$
 \|P'\|_\infty\le (4S-2n\delta)\|P\|_\infty
$$
holds on the half-line in exponential coordinates. Equality holds for the extremal function when the exponents are $0,\delta,\ldots,n\delta$: take $P(t)=C_n(2e^{-\delta t}-1)$, with $C_n$ the ordinary Chebyshev polynomial.

To prove the bound, take the intermediate-level functions $f_i,h_i$ of [§3](SHARP.md#3-a-level-set-trace-bound), and for $0<\epsilon<\delta$ substitute
$$
 F_i(t)=f_i(t)-\frac{e^{\epsilon(t-x_i)}-1}{\epsilon}h_i(t).
$$
Its native and shifted frequencies interlace in increasing exponent order:
$-\lambda_n,-\lambda_n+\epsilon,-\lambda_{n-1},\dots,-\lambda_1+\epsilon,0$.
The $n$ shifted coefficients alternate in sign, from the alternating coefficients of $h_i$. Each pair of consecutive shifted coefficients has one intervening native coefficient: there is exactly one variation between the forced opposite signs, irrespective of the intervening sign. The two outside native coefficients add at most two variations. Thus there are at most $n+1$ zeros and the other level roots and the double root at $x_i$ exhaust the count. The quotient $F_i/h_i$ is positive near $+\infty$: after removing common zeros, $f_i/h_i$ is positive to the right of $x_i$, and its leading growth is a positive multiple of $e^{\lambda_1 t}$ because $T(\infty)\ne y$. This dominates the comparison function of frequency $\epsilon$. The exact double zero therefore gives
$$
 \frac{T''(x_i)}{T'(x_i)} > 2h_i'(x_i)+\epsilon .
$$
Sum, integrate over $-1<y<1$, and let $\epsilon\uparrow\delta$. Translation and the real-part argument again give the supremum derivative bound.

## 4. The exact factors with one or two positive terms

The fixed-length factor is two for $N=1$, since the alternant with exponent $a>0$ is $2e^{-at}-1$. For $N=2$ it is $e$, attained in the confluent case $\operatorname{span}(1,e^{-at},te^{-at})$. For distinct $0<a<b$, the alternant has value one at both endpoints, so it equals $1-C(e^{-at}-e^{-bt})$ where $C$ is twice the reciprocal of the maximum of the parenthesis. Writing $r=b/a$, that maximum is $(1-1/r)r^{-1/(r-1)}$. Thus the endpoint norm relative to $S=a+b$ is $2r^{r/(r-1)}/(1+r)$. It decreases for $r>1$ because $\log r\ge2(r-1)/(r+1)$, and tends to $e$ as $r\downarrow1$. For the coincident pair, the alternant $1-2e at\, e^{-at}$ gives exactly $e$. These small cases are consequences of the endpoint characterization, not independent problem entries.
