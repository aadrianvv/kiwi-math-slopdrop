# Large weights survive degree increases for a simple linear exact threshold

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r314.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

An exact threshold representation on the Boolean cube is an integer polynomial $P$ with $f(x)=1$ if and only if $P(x)=0$. Unlike an ordinary threshold, it need not have a prescribed sign off its zero set.

Babai, Hansen, Podolskii and Sun [1, conclusion] ask for an analogue for exact thresholds of Beigel's example [2] of a simple linear threshold requiring exponential weights even at degree $n^{1/2-\epsilon}$. The following answers this linear-source question. For the distinct higher-degree source question see the [degree-uniform bound](UNIFORM-DEGREE.md).

**Theorem.** For every integer $D\ge1$ and even integer $m\ge2$ there is an explicit linear exact threshold function on $(3m-1)D$ bits for which every multilinear exact threshold representation of degree at most $D$ has a nonconstant coefficient of magnitude at least
$$
\frac{2^{m-2}}{H_D},\qquad H_D=\sum_{j=1}^D\frac1j .
\tag{1}
$$
For representations not required to be multilinear, the same statement holds with a further factor $2^{-D}$. The sum of absolute coefficients obeys (1) without any multilinearity restriction.

Consequently, a **single family** of linear exact thresholds on $n$ bits requires maximum weight $2^{\Omega(\sqrt n)}$ even for degree $\lfloor\sqrt{n/6}\rfloor$, hence also for every degree at most $n^{1/2-\epsilon}$ for any fixed $\epsilon>0$ and all sufficiently large $n$. Indeed take $D=\lfloor\sqrt{n/6}\rfloor$ and $m=2D$, ignoring unused bits, which can be set to zero in any putative representation. The function itself has a linear representation of maximum weight $2^{2D-1}$, so the order of its logarithmic weight is unchanged over this entire degree range.

## Construction and proof

Use $m$ blocks of bits, with $4D$ in the first block, $D$ in the last, and $3D$ in each intermediate block. Write $y_i$ for the number of 1 bits in block $i$. The function is the indicator of
$$
y_1-2y_2+4y_3-\cdots+(-2)^{m-1}y_m=0.
\tag{2}
$$

Let $P$ be any multilinear exact representation of degree at most $D$, and let $W$ be its largest nonconstant coefficient magnitude. On every singleton in the first block $P$ takes a nonzero integer value. Keep $2D$ such bits on which these values have a common sign, set all other first-block bits to zero, and if necessary negate $P$. The surviving singleton values are at least 1. This restriction does not increase $W$.

Average the restricted polynomial over independent uniform permutations in each remaining block. As a function of the counts this average is a real polynomial $Q(y)$ of total degree at most $D$: a monomial using $j$ bits in a block of size $b$ contributes the factor $\binom{y_i}j/\binom bj$, interpreted polynomially. All points with counts satisfying (2) have value zero, so the average still vanishes at those counts. The choice of the first block guarantees
$$
Q(e_1)\ge1.
\tag{3}
$$
No preservation of nonzero values at other count vectors is assumed.

Let $v_i=2e_i+e_{i+1}$ for $1\le i<m$. For every $c_i\in\{0,\ldots,D\}$ the vector $\sum_i c_i v_i$ satisfies (2) and is realized by surviving bits: its first coordinate is at most $2D$, every intermediate coordinate is at most $3D$, and the last is at most $D$. Thus the polynomial
$$
Q\left(\sum_{i=1}^{m-1} c_i v_i\right)
$$
vanishes on the whole Cartesian grid $\{0,\ldots,D\}^{m-1}$. Its degree in each variable is at most $D$, so successive univariate interpolation makes it identically zero. The $v_i$ are independent and span the real hyperplane (2). In particular, since $m$ is even, setting $\tau=2^{1-m}$ gives
$$
Q(e_1+\tau e_m)=0.
\tag{4}
$$

Consider the polynomial on the left as a function of the last coordinate:
$$
Q(e_1+t e_m)=\sum_{j=0}^D b_j\binom tj .
$$
For $j\ge1$, the coefficient $b_j$ is the sum of two averages of coefficients of $P$: those supported on $j$ bits in the last block and those supported on $j$ such bits together with one surviving first-block bit. Indeed terms meeting any intermediate block vanish, as do terms using two or more first-block bits; a single first-block bit contributes the factor $1/(2D)$. Thus $|b_j|\le2W$. For $0<\tau<1$ we have
$$
\left|\binom{\tau}j\right|
=\frac{\tau}{j}\prod_{i=1}^{j-1}(1-\tau/i)\le\frac{\tau}{j}.
$$
Combining (3) and (4),
$$
1\le |Q(e_1)-Q(e_1+\tau e_m)|\le 2W\tau H_D,
$$
which proves (1).

Finally, multilinearization preserves all Boolean values and does not increase the sum of absolute coefficients. A nonconstant monomial with support of size $j$ after multilinearization collects at most $\binom Dj\le2^D$ original coefficients, by counting positive exponent lists of total degree at most $D$. This proves the nonmultilinear assertion. $\square$

## Sources and scope

1. L. Babai, K. A. Hansen, V. V. Podolskii and X. Sun, [*Weights of exact threshold functions*](https://doi.org/10.1070/IM9113), Izvestiya: Mathematics **85** (2021), 1039–1059, concluding discussion. The question is also at the end of §4 in the [author manuscript, p. 11](https://homepage.mi-ras.ru/~podolskii/files/ExactWeights.pdf#page=11). Earlier [conference version, 2010](https://doi.org/10.1007/978-3-642-15155-2_8).
2. R. Beigel, [*Perceptrons, PP, and the polynomial hierarchy*](https://doi.org/10.1007/BF01263422), Computational Complexity **4** (1994), 339–349. This is the ordinary-sign comparator, not an exact-threshold result.
