# The entropy rate of the largest polynomial threshold weights

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r314.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Here the polynomial degree can grow with the input dimension. Three related results use the same integer-coefficient convention:

* [Fixed degree](FIXED-DEGREE.md): sharp leading constants in the logarithm of the required weight for ordinary and exact thresholds, and an inverse-entry estimate for box-row matrices.
* [Linear exact thresholds](DEGREE-INCREASE.md): a single family requiring exponential weights even when the representing degree is raised to order $\sqrt n$.
* [Higher-degree exact thresholds](UNIFORM-DEGREE.md): a degree-uniform lower bound after increasing the allowed degree. This and the linear case address the [open question of Babai, Hansen, Podolskii and Sun, §4](https://homepage.mi-ras.ru/~podolskii/files/ExactWeights.pdf#page=11).

## 1. Statement

Use $n$ Boolean input bits, with domain $\{0,1\}^n$. For an integer polynomial of total degree at most $d$, consider the two distinct models

* **threshold:** $f=1$ exactly where $p>0$;
* **exact threshold:** $f=1$ exactly where $p=0$.

Write $W_T(n,d)$ for the maximum, over functions representable in the first model, of the minimum sum of absolute coefficients, including the constant. Write $W_E(n,d)$ for the analogous quantity in the second model using the maximum absolute coefficient. Both optimizations restrict the representing polynomials to degree at most $d$. One may work with multilinear polynomials: for the sum norm, multilinearization cannot increase the norm; for the maximum norm our lower bound will force a coefficient on a squarefree monomial of degree exactly $d$, unchanged by multilinearization, and our upper bound constructs multilinear representatives. Logarithms are binary.

**Theorem.** For either $W=W_T$ or $W=W_E$,
$$
\binom{n-13}{d-2}-1\ \le\ \log W(n,d)\ \le\
\frac n2\binom{n-1}{d}+5n+1
\qquad (3\le d\le n-12).
\tag{1}
$$
The upper bound holds for all $0\le d\le n$ (with the binomial coefficient zero for $d=n$). The lower bound forces a single top-degree coefficient of that logarithmic magnitude, and the constructed functions have minimum degree exactly $d$ in their respective models. Both results hold also upon interchanging the coefficient norms.

In particular, for any fixed $0<\epsilon<1/2$, uniformly in $\epsilon n\le d\le(1-\epsilon)n$,
$$
\log\log W(n,d)=nH_2(d/n)+O_\epsilon(\log n),
$$
where $H_2(u)=-u\log u-(1-u)\log(1-u)$. In fact, the lower and upper bounds on this double logarithm are respectively $nH_2(d/n)-\frac12\log n-O_\epsilon(1)$ and $nH_2(d/n)+\frac12\log n+O_\epsilon(1)$, by Stirling's formula. Maximizing over the degree gives
$$
n-\tfrac12\log n-O(1)\ \le\ \log\log\max_d W(n,d)\
\le\ n+\tfrac12\log n+O(1).
\tag{2}
$$
For the lower bound take $d=2+\lfloor(n-13)/2\rfloor$. In these statements changing from $\{0,1\}$ to $\{-1,1\}$ inputs costs at most $2^{O(n)}$ in weight by affine substitution and clearing powers of two. Changing $p>0$ to $p\ge0$ costs at most one by translating the integer constant.

Podolskii [1, pp. 2–3] studies precisely the threshold extremum $\max_d W_T(n,d)$, giving the lower bound $2^{\Omega(2^{2n/5})}$ and reporting the upper bound $2^{O(n2^n)}$. Equation (2) determines the leading constant in the *double logarithm*; it does not determine the sharp order of the single logarithm. The equality model is the separate coefficient-magnitude problem of Babai, Hansen, Podolskii and Sun [2]. The same interpolation matrix yields the two results, with distinct final choices of right-hand side. Our lower bound concerns growing degree; it does not sharpen the classical fixed-degree estimates.

## 2. A colored path through a Boolean layer

Take $m\ge2$ and $1\le k<m$. We need an ordering $S_1,\ldots,S_L$ of the $L=\binom mk$ subsets of $[m]$ of size $k$. Identify sets with bit strings, coordinate 1 written first. Use the reflected list
$$
G(m,k)=G(m-1,k)0,\quad\operatorname{rev}(G(m-1,k-1))1,
$$
where commas concatenate lists, and the extreme weights 0 and $m$ have their one possible string. Each consecutive pair is called a transition, with endpoints $A,B$, union $U$ and intersection $D$.

Every transition is the crossing at a unique recursion node, with a fixed suffix after some coordinate $t$ and a weight $h$ on the first $t$ coordinates, $1\le h<t$. The crossing might be traversed backwards. The first and last words of $G(t,h)$ are $1^h0^{t-h}$ and $1^{h-1}0^{t-h}1$ for $h>0$, directly by induction. Consequently the two endpoints differ in just two positions and their union on the first $t$ bits is
$$
1^{h-1}0^{t-h-1}11.
\tag{3}
$$
Indeed, the endpoints are the last words of the two sublists before reversal with bits 0 and 1 appended, using the all-zero word for the second sublist when $h=1$. Both endpoints have a 1 in at least one of the last two positions of this prefix. The first $t-2$ bits of either endpoint have the form $1^a0^b$. When $h=t-1$, the intersection on the first $t$ bits is all ones except at $t$ and $t-2$, using positions $2,1$ when $t=2$. The scale $t$ and the suffix determine the transition uniquely, since the total weight is fixed.

Use ten colors in disjoint palettes:
* $h\le t-3$: the pair $(t\bmod2,h\bmod2)$ (four colors);
* $h=t-2$: $t\bmod3$ (three colors);
* $h=t-1$: $t\bmod3$ (three more colors).

Call the third palette **dense**, the other two **ordinary**.

**Separation lemma.** For two different transitions of the same ordinary color, neither transition's union contains an endpoint of the other. For two different transitions of the same dense color, neither transition's intersection is contained in an endpoint of the other.

**Proof.** At the same scale $t$, an endpoint contained in an ordinary union has local weight either $h$ or $h+1$ by (3). Equality of colors forces weight $h$, hence the same suffix and the identical transition. In the dense case, containment of an intersection in an endpoint forces identical suffixes because the two suffixes have equal weight and are comparable.

For different ordinary scales let $q<t$. Equal colors imply $q\le t-2$. A scale-$t$ endpoint cannot be contained in the scale-$q$ union: it would result from deleting one bit of that union, whose prefix ends with $011$ at positions $q-2,q-1,q$. One deletion of a 1 cannot make this prefix weakly decreasing, as required of the first $t-2$ bits of the larger-scale endpoint.

Conversely, suppose a scale-$q$ endpoint is contained in the scale-$t$ union. The latter must have a 1 at $q-1$ or $q$, so by (3) it has ones all the way through position $q-1$. Thus the smaller endpoint has weight at least $q-2$ on the first $q$ coordinates. It is ordinary, hence the weight equals $q-2$, so both transitions use the second palette. Since the smaller endpoint is obtained by deleting one bit of the larger union, that union has exactly $q-1$ ones on the first $q$ bits. Hence $h=q$ in (3), and $t=q+2$, contradicting equality modulo three.

For dense scales $q<t$ we have $t\ge q+3$. The scale-$t$ intersection and both its endpoints have ones everywhere through $q$. An endpoint at scale $q$ misses one of these positions, so cannot contain the larger-scale intersection. The smaller-scale intersection misses two of them, so cannot be contained in a larger-scale endpoint whose total size exceeds its own by only one. This proves the lemma. $\square$

In particular consecutive transitions have different colors, as they share an endpoint.

## 3. An interpolation matrix with a long doubling chain

Adjoin 13 input coordinates: three role markers $X,Y,Z$ and one marker for each of the ten colors. Use the same letter for a marker and its singleton. Set $n=m+13$, $d=k+2$. Identify a monomial with its support and a sample with the set of its 1 bits, so evaluation is subset incidence. In formulas below juxtaposition denotes union. Write $c_i$ for the color of $S_i\to S_{i+1}$ and choose $c_0$ to be any dense color. Declare the following degree-$d$ monomials active:
$$
x_i=S_iXc_{i-1}\quad(1\le i\le L),\qquad
y_i=S_iYc_i,\quad z_i=S_iZc_i\quad(i<L).
$$
For each dense transition declare also
$$
w_i=(S_i\cap S_{i+1})YZc_i .
$$
The latter has $k-1$ data bits and three markers. All active supports are distinct: this is immediate except possibly for two $w_i$, for which it follows from dense separation.

Take the first sample to be $x_1$. For each transition $i$, take samples as in the table, in order. The right column lists **all** active monomials evaluating to 1 there.

| Case | Sample | Active sum |
|---|---|---|
| always | $x_i y_i$ | $x_i+y_i$ |
| always | $x_i z_i$ | $x_i+z_i$ |
| ordinary only | $y_i z_i x_{i+1}$ | $y_i+z_i+x_{i+1}$ |
| dense only | $y_i z_i w_i$ | $y_i+z_i+w_i$ |
| dense only | $w_i x_{i+1}$ | $w_i+x_{i+1}$ |

For the first two samples the data part is $S_i$ and one of $Y,Z$ is absent, excluding every $w_j$. The ordinary transfer sample has data part $S_i\cup S_{i+1}$ and only the ordinary color $c_i$. Each ordinary variable with this color comes from an endpoint of a transition of this color; ordinary separation excludes all transitions except $i$. The special $x_1$ has a dense color. For the two dense transfer samples the data part is respectively $S_i,S_{i+1}$, and dense separation excludes all $w_j$ except $w_i$. The first such sample has no $X$; the second has no $y_{i+1},z_{i+1}$ in its support because the next color, if present, differs. This also explains why reusing a dense color at $x_1$ is harmless.

The active incidence matrix is therefore unit lower triangular in the order $x_1,y_1,z_1,(w_1),x_2,\ldots,x_L$, parentheses denoting optional columns. For the right-hand side 1 at the first sample and zero elsewhere, the solution satisfies
$$
x_1=1,\qquad y_i=z_i=-x_i,\qquad
x_{i+1}=\begin{cases}
2x_i &\text{ordinary},\\
-2x_i&\text{dense},
\end{cases}
$$
where the symbols now denote coefficient values. In particular $|x_L|=2^{L-1}$.

Complete this square matrix to a matrix $M$ on **all** monomials of degree at most $d$ by prepending the inactive monomials in order of increasing cardinality and prepending samples equal to their supports in that order. The inactive square block is unit lower triangular; its samples contain no active support, since these have degree $d$ and were omitted. The complete matrix is unit lower triangular. Let $s$ index the sample $x_1$ in this matrix. We have proved
$$
\left|(M^{-1})_{x_L,s}\right|=2^{L-1}.
\tag{4}
$$
In particular all samples are distinct.

## 4. Two different functions

**Threshold.** Let $q$ be the row of $M^{-1}$ indexed by $x_L$, multiplied by a sign so that $q_s>0$. Prescribe sample values $b_j=1$ when $q_j\ge0$ and $-1$ otherwise, and define the function on the whole cube by the positive sign of the polynomial with coefficient vector $M^{-1}b$. This is an integer polynomial. For any other integer polynomial of degree at most $d$ giving this function, write $v$ for its sample values. At $q_j\ge0$ one has $v_j\ge1$, and at $q_j<0$ one has $v_j\le0$. Thus the absolute coefficient of $x_L$ is
$$
|qv|\ge q_s=2^{L-1}.
$$
The argument accommodates zero evaluations on the nonpositive side without any generic-position assumption.

**Exact threshold.** Instead take the zero set of the polynomial with coefficient vector $M^{-1}e_s$. Any representing polynomial of degree at most $d$ is zero at all the selected samples except $s$ and nonzero there. Its sample vector is a nonzero integer multiple of $e_s$, so (4) again forces an absolute coefficient at least $2^{L-1}$.

In both arguments nonmultilinear representatives can first be multilinearized without changing the coefficient of $x_L$, since it has degree $d$. Neither function has a lower-degree representative, even over the reals: the oriented coefficient in the first case is strictly positive and in the second case is nonzero. This proves the lower half of (1). The construction defines the entire truth tables by finite interpolation; no assertion of polynomial-time evaluation in $n$ is needed.

## 5. Upper bounds

Write $N=\sum_{j=0}^d\binom nj$ and $D=\sum_{j=0}^d j\binom nj$. Take any nonsingular matrix $M$ of evaluations of all $N$ monomials on $N$ samples. Replace the monomials by the characters $\prod_{i\in S}(1-2x_i)$ to obtain $H=MB$. In inclusion order the basis change $B$ is triangular with diagonal $(-2)^{|S|}$, and every entry is at most $2^n$ in magnitude. Hence $|\det B|=2^D$. By the adjugate formula and Hadamard's inequality,
$$
\max_{ij}|\operatorname{adj}(M)_{ij}|
=\max_{ij}|(B\operatorname{adj}(H))_{ij}|/2^D
\le N2^n N^{N/2}2^{-D}
\le 2^{2n+(n/2)\binom{n-1}{d}}.
\tag{5}
$$
The last inequality uses $N\le2^n$ and
$$
nN-2D=\sum_{j=0}^d(n-2j)\binom nj=n\binom{n-1}{d}.
$$

For threshold functions choose a real coefficient vector with signed margins at least 1 on all samples of the cube. This is feasible by replacing an integer representative by $2p-1$. There is such a vector at which $N$ independent inequalities are tight: if the tight rows do not span, move in a direction annihilating them and choose its sign to decrease some other margin, stopping at the first new tight inequality. The full evaluation matrix has rank $N$ by the triangular submatrix on samples of size at most $d$. Thus at the final vector we have $Mv=b$ for a nonsingular sample matrix and a sign vector. Multiplying $v$ by $|\det M|$ makes it integral, and (5) bounds its coefficient sum by $N^2$ times the right-hand side of (5).

For exact thresholds take a row basis among samples where the function must equal 1 (the polynomial vanishes), and complete to a nonsingular sample matrix $M$ by other evaluation rows. If the function is constantly 1 take the zero polynomial. Otherwise let $b$ be zero on the basis rows and free on the added rows. Every sample outside the desired zero set gives a nonzero linear form in these free parameters by evaluating the polynomial with coefficient vector $\operatorname{adj}(M)b$: otherwise the sample row would belong to the span of the vanishing rows, contrary to representability. Choose the free parameters in $\{1,\ldots,2^n+1\}$. Each nonzero form excludes at most a fraction $1/(2^n+1)$ of this grid, so some choice avoids all forbidden zeros. The coefficient sum is bounded by $N^2(2^n+1)$ times (5). This proves the upper half of (1). $\square$

## Sources and finite check

1. V. V. Podolskii, [*Lower Bound on Weights of Large Degree Threshold Functions*](https://lmcs.episciences.org/722/pdf#page=2), Logical Methods in Computer Science **9**(2:13), 2013, [doi:10.2168/LMCS-9(2:13)2013](https://doi.org/10.2168/LMCS-9%282%3A13%292013), preliminary version CiE 2012. See Theorem 1.1 and the paragraph following it.
2. L. Babai, K. A. Hansen, V. V. Podolskii and X. Sun, [*Weights of exact threshold functions*](https://doi.org/10.1070/IM9113), Izvestiya: Mathematics **85** (2021), 1039–1059. See also their [author manuscript](https://homepage.mi-ras.ru/~podolskii/files/ExactWeights.pdf), Theorem 5 and §3.5, for the polynomial equality model and inverse-matrix approach.

The companion [`verify-threshold-weights.py`](checks/verify-threshold-weights.py) generates the order by filtering whole-cube binary reflected Gray codes, checks the literal degree-$d$ incidence of all active samples for every $2\le m\le14$, $1\le k<m$, and checks five full interpolation matrices and both whole-cube evaluations through $n=19,d=5$. The argument does not depend on these computations.
