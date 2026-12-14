# Sharp leading constants for bounded-degree threshold weights and box-row inverse entries

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r314.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

All logarithms are binary. Fix an integer $d\ge2$ and let $n\to\infty$.

## 1. Two statements

Let $W_T(n,d)$ be the largest, over Boolean functions on $\{0,1\}^n$ representable by $p>0$, of the smallest sum of absolute coefficients of an integer representative of total degree at most $d$. In both the representability and the minimization, require degree at most $d$. Write $W_E(n,d)$ for the analogous quantity with the predicate $p=0$ and the largest absolute coefficient. Constants are included.

**Theorem 1.** With $M=\binom nd$, for either $W=W_T$ or $W=W_E$,
$$
\log W(n,d)=\tfrac12 M\log M+O_d(M).
\tag{1}
$$
This remains true on interchanging the coefficient norms. The lower bound forces a single squarefree coefficient of degree $d$.

A binary matrix of order $N=n^d$ is *box-row* if its columns are indexed by $[n]^d$ and each row indicates a Cartesian product $B_1\times\cdots\times B_d$ with arbitrary $B_j\subseteq[n]$. These are the $d$-generable matrices of Babai, Hansen, Podolskii and Sun [1, Definition 1]. Define $\chi_d^\Box(n)$ as the largest absolute inverse entry among invertible such matrices.

**Theorem 2.**
$$
\log \chi_d^\Box(n)=\tfrac12 N\log N+O_d(N).
\tag{2}
$$
The lower bound holds with first row $(1,0,\ldots,0)$ and with the large entry at $(N,1)$ of the inverse.

**Comparison.** The $n^{\Theta_d(n^d)}$ scale of the weights for fixed $d$ is known. See Podolskii [2, §1, especially (1.1)] and [1, Theorem 5]. The issue here is the leading constant. For the box-row matrix, [1, Theorem 10] gives a lower bound with logarithm $\tfrac12 n^d\log n-2n^d-o(n^d)$, including the singleton first row. Formula (2) gives $\tfrac d2 n^d\log n-O_d(n^d)$, matching the unrestricted leading coefficient. The estimates here are for fixed $d$; they are not uniform substitutes for estimates valid with large $d$.

**Normalization of the comparison.** We use the lower side of [1, Theorem 5] at $2dn$ inputs, not its displayed upper side at that same argument. The proof of the upper estimate in [1, Appendix G](https://homepage.mi-ras.ru/~podolskii/files/ExactWeights.pdf#page=15) starts with $n$ actual inputs and introduces at most $n^d$ variables for the nonconstant monomials. Applying that proof at $2dn$ inputs requires replacing $n$ by $2dn$ in the estimate. Our own upper bounds use the exact number of squarefree monomials.

We use the method of ill-conditioned Boolean interpolation [1–3]. The key is to change all $d$ frequencies simultaneously while ensuring that every mixed choice of old and new frequencies is already solved. A dyadic ordering then permits use of essentially every degree-$d$ monomial, not just transversals of one partition. The two main upper bounds are elementary and are given at the end.

## 2. Products, data and connectors

We describe the two matrix constructions together. In the threshold case the columns are the squarefree monomials of degree at most $d$, and a row is evaluation at a Boolean sample (equivalently, containment in its support). In the box case they are the tuples of $[n]^d$, with rows as above.

Set $R=\lceil\log n\rceil$, $a=\lceil n/R^2\rceil$, $b=n-a$. Reserve the last $a$ indices as auxiliary, leaving $[b]$ as data. For boxes use these sets separately in each of the $d$ axes. At depth $t$ partition $[2^R]$ into the $2^t$ consecutive dyadic cells of size $m=2^{R-t}$. Call a cell full if contained in $[b]$.

* For thresholds, assign a $d$-element data subset to the **first** depth $0\le t\le\lfloor R/2\rfloor$ at which its elements lie in distinct full cells. Specify the cells in increasing order. Each such list occurring at that depth gives one entire product of $d$ cells: any selection of one element from each has exactly this first depth, since the containing cells at all previous depths are the same.
* For boxes, assign a data tuple to the first such depth with all its coordinate cells full, without requiring distinctness. Again each resulting product is taken in its entirety, with cells in axis order.

The products are disjoint as sets of column labels. Their columns are called data columns. Ignore unassigned labels for now. Write $K=M$ for thresholds and $K=N$ for boxes. We have
$$
\#\{\text{data columns}\}=K-O_d(K/R^2),\qquad
\sum_{\text{data columns}} t=O_d(K).
\tag{3}
$$
Indeed, the auxiliary indices affect at most $O_d(K/R^2)$ labels of size $d$. The fraction consisting entirely of data indices but not yet assigned at depth $t$ is $O_d(2^{-t})$: a selected index lies in the single partially full cell, or, for subsets, two selected indices share a cell. This follows by the union bound since $2^R<2n$. Apply this estimate at the last depth and sum it over all depths.

Process products at greater depths first, breaking ties arbitrarily. In a product we may select an arbitrary subset of each cell and sample their union (for boxes take the Cartesian product). In the threshold case, any sampled data column other than a transversal of the present product misses at least one of its cells and is in an earlier product. Indeed, it repeats a cell and cannot have been assigned at the present or a smaller depth. In the box case no other data product is sampled.

We will reserve distinct **connector columns**, one per path defined below. For thresholds these are arbitrary distinct $d$-subsets of the auxiliary indices. For boxes they are distinct auxiliary tuples. We can include one selected connector in a row by adjoining its $d$ elements to the sample, or one auxiliary point in each axis for boxes. No other connector is then present, and data incidences do not change. All remaining columns, including mixed data-auxiliary columns and all lower-degree monomials, are inactive. Prepend the samples equal to their own supports in increasing size (singleton boxes for tuples). Their square block is unit lower triangular and they contain no data or connector column. With zero right-hand sides these inactive coefficients all vanish.

## 3. Walsh coordinates and paths

In one product, put $r=R-t$ and identify each cell with $\mathbb F_2^r$. Let $u(x_1,\dots,x_d)$ be the vector of unknowns on the product. Change to Walsh coordinates
$$
X_{\beta}=\sum_x u(x)\prod_{j=1}^d\chi_{\beta_j}(x_j),
\qquad \chi_\nu(y)=(-1)^{\nu\cdot y},
\qquad \beta\in(\mathbb F_2^r)^d.
$$
This is invertible by orthogonality. If the selected subset of cell $j$ has indicator $f_j=\sum_\nu c_{j,\nu}\chi_\nu$, the present product contributes $\sum_\beta X_\beta\prod_j c_{j,\beta_j}$ to the sampled equation.

First solve all tuples $\beta$ having some Hamming weight $|\beta_j|<2$, in order of increasing number of nonzero components. Use the row given by $f_j=(1+\chi_{\beta_j})/2$, which equals 1 if $\beta_j=0$. Besides the nonzero pivot on $\beta$, all terms involve replacing a nonzero component by zero. Other data contributions are earlier as in §2. We do **not** assume the solved values are zero.

Call the remaining tuples eligible. Pair bit positions $1,2$; $3,4$; and so on within the $r$ bits. A pair of positions is good for a tuple if every component has the pattern $10$ there, or every component has $01$. At a good pair interchange these two bits simultaneously in all $d$ components. This preserves all component weights and the set of good pairs. These commuting flips partition eligible tuples into cubes of size $2^g$, where $g$ is their number of good pairs. Traverse each cube by a reflected Gray path (a singleton if $g=0$). Order the cubes first by increasing total Hamming weight, then by increasing $g$, with arbitrary tie breaking.

For a step $\beta\to\gamma$ within such a path, any tuple using each component from $\{\beta_j,\gamma_j\}$ but using at least one of each has lost precisely the flipped good pair, so was solved earlier. This is the scheduling property we need.

Let $P$ denote the total number of paths. In a product, their number is the sum of $2^{-g}$ over eligible tuples. Bounding by the sum over all tuples, the independent paired positions of a uniform tuple give at most
$$
m^d(1-2^{-2d})^{\lfloor r/2\rfloor}
$$
since a pair is good with probability $2^{1-2d}$. As $r\ge R/2$, there is a constant $\eta_d>0$ with $P\le K n^{-\eta_d}$ for all sufficiently large $n$. Thus there are enough connector columns: $\binom ad$ or $a^d$ are both $\gg_d K/R^{2d}$. There is at least one path for large $n$.

## 4. A simultaneous amplification step

We construct a square system, with one new independent equation per new unknown. All right-hand sides are zero except at the initial connector, specified in §5. Choose the rows in order while solving this particular right-hand side. Every choice below is among finitely many Boolean samples, so this is also a deterministic construction by breaking ties.

For a step $\beta\to\gamma$ of a path write $k_j=|\beta_j|=|\gamma_j|\ge2$. Let $V_j$ be the subspace generated by the $k_j-1$ standard vectors in common occupied positions and by $\beta_j+\gamma_j$. It has dimension $k_j$. The affine space $\beta_j+V_j$ consists of subsets of the common positions together with exactly one of the two differing positions; its only words of weight $k_j$ are $\beta_j,\gamma_j$.

Independently choose uniform signs $\sigma_j$ and uniform shifts $q_j\in\mathbb F_2^r$. Use the indicator
$$
f_j(x)=\tfrac12+\sigma_j\chi_{\beta_j}(x)
\left(\tfrac12-{\bf1}_{q_j+V_j^\perp}(x)\right).
\tag{4}
$$
It is binary. Expanding the coset indicator by orthogonality gives Fourier coefficients
$$
c_{j,0}=\tfrac12,\qquad
c_{j,\beta_j}=\sigma_j(\tfrac12-2^{-k_j}),\qquad
c_{j,\beta_j+\nu}=-\sigma_j 2^{-k_j}(-1)^{\nu\cdot q_j}
\quad(0\ne\nu\in V_j),
$$
with all others zero. Consequently the coefficient of $X_\gamma$ in this equation has absolute value $2^{-\sum_j k_j}$. Everything else is already known: either a component weight decreased, or the term is the old tuple $\beta$ or one of the earlier mixed tuples, or it comes from an earlier product.

Let $B$ be the contribution of these known terms, including any earlier products. Use no connector here. We have the exact identity
$$
\mathbb E\left[B\prod_j\sigma_j\right]
=X_\beta\prod_j(\tfrac12-2^{-k_j}).
\tag{5}
$$
Every earlier-product term misses some current cell and is independent of its sign, so averages to zero. A zero frequency in the product gives the same cancellation. For the other frequencies, the independent uniform shifts kill all terms different from $\beta$. The chosen shifts and signs are fresh at each step; the earlier values are fixed for this averaging.

Some choice makes $|B|$ at least the absolute value of (5). Solving the equation therefore gives
$$
|X_\gamma|\ge |X_\beta|\prod_j (2^{k_j-1}-1)
\ \ge\ |X_\beta|\,2^{\sum_j(k_j-2)}.
\tag{6}
$$
The pivot is nonzero for every choice.

## 5. Joining the paths

Index the paths consecutively through all products. Start with a connector $z_1$, using an auxiliary-only row containing just this active column, right-hand side 1. For the start $\alpha$ of path $i$, take $f_j=(1+\chi_{\alpha_j})/2$. Its pivot is $2^{-d}$ and all other data terms are already known, either because of a zero frequency or from a previous product. Choose between including and omitting the known connector $z_i$ in this row. The two possible known contributions differ by $z_i$, so one choice yields
$$
|X_\alpha|\ge 2^{d-1}|z_i|.
\tag{7}
$$

After the end $\omega$ of path $i$, unless this was the last path, introduce the next connector $z_{i+1}$ with a row containing it and using $f_j=(1+\sigma_j\chi_{\omega_j})/2$. The pivot on the connector is 1. The signed average, multiplying by $\prod_j\sigma_j$ and averaging over independent signs as in (5), is precisely $2^{-d}X_\omega$ for the data contribution. Hence a choice gives
$$
|z_{i+1}|\ge 2^{-d}|X_\omega|.
\tag{8}
$$
All other equations omit connectors. Thus the loss between successive paths is at most a factor two. In particular neither previous products nor unconstrained zero-frequency values obstruct the transfer.

In the resulting system the inactive block is nonsingular and the active equations, expressed in the invertible productwise Walsh coordinates and the original connector coordinates, are triangular with nonzero diagonal. The full Boolean evaluation matrix $A$ is square and nonsingular. The solution produced is a column of $A^{-1}$. In the box case we can place the initial singleton row first and its index first among the columns.

## 6. Size calculation

Each within-path step contributes at least $\sum_j(|\gamma_j|-2)$ to the logarithm in (6). In one product, summing this expression over **all** frequency tuples gives $m^d(dr/2-2d)$. The ineligible tuples are at most $d(r+1)m^{d-1}$, and the loss on discarding them is at most $dr$ per tuple. As $m\ge2^{R/2}$ the total such loss is $o_d(K)$. We omit the start of each path, losing at most $dRP=o_d(K)$, and (7)–(8) cost at most $P$. By (3), the final coordinate thus satisfies
$$
\log |X_{\rm last}|
\ge \sum_{\text{data columns}}\frac d2(R-t)-O_d(K)
=\frac d2 K\log n-O_d(K).
$$
It is a signed sum of at most $n^d$ ordinary data coefficients. Some actual data column index $v$ and the initial connector row index $s$ therefore give
$$
\log |(A^{-1})_{v,s}|\ge \tfrac12 K\log K-O_d(K).
\tag{9}
$$
In the box case put $v$ last; it is not the initial connector. This proves the claimed lower bound in (2), and the reverse bound follows immediately from Hadamard's inequality for cofactors and $|\det A|\ge1$.

## 7. Representing functions and the upper bounds

For thresholds let $q$ be row $v$ of $A^{-1}$, oriented by a sign so $q_s>0$. Prescribe values $b_j=1$ when $q_j\ge0$ and $-1$ otherwise. Take the positive sign of the polynomial with coefficient vector $|\det A|A^{-1}b$ on the entire cube. Any integer polynomial of degree at most $d$ representing it has sample values $y_j\ge1$ at $q_j\ge0$ and $y_j\le0$ otherwise. The absolute coefficient of $v$ is $|qy|\ge q_s$.

For exact thresholds take instead the zero set of the polynomial with coefficients $|\det A|A^{-1}e_s$. Every representative has sample vector a nonzero integer multiple of $e_s$, so (9) again applies. In both cases the coefficient is on a squarefree monomial of degree exactly $d$ and cannot be changed by multilinearizing a polynomial of degree at most $d$. These are existence bounds; no polynomial-time decision algorithm for the resulting truth tables is asserted.

For completeness let $D=\sum_{j=0}^d\binom nj=M+O_d(n^{d-1})$. The full evaluation matrix has rank $D$ by using samples of size at most $d$. In the ordinary model impose signed margins at least 1, feasible by replacing an integer representative by $2p-1$. There is a feasible point with $D$ independent tight inequalities: when the tight rows do not span, move in a direction annihilating them and decreasing some other margin until a new row becomes tight. Cramer's rule on the tight rows and Hadamard's inequality give integer weights of sum at most $D^{1+D/2}$ after clearing the common determinant.

In the exact model choose a basis of the rows on which the polynomial vanishes and complete it to an invertible sample matrix $B$ of order $D$. Take coefficients $\operatorname{adj}(B)b$ with $b$ zero on the initial rows and free on the rest. On every sample outside the zero set the evaluation is a nonzero linear form in the free entries, since such a row is not in the span of the vanishing rows. Choose each free entry from $\{1,\dots,2^n+1\}$. Each nonzero form vanishes on at most the fraction $1/(2^n+1)$, so some choice avoids all forbidden zeros. If there are no forbidden zeros take the zero polynomial. Hadamard gives an absolute coefficient sum at most $D^2(2^n+1)D^{D/2}$. These upper bounds have logarithms at most $\tfrac12 M\log M+O_d(M)$, proving (1). $\square$

The [exact replay](checks/verify-fixed-degree-threshold.py) checks three finite interpolation systems and their physical Boolean rows; it is not needed for the proof.

## Sources

1. L. Babai, K. A. Hansen, V. V. Podolskii and X. Sun, [*Weights of exact threshold functions*](https://doi.org/10.1070/IM9113), Izvestiya: Mathematics **85** (2021), 1039–1059. Numbering here refers to the [author manuscript](https://homepage.mi-ras.ru/~podolskii/files/ExactWeights.pdf#page=8), §3.5, Definition 1 and Theorem 10; see also Theorem 5 and Appendix J.
2. V. V. Podolskii, [*Lower Bound on Weights of Large Degree Threshold Functions*](https://lmcs.episciences.org/722/pdf#page=2), Logical Methods in Computer Science **9**(2:13), 2013, §1.
3. N. Alon and V. H. Vũ, [*Anti-Hadamard matrices, coin weighing, threshold gates, and indecomposable hypergraphs*](https://doi.org/10.1006/jcta.1997.2780), Journal of Combinatorial Theory A **79** (1997), 133–160; [author copy](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf).
