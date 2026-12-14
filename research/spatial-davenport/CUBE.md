# Eventual exact Davenport constant and uniqueness in the spatial cube

Research draft; not externally reviewed.

Write $Q_M=[-M,M]^3\cap\mathbb Z^3$. For all sufficiently large integers $M$,
$$
\mathsf D(Q_M)=
\begin{cases}
16M^3-16M^2+10M-2,&M\text{ odd},\\
16M^3-16M^2+8M-1,&M\text{ even}.
\end{cases}
$$
Every longest minimal zero-sum word is unique up to signed coordinate permutations and reordering of occurrences. Repetitions are allowed and there is no support restriction.

The constructions and lower bounds are Girard and Plagne's [2025 Theorem 7](https://arxiv.org/pdf/2510.20412v1#page=6). See also [*The Davenport constant of low-dimensional boxes*, Theorem 3 and the paragraph following Corollary 4, pp. 3–4](https://arxiv.org/pdf/2610.16562#page=3), where the exactness and uniqueness prediction is made explicit. This note gives the eventual form, not a threshold or a result for all $M\ge2$. It depends on [*Eventual tetrahedral extremality in dimension three*](PROOF.md), which addresses the [2015 question of Plagne and Tringali](https://www.impan.pl/shop/en/publication/transaction/download/product/91022#page=6) on the unrestricted asymptotic. The finite computation below has a short hand check and a separate exact replay.

## 1. Reduction to at most four units of inward displacement

By the spatial theorem, for all sufficiently large $M$ every longest word has exactly four letters. Dividing by $\sqrt3 M$ gives a limit regular tetrahedron on the unit sphere along subsequences, up to orthogonal transformations. Since the cube touches the sphere only at its corners in this normalization, sign corners must occur. Two distinct limiting corners differ in exactly two signs by their scalar product $-1/3$. Thus the four are one of the two parity classes. After signed coordinate permutations and relabeling we may write the columns as
$$
A=MS-C,\qquad
S=\begin{pmatrix}
1&1&-1&-1\\
1&-1&1&-1\\
1&-1&-1&1
\end{pmatrix},
\qquad C_{ij}=S_{ij}e_{ij},\quad e_{ij}\in\mathbb Z_{\ge0},
\qquad t=\sum_{i,j}e_{ij}=o(M).
$$
This reduction is valid on every candidate infinite countersequence after further extraction.

Let $F=\det\binom{A}{\mathbf1^\top}$. The signed cofactors $p_j$ of its final row are positive for large $M$, each asymptotic to $4M^3$. The unique primitive positive relation has coordinates $p_j/\gcd(p_0,p_1,p_2,p_3)$, indexing columns from zero. Since $F=\sum p_j\sim16M^3$, the known lower bound forces their gcd to be one. By $SS^\top=4I$ and $S\mathbf1=0$,
$$
F=16M^3\det\left(I-\frac{CS^\top}{4M}\right)
  =16M^3-4tM^2+O(Mt^2).
$$
The lower bound $16M^3-16M^2+O(M)$ and $t=o(M)$ imply $t\le4$ eventually. If $C$ has rank below three then all the maximal minors of $A$ are divisible by $M$, impossible. Thus $t=3$ or $4$.

## 2. Short enumeration

In the four-unit case permute rows so the first row carries two units. In the three-unit case each row carries exactly one. The second and third rows must have their units in distinct columns, by rank. Sign changes in an even number of rows permute the sign corners transitively. After such a change and the associated relabeling, put the second-row unit in column $0$ and the third-row unit in column $j\in\{1,2,3\}$. A digit or digit pair below lists the first-row unit positions, allowing repetition. At least one such position must be outside $\{0,j\}$ by rank.

With three units, the following are common divisors of all the $p_j$, by direct expansion:

| Third-row position | First-row position : common divisor |
|---|---|
| 1 | $2:2M-1$ ; $3:2M-1$ |
| 2 | $1:4M^2-2M+1$ ; $3:2M-1$ |
| 3 | $1:2M-1$ ; $2:4M^2-2M+1$ |

Thus three units cannot suffice. With four units the next table gives $F-16M^3+16M^2$. To check any entry put $T=CS^\top$; it equals
$$
M\sum_{a<b}(T_{aa}T_{bb}-T_{ab}T_{ba})-\det(T)/4.
$$

| Third-row position | 01 | 02 | 03 | 11 | 12 | 13 | 22 | 23 | 33 |
|---|---|---|---|---|---|---|---|---|---|
| 1 | – | $6M-1$ | $2M+1$ | – | $6M-1$ | $2M+1$ | $8M-2$ | $4M$ | $2$ |
| 2 | $6M-1$ | – | $4M-1$ | $10M-2$ | $8M-1$ | $8M-2$ | – | $6M-1$ | $6M-2$ |
| 3 | $6M-1$ | $8M-1$ | – | $6M-2$ | $8M-2$ | $4M-1$ | $10M-2$ | $6M-1$ | – |

The missing pair $00$ and dashed entries fail the rank test. For each of the top two values the two displayed possibilities are equivalent: swap rows two and three in the $j=2$ pattern and then flip signs of rows one and two, relabeling columns by $0,1,2,3\mapsto3,2,0,1$. This gives the matching $j=3$ entry.

## 3. The two candidate words

Use the $j=2$ representatives in both cases. Their four letters are the columns of $MS-C$ specified above. For the first-row pattern $11$, the cofactor multiplicities are
$$
(4M^3-2M^2+2M,\quad 4M^3-2M^2+M,\quad
4M^3-4M^2+2M,\quad4M^3-8M^2+5M-2).
$$
The first two differ by $M$ and the gcd of all four is $\gcd(M,2)$. This is the unique winning pattern for odd $M$ and fails primitivity for even $M$. For pattern $12$ the multiplicities are
$$
(4M^3-4M^2+M,\quad4M^3-4M^2+2M,\quad
4M^3-2M^2+M,\quad4M^3-6M^2+4M-1).
$$
Again the first two differ by $M$, and now the last is $-1$ modulo $M$, giving gcd one. This is the unique winning pattern for even $M$. All smaller entries of the table fall short for large $M$. This proves the theorem. $\square$

## Exact replay

The companion script [`verify-spatial-cube.py`](verify-spatial-cube.py) uses only Python's standard library. Independently of the row normalization and table, it enumerates all $\binom{16}{4}=1820$ multisets of up to four positions among the twelve cells. It computes the four signed minors as polynomial coefficient lists, checks rank failure by the constant terms, and checks divisibility for three units by exact polynomial division. For four units it generates both candidate orbits under the 24 sign-corner-preserving cube symmetries and checks all other polynomials are strictly smaller in descending lexicographic coefficient order, i.e. for all sufficiently large $M$. Counts: 1544 rank deficient, 24 three-unit exclusions, 204 smaller four-unit patterns and 24 members in each of the two candidate orbits.
