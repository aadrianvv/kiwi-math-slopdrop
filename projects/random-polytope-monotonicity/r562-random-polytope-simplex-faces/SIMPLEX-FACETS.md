# Strict facet monotonicity for points sampled inside a simplex

**Theorem.** Let $d\ge2$ and let $P_n$ be the convex hull of $n$ independent uniform points in a fixed nondegenerate $d$-simplex. For every $n\ge d+1$,
$$
 \mathbb E f_{d-1}(P_{n+1})>\mathbb E f_{d-1}(P_n).
 \tag{1}
$$

There is a weighted version. Use positive barycentric coordinates, so a facet of the random hull is represented almost surely by a $d\times(d+1)$ matrix of rows. Assign it a bounded nonnegative Borel weight $g$ on positive matrices, invariant under permutations of rows and multiplication of rows and columns by arbitrary positive scalars. Then (1) holds with the sum of facet weights in place of the facet count if $g$ is positive with positive probability on $d$ independent sample points; otherwise both sums vanish almost surely.

**Scope.** The ordinary count in $d=2,3$ is known for all convex bodies by [Devillers, Glisse, Goaoc, Moroz and Reitzner](https://arxiv.org/pdf/1211.7020#page=5) and [Aiger](https://arxiv.org/pdf/2612.05819), respectively. The case of interest here is every sample size above the dimension in a simplex in $d\ge4$. [Beermann–Reitzner, §§3–4](https://arxiv.org/pdf/1706.08342#page=2) present Beermann’s Gaussian and uniform-ball facet argument. [Bonnet et al., Theorem 1](https://arxiv.org/pdf/1703.02321#page=2) treat specific rotational laws. [Kabluchko and Thäle](https://www.ams.org/proc/2018-146-03/S0002-9939-2017-13827-1/S0002-9939-2017-13827-1.pdf) treat, among other models, a random projection of an increasing-dimensional regular simplex, equivalent for face counts to Gaussian sampling, not sampling inside a fixed simplex. The asymptotics of [Affentranger and Wieacker](https://link.springer.com/content/pdf/10.1007/BF02574691.pdf) for simple polytopes, the dimension-three tetrahedron formulas of [Buchta and Reitzner](https://doi.org/10.1515/crll.2001.050), and the general recurrences of [Cowan](https://doi.org/10.1007/s00454-008-9122-6) are distinct from the finite-sample sign in higher-dimensional simplices. No facet assertion is made for arbitrary convex bodies.

## 1. Reciprocal coordinates on oriented hyperplanes

Use independent rows $X_i$ with $d+1$ independent rate-one exponential entries each. Dividing each row by its sum gives the required uniform barycentric law by the change to total mass and proportions. The normalization has no effect on the weights or on which spans of $d$ rows support the positive hull. In particular we may test a set of $d$ rows by either orientation $u$ of their one-dimensional kernel: the remaining rows must all satisfy $u\cdot X_i>0$. Almost surely all the needed minors are nonzero, and the kernel entries of each $d$-tuple are pairwise distinct and nonzero, by absolute continuity. Exactly one orientation succeeds for a facet since $n>d$.

Fix the first $d$ rows. In each oriented chart write
$$
 u_j=\frac1{t-c_j},\qquad \min_j c_j=0,\quad\max_j c_j=1,\qquad z_j=|t-c_j|,\qquad Z(t)=\prod_j z_j .
$$
This selects a unique positive scaling of $u$: rescale the reciprocals to have range one and let $t$ be their maximum. They have both signs because the rows are positive. Fix the order of the distinct knots and the partition
$$
 N=\{j:c_j<t\},\quad P=\{j:c_j>t\},\qquad
 a=\max_{j\in N} c_j<t<b=\min_{i\in P}c_i .
$$
Thus $u_j=\ell_j/z_j$ with $\ell_j=1$ on $N$, $-1$ on $P$. Let $o$ index the knot zero. Write $X_{ij}=z_jY_{ij}$, where the positive rows of $Y$ satisfy $\ell\cdot Y_i=0$. Use their entries other than column $o$ as free coordinates and write $Y_{\widehat o}$ for the square matrix of these entries.

For each oriented chart the absolute Jacobian, in these row coordinates, the $d-1$ interior knots and $t$, is
$$
 Z(t)^{d-1}|\det Y_{\widehat o}|.
 \tag{2}
$$
Indeed, factor out $z_j$ in each output coordinate of column $j$, giving $Z^d$. In each row replace coordinate $o$ of the differential by its pairing with $\ell$, of absolute determinant one. The free row variables give an identity block and vanish in these last coordinates. The remaining block has rows
$$
 \sum_{j\ne o}\ell_jY_{ij}\,d\log(z_j/z_o).
$$
The log-ratio Jacobian in the knot and $t$ variables has absolute determinant $1/Z$: each interior knot contributes $1/z_j$, and the last ratio $(1-t)/t$ contributes $1/(t(1-t))$ after taking the logarithm. This proves (2). Off the null sets above, the inverse on each chart follows from the oriented kernel and division by the $z_j$.

The factor $\exp(-\sum_{i,j}z_jY_{ij})$ in the density does not vary with $t$, since $z_j'=\ell_j$ and every row pairs to zero with $\ell$. Likewise $g(X)=g(Y)$ does not vary. For an independent new row $X$ put
$$
 W(t)=\Pr(u\cdot X<0).
$$
By summing the two orientations for each tuple, organized by the charts, and applying Tonelli, the only $n$-dependent integral to compare for fixed knots and $Y$ is
$$
 I_n=\binom nd\int_a^b Z(t)^{d-1}(1-W(t))^{n-d}\,dt.
 \tag{3}
$$
All outside weights are nonnegative.

## 2. Two inequalities for the cap probability

Write $D(y)=-\ell\cdot y$ and $B=\{y>0:D(y)>0\}$. Changing variables $X_j=z_j y_j$ gives
$$
 F(t)=\frac{W(t)}{Z(t)}=\int_B e^{-z\cdot y}\,dy,\qquad
 \frac{F'}{F}=\mathbb E[D(Y)\mid D(Y)>0]\ \ge\ \frac1{b-t},
 \tag{4}
$$
where in (4) alone $Y_j$ are independent exponentials of rates $z_j$. To see the inequality, condition on all except the coordinate $i$ with $c_i=b$. Then $D=Y_i-r$ for fixed $r$; given $D>0$, the mean is $1/z_i$ for $r\ge0$ by memorylessness and at least this large for $r<0$. Differentiation is justified locally by exponential decay.

For $S=\{y>0:\ell\cdot y=0\}$ define
$$
 C_i=\int_S y_i e^{-z\cdot y}\,\frac{d\mathcal H^d(y)}{\sqrt{d+1}}.
$$
These are positive, finite, independent of $t$, and $C=\sum_{i\in P}C_i=\sum_{j\in N}C_j$. We have
$$
 W'=Z\sum_i\frac{C_i}{z_i}
 =\sum_{i\in P,j\in N}\frac{C_iC_j}{C}(c_i-c_j)\prod_{h\ne i,j}z_h.
 \tag{5}
$$
Indeed, differentiating $Z e^{-z\cdot y}$ gives
$Z\sum_i(\ell_i/z_i)\partial_{y_i}(y_i e^{-z\cdot y})$.
On integrating over $B$, the outward unit normal on $S$ is $\ell/\sqrt{d+1}$, the coordinate faces have zero flux and the boundary at infinity vanishes by exponential decay. This gives the first identity, and the second follows by pairing $1/z_i+1/z_j$ across the two groups.

Every term in the last sum is positive with log derivative at least $-(|P|-1)/(b-t)$: only retained $P$ factors have negative log derivative. Consequently
$$
 \frac{W''}{W'}>-\frac{d-1}{b-t}.
 \tag{6}
$$
This is immediate when $|P|<d$. When $|P|=d$, terms omitting the index of $b$ are strictly above the bound by distinctness of the knots and $d-1\ge1$.

## 3. Order statistics

By (5), $W$ is strictly increasing. Its limits are zero and one at $a,b$, respectively, since the corresponding term of $u\cdot X$ diverges with the appropriate sign. Equations (4) and (6) show that
$$
 H(W(t))=\frac{F(t)^{-(d-1)}}{W'(t)}
$$
is strictly decreasing: its log derivative in $t$ is $-(d-1)F'/F-W''/W'<0$. Thus
$$
 I_n=\binom nd\int_0^1 w^{d-1}(1-w)^{n-d}H(w)\,dw
     =\frac1d\,\mathbb E H(U_{d:n}),
$$
where $U_{d:n}$ is the $d$-th smallest of $n$ independent uniform variables on $(0,1)$. The integral is finite by (3). Adding one more variable never increases the order statistic and strictly decreases it with positive probability. Hence $I_{n+1}>I_n$ for every such chart and choice of knots.

Integrating proves the weighted assertion, with strictness whenever the outside weight is positive on a set of positive measure, equivalently when $g$ is positive with positive probability on the independent tuple. Taking $g=1$ proves (1).
