# A uniform range for the quantitative lattice Helly bound

**Proposed partial answer to [Averkov et al., Open Question 2](https://arxiv.org/abs/1602.07839).** There is an absolute constant $C$ such that
$$
 c(\mathbb Z^d,k)\le C\,2^d k^{(d-1)/(d+1)}
 \qquad\text{if }d\ge2,\quad 1\le k\le \exp\left(\frac{d^3}{1000\log d}\right).
$$
All logarithms are natural. The restriction on $k$ is material. This argument supplies one regime of the [subsequent proposed proof for all dimensions and counts](../../p9a-uniform-bound.md).

The proof uses the dimension slicing from Averkov et al. with two changes. We slice even when the polytope contains a deep lattice point, using a width estimate depending on the number of lattice points. We keep the cost of empty layers separate from the term coming from their fixed-dimensional vertex theorem. The latter term starts in a dimension much smaller than $d$.

## Width

Let $P$ be a lattice polytope in dimension $j$ with exactly $k\ge1$ nonvertex lattice points. Write $L=|P\cap\mathbb Z^j|$. By [Averkov et al., Theorem 3 and (7)](https://arxiv.org/abs/1602.07839) and Doignon's theorem,
$$
 L\le k+\lfloor(k+1)/2\rfloor(2^j-2)+2^j\le 3\cdot2^j k.
$$
We can cover its lattice points by at most
$$
 T\le D_j k^{1/j},\qquad D_j=32 j^4
$$
parallel lattice hyperplanes. If $P$ has lower dimension one suffices. Otherwise take an inscribed simplex of maximum volume and use affine coordinates in which its vertices are $0,e_1,\ldots,e_j$. In these coordinates $P\subseteq[-1,1]^j$, since replacing any $e_i$ with a point of $P$ multiplies the absolute volume by the absolute value of coordinate $i$. Also $[0,1/j]^j$ is inside the simplex.

Let $u=\lfloor L^{1/j}\rfloor+1\le 9 k^{1/j}$. Subdivide the small cube into $u^j$ equal cubes. The interior of each contains a translate of $P/(3ju)$, by the bounding box just proved. These copies are pairwise disjoint and lie in $P$. Undo the affine coordinate change. The copies are still translates of the same positive homothety of $P$. Since $u^j>L$, one copy avoids the lattice. By the flatness bound in [Averkov et al., Theorem 12](https://arxiv.org/abs/1602.07839), its width in a nonzero integer direction is at most $j^{5/2}$. The width of $P$ in that direction is at most $3ju\cdot j^{5/2}$. Counting integer levels proves the assertion.

## Two exponents

Write $g_j(k)$ for the most vertices under this nonvertex constraint. Fix a sufficiently large integer $m$ and put $\theta=2m/(m+1)$. For every $j\ge m$ and $k\ge1$ we claim
$$
 g_j(k)\le C_0 2^j k^{1-3/j}+A_j k^{1-\theta/j},\quad
 A_m=(3m)^{5m},\quad A_j=A_{j-1}D_j^{\theta/(j-1)}\quad(j>m),
 \tag{1}
$$
where $C_0$ is absolute, independent of $m$. At $j=m$ the second term alone suffices by [Averkov et al., Theorem 4](https://arxiv.org/abs/1602.07839). For $1\le k\le j^{10}$ the first term suffices by the linear estimate in the width argument, since $k^{3/j}\le j^{30/j}$ is uniformly bounded.

Now take $j>m$ and $k>j^{10}$. In each occupied hyperplane take the convex hull of its lattice points belonging to $P$. The lattice of each such hyperplane is affinely isomorphic to $\mathbb Z^{j-1}$. Each vertex of $P$ remains a vertex of its slice. Thus the numbers $k_i$ of nonvertex lattice points in the slices sum to at most $k$. When $k_i=0$, a slice has at most $2^{j-1}$ vertices by parity. Together these slices contribute at most
$$
 2^{j-1}D_j k^{1/j}\le 2^{j-1} k^{1-3/j}
$$
for $m$ large enough, since $k^{1-4/j}\ge j^{10-40/j}\ge D_j$.

For the other slices apply (1) at $j-1$. For $a\in\{3,\theta\}$ concavity gives
$$
 \sum_{k_i>0} k_i^{1-a/(j-1)}
 \le T^{a/(j-1)} k^{1-a/(j-1)}
 \le D_j^{a/(j-1)} k^{1-a/j}.
$$
The second term therefore has the required coefficient $A_j$. The first term, including the zero-nonvertex slices, has coefficient at most
$$
 2^{j-1}(C_0D_j^{3/(j-1)}+1)\le C_0 2^j
$$
once $C_0\ge2$ and $m$ is large enough that $D_j^{3/(j-1)}\le3/2$ for all $j>m$. This proves (1).

## Choosing the starting dimension

For large $d$ take $m=\lfloor d/(100\log d)\rfloor$. Then
$$
 \log A_d\le 5m\log(3m)+2\sum_{j=m+1}^d \frac{\log D_j}{j-1}
 \le (1/20+o(1))d,
$$
because the sum is $O((\log d)^2)$. The exponent $1-3/d$ is less than $(d-1)/(d+1)$. For the other exponent we lose only
$$
 1-\theta/d-\frac{d-1}{d+1}
 =\frac{2(d-m)}{d(d+1)(m+1)}
 \le\frac{200\log d}{d^2}.
$$
Multiplying this by $\log k$ in the stated range costs at most $d/5$. Hence $A_d k^{1-\theta/d}\le 2^d k^{(d-1)/(d+1)}$ for all sufficiently large $d$. The finitely many smaller dimensions can be absorbed into the absolute constant by Theorem 4. Finally the right-hand side is increasing in $k$, and $g_d(0)=2^d$, so [Averkov et al., (7)](https://arxiv.org/abs/1602.07839) transfers the result to $c$.

**Scope.** This is an unrefereed draft. Theorem 3 of Averkov et al. alone gives the requested uniform form when $\log k=O(d)$. Their Theorem 4 has the desired exponent for all $k$ with a much larger dimension factor. [Chestnut, Hildebrand and Zenklusen, Theorem 3.9](https://arxiv.org/abs/1512.07126) give a bound of order $2^d k\exp(-\Omega((\log k)^{1/7}))$, which already implies the desired inequality for $\log k\le c d^{7/6}$ with a sufficiently small absolute $c>0$. The proposed advance is the larger range through $d^3/(1000\log d)$ in the logarithm. Searches of DataCite, OpenAlex, Zenodo and GitHub for quantitative Helly and quantitative Doignon results did not identify this estimate. Some queries were rate-limited and priority is uncertain.
