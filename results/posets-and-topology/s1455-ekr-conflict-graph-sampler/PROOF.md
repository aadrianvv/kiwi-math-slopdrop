# Local disjoint sampling on an arbitrary conflict graph

Here is a graph-constrained version of the disjoint sampler. In the complete-graph case the scalar sampler in the companion note is simpler.

Let $G$ be any finite simple graph on the hosts $1,\ldots,m$. Use $N[j]$ for the **closed** neighborhood. On a common finite label set, host $j$ has a probability distribution $\mu_j$ on $r_j$-subsets (zeros allowed). Write $D_j=\sum_{h\in N[j]}r_h$, and $R=\sum_j r_j$.

**Theorem.** Assume that for each positive rank and each $(r_j-1)$-set $B$ and label $i\notin B$,
$$
(D_j-r_j+1)\mu_j(B+i)\le\sum_{b\notin B}\mu_j(B+b).
\tag{1}
$$
There is a joint law with these marginals in which $X_j\cap X_h=\varnothing$ for every edge $jh$. This law can be sampled exactly in expected polynomial bit complexity for explicit rational input. In particular uniform faces from unrelated hereditary hosts of minimum facet sizes at least $D_j$ have such a joint law. A single supported legal tuple attaining at least the sum of the marginal means of any additive objective can be found deterministically in polynomial time.

If (1) holds with $D_j+a$ in place of $D_j$ simultaneously for $a>0$, then for each legal tuple we can guarantee
$$
\Pr[\forall j,\ X_j=A_j]\ge\prod_{t=1}^R\frac{a}{a+t}\cdot\prod_j\mu_j(A_j).
\tag{2}
$$

## 1. Conditional moves and deterministic rounding

Set $d_j=D_j+a$, initially allowing $a=0$. Remove fixed zero ranks. Isolated hosts can be sampled independently or optimized separately; this does not change $D_j$ of their remaining peers. Write $p_{ij}=\mu_j(i\in X_j)$. Summing (1) (with parameter $d_j$) over shadows $B$ avoiding $i$ and subtracting the $B+i$ terms gives $p_{ij}\le r_j/d_j$. In particular $p_{ij}<1$ on every remaining host. The hereditary assertion follows since each positive shadow is contained in a facet supplying at least $D_j-r_j+1$ extensions.

An allowed move $(i,j)$, where $p_{ij}>0$, conditions host $j$ on containing $i$ and strips $i$ there; it conditions every neighbor of $j$ on avoiding $i$. Leave all other hosts unchanged: **the same label can be received later at a nonneighbor.** After the recursive call restore $i$ at $j$ only. Legal tuples remain legal. The new $d_h$ is smaller by one at exactly the modified hosts. At $j$ the coefficient is unchanged, so (1) there follows by adjoining $i$ to the smaller shadow. At a neighbor each surviving shadow sum $M$ before deletion loses at most $M/(d_h-r_h+1)$, by (1) applied to the removed entry, leaving at least $(d_h-r_h)$ times each surviving summand. Renormalize; the hypotheses persist.

For arbitrary real-valued functions $f_h$ on the supports set
$$
x_{ih}=\mathbb E[f_h\mid i\in X_h]-\mathbb E[f_h\mid i\notin X_h]
$$
when $p_{ih}>0$, and put $x_{ih}=0$ otherwise. On the receiving host the new function evaluates the original function after restoration. The change in the sum of means under move $(i,j)$ is
$$
\Delta_{ij}=x_{ij}-\sum_{h\in N[j]}p_{ih}x_{ih}.
\tag{3}
$$
Some allowed $x_{ij}$ is nonnegative, since for each $j$
$\sum_i p_{ij}(1-p_{ij})x_{ij}=\operatorname{Cov}(f_j,|X_j|)=0$.
Choose an allowed move maximizing $x_{ij}/d_j$. Its change is nonnegative since
$\sum_{h\in N[j]}p_{ih}d_h\le D_j\le d_j$. This gives deterministic rounding by induction. It already implies existence of the coupling by separation of the marginal vector from the convex hull of legal tuple vectors. When the input functions and weights are explicitly listed rationals the comparisons and conditional means use polynomial bit complexity.

## 2. A lottery preserving every marginal

The following probabilities are independent of the test functions. For fixed label $i$ put $S_i=\{j:p_{ij}>0\}$, omitting empty $S_i$. On $S_i$ form the substochastic matrix
$$
M^i_{jh}=\mathbf1_{h\in N[j]}\ p_{ih}d_h/d_j.
$$
Its row sums are at most $D_j/d_j$. Its connected blocks are exactly the components of $G[S_i]$, with positive transitions in both directions along every edge. With $y_h=x_{ih}/d_h$ the column of changes in (3) is $\operatorname{diag}(d)(I-M^i)y$.

If a block for some $i$ has every row sum one, use only that block and label, drawing $j$ proportionally to $p_{ij}d_j$. Indeed, the row vector with entries $p_{ij}d_j^2$ on the block is stationary by detailed balance, so the resulting expected change in (3) vanishes.

Otherwise each block has a deficient row. From every row there is a positive-probability path to a deficiency, so some power has all row sums strictly below one (a missing transition kills mass). Hence $(I-M^i)^{-1}=\sum_{k\ge0}(M^i)^k$ is nonnegative. Put
$$
b^i_j=p_{ij}(1-p_{ij})d_j,\qquad
\lambda^i=b^i(I-M^i)^{-1}\operatorname{diag}(1/d)
$$
using row vectors. Choose the move with probability $\lambda^i_j/Z$, $Z=\sum_{i,j}\lambda^i_j$. Then
$$
\sum_{i,j}\lambda^i_j\Delta_{ij}
=\sum_{i,j}p_{ij}(1-p_{ij})x_{ij}=0.
$$
Thus the average sum of means is unchanged for every choice of test functions, in particular for each individual atom indicator at each host. Induction proves that the sampling law has precisely the desired marginals.

There are at most $R$ recursive moves. Current weights are restrictions of original weights with forced labels erased and fresh normalization. Rational inputs can be cleared to integer lists at the start; for $a=0$, all displayed matrices and right-hand sides have polynomial bit length. Inverses and the resulting probabilities have polynomial bit length by clearing denominators and using determinant bounds, and are computable by rational linear algebra. Use integer sampling after clearing denominators of the probabilities; binary rejection uses fewer than two trials in expectation. The same holds for rational $a>0$.

## 3. Quantitative full support

For $a>0$ there is no stochastic block. One may keep isolated positive ranks in the recursion, since also there $p_{ij}<1$. Every $\lambda^i_j\ge p_{ij}$, using the diagonal contribution $\sum_{k\ge0}p_{ij}^k$ in the inverse. Multiplying $\lambda^i\operatorname{diag}(d)(I-M^i)=b^i$ by the all-ones vector gives
$$
aZ\le\sum_{i,j}b^i_j\le\sum_j r_jd_j\le R(R+a).
$$
For each legal target tuple of positive marginal masses follow any one of the $R!$ orders of its typed pairs $(i,j)$ with $i\in A_j$, distinguished even when labels repeat. At total remaining rank $t$ the transition probability is at least
$$
\frac a{t(t+a)}p_{ij}
\ \ge\ \frac a{t(t+a)}p_{ij}\prod_{h\in N[j]\setminus\{j\}}(1-p_{ih}).
$$
The products of conditional probabilities telescope, host by host, to the product of the original target masses: the requested exclusions are compatible by legality, and receiving the prescribed labels exhausts each rank. Once a label is excluded repeatedly in a host, subsequent exclusions there have probability one. Different orders give disjoint paths. Summing proves (2).

## 4. Consequences and comparison

For subfamilies $\mathcal F_j$ cross-intersecting across each edge, every sample's successful hosts form an independent set of $G$. Consequently the vector $(\mu_j(\mathcal F_j))_j$ belongs to the stable-set polytope, not just its edge relaxation. In particular for nonnegative weights $w_j$,
$$
\sum_j w_j\mu_j(\mathcal F_j)
\ \le\ \max_{I\text{ independent in }G}\sum_{j\in I}w_j.
$$
On a clique with a common rank $r$ the size threshold $mr$ is sharp for existence of the coupling: the same simplex on $mr-1$ labels makes it impossible.

[Peng–Wu, *Exterior-rank sampling, cross-intersecting hereditary families, and the Holroyd–Talbot conjecture*](https://doi.org/10.5281/zenodo.25021477) already treat **two** uniform hereditary hosts and their sharp disjoint coupling; see [manuscript](https://github.com/zxcipo753/exterior-rank-hereditary-ekr-and-trees/blob/v1.0.0/manuscript/exterior_rank_hereditary_ekr_and_trees.tex). [Frankl–Kupavskii](https://arxiv.org/abs/2201.03865) treat matchings between whole downsets. The graph-local sampler here uses only the one-step shadow inequalities and allows unrelated weighted hosts. It does not settle the maximum-star conjecture.

An independent exact rational replay used a conflict path on three hosts, rank-one label sets $\{0,1,2,4\}$ and $\{0,2,3,4\}$ at the endpoints, and the rank-two faces of the simplex on five labels in the middle, with slack $a=1$. The lottery produced all 57 legal tuples and exact uniform marginals, and satisfied (2) at every tuple. In 18 outcomes the nonadjacent hosts received the same label, which is intentionally allowed.
