# Equality in Edwards’ book bound

Research draft. Let $G$ be a simple graph on $n\ge3$ vertices with $m$ edges. Write $b$ for its booksize (maximum edge codegree) and $T$ for its number of triangles. A balanced $t$-blow-up replaces each vertex by an independent set of $t$ vertices and each edge by a complete bipartite graph.

## Classification

**Corollary.** For $m\ge\lfloor n^2/4\rfloor$ and $T>0$ the Edwards bound is
$$
 b\ge \frac{2m}{n}-\frac n3.
$$
Equality holds precisely for the following graphs, with positive integer parameters except where specified.

| Average degree | Graph | Order |
|---|---|---|
| $>n/2$ | Balanced complete tripartite graph $K_{t,t,t}$ | $3t$ |
| $>n/2$ | Balanced $t$-blow-up of $K_3\otimes K_s$, $s\ge5$ | $3st$ |
| $n/2$ | Balanced $t$-blow-up of the triangular prism | $6t$ |
| $n/2$ | Balanced $t$-blow-up of the complement of the icosahedron | $12t$ |
| $n/2$ | $J(a,c)$ with $a\ge c\ge0$ integers and $a+c=t$ | $12t$ |

Here $K_3\otimes K_s$ has a $3\times s$ array of vertices, with adjacency exactly when both coordinates differ. In $J(a,c)$ take the balanced $t$-blow-up of $K_3\otimes K_3$. Add six classes, independent even across classes, one per row of size $a$ and one per column of size $c$. Each such class sees precisely the cells outside its own row or column. The case $J(t,0)$ is the $s=4$ grid blow-up.

In particular the number of isomorphism classes attaining the half-degree threshold with a triangle is
$$
 \begin{cases}
 0&6\nmid n,\\
 1&n\equiv6\pmod {12},\\
 \lfloor n/24\rfloor+3&12\mid n.
 \end{cases}
$$

## Proof for the edge count

For $m>n^2/4$ this inequality is Edwards’ result, recorded in [Bollobás and Nikiforov, *Books in graphs*, Corollary 2](https://arxiv.org/abs/math/0405080). We track the equalities. Put $Q=\sum_v d(v)^2$. By their equation (8), also proved in [the book threshold argument, §1](../../p7i-triangle-densities.md),
$$
 (6b-n)T\ge b(Q-mn).
$$
If $m>n^2/4$, Cauchy–Schwarz gives $Q-mn\ge m(4m/n-n)>0$. Hence $6b-n>0$. Summing edge codegrees gives $3T\le mb$, so
$$
 (6b-n)mb/3\ge (6b-n)T\ge b(Q-mn)\ge bm(4m/n-n).
$$
This gives the stated bound. Equality forces a regular graph of degree $d=2m/n$ and every edge to have codegree $\lambda=b=d-n/3$. Thus $n=3(d-\lambda)$ with $d>n/2$. The [dense classification](PROOF.md) gives the first two rows. Conversely their pairs $(d,b)$ are $(2t,t)$ and $(2(s-1)t,(s-2)t)$, respectively, and both attain equality.

If $n=2r+1$ and $m=r(r+1)$, summing $(d(v)-r)(d(v)-r-1)\ge0$ gives $Q\ge mn$. Thus $b\ge n/6>2m/n-n/3$ since $T>0$.

For $m=n^2/4$ the same conclusion $b\ge n/6$ follows from $Q\ge mn$. Equality requires $6\mid n$ and degree $n/2$ everywhere. The [book threshold argument](../../p7i-triangle-densities.md) shows that each edge lies in zero or $n/6$ triangles and classifies graphs with a zero-codegree edge as the prism and icosahedral-complement blow-ups. Otherwise $\lambda=n/6$ on every edge and $p=n-2d+\lambda=\lambda$. The [boundary classification](BOUNDARY.md) gives exactly the last row. All three rows attain equality by their codegrees.

## Enumeration

For the enumeration, the half-degree rows have respective triangle counts $4n^3/432$, $5n^3/432$ and $6n^3/432$. The $J(a,c)$ are distinct up to interchanging the parameters. Indeed their nonempty classes are exactly the classes of vertices with identical open neighborhoods, as seen by restricting neighborhoods to the nine grid cells. For $c>0$ there are fifteen such classes and the smallest size is $c$. For $c=0$ there are twelve. Transposition swaps the parameters, giving $\lfloor t/2\rfloor+1$ choices. This agrees with the examples and lower count in Li, Liu and Ning, Examples 3.7–3.11 and Proposition 3.12. The proposed classification supplies exhaustiveness.

## Scope

The edge-count reduction uses classical inequalities. For the related spectral bounds and examples see [Li, Liu and Ning](https://arxiv.org/abs/2609.20225v2). The algebraic equality conditions and examples are known. The proposed new step is the exhaustive structural list. The [earlier book argument](../../p7i-triangle-densities.md) treats the zero-codegree family and a separate asymptotic gap theorem. The [stability argument](../../p7f-edwards-stability.md) uses the finite list to handle the highest triangle density and all denser edge regimes.

Searches covered the two comparison indexes, 2026 arXiv math.CO titles, zbMATH records, Crossref and DataCite including dissertation queries, Zenodo and GitHub README metadata, with combinations of booksize, Edwards, equality, edge-regular, extremal, Roblee and Smotzer. No matching full classification was found. OpenAlex and some Crossref queries were rate limited. The [2004 Roblee–Smotzer paper](https://doi.org/10.1016/j.ejc.2004.01.001) was checked through [Coolsaet et al., pp. 412–413](https://combinatorialpress.com/article/ars/Volume%20105/volume-105-paper-41.pdf), and the older Bulgarian and Russian literature was only partially accessible. These checks do not establish priority.
