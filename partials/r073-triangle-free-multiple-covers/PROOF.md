# A parity gap for triangle-free multiple covers at the zero-rate threshold

[Maya Stein’s question at Barbados 2018](https://web.math.princeton.edu/~pds/barbados18/openproblems2018.html) asks for $n(s,r)$, the largest order of a complete graph covered at least $s$ times on every edge by $r$ triangle-free graphs. Equivalently $n(s,r)=R(3;r,s)-1$ in set-coloring Ramsey notation. We can delete redundant incidences so that every edge is covered exactly $s$ times.

[Conlon, Fox, Pham and Zhao, Theorem 1.4](https://arxiv.org/pdf/2305.14132v2#page=3) proved $R(3;2s,s)\le4s+1$ for $s>1$, with equality for infinitely many even $s$. We obtain a different bound for odd $s$.

**Theorem.** For odd $s\ge1$,
$$
 n(s,2s-1)\le \left\lfloor\frac{6s^2+4s-2}{5s-1}\right\rfloor,
 \qquad
 n(s,2s)\le 2\left\lfloor\frac{6s^2+4s-2}{5s-1}\right\rfloor+1.
$$
Thus the ratio $R(3;2s,s)/s$ has limsup four but liminf at most $12/5$. A [bipartite approximation argument](stability.md) improves the liminf bound to $270/113$. In particular the asymptotic $(4+o(1))s$ in the sentence following Theorem 1.4 of the linked preprint cannot hold along all integers. The theorem itself and the infinitely many equality cases remain intact.

**Proof.** Consider any exact cover of $K_t$, $t\ge2$, by $r$ triangle-free graphs $G_j$ with multiplicity $s$ odd. In each triple of vertices the sum of the numbers of edges of the $G_j$ is $3s$, which is odd. Each graph contributes at most two edges, so at least one contributes exactly one.

In a triangle-free graph with degrees $d_v$, the number of triples with exactly one edge is
$$
 \sum_{uv\in E}(t-d_u-d_v)=t|E|-\sum_v d_v^2.
$$
Indeed the two endpoint neighborhoods of an edge are disjoint, and the third vertex must avoid their union. Summing over the cover and applying Cauchy–Schwarz to the $r$ degrees at each vertex gives
$$
 \binom t3\le ts\binom t2 - \frac{t s^2(t-1)^2}{r},
$$
since the degrees at each vertex sum to $s(t-1)$. Equivalently
$$
                    t-2\le 3s t - \frac{6s^2(t-1)}r .
$$
Putting $r=2s-1$ gives the first bound.

In an exact cover of $K_n$ with $2s$ graphs, some vertex in some graph has degree at least $(n-1)/2$ by averaging. Its neighborhood in that graph is independent. The other $2s-1$ graphs thus give an exact cover of this neighborhood with multiplicity $s$. The first bound proves the second.

For completeness, when $2s=2^k$ the $2^k$ truth-table coordinates of the affine functions on $\mathbb F_2^k$ give $2s$ cuts of a complete graph on the $2^{k+1}=4s$ functions. Distinct functions differ in at least $2^{k-1}=s$ coordinates. This is the standard Hadamard construction giving the matching subsequence for the limsup. Together with the cited upper bound this proves the ratio claims.

For a lower bound above the binary code maximum when $r=2s-1$, see the [five-cycle construction](SEPARATION.md).

## Scope and prior checks

This addresses a subfamily of Stein's question. It does not determine the sharp constant for odd $s$ or resolve the full parameter problem. The [2023 preprint, version 2](https://arxiv.org/abs/2305.14132v2) is the source for the sentence about the asymptotic, and we have not checked whether the [journal version](https://doi.org/10.1109/TIT.2023.3327846) repeats it. The restriction to an independent color class is also used in their proof. The parity count concerns arbitrary triangle-free covers, which need not arise from binary codes.

Checks included both project collections, [set-coloring Ramsey numbers via codes](https://arxiv.org/abs/2206.11371), the cited 2023 preprint, [On the set-coloring Ramsey numbers of graphs](https://arxiv.org/abs/2505.20652), and searches of zbMATH, GitHub README results, Zenodo and DataCite for set-coloring Ramsey numbers, triangle covers and the zero-rate threshold. No matching odd-multiplicity bound surfaced. The searches are incomplete. No late-2026 paper or recent thesis is used as input.
