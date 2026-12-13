# Computing symmetric Kronecker coefficients is #P-hard

*Companion to [“Concise symmetric Kronecker coefficients”](PROOF.md), 13 December 2026. For independent review.*

**Theorem.** Computing $g(\lambda,\lambda,\lambda)$ for a partition $\lambda$ given in unary is $\#\mathsf P$-hard under polynomial-time Turing reductions. Hardness already holds for the one-dimensional label spaces of the companion's graph construction.

More precisely, for a loopless two-connected plane graph $X$ with $m$ edges one can construct in deterministic polynomial time a partition $\lambda$ with $|\lambda|=O(m^3)$ such that
$$
g(\lambda,\lambda,\lambda)=1+3T(X;4,4),
\tag{1}
$$
where $T$ is the Tutte polynomial. The two-vertex graph with at least two parallel edges is allowed. No membership conclusion for general symmetric Kronecker coefficients, nor any hardness of their vanishing test, is asserted.

## 1. From a plane graph to an edge-coloring count

Take the medial graph $M$ of $X$. Its vertices are the edges of $X$, and the corners at each vertex of $X$ join consecutive incident edges in cyclic order. Thus $M$ is loopless and four-regular, allowing parallel edges. It has no cut of size less than four: in any proper nonempty partition of $E(X)$, each vertex incident with both parts contributes at least two transitions in its cyclic list. At least two vertices meet both parts, because $X$ is connected and has no cut vertex.

Replace every vertex of $M$ by a square, with its four incident half-edges attached to distinct corners in cyclic order. The resulting plane graph $G$ is simple and cubic. It is bipartite, since every face is a square or has twice the boundary length of an old face. Explicitly, orient every medial edge with the face around an original vertex on its left. Those faces alternate with faces coming from the original faces of $X$, so the four ports at each medial vertex alternate incoming and outgoing. Each square edge and each external edge joins opposite port types. Every cut of size at most three splits at most one square, since splitting a square costs at least two edges. If no square is split, a nonempty proper cut would contradict the cut bound on $M$. If one is split, at most one external edge crosses. In case both sides contain intact squares, moving the minority of the split square to its majority side (either choice in a tie) gives a nontrivial cut in $M$ of size at most $1+2=3$. Hence one side lies in a single square, and, by inspection of its external and square edges, must be a singleton. This proves the cut condition required in Lemma 2 of the companion.

Let $C(G)$ count proper edge colorings by three labeled colors. Fix four external colors on a square. Each color occurs an even number of times externally, since at the four vertices it occurs once per vertex and internal edges count twice. Four equal colors permit two alternating completions. Two consecutive equal pairs of different colors permit one completion: the two internal edges between different external colors must use the third color, forcing the other two. Alternating distinct colors permit none. Thus the square's count is the sum of the two noncrossing pairings of its four half-edges, with each pairing requiring equal colors at its paired ends.

This is the medial-graph signature of Cai, Guo and Williams [2, Lemma 4.6 in the preprint]. For completeness, summing over the pairing choices amounts to choosing a spanning subgraph $(V(X),A)$: take small vertex disks and add the edge bands exactly for $A$. Its boundary follows the medial pairings, one resolution for each absent edge and the other for each present edge. Each boundary circuit can be colored independently in three ways. By Euler characteristic the number of boundary circuits is $2c(A)-|V(X)|+|A|$, where $c(A)$ counts connected components including isolated vertices. Consequently
$$
C(G)=\sum_{A\subseteq E(X)}3^{2c(A)-|V(X)|+|A|}
=3T(X;4,4).
$$

## 2. From edge colorings to the diagonal coefficient

Apply the companion's Lemmas 1 and 2 with this single graph component. In detail, delete a left vertex, use one label per remaining edge with the star relations, and include label zero. All spaces are one-dimensional; the target at an edge is $(2)$ and at zero is $(1)$. The zero triple contributes one inactive choice, and the active choices are exactly the $C(G)$ proper edge colorings. This proves (1).

The generic labels here can be made deterministic with polynomial bit length. In the graph after deletion, fix a spanning tree and use the standard fundamental cycle basis of circulations for the orientation from left to right. Each basis vector has entries $0,\pm1$. Take their linear combination with coefficients $10^j$ for distinct consecutive nonnegative $j$. For any forbidden relation (a zero label, a difference of two labels, or a zero-sum triple with repetitions), the resulting value is a sum of powers of ten with integral coefficients of magnitude at most three. It vanishes only if every coefficient vanishes, by reduction modulo ten and induction. Hence only the forced equations hold. Sorting labels and counting strictly negative triples as in Lemma 1 gives the partition explicitly, with polynomial-bit arithmetic and $O(m^3)$ boxes.

By Vertigan's classification [1], computing $T(X;4,4)$ on planar graphs is $\#\mathsf P$-hard. It suffices to evaluate it on the blocks used above: loops and bridges each supply a factor four at this point, isolated vertices contribute one, and disjoint unions and one-vertex sums multiply Tutte polynomials, as follows directly from the rank expansion. Block decomposition and planar embedding are polynomial time. This completes the Turing reduction. $\square$

## Replay

The companion [script `verify-symmetric-kronecker-hardness.py`](verify-symmetric-kronecker-hardness.py) independently checks port parity and the coloring count against the rank expansion for 176 sphere rotation systems on 15 small graph cases. For the first embedding of each graph it enumerates all deletions of one, two or three edges to check the required cut property.

## References

1. D. Vertigan, [*The computational complexity of Tutte invariants for planar graphs*](https://doi.org/10.1137/S0097539704446797), SIAM Journal on Computing (2005).
2. J.-Y. Cai, H. Guo and T. Williams, [*The complexity of counting edge colorings and a dichotomy for some higher domain Holant problems*](https://doi.org/10.1186/s40687-016-0067-8), Research in the Mathematical Sciences (2016). [Preprint, Lemma 4.6](https://arxiv.org/pdf/1404.4020#page=13).

