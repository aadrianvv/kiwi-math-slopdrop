# Regular spanning-tree spectra: Hamilton-cycle and perfect-matching deletions

Companion to the [growing-regular-degree theorem](REGULAR.md), using its parameters and two-factor decoding. It is separate from the [construction for unrestricted dense hosts](PROOF.md).

**Theorem.** Let $0\le d<n$, $nd$ even and $h=\min(d,n-1-d)\to\infty$. For every sufficiently large admissible pair there is a single simple $(d+2)$-regular graph $H$ on $n$ vertices such that
\[
 \log|\{\tau(H-E(C)): C\ \text{a Hamilton cycle of }H,\ H-E(C)\ \text{connected}\}|
 \ge (n/9)\log h-O(n\log\log h).
\]
For even $n$ there is also a single simple $(d+1)$-regular host, generally different, for which deleting only perfect matchings and retaining connected outcomes gives a log-count of at least $(n/18)\log h-O(n\log\log h)$.

The parity conditions are necessary: a cycle removes $n$ edges and a perfect matching removes $n/2$; the host degrees have even total because $nd$ is even and, in the second case, $n$ is even. The degree bounds $d+2\le n-1$ and $d+1\le n-1$ hold for large $h$ (requiring $h\ge2$ and $h\ge1$ respectively). The constructions work at odd $n$ in the cycle case, where $d$ must be even. When $d$ is close to $n-1$ the proof still has $h\to\infty$ available for completing the complement. No assertion for bounded $h$ is made.

## 1. Arrange that the variable edges are deleted, not added

As in the core proof, the graph $R$ has degree $h$ and we use $G=R$ for $d=h$, or $G=\overline R$ otherwise. Write $\mathcal P$ for the union of the three paths on primary vertices, consisting of the equal-coordinate matchings in the chosen order. Their fixed endpoint triples are denoted by $U,V$.

When $d>h$ keep the construction of the core. In $G$ the edges of $\mathcal P$ are absent, and restoring them makes the graph independent of the chosen word. When $d=h$, change only the primary-to-primary links. Start with complete joins on all pairs of primary triples within each block, and on the fixed boundary pair from the last triple of one block to the first of the next. Delete the equal-coordinate matchings of $\mathcal P$. This again makes $G+E(\mathcal P)$ independent of the word. In this case each consecutive pair acts by $-1$ instead of $+1$ on both zero-sum directions, because its matching has been removed from a complete join. The other such pairs act by zero. Thus only the sign of the path off-diagonal changes in the core proof, leaving the continuant recurrence, the marker computation and decoding intact. Every triple still has word-independent internal degree $e_i=O(m)$ at each vertex. The existing forbidden set for complete-join completion already excludes all these potential path pairs.

Everything up through spare-to-triple assignment goes through exactly as in the core. Perform the round-robin assignment listing the non-primary triples first. We will specify some extra joins or forbidden pairs before taking the final factor.

## 2. Enough fixed connector edges can be chosen outside the output graph

Write $\mathcal W$ for the $N-M=(2/9+o(1))n$ non-primary triples, including the markers and any unused triples. Let $J$ be the core proof's allowed graph on triples for complete joins, so each triple has only $O(m+1)$ excluded partners. The following two observations let us choose connector edges definitely absent from $G$.

**Spare incidences.** Each spare can be assigned two fresh triples of $\mathcal W$, all these choices disjoint, such that the spare has no neighbors in the assigned triples in $G$. For $d=h$ this follows greedily: any spare is attached in $R$ to at most $h/3$ triples, so at least $|\mathcal W|-h/3\ge(1/18-o(1))n$ triples of $\mathcal W$ are available and $s=o(n)$. For $d>h$ we need attachments in $R$. The core bounds give $24\le z_i\le 40$ for all large $h$. The contiguous first part of the round-robin list gives every spare at least $\lfloor24|\mathcal W|/s\rfloor=\Omega(h)$ neighbors among these triples, each of which is incident to at most 40 spares. Every subset of spares therefore has at least twice its size in neighboring triples for sufficiently large $h$. Hall's theorem applied to two copies of each spare gives the claimed choices.

**Prescribed ordinary edges.** Between vertices of distinct triples related in $J$, we can prescribe any collection of extra edges to be absent from $G$, provided the collection has bounded maximum degree. For $d=h$ forbid the corresponding triple pairs in $J$. For $d>h$ first put complete joins on those pairs in $R$, then remove those pairs from $J$ and subtract their degree sequence from $f$. Each triple then loses only a bounded number of allowed partners and the prescribed degrees change by $O(1)$, since a triple contains three vertices. The sum of prescribed degrees remains even. The dense completion lemma still applies with $p=h/3$ and $b=O(m+1)=o(p)$. Additional complete joins have zero adjacency on both contrast spaces. Thus the completion still gives the required connected $R$ and does not affect decoding.

## 3. Hamilton cycles

For every spare make a three-vertex path through it, choosing one endpoint in each of its two assigned triples. Regard each such path as a unit that can be used in either orientation. The other vertices of $\mathcal W$ are singleton units. Add six singleton terminals $U_i,V_i$ ($i=1,2,3$). Declare two units compatible if every pair of their exposed ends lies in distinct triples forming an allowed pair in $J$; a singleton has only one exposed end. There are $\Theta(n)$ units and every unit is incompatible with $O(m+1)=o(n)$ others. Indeed each unit has at most two exposed ends, each triple supplies at most three ends, and $J$ omits only $O(m+1)$ partners per triple.

Use two different singleton units of $\mathcal W$ as intermediaries for $V_1$ to $U_2$ and $V_2$ to $U_3$, compatible with both ends in each case. There are linearly many singleton choices because $s=o(n)$. On the remaining units including $V_3,U_1$, take a path in the compatibility graph from $V_3$ to $U_1$ visiting them all. Here is an elementary justification: if there are $l$ units left and each misses at most $b'=o(l)$ others, start a path from the first terminal, reserving the last, extending greedily until it has $\lfloor l/3\rfloor$ vertices. Use a fresh common neighbor to reach the reserved terminal. Any unused vertex now has both ends of some path edge as neighbors, since at most $2b'$ path edges meet its nonneighbors. Insert it on that edge and repeat.

Expand the units in any orientation. All internal spare edges are already absent from $G$, and all edges between units can be prescribed absent by Section 2 since their maximum degree is at most two. Write $Q$ for the fixed connector paths just obtained. Complete $R$ once with these constraints. Then $\mathcal P\cup Q$ is a Hamilton cycle for every order, by following the three primary paths from $U_i$ to $V_i$ cyclically. The graph $H=G+E(\mathcal P)+E(Q)$ is fixed, simple and $(d+2)$-regular. The count follows without any restriction on the core word family.

## 4. Perfect matchings

Suppose now $n$ is even. As $m$ is a power of two tending to infinity, it is even. Group the slots of each block into adjacent ordered pairs. Start with any assignment and fix both labels in every pair containing a bad label as well as the first and last pairs in the block. Permute the other whole ordered pairs, preserving their internal order. The number of movable pairs is $g'=m/2-O(m/\log h)-O(1)$. At most $\prod_\ell a_\ell!$ assignments can have a given sequence of unordered eigenvalue pairs, since this bound holds even among all permutations of individual labels. Thus there are at least
\[
 g'!/\prod_\ell a_\ell!\ \ge\ \exp((m/2)\log m-O(m))
\]
words per block. Choose one assignment per word. All within-pair matchings of triples are fixed.

Let $\mathcal M$ consist of the equal-coordinate links between successive ordered pairs in the word, including links across block boundaries. These edges form a matching covering every primary vertex except the six vertices of $U,V$. Restoring $\mathcal M$ removes every variable deletion. To complete it, match each spare to one vertex of one of its assigned triples, using distinct vertices. The remaining unmatched vertices, all in $\mathcal W$ or $U,V$, form a set of even cardinality $\Theta(n)$. Their allowed graph given by distinct triples related in $J$ misses only $O(m+1)=o(n)$ neighbors per vertex, so it has a perfect matching. For instance, split the set into equal parts; across that split every vertex has more than half the opposite part as neighbors, which implies Hall's criterion. Prescribe the chosen matching edges absent from $G$ as above. Write $Q'$ for this fixed matching including the spare edges.

Completing $R$ under those constraints gives a fixed host $H'=G+E(\mathcal M)+E(Q')$, simple and $(d+1)$-regular. The deleted edges $\mathcal M\cup Q'$ are a perfect matching. Applying exactly the same factor decoding and divisor cost to the restricted family gives the claimed log-count.

## Reproducibility

Run `python3 check-host.py` with NumPy, SciPy and SymPy. The replay checks the fixed-host, cycle or matching, regularity and decoding assertions at explicit small parameter choices. The optimizer only proposes a factor; the edges and degrees are checked exactly. The spanning-tree computations use modular elimination and exact integer reconstruction with independent modular checks.
