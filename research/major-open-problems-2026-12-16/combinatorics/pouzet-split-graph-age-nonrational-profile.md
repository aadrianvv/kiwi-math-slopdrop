# An undirected graph age with a genuinely nonrational profile

There is a four-row multichainable **simple undirected graph**, without any unary names, whose ordinary unlabeled profile has the asymptotic
\[
  \phi(n)=\frac{(2+\sqrt 2)^n}{4n}+O(\beta^n)
  \qquad\text{for some }1<\beta<2+\sqrt2.
\]
In particular its profile generating function is not rational. This gives a negative answer to the rationality clause of [Pouzet, *The Profile of Relations*, Problem 7 (2007), PDF p. 9](https://arxiv.org/pdf/math/0703211#page=9) even for an undirected graph age of finite lettericity. It concerns the exponential regime only, and is consistent with the separate positive polynomial-profile theorem.

The distinction from earlier work matters. [Brouwer's 1980 report on locally transitive tournaments](https://ir.cwi.nl/pub/6805/6805D.pdf#page=8) already identified those directed graphs with cyclic binary shift registers with sign reversal across the cut, giving a prior directed nonrational example at the level of its age profile. Our result is the undirected split-graph construction, intrinsic recovery up to twisted dihedral symmetry, and the exact leading coefficient for that ordinary graph profile. The encoding is in the general framework of [Petkovšek's letter graphs](https://doi.org/10.1016/S0012-365X(01)00094-2); no general rationality claim about letter graphs is used. Focused searches on the exact simple-graph scope and switch-equivalent chain matrices did not locate this enumeration or the undirected counterexample.

## 1. Four letters, no marks in the graph

Use letters \(A_0,A_1,B_0,B_1\) and finite words in them. Vertices of role \(A\) form a clique, and vertices of role \(B\) an independent set. For an \(A\)-vertex \(a\) and a \(B\)-vertex \(b\), with bits \(s_a,s_b\), the edge indicator is
\[
 {\bf1}_{a<b}\ \mathbin{\oplus}\ s_a\ \mathbin{\oplus}\ s_b,
\]
where \(<\) denotes their word order and \(\oplus\) addition modulo two. In particular switching all signs preserves the graph. The graph on \(\{A_0,A_1,B_0,B_1\}\times\mathbb Q\) obtained by sorting first by rational coordinate and then by a fixed row order has exactly these finite graphs as its age. Any word can be placed in distinct levels, and any finite selection yields a word after sorting. Every local order isomorphism of \(\mathbb Q\) preserves the rule diagonally, so the graph is multichainable without a finite exception set.

Moving a word prefix to the end and flipping all its signs preserves the graph: each pair crossing the cut reverses order and toggles exactly one sign, and all other pairs keep the rule. Positions within a contiguous run of one role may be permuted without changing adjacencies, keeping the signs attached to the vertices. Therefore every graph using both roles has an encoding by alternating nonempty blocks
\[
    A_1B_1A_2B_2\cdots A_kB_k,\qquad k\ge1,
\]
where each block is a pair of nonnegative sign counts, not both zero. Rotate to a boundary from a \(B\)-run to an \(A\)-run before doing this. The graphs with just one role are the complete and empty graphs.

Write \(C^*\) for a block with its sign counts exchanged. On these encodings the transformations
\[
 \begin{split}
 T(A_1,B_1,\ldots,A_k,B_k)&=(A_2,B_2,\ldots,A_k,B_k,A_1^*,B_1^*),\\
 R(A_1,B_1,\ldots,A_k,B_k)&=(A_1,B_k,A_k^*,B_{k-1},A_{k-1}^*,\ldots,A_2^*,B_1)
 \end{split}
\]
preserve the unmarked graph. For \(R\), reverse the whole word and flip all \(B\)-bits, then move everything before the terminal \(A_1\) to the end and flip those moved bits. This keeps \(A_1\) and the \(B\)-bits, while flipping the other \(A\)-bits. These operations obey \(T^{2k}=R^2=1\) and \(RTR=T^{-1}\), by the displayed formulas; \(T^k\) is global sign reversal. Thus the abstract dihedral group of order \(4k\) acts (faithfulness is not needed).

## 2. On uniquely split graphs these are all coincidences

Assume the partition of the graph into a clique \(A\) and an independent set \(B\) is unique. Compare two encodings of the same graph by identifying their vertices along an isomorphism. The roles now agree. Pick a vertex \(v\) in the first \(A\)-block of the first encoding. In the other encoding apply a power of \(T\) so its block of \(v\) also comes first. Inside the first block put \(v\) first, and normalize its sign to zero using \(T^k\) if necessary. Neither normalization changes the encoding other than by the stated group.

Now the signs of \(B\)-vertices are read from \(v\): \(s_b=1\oplus{\bf1}_{vb\in E}\). Toggle the corresponding columns of the cross adjacency matrix. The resulting row at \(a\) is the indicator of the \(B\)-vertices later than \(a\) if \(s_a=0\), and the indicator of the earlier ones if \(s_a=1\). Its nonconstant rows therefore give unordered splits of \(B\) into an initial and a final segment. Two vertices of \(B\) lie on the same side of all splits if and only if they belong to the same \(B\)-block: each consecutive boundary between two \(B\)-blocks has a nonempty \(A\)-block giving that cut. The number of distinct splits separating two of these equivalence classes is their distance in the path of \(B\)-blocks. Consequently the path and its order up to reversal are intrinsic.

Given one orientation of this path, each nonconstant row specifies the intervening \(A\)-block and whether its bit is zero or one (suffix or prefix). The constant rows belong exactly to the first \(A\)-block, since the encoding ends with \(B\); constants one and zero correspond respectively to bits zero and one there. The \(B\)-sign counts were already read from \(v\). Thus the encoding is fixed by the choice of path orientation. Reversing the orientation is precisely \(R\), which fixes \(v\)'s position up to the harmless order within its block and fixes its bit. This proves that encodings of uniquely split graphs coincide exactly modulo \(T,R\), including the one-block-pair case.

Call a block rich if it contains at least two of each bit. If there is a rich \(A\)-block and a rich \(B\)-block, the split partition is unique: each \(A\)-vertex has at least two neighbors in the rich \(B\)-block and each \(B\)-vertex has at least two nonneighbors in the rich \(A\)-block, since each compared vertex lies entirely before or after that block. In a second split partition at most one original \(B\)-vertex could move to the clique. Hence no \(A\)-vertex can move out (it would retain at least one neighbor in the independent set); then no \(B\)-vertex can move into the clique. Richness of both roles is preserved by \(T,R\).

## 3. Exact leading asymptotic from twisted dihedral orbits

The size-generating series of a single nonempty sign-count block is
\[
   U(z)=\sum_{m\ge1}(m+1)z^m=(1-z)^{-2}-1 .
\]
Let \(\rho=1-1/\sqrt2\), the positive solution of \(U(\rho)=1\). The series of non-rich blocks is \(V(z)=U(z)-z^4/(1-z)^2\); hence \(V(\rho)U(\rho)<1\). Alternating encodings with no rich block of one of their roles are bounded by twice the coefficients of \(\sum_{k\ge1}(VU)^k\). Choose \(q\) with \(\rho<q<\sqrt\rho\) so close to \(\rho\) that \(V(q)U(q)<1\). Nonnegativity bounds the number of these bad encodings by \(O(q^{-n})\). By §2 the count of all dihedral orbits differs from the graph profile by at most this number plus the two one-role graphs.

For fixed \(k\) apply Burnside by total vertex size. The identity contributes \([z^n]U(z)^{2k}/(4k)\). Every nonidentity rotation \(T^j\) with \(j\not\equiv0\bmod k\) has all pair-index cycles of a common length \(\ell\ge2\). Once an \(A,B\) block pair is assigned at one position in a cycle all the others are forced (possibly with sign flips). Thus for \(g=k/\ell\) these fixed encodings are bounded by the coefficients of \(U(z^\ell)^{2g}\). At \(q\), this is at most 1, since \(U(q^2)<1\). The one nonidentity rotation fixing the indices is \(T^k\), for which every block has equal bit counts; its single-block series \(z^2/(1-z^2)\) is less than 1 at \(q\). Finally a reflection \(T^jR\) has at most two fixed positions in each role, because the two index maps are of the form \(i\mapsto c-i\) modulo \(k\). All others are in 2-cycles. A fixed sequence is determined by one block per cycle and uses that block's size twice on a 2-cycle. Thus its fixed-count generating series at \(q\) is bounded by \(\max(1,U(q)^4)\), using \(U(q^2)<1\); any bit constraints only decrease the bound. All these nonidentity terms together are \(O(n^2q^{-n})\), since \(2k\le n\).

Summing the identity terms over \(k\) gives \(-\tfrac14\log(1-U(z)^2)\). Since
\[
 1-U(z)^2=\frac{(1-z/\rho)(1-z/\rho')}{(1-z)^4},
 \qquad \rho'=1+1/\sqrt2,
\]
its coefficient at \(n\ge1\) is \((\rho^{-n}+(\rho')^{-n}-4)/(4n)\). Absorb the exponentially smaller errors by choosing any \(\eta\in(\rho,q)\); thus \(\beta=\eta^{-1}<\rho^{-1}=2+\sqrt2\) works in the asserted asymptotic. It gives a logarithmic singularity at \(z=\rho\) with an analytic remainder on a larger disk. A rational function has only poles or removable singularities, not a logarithmic singularity there.