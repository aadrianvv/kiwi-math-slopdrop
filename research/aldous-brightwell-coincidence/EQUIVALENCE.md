# Maximum coincidence and simultaneous antichains have the same leading size

Research manuscript. Let \(X_n\) be the largest subset on which two independent labelled random two-dimensional orders on \([n]\) agree, and \(Z_n\) the largest subset that is an antichain in both, using the **same** two orders. These are the variables in [Aldous–Brightwell's 2001 Conjecture 1 and Subproblem 3](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=5); see also [Aldous's current problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures.html).

**Theorem.** There are absolute constants \(c,C>0\) such that for all sufficiently large \(n\),
\[
 0\le \mathbb EX_n-\mathbb EZ_n\le C\frac{n^{1/3}}{\log n},
 \qquad
 \Pr\!\left\{X_n-Z_n>C\frac{n^{1/3}}{\log n}\right\}
       \le C e^{-c n^{1/5}}. \tag{1}
\]
Consequently the existence of the limiting normalized expected maximum, and its value if it exists, are identical for the conjecture and the antichain subproblem. On any subsequence where one normalized expectation converges, both normalized random variables converge to the same value in probability. The theorem does not assert existence of this limit.

The combinatorial decomposition used below is the known type-A inversion-set classification of [Dewji et al., Theorem 1.10](https://arxiv.org/pdf/1110.5880#page=5). The new step is to use the factorial cost of its small quotients uniformly over **all** coincidence witnesses, followed by volume packing for the remaining pure parts. In particular, no presumed typical structure of a maximum witness is used. The [factorial collision asymptotic](COLLISION.md) is not an input to (1).

## 1. Balanced orders and decomposition cost

Represent the \(n\) labels by iid uniform points with four coordinates in \([0,1]^4\); the first and second coordinate pairs give the two orders. For checking coincidence, reverse the third and fourth coordinates. A subset is a coincidence witness if and only if at each pair of its labels precisely two of the resulting four total orders give each orientation. Indeed an original comparable pair must have the same two increasing or two decreasing comparisons in both pairs of orders, and an incomparable pair must have one of each in both.

Index any fixed witness by its first-coordinate order. For every edge \(i<j\) among the witness labels, color it by the unique one of coordinates 2, 3, 4 that agrees with coordinate 1 at this edge. These are the three named colors. The necessary and sufficient condition for the three recovered rankings to be transitive is
\[
                         c(i,k)\in\{c(i,j),c(j,k)\}\quad(i<j<k).
\]
Equivalently the color classes partition the pairs into inversion sets if the three recovered orders are reversed. In particular a subset of a coincidence witness using at most two colors has both order pairs reversed in one of the three pairings of the four transformed coordinates: coordinate 1 is opposite the absent color, and the remaining two coordinates are opposite each other. Call this a pure subset for the prescribed pairing. Every fixed pairing has the same random-sample optimum law as \(Z_n\), by exchangeability of the independent coordinate arrays. Reversing both coordinates in the second original pair preserves its antichains.

The known substitution decomposition expresses a transitive coloring as an ordered rooted tree with \(m\) leaves and no unary internal vertex. Children of an internal node are blocks, contiguous in the first order, with one color on all edges between any two prescribed children. The quotient uses either one color or a pair of colors and a simple permutation. The same applies recursively inside each child with the original three colors still available. This is the type-A specialization of Dewji et al.; a direct verification of the decomposition is given in §2 of COLLISION.md. For the argument here only existence of such a tree is needed. There are at most \(6 k!\) choices for a quotient of arity \(k\), including the possible monochrome case: after a two-color palette is named, any quotient coloring determines a permutation's inversion set. Constancy of the colors between two children also gives their simultaneous contiguity in each coordinate ranking restricted to their parent. Inductively the leaf set of every node is an interval in **all four** rankings of the whole witness. More explicitly, since a child is already an interval in coordinate 1, any outside witness label in its parent has the same coordinate 1 orientation toward all labels in the child; the constant color then forces a fixed orientation in each other coordinate as well.

Fix \(a=1/24\). For a tree on \(m\) leaves write \(\ell_v=k_v-1\) for an internal node with \(k_v\) children. Then \(\sum_v\ell_v=m-1\). Call a node small if \(\ell_v\le m n^{-a}\), and let \(p=\sum_{v\ {\rm small}}\ell_v\). This threshold depends on the full witness size and the ambient \(n\), not on each subtree's size. There are at most \(n^a\) other, large, nodes. Since \(k_v!=(\ell_v+1)\ell_v!\le2^{\ell_v}\ell_v!\),
\[
                \prod_v k_v!\le 2^{m-1}m^{m-1}n^{-ap}
                                  \le (2e)^m m!\,n^{-ap}. \tag{2}
\]
Here the factorial of a small degree excess is bounded by \((m n^{-a})^{\ell_v}\), and all others by \(m^{\ell_v}\). The total number of ordered rooted tree shapes with \(m\) leaves and no unary internal nodes is at most \(C_0^m\): each such tree has at most \(2m-1\) vertices and the number of plane trees on \(j\) vertices is at most \(4^{j-1}\).

For a fixed \(m\)-subset, condition on the first ranking. The other three reversed or unreversed rankings remain independent uniform permutations. The tree, its quotient labels, and the order of its leaves along the fixed first ranking uniquely specify their triple. Thus (2) bounds the probability that the subset has a coincidence decomposition with \(p\ge P\) by \(C_1^m n^{-aP}/(m!)^2\). Counting all decompositions only overcounts. Sum over all nonempty subsets:
\[
 \Pr\{\text{some witness has a decomposition with }p\ge P\}
    \le n^{-aP}\sum_{m=1}^n\frac{(C_1 n)^m}{(m!)^3}
    \le \exp\big(3 (C_1n)^{1/3}-aP\log n\big).  \tag{3}
\]
The last inequality bounds the diagonal terms by the full cube of the exponential series. Choose \(P=D n^{1/3}/\log n\) for sufficiently large fixed \(D\). Except for a probability \(\exp(-\Omega(n^{1/3}))\), every witness admits the above decomposition with \(p\le P\); indeed all these decompositions then obey the bound.

## 2. The packing regions of the large quotients

Fix any witness and choose one of its decompositions. Consider the forest of large nodes, connecting each nonmaximal large node to its nearest large ancestor. For a large node \(v\), take one representative label from each of its original children that contains no large node, counting the child itself. This is a pure subset: all comparisons among the representatives are from that node's quotient, which uses at most two colors. The number of excluded children is at most the number of children of \(v\) in the large-node forest, since each excluded child contains at least one nearest large descendant. In particular if \(s_v\) is the number of selected representatives,
\[
            m-1=\sum_v\ell_v\le p+\sum_{v\ {\rm large}}s_v. \tag{4}
\]
For this inequality, sum \(s_v\ge k_v-\#\{\hbox{children of }v\hbox{ in the forest}\}\) and note that the number of forest edges is at most the number of its nodes. With no large node, (4) is the identity \(m-1=p\).

In coordinate \(i\in\{1,2,3,4\}\) let \(I_i(v)\) be the closed interval spanned by the witness labels at node \(v\), and put
\[
 J_i(v)=I_i(v)\setminus
          \bigcup_{\substack{w\ {\rm child\ of}\ v\\{\rm in\ the\ large\ forest}}}
                    I_i(w),\qquad
 R_v=J_1(v)\times J_2(v)\times J_3(v)\times J_4(v).
\]
Coordinates here may be taken after the prescribed reversals. Every representative counted in \(s_v\) lies in \(R_v\): intervals of disjoint subtrees contain no witness label of the other subtree, along every coordinate. For a fixed coordinate \(i\), the \(J_i(v)\) are pairwise disjoint. Incomparable nodes have disjoint coordinate intervals, while descendant intervals are removed at the first corresponding forest edge. Each \(J_i(v)\) is a union of at most \(1+\lceil n^a\rceil\) intervals. Writing \(u_v=|R_v|=\prod_i |J_i(v)|\) for Lebesgue volume, Hölder gives
\[
               \sum_v u_v^{1/4}\le
                 \prod_{i=1}^4\left(\sum_v |J_i(v)|\right)^{1/4}\le1. \tag{5}
\]
There is no assertion that the representatives chosen at different large nodes realize the **same** pure pairing in the original geometry.

## 3. Uniform pure optima and deterministic repacking

Let \(F_n(u)=\mathbb E Z_{N}\) for \(N\sim{\rm Bin}(n,u)\), where \(Z_0=0\), with fresh uniform coordinates conditional on \(N\). For a deterministic product region \(R\) and a prescribed pairing, the optimum restricted to \(R\) has expectation \(F_n(|R|)\). Given its sample count the points are uniform independently in the product region, and increasing quantile transformations in its four coordinates preserve the ordering, even if a coordinate factor is a union of disjoint intervals. For the empty-volume deterministic region the count is zero almost surely. Monotone coupling of binomial counts and deletion of individual labels give
\[
                     0\le F_n(u')-F_n(u)\le n(u'-u)
                                          \quad(0\le u\le u'\le1). \tag{6}
\]
A fixed \(m\)-subset is pure for the prescribed pairing with probability \(1/(m!)^2\), so
\(\Pr\{Z_n\ge m\}\le \binom nm/(m!)^2\).
Stirling's bound \(m!\ge(m/e)^m\) shows \(\mathbb E Z_n\le C_2 n^{1/3}\) uniformly; for \(m\ge 2e n^{1/3}\) that tail is at most \(2^{-3m}\).

We now prove a uniform high-probability bound valid for the sample-dependent regions from §2. A pure optimum in any deterministic region is a self-bounding function of the independent point vectors: deletion decrements are in \(\{0,1\}\), and only labels in a fixed optimum can have positive decrement. The sum of all decrements is therefore at most the optimum. The [Boucheron–Lugosi–Massart upper tail inequality](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/690/690-2335-1-PB.pdf#page=2) bounds deviations above its mean by \(t=n^{1/3-a}/\log n\) with probability at most
\(\exp[-c_2 n^{1/3-2a}/(\log n)^2]\) for large \(n\), since the mean is at most \(C_2 n^{1/3}\). Enclose each of the at most \(K=1+\lceil n^a\rceil\) coordinate intervals by grid intervals with endpoints on the \(1/n^2\) grid, and enclose any singleton by a grid interval if necessary. Each enlarged coordinate factor has length increase at most \(2K/n^2\). The product volume increases by at most \(8K/n^2\). There are \(\exp(O(K\log n))\) choices of enlarged grid regions; count endpoints and a list of at most \(K\) intervals in each of four coordinates. Use a union bound over those regions and the three pairings. Because \(a=1/24\), \(1/3-2a=1/4>a\); the resulting exceptional probability is at most \(C_3 e^{-c_3 n^{1/5}}\). On the complement, monotonicity in the region and (6) yield, simultaneously for every allowed product \(R\) and every pairing,
\[
               \text{pure optimum in }R\ \le F_n(|R|)+2t. \tag{7}
\]
The \(8K/n\) expected enlargement error is below \(t\) for sufficiently large \(n\).

The final deterministic comparison uses a fresh-sample construction only to compare expectations:
\[
           \sum_j F_n(u_j)\le F_n(1)=\mathbb E Z_n
                  \quad\text{whenever }\sum_j u_j^{1/4}\le1. \tag{8}
\]
To prove (8), choose disjoint consecutive intervals in \([0,1]\) of lengths \(u_j^{1/4}\) after discarding any zero lengths. For each \(j\) place its interval in coordinates 1 and 3 and its reflected interval in coordinates 2 and 4, making disjoint product cubes of volumes \(u_j\). Any two labels from different cubes are oppositely ordered in both pairs. Within each cube select a pure subset for the pairing \((1,2),(3,4)\). The union is an admissible simultaneous antichain. Marginally each cube contributes expected optimum \(F_n(u_j)\); independence between counts in different cubes is not required. This proves (8) even if the tuple \((u_j)\) is chosen later using another sample, because the inequality holds pointwise for every deterministic tuple. It does not use any asymptotic self-similarity assumption about \(F_n\).

## 4. Conclusion

Apply (4)–(8) to a maximum coincidence witness on the good events in (3) and (7):
\[
 X_n\le1+P+\sum_v\big(F_n(u_v)+2t\big)
          \le \mathbb E Z_n+ C_4\frac{n^{1/3}}{\log n}.
\]
The exceptional probability is at most \(C_5 e^{-c_5 n^{1/5}}\), uniformly over the choice of the optimum; since \(X_n\le n\), taking expectations proves the upper expectation difference in (1). The deterministic lower difference is immediate, because simultaneous antichains give coincidence. The self-bounding lower tail for \(Z_n\), again using mean \(O(n^{1/3})\), shows \(Z_n\ge\mathbb E Z_n-n^{1/3}/\log n\) outside probability \(\exp(-\Omega(n^{1/3}/(\log n)^2))\); combine it with the displayed inequality to finish (1). Self-bounding variance of \(Z_n\) is at most \(\mathbb E Z_n\), so \(n^{-1/3}(Z_n-\mathbb E Z_n)\to0\) in probability. This and (1) give the asserted subsequential equivalence. In the natural coupling by an infinite iid sequence, the quantitative tail for the difference is also summable. 

A targeted search under the exact Aldous–Brightwell title and model, its problem-page link, simultaneous antichains, and reversal-paired balanced quadruples found the earlier decomposition/enumerative results but no maximum/antichain equivalence. This is a bounded priority screen. The conclusion concerns iid four-coordinate orders, not randomly chosen unlabelled order types or arbitrary laws on permutations.
