# Cameron's common-level rooted-tree growth inequality

Let \(f(k,n)\) be the number of isomorphism classes of rooted, non-plane trees with \(n\) leaves, every leaf at distance \(k\) from the root. Then for all integers \(k,n\ge1\),
\[
\frac{f(k+1,n)}{f(k,n)}\ge 1+\frac{n-1}{k}.
\tag{1}
\]
The inequality is strict for every \(k\ge1\) if \(n\ge4\), and an equality for all \(k\) if \(n\le3\). For each fixed \(n\), \(n-1\) is the sharp first-order coefficient as \(k\to\infty\).

This answers the second, quantitative question in [Peter J. Cameron's old problem list, Problem 2](https://cameroncounts.github.io/web/QM/oldprob.html) ([author's PDF, p. 1](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/oldprob.pdf#page=1)). The list credits Peter Johnson with the first, fixed-\(k\) divergence statement, proved in Cameron, [*On the probability of connectedness*, Discrete Mathematics 167–168 (1997), Theorem 2.7](https://doi.org/10.1016/S0012-365X(96)00226-9), using insertion of a level at a vertex with many children and the integer partition function. The 1997 theorem is not the quantitative question; the posting date of the latter is not established here. The proof below uses a tagged rank-by-rank version of level insertion. Searches for the quantitative inequality, the exact question and depth-partition terminology did not locate an earlier exact answer.

## 1. An orbit-multichain inequality

Let \(P\) be any finite bounded graded poset, with least and greatest elements \(\hat0,\hat1\) and rank difference \(d\). Let a group \(G\) act by order automorphisms. Define \(c_j\) as the number of \(G\)-orbits of strict chains
\[
\hat0=x_0<x_1<\dots<x_j=\hat1,
\]
and \(F(k)\) as the number of \(G\)-orbits of weak chains of \(k\) steps with the same endpoints. For \(d=0\) there is just one chain of every weak length, so suppose \(d>0\), with \(c_0=c_{d+1}=0\). Repetitions in the weak chain are encoded precisely by the set of the \(j\) indices at which a strict increase occurs. This set is invariant under \(G\), and deletion of repeated terms and repetition at the prescribed places are mutually inverse on orbits. Thus
\[
F(k)=\sum_{j=0}^d c_j\binom{k}{j}.                                         \tag{2}
\]

Take the \(j c_{j+1}\) orbits of strict chains of \(j+1\) steps with one of their \(j\) internal positions tagged. Deleting the tagged element is a well-defined map to the \(c_j\) chain orbits. For a representative of any target orbit and any gap \((x_{\ell-1},x_\ell)\), all ranks strictly between the endpoint ranks occur along a saturated chain in that interval. Insert an element of each such rank and tag position \(\ell\). For different gaps the tags differ, and for different ranks in the same gap the rank of the tagged element differs, so these give distinct tagged orbits. In total each target has at least
\(\sum_\ell(\operatorname{rk}x_\ell-\operatorname{rk}x_{\ell-1}-1)=d-j\)
tagged preimages. Therefore
\[
j c_{j+1}\ge(d-j)c_j\qquad(1\le j\le d).                                  \tag{3}
\]
Pascal's identity and \(k\binom{k}{i} = i\binom{k}{i}+(i+1)\binom{k}{i+1}\) yield
\[
 k F(k+1)-(k+d)F(k)
 =\sum_{j=0}^d \big[jc_{j+1}-(d-j)c_j\big]\binom{k}{j}\ge0.                \tag{4}
\]
In particular \(F(k)/\binom{k+d-1}{d}\) is nondecreasing for \(k\ge1\). The proof gives nonnegativity in the binomial-coefficient basis, not just at integer \(k\).

## 2. The rooted trees and equality

Label the leaves temporarily by \([n]\). At each height, split the leaf set into the nonempty descendant sets of the vertices at that height. This is a weak chain in the partition lattice, directed from its one-block partition to its singleton partition. Conversely, from each partition level create one vertex per block and direct from a block to its subblocks at the next level. Even when two consecutive partitions coincide there is a distinct unary step, so the constructions invert one another. Relabeling the leaves is exactly the action of \(S_n\), and rooted-tree isomorphism is precisely being in the same orbit. The partition lattice in this order has rank equal to the number of blocks minus one. Thus \(f(k,n)=F(k)\) and \(d=n-1\), proving (1) by (4).

For \(n\ge2\), \(c_1=1\); for \(n\ge3\), \(c_2=p(n)-2\), since the single internal partition is determined up to \(S_n\) by its multiset of block sizes, excluding the two endpoint partitions. The coefficient of \(\binom{k}{1}\) in (4) is therefore \(p(n)-n>0\) when \(n\ge4\): there is a partition \((n-\ell+1,1,\ldots,1)\) of each length \(\ell\), and \(2+2+1+\dots+1\) is an additional partition. The cases \(n=1,2,3\) give \(f(k,n)=1,k,\binom{k+1}{2}\), respectively. Finally \(c_d>0\) by existence of a saturated chain, so (2) is a polynomial of degree \(d\) in \(k\), and \(f(k+1,n)/f(k,n)=1+d/k+O_n(k^{-2})\). This proves sharpness of the first-order coefficient.
