# Exact face totals in pure simplicial complexes of codimension two

*Research draft, 13 December 2026. For independent review.*

Kaibel and Pfetsch ask whether one can verify in NP that a simplicial complex given by its facets has a specified **total** number of faces [1]. Their reduction for one entry of the $f$-vector does not by itself answer this decision question.

**Theorem.** Exact total-face verification is $\mathsf C_{=}\mathsf P$-complete under deterministic polynomial-time many-one reductions. This holds even for pure complexes of codimension two whose omitted pairs form a bipartite graph. It holds whether or not the empty face is counted.

In particular, membership in NP would imply $\mathsf{NP}=\mathsf{coNP}$, because $\mathsf{coNP}\subseteq\mathsf C_{=}\mathsf P$. This is a complexity classification, not an unconditional separation from NP.

The argument also shows that both exact verification and pairwise coincidence of the numbers of independent sets of bipartite graphs are $\mathsf C_{=}\mathsf P$-complete under many-one reductions. This is related to the non-PH result for coincidence on **planar** bipartite graphs in Chan and Pak [2, Theorem 1.4(2)] and their discussion of reduction strength in §6.18. We do not preserve planarity.

## 1. Combining signed counts into a single graph

Write $I(B)$ for the total number of independent sets in a bipartite graph $B$, including the empty set. All graphs come with a bipartition. We claim that for any polynomial-length list of such graphs and signed binary integer coefficients, one can construct a bipartite graph $H$ and a known integer $a$ in polynomial time such that

$$
I(H)=a+\sum_i c_i I(B_i). \tag{1}
$$

There are three ingredients.

**Negative terms.** Order the edges $e_1,\ldots,e_m$ of $B$. Each nonindependent vertex subset has a first edge $e_j=uv$ that it contains. The endpoints $u,v$ are selected, all of their neighbors in the earlier-edge graph $(V,\{e_1,\ldots,e_{j-1}\})$ are forbidden, and the remaining chosen vertices form any independent set of that earlier-edge graph induced on the remaining vertices after removing the endpoints and forbidden neighbors. Call this induced graph $B_j'$. The decomposition is disjoint and reversible, so

$$
-I(B)=\sum_{j=1}^m I(B_j')-2^{|V|}. \tag{2}
$$

Thus every negative term can be replaced by positive terms and a known integer offset, preserving bipartiteness.

**Binary scaling.** Adjoining $b$ isolated vertices multiplies the count by $2^b$. Expanding each positive coefficient in binary therefore leaves only an unweighted list of independent-set counts and a known integer offset.

**Addition.** Given the resulting blocks $G_i=(L_i,R_i)$ on disjoint vertex sets, keep the internal edges and add every edge between $L_i$ and $R_j$ for $i\ne j$. In the resulting bipartite graph $H$, an independent set meeting both sides must lie in a single block. Define $s(l,r)=2^l+2^r-1$, the number of subsets confined to one side or the other. Then

$$
I(H)=s\left(\sum_i|L_i|,\sum_i|R_i|\right)
+\sum_i\big(I(G_i)-s(|L_i|,|R_i|)\big). \tag{3}
$$

This proves (1), including the case of no blocks by taking the empty graph. The vertex overhead is polynomial: each negative term creates at most one graph per edge, each coefficient requires at most one copy per bit, and each binary shift uses at most the coefficient bit length in isolated vertices. The offsets have polynomial bit length.

## 2. Interpolation starting from arbitrary counting predicates

We use the witness-count characterization of $\mathsf C_{=}\mathsf P$: membership in a language in this class is equality of two polynomial-time predicate counts on polynomial-length Boolean strings. Fix an input. For either predicate, build a polynomial-size Boolean circuit with fan-in at most two on its witness bits, with the input hardwired. Form a graph $G$ with a clique for each gate, each input bit, and an output test. The vertices of a clique are the locally valid bit assignments on that constraint's wires. The output test forces the output to be one. Join vertices from different cliques if they give different values to some shared wire. Include the input-bit cliques even for unused bits. An independent set of size $b$, the number of cliques, then corresponds bijectively to an accepting witness: all wire values are consistent and a circuit evaluates uniquely.

Thus the desired count is the coefficient of $x^b$ in the independence polynomial $p_G(x)=\sum_{S\text{ independent}}x^{|S|}$. To evaluate $p_G(j)$, replace every vertex by a clique of size $j$ and every edge by a complete join of its endpoint cliques. Each independent set of the original graph has $j^{|S|}$ lifts. Evaluating at $j=1,\ldots,|V(G)|+1$ and using polynomial interpolation expresses the desired coefficient as a rational linear combination of total independent-set counts on graphs without a bipartiteness requirement. If $b>|V(G)|$ the coefficient is simply zero.

To express the count of independent sets in any such graph $G'=(V,E)$ using bipartite graphs, define

$$
Q(x)=\sum_{T\subseteq V}x^{|E(G'[T])|}.
$$

Its constant coefficient is $I(G')$. For $j=0,\ldots,|E|$ construct $B_j$ with left side $V$ and $j$ right-side copies of each edge, each copy adjacent to its two endpoints. After fixing the unchosen left vertices $T$, the selectable right vertices are exactly the copies of edges induced by $T$. Therefore $I(B_j)=Q(2^j)$. Interpolation recovers the constant coefficient as a rational linear combination of bipartite counts.

Both interpolations have polynomial size and polynomial bit complexity. The points are distinct integers of polynomial bit length, and the Lagrange basis uses products of polynomially many differences or linear factors at these points. Clearing denominators by a common product still gives polynomial bit length. In particular for the difference $f-g$ of the two witness counts we obtain, in polynomial time,

$$
D(f-g)=\sum_i c_i I(B_i),\qquad D>0,
$$

with integer coefficients. By (1), $f=g$ if and only if $I(H)=a$. A target outside $[1,2^{|V(H)|}]$ can immediately be replaced by a fixed no-instance. This is a many-one reduction, not an oracle algorithm: no evaluation of any graph count is made during the construction.

For pairwise coincidence, one may alternatively take the blocks in (3) after (2) and binary expansion, and on the comparison side replace each block by the edgeless graph with identical part sizes. The difference of the two resulting counts is the desired signed sum plus a known integer. Cancel that integer by additional matched pairs of blocks: a single edge versus its two isolated endpoints gives difference minus one, reversing the sides gives plus one, and matching shifts by isolated vertices yield the powers of two. Formula (3) introduces no difference in offsets because the part sizes match throughout. The final graphs even have equal bipartition sizes on corresponding sides.

## 3. From bipartite graphs to pure complexes

Adjoin two disjoint isolated edges to $H$ to form $H'$ on $N$ vertices. Then $I(H')=9I(H)$. For every edge $uv$ of $H'$ include the facet

$$
V(H')\setminus\{u,v\}.
$$

These sets are distinct and each has size $N-2$. Every vertex occurs in a facet thanks to the two disjoint edges. A subset is a nonface exactly when it meets every edge, or equivalently when its complement is independent. Thus the number of faces including the empty set is

$$
2^N-9I(H).
$$

For verification use the target $2^N-9a$, subtracting one if the empty face is not counted. This target is positive for the allowed range of $a$. The facet list has polynomial size, and the omitted pairs form a bipartite graph. This proves hardness.

All the stated verification and coincidence problems belong to $\mathsf C_{=}\mathsf P$: independent sets and faces are counted by guessing subsets and testing their defining conditions in polynomial time, while a binary integer is itself a witness count by comparing a guessed integer with it. $\square$

The same reasoning applies to counting order ideals of height-two posets, by viewing bipartite edges as all strict comparisons from the lower to the upper side. Independent sets are the antichains and correspond to ideals by downward closure. If height is required to be exactly two, one extra disjoint edge multiplies both counts, or the target, by three.

## References

1. V. Kaibel and M. E. Pfetsch, [*Some Algorithmic Problems in Polytope Theory*, Problem 32, pp. 19–20](https://arxiv.org/pdf/math/0202204#page=19), 2002; [online catalogue, Problem 33](https://www2.mathematik.tu-darmstadt.de/~pfetsch/apropo/f_vector_of_simplicial_complexes.html).
2. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Preprint](https://arxiv.org/abs/2308.10214).

