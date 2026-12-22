# Primitive-root obstruction for Gaussian posets, with tree, low-height, and bounded-cactus classifications

Research draft, 18 December 2026; independently checked by a second internal reader. The unrestricted Gaussian-poset conjecture is not settled here.

## 1. Exact problem and statements

For a finite poset \(P\) with \(n\) elements, write
\[
U_{P,m}(q)=\sum_{f:P\to\{0,\ldots,m\}\ {\rm order\ reversing}}q^{\sum_{v\in P}f(v)}.
\]
It is **Gaussian** when fixed positive integers \(h_1,\ldots,h_n\) give
\[
U_{P,m}(q)=\prod_{j=1}^n\frac{1-q^{m+h_j}}{1-q^{h_j}}\qquad(m\ge0).
\tag{1}
\]
[Stanley, *Enumerative Combinatorics* I, second edition, Exercise 3.172(g), author PDF pp. 451–452](https://math.mit.edu/~rstan/ec/ec1.pdf#page=452) asks if the known connected Gaussian posets exhaust the class, in particular if every connected Gaussian poset is a distributive lattice. [Proctor, *Bruhat lattices, plane partition generating functions, and minuscule representations* (1984)](https://doi.org/10.1016/S0195-6698(84)80037-2), Theorem 6, is the minuscule construction and classical discussion of the converse. We use the standard necessary conditions from Stanley Exercise 3.172(b)–(d): connected Gaussian \(P\) is graded, every maximal chain has the same number \(h\) of elements, and the factors \(h_j\) are the levels \(1,\ldots,h\) with their multiplicities \(a_1,\ldots,a_h\). The level sequence is palindromic. These nontrivial facts are prior; here height means **number of elements** in a longest chain.

* For arbitrary connected **Hasse-tree** \(P\), the unbounded order-partition series \(F_P(q)=\lim_{m\to\infty}U_{P,m}(q)\) has a simple pole at every primitive \(n\)-th root (\(n\ge2\)), with an exact bridge-product value after multiplying by \(1-q^n\). In particular the Gaussian ones are exactly the chains. The tree need not have any rooted-forest orientation.
* For **Hasse cacti** (each non-bridge block a simple cycle), a primitive-root residue factors explicitly over the blocks when \(P\) is graded. In particular for square cacti the primitive residue vanishes if and only if some four-cycle is a directed diamond with equal global attachment sizes at its bottom and top. This condition is necessary, not claimed sufficient, for a Gaussian nonchain.
* A connected Gaussian poset of height at most three is a singleton, a two- or three-element chain, or the four-element diamond. A connected Gaussian poset with Hasse cactus and both a unique minimum and a unique maximum is a chain or an equally long double-tailed diamond. The latter also classifies connected Gaussian Hasse cacti whose level sizes are at most two, without hypothesizing unique extrema.

## 2. The residue equals a quotient-cone character

Orient each Hasse edge from its lower to its upper endpoint, and put \(d_e=f({\rm lower})-f({\rm upper})\). Let \(D_P\) be the set of all edge-difference vectors from integer-valued order-reversing functions, with no bounds on the vertex values. This is exactly the nonnegative integer vectors satisfying the signed sum-zero relation along each graph cycle. Indeed, fix one vertex value to zero, then integrate along paths; consistency follows by checking the cycles of a spanning-tree basis. Connectedness shows that each vector is realized by a unique order-reversing map having minimum zero. All nonnegative order-reversing maps are bijectively given by such a map and a nonnegative common shift. Thus
\[
H_P(q):=(1-q^n)F_P(q)=\sum_{\min f=0}q^{\sum f},
\qquad
G_P(\boldsymbol t):=\sum_{d\in D_P}\prod_e t_e^{d_e}.
\tag{2}
\]
These series are initially formal (or in their open disks of absolute convergence). Let \(\zeta\) be a primitive \(n\)-th root. For every edge let \(c_e\) be an integer such that \(\sum f\equiv\sum_e c_e d_e\pmod n\) for all compatible \(d\). Such coefficients exist: integrate on a fixed rooted spanning tree with its root value zero, expressing every vertex value as an integer linear function in the tree differences; changing that root value adds a multiple of \(n\) to the sum. We have the **evaluation identity**
\[
H_P(\zeta)=G_P((\zeta^{c_e})_e).
\tag{3}
\]
Here evaluation is of rational expressions, not of the generally divergent sums in (2). To justify this, fix a natural labelling and sort a minimum-zero map in decreasing order of its values, breaking ties by increasing label. This gives a unique linear extension \(\pi\). For this extension let \(I_j\) be its first \(j\) vertices, \(1\le j<n\); the successive value differences along \(\pi\) are nonnegative integers and must be positive exactly where a descent requires it. Equivalently these maps are sums of the indicators of \(I_j\), with coefficients at least 1 at descents and at least 0 otherwise. Hence for each extension (2) is a product of geometric factors with denominators \(1-q^j\) and \(1-\boldsymbol t^{d(1_{I_j})}\), respectively, with corresponding monomial numerators. Common convergence while all variable moduli lie in \((0,1)\) holds for the multivariate block since every \(d(1_{I_j})\) is nonzero: the Hasse graph is connected and \(I_j\) is proper nonempty. The phase of the latter monomial at the right side of (3) is \(\zeta^j\), never 1. Both rational formulas are therefore regular there, and agree factor by factor.

If the Hasse graph is a tree, \(D_P=\mathbb N^{n-1}\). A rooted integration expresses \(c_e\) as the signed number of vertices on the child side of edge \(e\), of absolute value between 1 and \(n-1\). The sign is positive when the child endpoint is lower than its parent in the poset, negative otherwise. Therefore
\[
H_P(\zeta)=\prod_{e}\frac1{1-\zeta^{c_e}}\ne0.
\tag{4}
\]
For example, the assertion also yields the primitive-root evaluation \(n\prod_e(1-\zeta^{c_e})^{-1}\) of the ordinary major-index enumerator of naturally labelled linear extensions, by the geometric formula above and \(\prod_{j=1}^{n-1}(1-\zeta^j)=n\). If \(P\) is connected Gaussian but not a chain, \(h<n\) and by (1) \(F_P(q)=\prod_i(1-q^i)^{-a_i}\) has no pole at \(\zeta\). Then \(H_P(\zeta)=0\), contradicting (4). A chain is Gaussian by the Gaussian binomial formula. The singleton is immediate.

## 3. Cactus block formula

A cactus block is a bridge or a simple cycle, and each graph cycle relation is in a single block. Thus \(D_P\) is a Cartesian product of independent block sets. The character in (3) factors over these sets. To determine the bridge factor, vary that bridge's difference alone and compare the constants on its two components; this again gives (4)'s factor. For a cycle \(v_0,\ldots,v_{\ell-1},v_0\), remove its edges. Each resulting component contains exactly one cycle vertex; let its size be \(w_i\ge1\) for \(v_i\), with \(\sum_i w_i=n\). When other blocks' differences are zero, these components have constant values \(x_i\). Along the cycle write \(x_{i+1}-x_i=\epsilon_i d_i\) with \(\epsilon_i\in\{+,-\}\) determined by the poset orientation. Gradedness gives the same number \(k=\ell/2\) of both signs. Define
\[
\xi_i=\zeta^{\sum_{j>i}w_j}\quad(0\le i<\ell),\qquad
a=(\xi_i:\epsilon_i=+),\quad b=(\xi_i^{-1}:\epsilon_i=-).
\]
The \(\xi_i\) are distinct. Choosing \(x_0=0\), telescoping verifies that the block character is \(\prod_i \xi_i^{\epsilon_i d_i}\). Its rational factor is
\[
\sum_{r\ge0}h_r(a)h_r(b)
=\sum_{i:\epsilon_i=+}
\frac{\xi_i^{k-1}}{\prod_{i'\ne i:\epsilon_{i'}=+}(\xi_i-\xi_{i'})}
\prod_{j:\epsilon_j=-}(1-\xi_i/\xi_j)^{-1}.
\tag{5}
\]
This identity can first be proved with independent \(a,b\) of small moduli and distinct \(a\), by partial fractions of \(\prod_{i}(1-a_i t)^{-1}\) and the ordinary generating function of \(h_r(b)\). The displayed expression is regular at the character because its factors use distinct \(\xi_i\). This justifies factoring (3) in the rational function field and then evaluating, regardless of boundary convergence.

For a four-cycle, (5) is \((1-a_1a_2b_1b_2)/\prod_{i,j}(1-a_i b_j)\), as follows by combining its two summands. For alternating signs \(+,-,+,-\) the numerator product has exponent \(w_1+w_3\), strictly between 0 and \(n\), so is not 1. Otherwise rotate to \(+,+,-,-\); the numerator product has exponent \(w_1+2w_2+w_3=n-w_0+w_2\), strictly between 0 and \(2n\). It is 1 exactly if \(w_0=w_2\). Those are the opposite extrema of the directed diamond. Bridge factors are nonzero, so this proves the equivalence stated for square cacti.

More generally an alternating cycle of any even length contributes nonzero at \(\zeta=e^{2\pi i/n}\). Indeed the summands in (5), after extracting a common nonzero factor, are \(\xi_i^{k-1}/\prod_{j\ne i}(\xi_i-\xi_j)\). Write \(\xi_i=e^{it_i}\) with the angles in circular order in \([0,2\pi)\). The identity \(\xi_i-\xi_j=2i e^{i(t_i+t_j)/2}\sin((t_i-t_j)/2)\) cancels the phase depending on \(i\) in this ratio. The remaining real factors have the same sign for all selected \(i\) because their circular indices all have the same parity. There is no cancellation.

## 4. Classification in height at most three

For \(m=1\), (1) reads
\[
U_{P,1}(q)=\frac{\prod_{i=1}^h(1-q^{i+1})^{a_i}}{\prod_{i=1}^h(1-q^i)^{a_i}},
\tag{6}
\]
the ordinary generating polynomial of order ideals by size. Comparing the \(q^2\) coefficient with the ideals of size 2 consisting of two minima, one sees that all rank-two elements cover exactly one minimum (also prior as Stanley Exercise 3.172(e)). Indeed the coefficient must be \(\binom{a_1}{2}+a_2\), and only a rank-two element with a single predecessor can provide the extra ideal. Duality gives the reversed assertion at the top. In height two, these are disjoint matching edges, so connectedness leaves a chain.

In height three let \(a_1=a_3=m,\ a_2=s\). Every middle point has one lower and one upper neighbor. Regard it as an edge of a bipartite multigraph \(B\) on the two extrema levels; parallel edges are allowed. Its leaves are defined by degree 1, and no vertex has degree zero. With \(d_v\) the lower-side degrees and \(L_+\) the number of upper-side leaves, actual ideals of size 3 number
\[
\binom m3+s(m-1)+\sum_{v\ {\rm lower}}\binom{d_v}{2}+L_+.
\]
These terms correspond to three minima, a middle with its own minimum and another minimum, two middles with one common minimum, or an upper point with only one middle predecessor plus the latter's unique minimum. The coefficient of \(q^3\) in (6) is \(\binom m3+s(m-1)+m\). Hence \(\sum_{\rm lower}\binom{d_v}{2}\) equals the number of upper degrees at least 2. Duality gives the reciprocal equality. Since \(\binom d2\ge\mathbf1_{\{d\ge2\}}\) for \(d\ge1\), strict for \(d\ge3\), all degrees are 1 or 2. Connected \(B\) is an alternating path or cycle, including a doubled edge as a 2-cycle. The path's subdivided Hasse graph is a tree, already settled in §2.

In the cycle case \(s=2m\), set the height cap in (1) to 1 and then take \(q\to1\); the formula would give \(\#J(P)=6^m\). For fixed indicator states of the lower and upper vertices, the number of allowed middle states along one edge is the appropriate entry of
\[
D=\begin{pmatrix}1&0\\2&1\end{pmatrix}.
\]
The rows indicate exclusion/inclusion of the minimum and the columns exclusion/inclusion of the maximum. Summing the product of these weights around the cycle gives \(\#J(P)=\operatorname{tr}[(DD^\mathsf T)^m]\), valid also for parallel edges. Both eigenvalues of \(DD^\mathsf T\) are strictly positive and their sum is 6, so the trace is strictly smaller than \(6^m\) if \(m>1\). Thus \(m=1\), the diamond, which is Gaussian by the \(2\times2\) rectangle formula.

## 5. Bounded cacti and at most two points per level

We first show a general useful consequence of (6): if \(a_1=\max_i a_i\), then a connected Gaussian poset is a chain. Start with its \(a_1\) disjoint singleton chains. Suppose its first \(i-1\) levels are \(a_1\) disjoint chains. In (6) the factors of levels \(i,i+1,\ldots\) add exactly \(a_i q^i\) at degree \(i\) to the ideal polynomial of these lower levels. The only additional ideals of size \(i\) come from level-\(i\) points whose principal ideal has size exactly \(i\). Hence all those points continue exactly one chain. Each of the \(a_1\) old tops must be continued, because all maximal chains have the same height. Since \(a_i\le a_1\), these continuations form a matching. Inducting gives \(a_1\) disjoint full chains, so connectedness forces \(a_1=1\). In particular if all level sizes are at most two, connected Gaussian nonchains have a unique minimum, and dually a unique maximum.

Now suppose the Hasse graph is a cactus with unique minimum and maximum. Each point lies on some saturated chain from minimum to maximum. The block-cut tree then shows that every block is on the unique route between the blocks of these extrema: a simple path from minimum to maximum cannot enter and leave an off-route block via the same attachment vertex. Consequently the poset consists serially of bridges and simple cycle blocks, with each cycle formed by two directed paths of the same length from its entry to its exit. Each vertex of a cycle must have both such entry and exit paths within the cycle; for either arc its orientation must therefore go from entry to exit. There are no additional attachments at interior cycle vertices. In particular the level sizes are 1 or 2, and the maximal runs of doubled ranks correspond precisely to the cycles.

Write \(h\) for the number of levels. Formula (6) telescopes to
\[
U_{P,1}(q)=\frac{1-q^{h+1}}{1-q}
\prod_{\text{maximal doubled runs }[a,b]}\frac{1-q^{b+1}}{1-q^a}.
\tag{7}
\]
If the first double run starts at \(a\) and has length \(\ge2\), the initial \(a-1\) vertices are singleton levels (\(a\ge2\)), and after them the first two double levels are two disjoint two-element chain prefixes. There are 3 ideals of size \(a+1\), namely select two elements from these first double levels by lengths \((2,0),(1,1),(0,2)\). But (7) has coefficient 2 there: only \((1-q)^{-1}(1-q^a)^{-1}\) contribute and \(a+1<2a\). Thus the first doubling is a single layer \(a\).

Suppose there is a second doubled run, starting at \(c\ge a+2\). At degree \(j=\min(c,2a)\), (7) has coefficient greater than 1. Indeed the first-run contribution including the chain denominator is
\[
\frac{1-q^{a+1}}{(1-q)(1-q^a)}=\frac1{1-q}+\frac{q^a}{1-q^a}.
\]
The second denominator contributes an additional positive term if \(j=c\); the second numerator and all later factors begin later, as does \(1-q^{h+1}\). But the actual ideal coefficient at \(j\) is 1. After the first diamond, all intermediate levels before the second cycle are singleton levels, and the first ideal using a vertex of that cycle needs all previous \(c\) vertices (there are \(c-1\) preceding levels and one extra vertex at level \(a\)), so cannot occur at size \(j\le c\). The only prior nontrivial choice of ideal was at size \(a\). This contradiction rules out a second cycle. Palindromicity of the level sequence gives equal-length singleton tails on either side of the unique double layer. These are precisely the connected double-tailed diamonds listed by Stanley Exercise 3.172(f)(iii), and are Gaussian. No assumption is made here about general cacti with multiple extrema and three or more vertices in some level.

## 6. Prior boundary

[Boussicault–Féray–Lascoux–Reiner, *Linear extension sums as valuations on cones*, J. Algebraic Combin. 35 (2012), DOI 10.1007/s10801-011-0316-2](https://www-users.cse.umn.edu/~reiner/Papers/Greene.pdf), §3 Remark 3.2, Cor. 5.3, §6 and Cor. 8.3, is the relevant prior on root and weight cones, tree unimodularity, standard P-partition geometric factors, and root-cone factorization at cut vertices. Here it is the integral **quotient of the weight cone by the constant direction**, not their root cone in its own ambient lattice, whose finite-character Hilbert series identifies the primitive-root pole of the ordinary partition series. Their §6 forest formula concerns the rooted orientation in which each element is covered by at most one other; this is not assumed here. The claims above concern that specialization, its cactus evaluation and the stated Gaussian consequences; the rank and basic low-coefficient facts and existence of the known Gaussian examples are not new. A focused search under Gaussian posets, arbitrary Hasse trees/cacti, and primitive-root major-index specializations did not locate these scoped conclusions. The general converse to Proctor stays open.
