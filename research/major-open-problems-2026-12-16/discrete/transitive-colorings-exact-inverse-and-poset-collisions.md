# Exact enumeration of transitive colorings, and the Aldous–Brightwell collision

For fixed \(n\ge1\), \(q\ge0\), let \(a_{n,q}\) count colorings by a named palette of \(q\) colors of the pairs \(i<j\) of the ordered set \([n]\) with
\[
 c(i,k)\in\{c(i,j),c(j,k)\}\qquad(i<j<k).
 \tag{1}
\]
Write \(U(z)=\sum_{n\ge1}n!z^n\), \(A_q(z)=\sum_{n\ge1}a_{n,q}z^n\), and denote compositional inverse by a superscript \(\langle-1\rangle\). These are formal ordinary series. Then
\[
 \boxed{
 A_q^{\langle-1\rangle}(z)
 =\bigl(1-q+\tbinom q2\bigr)z
   +\bigl(q-2\tbinom q2\bigr)\frac z{1+z}
   +\tbinom q2\,U^{\langle-1\rangle}(z).}
 \tag{2}
\]
In particular, for each fixed \(q\ge2\),
\[
 \boxed{a_{n,q}=\tbinom q2 e^{q-2}n!+O_q((n-1)!).}
 \tag{3}
\]
Equation (2) is also the full bivariate transitive-coloring polynomial, since it holds for all nonnegative integer palette sizes and every coefficient on both sides is polynomial in \(q\). For \(q=2\) the exact answer is \(n!\).

For Aldous–Brightwell's May 2001 random labelled posets, (3) with \(q=3\) gives the sharp collision probability \((3e+O(n^{-1}))/(n!)^2\), hence the conjectured exponential base \(1\) of [their Subproblem 4](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=5), and their suggested first-moment strategy yields an explicit \(2.668162\ldots n^{1/3}\) asymptotic upper bound on the expected largest coincident subset. The actual limit in their main problem is not shown here.

Exact prior: [Berenstein–Greenstein–Li, Monomial bialgebras, §3.3, Table 1](https://arxiv.org/pdf/2602.02342#page=38) give the transitive-coloring polynomial setup and small counts for \(q=3,4\), not (2)–(3). [Adin et al., EJC 130 (2025), 104225](https://doi.org/10.1016/j.ejc.2025.104225) give exact maximal-color counts and related enumerations. The almost-maximal count, Berenstein–Greenstein–Li Conjecture 3.13, has a [posted proof by Shivam Patel](https://mathdb.com/p/w1888f34e300/catalan-type-formula-for-transitive-partitions-of-the-comple), which proves that count only by a distinct cut argument (§5 below recovers it, not as a novelty claim). [Hartmann et al., Complete Edge-Colored Permutation Graphs, Theorem 4.1](https://arxiv.org/pdf/2004.07118#page=10) give a nearby characterization allowing the base labelling to be chosen, by decomposition into the undirected strong color modules. Their undirected primitive two-color fact (Lemma 2.7) is a consequence of Gallai's theorem. We use the fixed-label \(\{1,\ldots,n\}\) model and its **common ordered** intervals, not a sum over possible base label orders. The checked sources do not supply the exact general polynomial identity or asymptotic.

## 1. Canonical interval anatomy

An interval module is a consecutive set in \([n]\) such that, for each outside vertex \(v\), its edges to the interval have one color (depending on \(v\)). Two disjoint interval modules have a single color on all their mutual edges. A strong interval module overlaps no other one, where overlap means that intersection and both differences are nonempty.

For each color \(a\), define a total order \(L_a\) by putting \(i<j\) in that order iff \(c(i,j)=a\) and otherwise \(j<i\). This tournament has no directed triangle: the only two cyclic patterns in natural order either have two adjacent edges of color \(a\) with outer edge not \(a\), or two adjacent edges not \(a\) with outer edge \(a\), both forbidden by (1). Conversely a family of orders with exactly one agreeing with the natural order on each pair is necessarily a coloring satisfying (1), by these same two patterns. An interval of the natural order is an interval module exactly when it is an interval in every \(L_a\): for an outside vertex the comparisons to the interval in \(L_a\) are constant iff the indicators of color \(a\) on its incident edges to the interval are constant. This is checked separately on either side of the interval in natural order.

Use the standard canonical common-interval \(PQ\) tree for a collection of permutations including the identity ([Bergeron–Chauve–de Montgolfier–Raffinot, Proposition 5.3](https://www.cecm.sfu.ca/~cchauve/Publications/SIAMJDM-08.pdf#page=9)). Its nodes are the strong intervals. At an internal node, proper quotient intervals of size at least two either do not exist, or comprise all consecutive proper unions of child blocks in their natural order. The latter are \(Q\)-nodes in the cited convention; for a \(P\)-node of arity 2 we treat it with the monochromatic nodes. To see explicitly which order occurs at a \(Q\)-node, every consecutive pair in the preferred \(Q\)-order is an interval in the identity, hence the preferred order agrees with the natural order up to reversal: the required adjacencies exhaust all edges of the order path. The same adjacencies are present in every \(L_a\) on the quotient, so each induces either the natural order or its reverse. Exactly one of them agrees with the natural order on any pair, so there is one common interblock color on the whole quotient. This also holds trivially at arity 2. Call these nodes monochromatic. All remaining nodes are prime in the **ordered-interval** sense (arity at least 3, no nontrivial proper interval module).

A prime ordered quotient uses exactly two colors. To prove the upper bound, fix any used color \(a\). Each connected component of the graph of \(a\)-edges is a consecutive interval: an absent index between its vertices would be spanned by an \(a\)-edge along a connecting path, but (1) forces an \(a\)-edge from that middle vertex to one of the endpoints. For a vertex outside the component, its edges into it all have color other than \(a\), and their colors must be equal along every \(a\)-edge, since a rainbow triangle is forbidden by (1). Thus the components are interval modules. Prime implies each used color spans a connected graph, since it has at least one edge and otherwise a proper nonsingleton component. By [Gyárfás–Simonyi 2004, Lemma A](https://www.math.u-szeged.hu/~hajnal/seminars/kombszem/cikkek/szemi_gallai_color.pdf#page=3), every Gallai coloring with at least three used colors has a disconnected color. This proves at most two colors. A one-color quotient of arity at least three is not prime. On a fixed pair of colors, specify one of the two, for example the one earlier in a fixed palette order; its \(L_a\) is an arbitrary permutation and uniquely specifies the two-coloring. Prime means it is a simple permutation (no nontrivial proper common interval with the identity). There are no simple permutations of length 3. Consequently, at arity \(j\ge4\) the number of prime quotients is \(\binom q2 s_j\), where \(s_j\) counts ordinary simple permutations. There is no extra factor of two: the chosen \(L_a\) already ranges over every simple permutation, including complements.

Two converse/uniqueness details matter for enumeration.

* A monochromatic \(a\)-cut is a split between consecutive positions with all edges crossing of color \(a\). No coloring has cuts of two different colors, since the edge between its first and last position crosses every cut. A cut must respect the boundaries of maximal proper strong intervals: its two sides are interval modules, so splitting a proper strong child would overlap it on a side containing some outside point. At an ordered-prime root of at least three children, an aligned cut would leave a nontrivial proper quotient interval on at least one side, impossible. Thus the object has a cut exactly when its canonical root is monochromatic (with the same color). Its unique decomposition into \(a\)-indecomposable blocks is by making all \(a\)-cuts: each resulting block has no cut of color \(a\) within it because such a split would also be a global \(a\)-cut. Conversely any consecutive sequence of \(a\)-indecomposable blocks with cross color \(a\) has precisely these cuts.
* Any inflation of an ordered-prime quotient with \(j\ge4\) by arbitrary nonempty blocks of this class is legal: a triple in three blocks tests the quotient; a triple in two blocks has its outer edge and one adjacent edge in the same cross color. Its inflated blocks are the maximal proper strong intervals. In fact, if an interval module overlaps a block then the set of blocks it meets is a quotient interval module (test outside blocks against one representative from each met block). Since at least two blocks are met, prime forces it to meet all of them. A partially met block must then be first or last. A vertex of that block outside the overlapping interval sees a single color to that interval, forcing all edges of the extreme quotient vertex to the other quotient vertices to have the same color. Those other vertices then form a nontrivial proper quotient interval module, contradiction. The blocks are therefore strong, and no larger proper strong interval can contain two of them, by primeness again. Conversely the canonical prime quotient and the induced block colorings reconstruct the object. There is no overcount from weaker interval modules.

## 2. Exact coefficients and factorial growth

Let \(S(z)=\sum_{j\ge4}s_jz^j\). The series for \(a\)-indecomposable objects is \(B=A_q/(1+A_q)\), since all colorings are uniquely nonempty sequences of such blocks joined with cross color \(a\). The contribution of a monochromatic root with that color is \(A_q-B\). Splitting into the singleton, the \(q\) monochromatic root types, and the prime case established above gives
\[
 A_q=z+q\left(A_q-\frac{A_q}{1+A_q}\right)
           +\tbinom q2 S(A_q).
\]
The \(q=2\) colorings are in bijection with all permutations by their first color order, so \(A_2=U\), hence \(S(U)=2U/(1+U)-U-z\). Substitute its composition with \(U^{\langle-1\rangle}\) and then isolate \(z\), obtaining (2). The same final formula works for \(q=0,1\) directly. As a check exact triangle-color enumeration through \(n=6\) agrees for \(q=2,\ldots,8\); \(q=3\) starts \(1,3,15,99,771,6693\) and \(q=4\) starts \(1,4,28,256,2704,31192\).

For (3), use [Borinsky, Theorem 35, Eq. (26)](https://arxiv.org/pdf/1603.01236#page=13) with factorial normalization \(\alpha=\beta=1\). The class of full asymptotic expansions in \((n-j)!\) is closed under linear combinations and compositional inverse tangent to identity. If a tangent-to-identity \(g(z)=z+g_2z^2+\cdots\) has leading factorial coefficient \(\gamma\) (coefficient of \(n!\) in the expansion), its inverse has leading factorial coefficient \(-e^{-g_2}\gamma\): in Eq. (26) the derivative and power prefactors have constant 1, and \(1/z-1/g^{\langle-1\rangle}(z)\) has constant \(-g_2\). For \(U\), \(\gamma=1\), \(U_2=2\), so \(U^{\langle-1\rangle}\) has leading factorial coefficient \(-e^{-2}\). The right side \(g=A_q^{\langle-1\rangle}\) of (2) has ordinary quadratic coefficient \(-q\) and leading factorial coefficient \(-\binom q2 e^{-2}\) (the analytic series contribute zero). Inverting \(g\) gives (3), with the stated error by the factorial expansion. The argument is for fixed \(q\), without a uniform growth-on-\(q\) claim.

## 3. Number of colors used

For \(2\le j\le q\) fixed, the number of these colorings using exactly \(j\) distinct colors from the \(q\)-palette is
\[
 \binom qj\binom j2(e-1)^{j-2}n!+O_q((n-1)!).
\]
Indeed inclusion–exclusion on a fixed \(j\)-subset of the palette gives the sum of \((-1)^{j-\ell}\binom j\ell a_{n,\ell}\). Use (3) and \(\binom j\ell\binom\ell2=\binom j2\binom{j-2}{\ell-2}\), with the \(\ell=0,1\) terms negligible at scale \(n!\). Thus when the named palette size is \(q\ge2\), the number of used colors minus two converges to \(\mathrm{Bin}(q-2,1-e^{-1})\). This differs qualitatively from the known undirected Gallai coloring count, where for fixed palette almost all use only two colors.

## 4. The exact old poset application

For four independent uniform strict orders \(L_1,L_2,L_3,L_4\) on \([n]\) consider equality of the labelled intersections. Reverse the third and fourth orders. Equality then is equivalent to each pair receiving two orientations of each kind among the four orders. Relabel the first to the natural order; on each pair exactly one of the other three orders must agree. Its index is its color in (1), by the equivalence in §1. For each of the \(n!\) choices of original first order there are exactly \(a_{n,3}\) such quadruples, and the total space has \((n!)^4\) tuples. So the probability is \(a_{n,3}/(n!)^3\), as claimed. This is a full solution of their Subproblem 4, not of the largest coincident subset constant. The related older [Winkler, Random orders of dimension 2](https://doi.org/10.1007/BF00383197) studies distinct labelled/unlabelled models and uniqueness probabilities, not a collision theorem in the available abstract and detailed theorem synopsis (the full paywalled text was not verified).

For completeness, write \(X_n\) for the largest coincident subset of labels. For \(m=\lfloor bn^{1/3}\rfloor\), \(k=\lceil cn^{1/3}\rceil\), \(0<b<c\), Markov on \(\binom{X_n}m\) bounds \(\mathbb P(X_n\ge k)\) by \(\binom nm p_m/\binom km\). Its logarithm divided by \(n^{1/3}\) tends by Stirling to minus
\[
 F(b,c)=c\log c-(c-b)\log(c-b)+2b\log b-3b.
\]
Let \(y>2\) be the unique solution of \(\log(1+y)=3y/(1+y)\), and put \(b_*=y^{1/3}\), \(c_*=b_*+b_*^{-2}=2.668162\ldots\). Then \(F(b_*,c_*)=0\); for \(c>c_*\) it is strictly positive by its derivative in \(c\). The upper tail is exponentially small in \(n^{1/3}\) for every fixed \(c>c_*\); since \(X_n\le n\), \(\limsup n^{-1/3}\mathbb EX_n\le c_*\). This is the candidate upper bound proposed in the original notes conditional on base \(1\), not a claimed matching lower bound.

## 5. Recovering the credited almost-maximal count

The tree of §1 also yields the formula for transitive partitions with \(n-2\) unnamed colors, proved already in the linked MathDB post. In a plane tree with \(n\) leaves, \(\sum_{\text{internal nodes }u}(\operatorname{arity}(u)-1)=n-1\). A monochromatic node of arity \(d\) has one color slot, and a prime node of arity \(s\ge4\) has two. Hence the respective deficits in slots are \(d-2\) and \(s-3\). To use \(n-2\) colors, the total of structural deficits plus the number of color identifications beyond distinct slots is exactly one.

Thus there are three cases. With a fully binary tree, precisely one pair of slots has to share a color. Their nodes must be nonadjacent (and this is sufficient): equal-color adjacent monochromatic nodes merge in the canonical cut decomposition, whereas the canonical constructions in §1 permit all nonadjacent repetitions. This contributes \([\binom{n-1}2-(n-2)]C_{n-1}\), where \(C_m\) is the Catalan number. The other two cases have distinct slots throughout and exactly one ternary monochromatic node or one prime node of arity four. The latter has one pattern with its two colors unnamed because the two simple permutations of size four are exchanged by complementing values. With \(T=z+T^2\) the leaf-count series for binary plane trees, the counts for one exceptional arity \(j=3,4\) are \([z^n]T^j/(1-2T)=\binom{2n-j}{n-j}\) by Lagrange inversion (\(T'=1/(1-2T)\)). Adding the three terms gives
\[
 (n-2)\binom{2n-3}{n}+\binom{2n-4}{n}\qquad(n\ge3),
\]
with the second term zero at \(n=3\). This is only a consistency/corollary, not a separate priority claim.
