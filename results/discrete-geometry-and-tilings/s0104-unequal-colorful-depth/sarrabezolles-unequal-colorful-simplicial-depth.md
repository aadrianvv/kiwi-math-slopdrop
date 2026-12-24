# The unequal-size colourful simplicial-depth conjecture in Sarrabezolles's introduction

Research draft, December 18, 2026. This proves the exact **unnumbered conjecture on printed p.18** of [Pauline Sarrabezolles's 2015 thesis](https://cermics.enpc.fr/cermics-theses/2015/2015/sarrabezolles.pdf#page=22), for arbitrary unequal class sizes all at least \(d+1\). The broader numbered Conjectures 5.3.2–5.3.3 (printed p.107) allow classes smaller than the dimension threshold and are not fully addressed. The equal-size result was already proved by Sarrabezolles, [JCTA 130 (2015), 119–128](https://arxiv.org/abs/1402.3413); we use her umbrella decomposition and forest overlap, but add an unequal-size argument for the disappearance of whole colours, and a largest-class weighting in the surviving case.

## 1. Results

**Geometric theorem.** Let \(S_1,\ldots,S_{d+1}\) be finite labelled colour classes in \(\mathbb R^d\), each of cardinality \(m_i\ge d+1\ge2\). For every \(p\in\bigcap_i\operatorname{conv}(S_i)\), at least \(\sum_i(m_i-2)+2\) colourful selections \((x_1,\ldots,x_{d+1})\in\prod_i S_i\) have \(p\in\operatorname{conv}\{x_1,\ldots,x_{d+1}\}\). No general position is needed in the conclusion.

**Combinatorial theorem.** Let \(X=\prod_{i=1}^N X_i\), with each \(X_i\) finite of size \(m_i\ge2\). An octahedral system is a subset \(\Omega\subset X\) meeting every product of two-point subsets in an even number of points. A class \(i\) is *covered* when every element of \(X_i\) occurs in an edge of \(\Omega\). If \(J\) is the set of covered classes, \(k=|J|\ge1\), and \(m_i\ge k\) for all \(i\in J\), then
\[
 |\Omega|\ \ge\ \sum_{i\in J}(m_i-2)+2. \tag{1}
\]
This is sharp for all such sizes. In particular, it proves the lower estimate of the thesis's numbered Conjecture 5.3.3 when all \(N\) classes have size at least \(N\), which there equals the value in (1) (and the upper bound from the original Proposition 5.1.1).

## 2. Slices and the suitable umbrella decomposition

An umbrella of colour \(i\) varies freely in \(X_i\) and fixes every other coordinate. It is an octahedral system, and symmetric difference preserves the parity property. We use three immediate facts; the first two are also the basis for the decomposition in Sarrabezolles, thesis §4.2.

1. A nonempty system covers some class. Otherwise choose one isolated vertex from each class and make a two-point box with a chosen edge. This box meets the system only in that edge, a contradiction.
2. If class \(i\) is uncovered, every fixed-\(i\) slice, considered on the product with that coordinate deleted, is an octahedral system. Indeed, append to any lower-dimensional box the given \(i\)-coordinate and an isolated vertex of \(X_i\). The slice at the isolated vertex contributes nothing. If the given value itself is isolated the slice is already empty. A fixed-coordinate slice code on the smaller product likewise lifts to a code on the full product by setting every other slice to zero.
3. A system covering exactly one class \(i\) is a disjoint union of umbrellas of that colour: repeatedly split away all other coordinates by fact 2, since a globally uncovered class is uncovered in every remaining fiber (its isolated vertex persists). A one-dimensional octahedral system is either its whole class or empty, by parity on all two-element subsets.

For (1) use induction on \(k\). At \(k=1\) covering its sole class already requires at least its size. Now take \(k\ge2\) and choose a largest covered class \(\star\), of size \(M\), and a minimum-degree vertex \(x_0\in X_\star\), of degree \(u\ge1\). Each edge through \(x_0\) generates an umbrella of colour \(\star\); let \(W\) be the union of these \(u\) pairwise disjoint umbrellas. The system \(\Omega\triangle W\) has empty \(x_0\) slice. Thus its slices \(D_x\) over \(x\in X_\star\setminus\{x_0\}\) are octahedral systems in the lower product. In *every* such slice, the covered colours are contained in \(J\setminus\{\star\}\): an isolated vertex of \(\Omega\) outside \(X_\star\) is also isolated in \(W\), since each umbrella fixes every coordinate except \(\star\). View \(D_x\) also as a full-product set supported in slice \(x\). We have
\[
 \Omega=W\triangle\Bigl(\bigsqcup_{x\ne x_0}D_x\Bigr),\qquad
 |\Omega\cap\{e_\star=x\}|\ge \max\{u,\ |D_x|-|D_x\cap W|\}.
 \tag{2}
\]

## 3. Disappearing colours: simultaneous slicing and the unequal-size budget

First suppose some \(j\in J\setminus\{\star\}\) is covered in none of the \(D_x\). Every \(j\)-slice of each \(D_x\), with \(j\) dropped, is a code by fact 2 (lift into its fixed \(\star\)-slice if desired). Every \(j\)-slice of \(W\) is also a code, since every \(\star\)-umbrella restricts to such an umbrella or to the empty set. Hence every \(j\)-slice of \(\Omega\) is a code.

Starting with \(E=\{j\}\), increase \(E\subset J\) whenever a remaining covered class is covered in none of the current nonempty joint fibers over \(E\). Fact 2 ensures that after adjoining it every fiber is still a code on the remaining coordinates; the isolated vertex used in this step may depend on the fiber. The process cannot consume all of \(J\), since a nonempty fiber is a code and fact 1 gives it a covered class, necessarily globally covered and outside \(E\). More explicitly, if only one covered class is left, every nonempty fiber covers it, so the process stops before that final removal. At termination, write \(e=|E|\) and let \(t\) be the number of nonempty fibers. A class \(i\in E\) was covered in the original system, so \(t\ge m_i\) for each such \(i\). In particular \(t\ge k\).

Every class in \(J\setminus E\) is covered in at least one fiber. Choose \(v\le k-e\) nonempty fibers whose covered classes contain this union. Each selected fiber has some positive number of covered classes strictly below \(k\), and each such class still has its whole original ground set. By induction their combined edge count is at least
\(\sum_{i\in J\setminus E}(m_i-2)+2v\). Each of the remaining \(t-v\) nonempty fibers has at least \(k\) edges, since it covers a class of size at least \(k\). Thus the combined budget beyond \(\sum_{i\in J\setminus E}(m_i-2)\) is at least
\[
 2v+k(t-v)\ \ge\ 2(k-e)+k(t-k+e).
\]
On the other hand, \(\sum_{i\in E}(m_i-2)+2\le e(t-2)+2\). The difference between the last sufficient budget and this required amount is
\[
 (k-e)(t-k)+2k-2\ \ge 0.
\]
This proves (1) in this case. It replaces a product of the two equal class sizes in the original argument, which need not pay for a much larger third class.

## 4. Surviving colours: weighted cover and forest cancellation

Assume every \(j\in J\setminus\{\star\}\) is covered in some \(D_x\). Choose an inclusion-minimal collection \(\mathcal O\) of such slices covering all these colours. Put \(q=|\mathcal O|\), let \(p\) be the number of members that are single umbrellas, and let \(a\) be the number that cover exactly one colour without being single umbrellas. Let \(k_D\) be the number of covered colours of \(D\in\mathcal O\), and \(S=\sum_{D\in\mathcal O}k_D\). Minimality implies that each slice has a private covered colour, while the union is exactly \(J\setminus\{\star\}\). Therefore
\[
 S\ge k-1,\qquad S\ge p+a+2(q-p-a)=2q-p-a. \tag{3}
\]

For the intersection budget, make a bipartite graph with one side the \(u\) root umbrellas, and the other side the \(p\) single-umbrella slices in \(\mathcal O\). An edge means the umbrellas intersect. Every such pair meets in at most one point. The \(p\) slice umbrellas have distinct colours: if two shared a colour, that sole covered colour would not be private in either slice. The graph is a forest. On a putative cycle, take one slice umbrella of colour \(i\). Its two neighbors in the cycle are distinct root umbrellas, so their two points of intersection with this slice differ in coordinate \(i\), the only coordinate it varies. Every other umbrella on the cycle fixes coordinate \(i\), and agreement at each subsequent intersection forces the two \(i\)-values to be the same, a contradiction. Thus the single-umbrella slices contribute at most \(u+p-1\) edges of overlap with \(W\). Any other selected slice intersects \(W\) in at most \(u\) edges, because it is contained in just one slice over \(X_\star\). By (2),
\[
 |\Omega|
 \ge u(M-2q+p-1)+\sum_{D\in\mathcal O}|D|-p+1. \tag{4}
\]
This is Sarrabezolles's forest bound, and no equal-size assumption was used to derive it.

If \(u\ge k\), the trivial estimate \(Mu\) proves (1). If \(u=k-1\) and some covered class other than \(\star\) has size \(k\), then
\(\sum_{J}(m_i-2)+2\le(k-1)M+k-2k+2\le(k-1)M\), so again \(Mu\) suffices. (If \(M=k\), such an additional class always exists.) In all remaining cases, \(u\le k-1\) and \(m_i-2\ge u\) for \(i\in J\setminus\{\star\}\).

Induction bounds each \(|D|\) by the sum of \(m_i-2\) over its covered classes plus 2. For each of the \(a\) one-colour nonsingle umbrellas, fact 3 improves this by an additional \(m_i\ge u\). Counting repeated appearances of a covered class outside \(\star\) with weight at least \(u\), we obtain
\[
 \sum_{D\in\mathcal O}|D|
 \ge \sum_{i\in J\setminus\{\star\}}(m_i-2)
    +u(S-k+1)+2q+ua .
\]
Together with (4) this gives
\[
 |\Omega|\ \ge\ \sum_{i\in J\setminus\{\star\}}(m_i-2)
   +2q-p+1+u\bigl(M-k+S-2q+p+a\bigr).
\]
By (3) and \(M\ge k\), the parenthesis is nonnegative. Replacing \(u\) by 1 there, the right-hand side is at least
\(\sum_{i\in J\setminus\{\star\}}(m_i-2)+M\), since \(S\ge k-1\). This is (1).

For sharpness in the combinatorial theorem, order the \(k\) covered colours. Pick two distinguished vertices \(1,2\) in each and take one umbrella for each listed colour: it fixes preceding coordinates at 2 and subsequent coordinates at 1 (coordinates outside \(J\) fixed at one value). Consecutive umbrellas intersect in one point, and nonconsecutive umbrellas do not meet. The \(k-1\) intersections are distinct, so the symmetric difference has exactly \(\sum_{i\in J}m_i-2(k-1)\) edges. Any coordinate value lost in its own umbrella at an intersection is still represented by the adjacent umbrella: for \(k\ge3\) each neighboring umbrella has at least three points before at most two cancellations, and for \(k=2\) there is only one cancellation per umbrella. The case \(k=1\) is a single umbrella. Thus this example covers exactly \(J\).

## 5. The geometric conjecture, including degeneracies

First translate \(p\) to zero and assume the configuration with \(p\) is in general position, so no colourful simplex facet contains \(p\). The colourful selections containing \(p\) form an octahedral system by the [octahedron parity lemma of Deza–Huang–Stephen–Terlaky](https://doi.org/10.1007/s00454-006-1233-3) (see also Sarrabezolles's thesis §1.5). One explanation is that a two-per-colour subconfiguration gives a piecewise affine map from the boundary of the \((d+1)\)-crosspolytope into \(\mathbb R^d\); the preimages of \(p\) lie in facet interiors and are counted with mod-two degree zero, since the map omits infinity. Every vertex is covered by Bárány's prescribed-point colourful theorem, e.g. [Bárány–Matoušek, §2 Theorem 2.1](https://www.renyi.hu/~barany/cikkek/109.pdf#page=2), applied to the \(d\) other colour classes and the chosen point. Hence (1) with \(k=N=d+1\) is the desired count.

For a degenerate input fix the labelled points and take a sequence of arbitrarily small perturbations for which zero is strictly interior to each colour hull and the joint configuration is generic. These exist: within a class choose a convex combination equal to zero, approximate its coefficients by strictly positive coefficients summing to one, and translate every point by the negative of the small resulting barycentre. To ensure a full-dimensional affine hull while retaining this exact positive dependence, perturb the \(m_i\) points slightly to full affine dimension first and then subtract their new weighted barycentre; the translation preserves full dimension. Full affine dimension is possible because \(m_i\ge d+1\). A full-dimensional hull with a strictly positive combination at zero has zero in its interior; this condition is open, so the final generic perturbation can be made within it. There are finitely many labelled selections and therefore finitely many collections of selections of the stated lower-bound size. Along a subsequence one such collection is fixed. Convex-hull membership is closed under convergence of a fixed finite tuple, so all these selections also count in the original input.

**Priority and scope.** The exact addressed inequality is in the thesis's initial unnumbered conjecture, not the 2006 equal-size depth conjecture (already fully settled in 2015). The lower bound just proved is also a large-class regime of the thesis's more general numbered conjectures, which are left open outside that regime. Targeted primary literature searches and direct default-branch code searches for Sarrabezolles, octahedral systems and colourful simplicial depth in both Kiwi and Cinna found no exact overlap. Sharpness was shown for abstract octahedral systems; the geometric statement only needs the lower bound, and no geometric equality classification is asserted.