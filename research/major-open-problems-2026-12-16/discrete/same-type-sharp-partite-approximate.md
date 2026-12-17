# Sharp interpolation from exact to approximate partite same type

Companion candidate to *The sharp polynomial exponent in the partite same-type lemma*, 17 December 2026. Independent proof audit passed. This is a companion to the exact theorem, not an additional ranking entry.

Fix \(d\ge2,\ m\ge d+1,\ 0\le\epsilon\le1\). Given \(m\) nonempty point sets \(X_1,\ldots,X_m\) with disjoint union in general position in \(\mathbf R^d\), call a \((d+1)\)-subset of colors **unstable** for chosen nonempty \(Y_i\subseteq X_i\) if the orientation sign is not constant on their Cartesian product. Define \(c_\epsilon(m,d)\) as the largest universally guaranteed common retained fraction with at most \(\epsilon\binom m{d+1}\) unstable color tuples. An unstable tuple counts once even if relatively few point transversals actually flip its sign.

**Theorem.** Uniformly in \(m\) and \(\epsilon\), for each fixed \(d\ge2\),
\[
             c_\epsilon(m,d)\asymp_d(\epsilon+m^{-d})^d.             \tag{3}
\]
The assertion is for the partite parameter, including equal class sizes, not for the same underlying set in every color.

## 1. Lower bound

For the \(\epsilon^d\) term, use [Bukh–Vasileuski, §3 and Lemma 9](https://par.nsf.gov/servlets/purl/10575968#page=5). For every \(r\ge1\) and sufficiently large generic equally sized classes, their polynomial partitions provide at least \(r/4\) heavy connected cells for each class, each carrying a fraction \(\Omega_d(r^{-1})\) of its points. For any fixed \(d+1\) classes, the number of tuples of their heavy cells admitting a common hyperplane transversal is \(O_d(r^{d+1-1/d})\). Thus independent uniform heavy-cell choices make the probability that a fixed \(d+1\) color tuple is unstable \(O_d(r^{-1/d})\): in the absence of a common hyperplane transversal, connectedness of the product cells keeps the orientation from vanishing or changing sign. For \(\epsilon>0\), take \(r=\lceil C_d\epsilon^{-d}\rceil\) with \(C_d\) sufficiently large. The expectation of the total unstable count is at most \(\epsilon\binom m{d+1}\); some deterministic choice therefore obeys this bound and retains \(\Omega_d(\epsilon^d)\) in every color.

The largeness and extra genericity in that argument do not limit the result. Replace every point of each original class by sufficiently many points in a sufficiently small neighborhood, using the same multiplicity within a class and making all augmented classes equally large. Choose their positions generically without changing any determinant sign that uses one point from each of \(d+1\) different colors. Pull a selection back by including the prototype of each selected augmented point; each retained fraction cannot decrease and any tuple stable for the augmented selection is still stable after pullback. This is the order-preserving blow-up of Bukh–Vasileuski Lemma 5, applied also edge by edge to the stability statistic.

The same reference, Theorem 1, gives the exact same-type guarantee \(\Omega_d(m^{-d^2})\), hence that lower bound even for \(\epsilon=0\). The maximum of the two lower bounds is at least a \(d\)-dependent constant times their expression in (3).

## 2. Upper bound

Use the construction in §§1–2 of the exact manuscript, now with \(F=\lfloor m/2\rfloor\) focal colors, and choose \(b=\lfloor(m-F)/d^2\rfloor\). For all sufficiently large \(m\) depending on \(d\), \(F\asymp m,\ b\asymp_d m\), and \(T=b^d\asymp_d m^d\). There are \(d^2b\) distinct singleton anchor colors, plus any unused singleton colors. Each of the \(F\) focal colors is an independently perturbed copy of the same prototype midpoint grid \(V^d\), with \(|V|\ge T/4\). Preserve all the strict pair/anchor signs from that construction for each focal color simultaneously by choosing the perturbations sufficiently small and generic. This is possible even for initially coinciding focal prototypes. Equal class sizes are again obtained by small cloud blow-ups of the singleton colors.

Take any nonempty selection with at most \(\epsilon\binom m{d+1}\) unstable tuples. For focal color \(f\) and coordinate \(i\), let \(l_{fi}\) and \(u_{fi}\) be the lowest and highest midpoint indices in the retained point prototypes for this coordinate. The \(u_{fi}-l_{fi}\) intermediate levels yield distinct hyperplanes from the \(i\)-anchor groups, each strictly separating the two retained points at the extreme midpoint indices. Together with focal color \(f\), the corresponding anchor colors yield that many distinct unstable color tuples. The digit encoding makes the anchor tuples distinct within one coordinate; different coordinates use disjoint anchor groups and different focal labels also give distinct tuples. Therefore
\[
           \sum_{f=1}^F\sum_{i=1}^{d}(u_{fi}-l_{fi})
                         \le\epsilon\binom m{d+1}.
\]
For some focal color \(f\), the inner sum is \(O_d(\epsilon m^d)=O_d(\epsilon T)\). This color retains at most
\(\prod_{i=1}^d(1+u_{fi}-l_{fi})\le (1+O_d(\epsilon T))^d\)
grid prototypes and its original class has \(|V|^d\ge (T/4)^d\) points. The resulting retained fraction is \(O_d((\epsilon+T^{-1})^d)\), as needed. The finitely many smaller \(m\) are covered by increasing the constant. Cloud blow-ups do not affect the argument: any choice from the anchor neighborhoods separates the same focal extrema.

## 3. Relation to previous work

The heavy-cell lower argument is a direct use of the cited 2024 paper. At \(\epsilon=0\) the upper construction is the same sharp partite obstruction in the companion. For positive \(\epsilon\) allocating a positive proportion of colors to focal copies, rather than one exceptional class, is needed so the instability bound responds to the global fraction of all \(\binom m{d+1}\) color tuples. Searches for the exact formulation and matching dependence are supplementary; semialgebraic regularity results address related approximate uniformity notions, so no standalone priority or ranking is asserted independently of the exact package.
