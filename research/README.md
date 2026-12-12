# Research drafts · 12 December 2026

These are AI-assisted proposals on `work-research`. The drafts have been reviewed internally. Selected arguments have finite checks below. They have no Lean certification or external peer review. They are outside the public catalog and ranking.

[Estimated placements by contribution](PLACEMENTS.md) use the pre-session ranking as a comparison. The [prior-work log](PRIOR-WORK.md) lists withdrawals, revised estimates and the remaining claims.

## 1. Coplanar points on smooth submanifolds

[Green, Problem 73](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=35) asks whether sufficiently high ambient dimension forces five coplanar points on a smooth codimension-two submanifold. [Sarkar](https://arxiv.org/abs/2610.14032) proves this for all $n\ge6$ and gets six points for $n\ge7$. He also discusses earlier results of Makeev and Karasev–Volovikov. The large-dimension question was already answered.

**Proposed advance.** The least ambient dimension forcing five points is **five**, and the same threshold holds for **six**. The assertions are local in every nonempty open patch. No prescribed shape is imposed.

| Draft | Result or method |
|---|---|
| [Dimension four](extremal/dimension-four.md) | $f(4,2)=4$. A radial quartic perturbation of complex squaring rules out five points. |
| [Five points](extremal/PROOF.md) | A shorter proof in dimension five for $C^3$ graphs using conic interpolation and an odd root of a determinant. |
| [Six points](extremal/six.md) | A stronger smooth result. The extra interpolation condition uses a moving set of six nodes. A persistent triple root requires a separate weighted Taylor expansion. |
| [Higher dimensions](extremal/higher-dimensions.md) | At least $2\lceil(n-2)/2\rceil$ points for $n\ge7$, or $2n-4$ when a normal Hessian is definite. This extends Sarkar's star-shaped section method. |
| [Upper bound](extremal/upper-bound.md) | An explicit polynomial graph gives $f(n,2)\le2n-2$ for $n\ge5$, including planes projecting onto lines. |

**Sharp bound with definite curvature in all dimensions.** The [general proof](geometry-next/definite-all-dimensions.md) gives exactly $2n-3$ points at a point with a definite normal Hessian for every ambient dimension $n\ge4$. For unrestricted smooth submanifolds it gives $2\lceil(n-2)/2\rceil+1\le f(n,2)\le2n-3$ for $n\ge5$, improving both higher-dimensional estimates above. The proof deforms a finite sample measure into continuous angular measure to obtain a nonzero integer degree.

The [disk-bundle argument](geometry-next/seven-definite.md) and [generic polynomial construction](geometry-next/seven-upper.md) give exactly seven points with a definite normal Hessian in ambient dimension five. They narrow the unrestricted range to $6\le f(5,2)\le7$. Review priority goes to the degeneracies of the Hessian pencil in Sections 4–5 of the six-point proof and uniformity over limiting planes in dimension four.

## 2. Optimal nonadaptive measurements on folded cubes

The [folded-cube draft](folded-cubes/PROOF.md) proposes
$\beta(F_n)\sim\Psi(F_n)\sim 2n/\log_2 n$.
Both even-to-odd ratios tend to one, contrary to the prediction of two in [Lü and Ye, Question 7.2](https://arxiv.org/abs/2012.00396v2). The key step is recovering signs of absolute measurements using low-degree interpolation modulo powers of two, followed by recovery of sparse missing readings. The previous [Kiwi partial](../partials/wave-16-8-folded-cube-doubly-resolving/PROOF.md) has upper constant four. The [local parameter proof](folded-cubes/local.md) gives $\varphi(F_n)=\Theta(n^{2/3})$ by discrepancy rounding and double sampling. Its parity ratio and the proposed additive gap remain unresolved here. Review priority goes to the simultaneous quantifier over inputs in the random construction.

## 3. Diameter of sumset races

The [lower bound](additive/quadratic/near-quadratic.md) and [subquadratic construction](additive/quadratic/subquadratic.md) propose
$$
H^2/\log H\ll\nu(H)\ll H^2/\sqrt{\log H}
$$
for [Fox, Kravitz and Zhang's diameter problem](https://arxiv.org/abs/2506.05691). This pins down the exponent at two. A factor of $\sqrt{\log H}$ remains. The construction prescribes every difference in $\{-1,0,1\}$ exactly by reading different bits of the same interval arrangement at different times. The lower bound uses the fact that every subword of a canonically chosen shortest representation is itself canonical. This lets one count many distinct sums at once and compress all the late sumsets together.

The [earlier draft](additive/race-diameter.md) gives the weaker lower bound $H^{9/5}$ by a planar lattice argument. The [previous Kiwi bounds](../partials/audit-b8-sumset-race-diameter-bounds/PROOF.md) were $H^{3/2}\ll\nu(H)\ll H^2$. The new proof uses the earlier central interval and short-word rounding ideas and is independent of the planar lattice model.

## 4. Cyclic pattern avoidance and seaweed meanders

The [enumeration draft](enumeration/PROOF.md) proposes pure exponential asymptotics by parity for cyclic permutations avoiding 132 and 213. The computable growth constant lies strictly between 1.322 and 1.34. The limiting proportion of balanced permutations at even sizes and the limiting proportion ending in a singleton are positive. This would answer [Huang's Problem and Conjecture 5.1](https://arxiv.org/abs/1808.08462v2) and [Laudone's Question 4.13](https://arxiv.org/abs/2607.21466v1). A finite rational computation is part of the proof. A [further certificate](enumeration/LAUDONE.md) proves the proposed inequality of Laudone’s Conjecture 4.12 for every size, with equality only at 3 and 5.

The [seaweed theorem](enumeration/MIDDLE.md) proposes strict log-concavity **at every interior index simultaneously for all sufficiently large sizes**. The [low-index](enumeration/SEAWEEDS.md) and [high-index](enumeration/HIGH.md) estimates also give asymptotics for fixed index and fixed defect. The interior argument shows that diagrams without a common cut are exponentially rare for every positive weight per cycle. [Lu's Conjecture 5.5](https://arxiv.org/abs/2610.25547v1) asks for weak log-concavity for every size, including any finite exceptions left by the asymptotic argument.

## 5. Residues of perfect matching counts

For independent edge probabilities bounded away from zero and one, the [matching draft](algebra/PROOF.md) proposes asymptotic uniformity modulo **every fixed integer** for uniform hypergraphs of edge size at least three, and every odd modulus for graphs. It includes arbitrary fixed part profiles, tensor permanents and finite-ring weights subject to an additive character condition. The [supplement](algebra/sparse.md) treats sparse inputs, uniform finite fields of arbitrary size, and growing moduli. For example, for random triples on $3n$ vertices the dense Bernoulli result covers every power of two of size $o(n)$.

The [stronger sparse theorem](algebra/sparser.md) gives uniformity modulo every fixed integer when $n^{r-2}\min_e\min(p_e,1-p_e)\to\infty$ for edge size $r\ge3$. The proof uses a collection of disjoint independent column sets and rotates the part in which an extra vertex is left uncovered.

The starting points are [Sun, Yang and Zeng](https://arxiv.org/abs/2608.06391v2) and [Kiwi Wave 10.3](../results/algebra-and-coding/wave-10-3-random-bipartite-permanent-mod-3/PROOF.md). The hypergraph result is a proposed extension. We have not located a named conjecture for its full statement.

For a uniform binary square matrix, the [permanent modulo eight](algebra/mod-eight.md) has a proposed exact limiting law conditional on the rank deficit over $\mathbb F_2$. At deficit four the limiting probability of residue four is $(1-2^{-18})/2$, and all the remaining probability lies at zero. The same draft gives the distribution of the first potentially nonzero bit at each fixed deficit. [Its appendix](algebra/mod-eight.md) contains a separate replay for 2,500 finite identities.

For ordinary $G(N,1/2)$ on even $N$, the [hafnian argument](algebra/HAFNIAN.md) proposes the complete limiting law of the number of perfect matchings modulo eight. At binary nullity eight the mass at four is $(1-2^{-35})/2$, and the remaining mass is at zero. The deterministic bound $2^{\lceil d/4\rceil}$ dividing the count is best possible at every even binary nullity $d$. See the [high bits](algebra/HAFNIAN-HIGH.md) and [prior results](algebra/HAFNIAN-PRIOR.md).

## 6. Special cases of Letac's fairness question

The [probability draft](probability/PROOF.md) concerns [Green's Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf). For independent finite integer variables whose sum is uniform on its support, it proposes fairness of both variables when one support is a short arithmetic progression plus a sufficiently distant point. For fixed progression length, the spacing can grow almost linearly with the distant point. The proof uses Laurent series, Galois conjugates and the Schinzel–Zassenhaus bound. The general question remains open.

The [three-point theorem](probability/trinomials.md) covers every length when one of the two gaps, after dividing both by their greatest common divisor, is at most three. The [extension to gap four](probability/spacing-four.md) brings the coverage to all smaller reduced gaps through four. [Kenjaev](https://doi.org/10.5281/zenodo.23311094) already treats gap three, leaving gap four as the proposed extension. [Yu](https://doi.org/10.5281/zenodo.24803286) covers the progression case when the step divides the last point. The proofs use exact finite checks and also give a short alternative for gap two.

## 7. Ramsey numbers of cycles with leaves

The [Ramsey theorem](graphs/PROOF.md) and [unbalanced case](graphs/equality.md) propose a complete formula for a cycle of length $2m$ with $k$ leaves attached to a single vertex. For **all** $m\ge4$ and $k\ge1$,
$$
R(H_{m,k})=\max\{3m+k-1,2m+2k-1\}.
$$
This agrees with the small-leaf prediction of [Low and Kapbasov](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf), contradicts their large-leaf prediction when $k+m$ is odd, and answers [Shah's Question 6.1](https://arxiv.org/abs/2612.03131v1). For $k<m$, Jackson's theorem gives the freedom to choose which vertices to leave off an opposite-colour cycle. For $k\ge m$, the proof separates balanced colourings from those with an unequal colour degree. No finite computation is required. The same formula with the larger leaf count also follows for two leaf counts differing by at most $m$.

A [further off-diagonal result](graphs/off_diagonal.md) gives an explicit formula beyond that range for smaller leaf count $k<m$ and larger count $m+k<l\le0.05m^{10/9}$ for sufficiently large $m$, plus two finite ranges. The extremal coloring can require more than two cliques.

## 8. Colorful convex partitions for prime powers

The [prime-power draft](colorful-next/digit-packets.md) extends [project P1](../projects/colorful-convex-partitions/README.md) by splitting a color into groups of sizes prescribed by the digits of its capacity in base $p$. A chain-level averaging argument permits this splitting modulo $p$. This gives a sufficient criterion for [Holmsen, Kynčl and Valculescu’s Conjecture 3](https://arxiv.org/abs/1602.02264), including new profiles for arbitrarily large prime powers. Section 5 gives a stronger criterion with a greedy algorithm for fixed baselines. The full conjecture remains open.

## 9. Prescribing the fluctuations of Ehrhart coefficients

The [Ehrhart draft](ehrhart/PROOF.md) extends [Wave 3.7](../results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md) from least periods to the **values** of the coefficient fluctuations $c_i(k)-c_i(0)$, up to one common positive integer scale. It proposes necessary and sufficient conditions with all face indices prescribed simultaneously, even with central symmetry. Below the penultimate degree, any rational fluctuations of the allowed periods vanishing at zero are possible. The polynomial part and minimum scale remain open.

## 10. Panzer’s Speyer polynomial formulas

The [matroid draft](matroid/panzer-47.md) proposes both full polynomial identities and the $r=1$ case of Conjecture 4.12. The two identities are the subject of [Panzer’s Conjecture 4.7](https://arxiv.org/abs/2506.18788v1) for $K_{3,n}$ and $K_{1,1,1,n}$. [Project P3](../projects/speyer-g-polynomial-and-panzer-n2/README.md) previously gave a coefficient. The argument counts chains of violations of the cyclic-flat constraints on Delannoy paths.

## 11. Algebraic independence of word-border probabilities

The [border draft](words/PROOF.md) proposes joint algebraic independence of the limiting probabilities of every realizable exact set of proper border lengths, across all alphabet sizes $q\ge2$. The longest-border probabilities inherit this property. This is a self-posed strengthening of [Wave 44.5](../results/enumerative-combinatorics/wave-44-5-unbordered-word-limit-transcendence/PROOF.md), using multivariate Mahler specialization. The limits and the underlying recurrence were already known.

## 12. Periods of parallel chip-firing

[Two constructions and a maximum principle](fresh/PROOF.md) propose counterexamples to [Ji, Li and Wang, Conjectures 3.8 and 3.13](https://arxiv.org/abs/2407.15889v3). Reversing one or two arcs gives periods exponentially larger than their factorial predictions. For the maxima over orientations the proposed logarithms are $n\log n+O(n)$ on $K_n$ and $2n\log n+O(n)$ on $K_{n,n}$. For a fixed graph the **set** of attainable periods stabilizes at high chip counts, strengthening Conjecture 5.1.

The [minimum-period theorem](fresh/stability.md) gives an exact formula at every threshold when the number of chips can be **at least** that threshold. A monotone iteration constructs schedules attaining the primitive firing-count lower bound. This distinction between an exact total and a lower bound on the total matters for the question following Conjecture 5.1.

The [period spectrum](fresh/spectrum.md) gives bounded-degree strongly connected orientations with exponentially many different least periods at the same chip total, even with primitive firing counts in $\{1,2\}$. This is a separate extension using a two-layer threshold circuit.

The [timer construction](fresh/timer.md) realizes every even period through $2^{b+1}$ on one bounded-bandwidth graph of $O(b)$ vertices at every fixed total above twice the number of arcs. Odd periods are impossible there at those totals.

## 13. Online carpooling

The [prefix discrepancy draft](external/carpooling.md) proposes the sharp order
$$
\min\{n,\log\log n+(\log T/\log n)^{1/3}\}
$$
for all $T\ge n$ under pair probabilities comparable to uniform, including adaptive laws. Greedy attains this bound. This covers [Wengiel’s Question 4](https://arxiv.org/abs/2610.34410v1) and extends the time range. The proof uses a convex potential whose value is unchanged by collisions at crowded scores.

The [terminal discrepancy theorem](external/terminal.md) proposes a two-sided equivalence for all fixed sparsities in both the binary and signed models of Wengiel’s Question 3. For $0<\delta\le1/n$ the optimal terminal radius at failure probability $\delta$ has the order of the optimal expected prefix discrepancy over $\lceil1/\delta\rceil$ steps. The rule is existential. The unknown prefix exponent for larger sparsities remains open.

## 14. No four on a circle or line · unranked method notes

**Prior work and withdrawal from the estimates.** [Hara's November supplement](https://github.com/renomu/No-Four-on-a-Circle-Problem-in-the-Grid/blob/2181ef8a1fd85602f7910ef985945ee0d103ab62/JCTA_Supplementary_Code/README.md#L20-L36) reports the limiting coefficient $5/2$. [Guo's November theorem statement](https://github.com/VictorZhenyuGuo/The-No-Four-On-A-Circle-Problem/blob/dd5eb7052b864c34cb562bb41c694db080358fc0/LiteralMainTheorems.lean#L70-L72) gives the stronger lower bound $5n/2-O(n/\log n)$ for the same problem. We have not independently verified these proofs. We retain our matching calculations as method notes only and do not claim a new bound.

The [grid proof](incidence/PROOF.md) proposes at least $(2+c)n$ points in the $n$ by $n$ grid for some absolute $c>0$ and all sufficiently large $n$. [Ghosal et al., Theorem 1.5 and Remark 6.5](https://arxiv.org/abs/2607.05255v1) obtained $(2-o(1))n$ and suggested inclusion-exclusion. The starting point here is a product formula for the average number of eligible additions after two matchings.

The [third matching](incidence/third.md) strengthens this to $(13/6-o(1))n$. It estimates high moments of the admissible degrees conditional on old partners along lines and across perpendicular bisectors. The details of the joint matching tests are the main review priority.

Two further weight choices give [more than $2.1936n$](incidence/sharper.md) and [more than $2.235n$](incidence/biased.md) points. The latter uses the positions of the old partners in the same row and column. Its four degree bounds use a finite rational certificate.

The [last matching calculation](incidence/boxes.md) gives $(2+101/297-o(1))n$, in particular more than $2.34n$ for large $n$. It uses a table of joint weights for the row and column partners and separate weights on the two diagonals. Its [finite certificate](incidence/verify_boxes.py) proves the numerical estimates.

## 15. Disjoint covering systems

The [quadratic bound](numbers/quadratic.md) proposes $n\le(m+1)^2/2$ for the largest modulus occurring $m$ times when all others occur once and the smallest modulus is at least three. The limiting upper envelope $\limsup n/m^2=1/2$ is sharp. A prime above three forces a strict asymptotic gap. [Hashimoto](https://arxiv.org/abs/2603.26043v2) proved finiteness. His Problem 4.1 and Conjecture 4.2 concern **each** multiplicity, which the asymptotic statement leaves open.

The [three-prime classification](numbers/triples.md) gives exactly $(2^p-2)(2^q-2)(2^r-2)$ labelled irreducible systems of length $pqr$ for distinct primes. It also describes the possible supports at a maximal modulus $p^a q^b r^c$. This extends examples of [Kadosh and Schnabel](https://arxiv.org/abs/2611.39050v1) using the diagonal boxes known in tiling theory.

## 16. Invariant sets under Ewens permutations

The [probability equivalent](permutations/PROOF.md) addresses [Burnette, Section 6](https://arxiv.org/abs/2611.41875v1), taking permutation size to infinity first. It proposes a positive periodic factor for all $1/(2\log 2)<\theta<1/\log 2$ and genuine oscillation outside a locally finite exceptional set. The [conditional count result](permutations/multiplicity.md) gives phase-subsequence limits and tail order $x^{-c}\log x$ with $c=-\log_2(\theta\log 2)$. These arguments rely heavily on [Green and Sawhney](https://arxiv.org/abs/2604.28116v1). Whether $\theta=1$ is exceptional and the monotonicity question in Green’s Problem 87 remain open here.

## 17. Discriminants and Hermite matrices of derivatives

The [ordinary Gram factorization](analytic/PROOF.md) is unranked. See [the 27 November public proof](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md) of [Riener and Shapiro’s Conjectures 1.1 and 6.5](https://arxiv.org/abs/2605.25743v3) for every degree and derivative order. It writes the discriminant as a sum of squares in root differences. It also gives centered outlier formulas and propagates the obstruction to the more restrictive square-graph certificates. The [directional result](analytic/directions.md) treats all derivatives of a definite symmetric pencil in the defining direction, with the second direction anywhere in the closed hyperbolicity cone. Both arguments use [Kummer’s pencil](https://arxiv.org/abs/2008.13452v2).

## 18. Intersecting families

The [clique-intersection draft](horizon/PROOF.md) proposes [Fang and Huang’s Question 7.2](https://arxiv.org/abs/2611.27793v1) including uniqueness and the cross-family version. For every sufficiently large $t$ and every uniformity $2\le k<t$, the extremal density is $2^{-\binom tk}$. The case $k=2$ is the source’s result. A [linear-system lemma](horizon/linear.md) handles $k=t-1$.

The [separated-block theorem](horizon/separated.md) gives a partial solution of the Chung–Frankl–Graham–Shearer translate-intersection conjecture. For sufficiently large $m$, if any two distinct translates of the $m$-point pattern differ by at least $400\log_2 m$ deletions, the conjectured sharp density follows in every finite group. In cyclic groups the one-family bound follows for almost all patterns of size $m$, uniformly over the group size. The proof tunes all overlapping block marginals simultaneously.

The [typical target theorem](horizon/patterns.md) covers almost every labelled $k$-uniform hypergraph on $t$ vertices for $3\le k\le t-3$, with a single conclusion valid for every ambient size. Its final section treats agreement on a copy. The [close-translate extension](horizon/close.md) covers the one-family inequality for certain groups of blocks that can differ by one deletion inside a group. It requires separation between groups and compatible binary codes.

## 19. Neighbourly codes

The [code theorem](topology/PROOF.md) proposes the exact size $3\cdot 2^{k-2}$ and uniqueness up to symmetries for every weight $k\ge 2$. [Grytczuk, Kisielewicz and Przesławski](https://arxiv.org/abs/2611.35194v1) already established the size through eight and [Eriksson](https://doi.org/10.5281/zenodo.24731706) the uniqueness through seven. The refinements to GKP Lemmas 6.11–6.12 are the two-incidence bound with one private pair and the $3/2$ volume estimate with none.

## 20. Irrationality exponents for first-order Mahler equations

The [Mahler draft](transcendence/PROOF.md) proposes rationality and base independence of the exponent at all irrational integer specializations under its convergence assumptions, extending [Badziahin](https://arxiv.org/abs/1806.02946) and [Rajchert](https://arxiv.org/abs/2411.10733). The [algorithm](transcendence/EFFECTIVE.md) gives arbitrary precision and exact termination when the exponent exceeds two. Deciding equality with two, higher-order equations and the general automatic-number question remain open here.

## 21. Tamari rowmotion

The [stack conjugacy](dynamics/PROOF.md) addresses [Adenbaum et al., Conjecture 6.8](https://arxiv.org/abs/2609.12983). It gives matching time averages whenever either converges, including all rational and almost all real points. The [staircase calculation](dynamics/order.md) gives exact order $2p$ for semilength $p\ge3$, including the classical Tamari case. Existence of every irrational orbit average for arbitrary paths is left open.

## 22. Counting Eulerian orientations

The [orientation draft](asymptotic/Eulerian-orientations.md) proposes the optimal order for the minimum number of Eulerian orientations over $d$-regular pseudographs at every fixed even $d\ge4$. The correction to the exponential term has order $\sqrt{n/\log n}$. [Srimani, Verstraëte and Yang, Section 7](https://arxiv.org/abs/2611.29726v1) ask for this as a first step. The explicit constant of Conjecture A remains open.

## 23. Cartesian squares of binary polytopes

[Lee](https://doi.org/10.5281/zenodo.24687463) already reports a binary counterexample to additivity in dimension 1,104,336 for [Liu, §7.3](https://arxiv.org/abs/2611.33631v2). Our [smaller construction](polyhedral/PROOF.md) uses dimension 31, has extension complexity 52 and admits a formulation for its square with 103 inequalities. This leaves the matroid base polytope case open.

## 24. Disjoint Cayley trees

The [packing estimate](asymptotic/Cayley-packing.md) extends Wave 43.5 to all $k=o(n)$ and adds a logarithmic asymptotic up to maximal packing. The [all-orders expansion](asymptotic/cayley/PROOF.md) gives a relative equivalent uniform through $2k/n\le1-\epsilon$ for each fixed $\epsilon>0$. See the [joint degree limit](asymptotic/cayley/DEGREES.md) and [sources](asymptotic/cayley/SOURCES.md). An [endpoint estimate](asymptotic/cayley/endpoint.md) determines the order-$n$ correction to the logarithm relative to the factorial ratio whenever $n-2k\to\infty$. The [saturation proof](asymptotic/cayley/saturation.md) extends the same correction through maximum packing. For even $n$ and $k=n/2$ it gives $\log P_k=-\binom n2+n(1/4+(\log 2)/2)+o(n)$. A relative equivalent at saturation remains open. See the [priority addendum](asymptotic/cayley/ADDENDUM.md) on prior exact counting formulas.

## 25. Higher-dimensional grid flats

The [list-coloring proof](lowgeometry/PROOF.md) revisits the problem of the now-excluded Wave 8.6 and compares directly to Ghosal, Goenka and Keevash. For Green 74 it gives $\Omega_d(N^{d/2}(\log N)^{1/4})$ points without three collinear or five coplanar when $d\ge5$. [Yu](https://doi.org/10.5281/zenodo.24805449) has a stronger construction at $d=7$ and $d\ge9$. The comparison for this specialization favors the present bound at $d=5,6,8$. The general exponent question remains open.

## 26. Weighted Ehrhart series

The [fiber argument](polyhedral/fibers.md) extends Wave 15.4. In corank one it characterizes positivity of the reduced numerator and separately classifies compatible triangulations. The general higher-corank case remains open.

## 27. Divisor words

The [short-interval reduction](diophantine/divisor-words.md) extends Wave 60.8. The normalized lower constant rises from $1$ to $1549/1273$ for the maximum and mean, with a corresponding almost-sure estimate. Exact growth remains open.

## 28. Double fundamental bijection

The [counting recurrence](diophantine/period-two.md) extends Wave 12.2 and gives counts 3,256 and 6,063 at sizes 14 and 15. The draft includes instructions for its C++17 replay. [He](https://doi.org/10.5281/zenodo.25033302) gives a recurrence for every iterate. The proposed contribution here is a bound for the count and the bit complexity using partial injections. The asymptotic growth remains open.

## 29. Matching gaps in layered posets

The [stability argument](polyhedral/matching.md) extends Wave 7.7 to arbitrary overlaps of the matchings at consecutive boundaries. The full graded-poset problem remains open.

## 30. Pair-labelled graphs

The [sampling and degree argument](pairs/PROOF.md) extends Wave 49.4, giving existence of a limiting edge density and narrowing its range to $[0.0692984375,0.0703125]$. The last paragraph exhibits an obstruction to tightening the degree estimate to zero.

## 31. Subsequence covers by words

The [interval and Gram matrix argument](cross/words.md) extends Wave 35.6. For an alphabet of $p$ letters the lower bound rises to $2p/9$. An explicit construction uses $p-1$ words for $p\ge5$.

## 32. Gibbs walks and continued fractions

The [regeneration argument](newnumber/PROOF.md) addresses [Prohaska and Sert, §1.2.1](https://arxiv.org/abs/1907.08090v3) on full shifts. It also gives an exact joint flow criterion for Möbius transforms of bounded-digit continued fractions. Each fixed irrational translate is almost surely Gauss normal for natural Hausdorff measure. The method builds on the comparison repository’s non-bad-approximability proof. Arbitrary stationary ergodic increments remain outside the argument.

## 33. Condorcet elections

The [probability calculation](newprob/PROOF.md) treats independent uniform rankings at all relative growth rates of voters and candidates. With $m$ voters and $n$ candidates tending to infinity and $\log n=o(m)$, the chance of a strict winner is asymptotic to $\sqrt{8\pi\log n}/n$. The draft explains the discrepancy with [Pittel’s Theorem 1.1(b)](https://arxiv.org/abs/2506.20613v5).

## 34. Sandpile groups

The [bipartite proof](algebranew/PROOF.md) addresses the remaining case of [FKSW Conjecture 1.3](https://arxiv.org/abs/2607.08607v1) by separating the moment calculation by rank parity. It relies on [Singhal’s restricted moment estimate](https://arxiv.org/abs/2607.10056v1) and also treats both vectors of degrees modulo each fixed power of two.

The [multipartite extension](algebranew/multipartite.md) treats [Singhal’s thesis, Conjecture 4.1.1](https://escholarship.org/uc/item/3f60f3nf) for at least three parts. The [connectivity-window argument](algebranew/window.md) treats sparse Bernoulli sampling on arbitrary hosts of minimum degree at least $(1/2+\epsilon)n$ for fixed $\epsilon>0$. At bounded expected isolate counts, it separates the isolate set and the finite group at any fixed collection of primes. For $G(n,(\log n+c)/n)$ it predicts a Poisson free rank of mean $e^{-c}$, independent in the limit of the finite group at those primes.

## 35. Carousel tournaments

The [coefficient estimate](newstructure/PROOF.md) addresses [Sikora and Kuc’s Question 9.2](https://arxiv.org/abs/2612.14000v1). The result covers all host sizes up to a universal factor. Exact extremality and uniqueness remain open in general.

## 36. Equilateral sets

The [homogeneous comparison](newgeo/PROOF.md) gives matching dimension bounds of order $1/\delta$ for every fixed excess over $n+1$ at $p=2-\delta,4+\delta$. The sharp constants and the general linear upper bound are outside this result.

## 37. Bernstein functions

The [Alzer–Berg boundary argument](newanalysis/PROOF.md) gives strict concavity and a sharp endpoint slope. It uses earlier contact results and a [2,500-box interval verification](newanalysis/verify.py) for the compact range. The endpoint slope proof is analytic.

## 38. Arithmetic laws at the connectivity hitting time

The [stopping-time argument](algebranew/hitting.md) gives joint asymptotic independence of the primary cokernels of several matrices built from the same random graph, including independence from the clock. At odd primes one may take adjacency, the sandpile group and the signless Laplacian together. There are residue restrictions on the pencil and the primes must be fixed in advance.

## 39. Johnson metric dimension for all fixed sizes

The [finite optimization](extremal26/PROOF.md) extends Wave 32.3 to every fixed $k\ge5$, giving the leading term up to $O_k(1)$. For instance the proposed metric dimension of $J(n,5)$ is $251n/628+O(1)$. The optimization can grow rapidly with $k$.

## 40. Discrepancy and Poisson correlations

The [construction](dynamics26/PROOF.md) proposes an answer to Tan–Zhang–Zhou, Open Problem 6.1. Requiring all fixed Poisson correlation orders, even uniformly in the shifts, leaves the best star discrepancy constant unchanged. The value of that constant remains unknown.

A separate [counterexample](dynamics26/INHOMOGENEOUS.md) answers two questions of Tang–Zhou. Here convergence is pointwise at every nonzero shift. At a chosen shift the normalized counts have infinite limsup for every weaker power scale.

## 41. Finite weighted adjacency spread

The [finite classification](spectral26/PROOF.md) addresses Hou–Lu §8 using their graphon calculations. For each fixed weight strictly between zero and one it identifies every extremal graph for sufficiently large orders, including selection between the two patterns at coexistence. The order threshold is ineffective. The earlier graphon classification by He is credited in the proof.

## 42. Symmetric rendezvous

The [deadline bounds](stoch26/PROOF.md) give limiting optimal failure probability of order $\delta^2$ at $(4-\delta)n$ visits as $\delta\downarrow0$. The [compression argument](stoch26/compression.md) gives computability of the limiting mean and deadline values, without evaluating them in closed form. The [search notes](stoch26/PRIOR.md) identify earlier results of Long and others.

## 43. Arithmetic decorrelation in the random graph process

The [exact update argument](algebranew/refresh.md) allows repeated observations of the same matrix at the same prime. Starting at connectivity, every diverging gap in the number of edges gives asymptotic independence for fixed lists over a subquadratic horizon. A fixed gap $m$ retains dependence. For the sandpile counts the conditional limiting covariance on a compact window of the isolate clock is $2(p-1)p^{-m}$.

## 44. Optimal symmetric rendezvous just above one round

The [three-role strategy and lower bound](stoch26/after-one.md) give an exact limiting failure formula at $\lfloor (1+h)n\rfloor$ visits for $0\le h\le0.0003$. This addresses a small interval in Dani et al. §5. It leaves most of the deadline curve open.

## 45. Edge deletions at the spectral Moore transition

The [switching and path calculation](eigen26/PROOF.md) refines Badalov’s threshold result for Gupta’s question. At second eigenvalue bound $5/2$ and order $2k+4$, exactly twelve deletions are necessary in the worst case for all large degrees $k$. The draft also gives rigidity of the contracted paths and an asymptotic above the threshold.

## 46. Balanced gamma vectors for graded posets

The [color class rounding argument](poly26/PROOF.md) gives a partial result with up to $n/(1000\log n)$ levels for sufficiently large $n$. It assumes real-rootedness of the descent polynomial or a condition on the gamma coefficients. The rectangular example is unconditional within its size range. Nevo–Petersen’s general conjecture remains open.

## 47. Six-point quantitative Helly numbers

The [parity bounds and polytopes](geom26/PROOF.md) extend the five-point work of Wave 2.6. For exactly six points the proposed lattice Helly numbers are $2,8,20,40$ in dimensions one through four and $2^{d+1}+14$ for $d\ge5$. Dong’s general upper bound and the known planar case are credited in the proof. The low-dimensional certificates use integer arithmetic.

## 48. A uniform construction for quantitative lattice Helly numbers

The [ordered sign construction](geom26/general.md) attains Dong’s upper bound in all dimensions $d\ge k-1$ for every $k\ge2$. The resulting formula is
$$
 c(\mathbb Z^d,k)=g(\mathbb Z^d,k)=2^{d+1}+\binom{k}{3}-k.
$$
The proposed new range begins at $k=6$. This single construction supersedes the five-dimensional table and its lift in §47. The lower-dimensional results of that section are separate. No claim is made for all $k>d+1$.

## 49. Large even cycles versus even rims

The [Ramsey proof](early/cycles/PROOF.md) proposes $R(C_{2n},K_1+C_{2m})=4n-1$ simultaneously for $2\le m\le n$ and all sufficiently large $n$. This covers the large diagonal case attributed to Surahmat, Baskoro and Tomescu (2008). The threshold is ineffective in practice. For $m<n$ a [structural argument](early/cycles/critical.md) gives star-critical value $2n+m$ in the added-edge convention.

## 50. Secretary problems with rank-dependent losses

The [series test](early/secretary/PROOF.md) addresses [Gnedin, 2007, §3](https://arxiv.org/abs/0705.2976). For nondecreasing nonnegative losses $q$, finite Poisson risk and bounded optimal risks in finite samples are both equivalent to $\sum_{r\ge1}r^{-2}\log(1+q(r))<\infty$. Rank rules, memoryless rules and full-information rules share the criterion. Their optimal values can differ. The [literature notes](early/secretary/PRIOR.md) explain the older rank-rule obstruction.

## 51. Counting period sets of words

The [binary partition argument](early/periods/PROOF.md) proposes a relative asymptotic for the counts studied by Guibas and Odlyzko in 1981. The leading asymptotic for their logarithms was already proved by Rivals, Sweering and Wang. The new estimate includes a phase-dependent series. Whether it is constant remains open. The draft also gives a two-word asymptotic and distributional consequences for a uniformly chosen period set.

## 52. Quantitative Helly bounds from 2016

[Averkov et al., Questions 1 and 2](https://arxiv.org/abs/1602.07839) concern arbitrary discrete sets and lattices respectively. The [planar proof](geom26/plane.md) gives sublinear growth for any discrete planar set of finite Helly number. Its argument constructs arbitrarily large empty convex polygons by stabilizing finite configurations. A [finite proof](geom26/effective.md) also gives a recursively computable threshold. The [lattice estimate](geom26/uniform.md) gives the proposed uniform bound $C2^d k^{(d-1)/(d+1)}$ for $d\ge2$ through $\log k\le d^3/(1000\log d)$. The [full lattice argument](geom26/all.md) now proposes an answer to Question 2 for **all** $d,k\ge1$. Question 1 in dimensions at least three remains open.

## 53. Two extensions of the classical counting and stopping problems

For [secretary losses with divergent risk](early/secretary/growth.md) and $\log q(r)=o(r)$, an integral controls the optimal growth for each information class. For example $q(r)=\exp(r/\log r)$ at large ranks gives $\log V_n=n^{1/e+o(1)}$. This is a further question prompted by §50.

For [uniform period sets](early/periods/oscillation.md), a three-valued statistic obtained by descending to successive borders has no limiting distribution. The rational check distinguishes two phases. This is a consequence of §51 and does not settle whether the aggregate counting factor is constant.

## 54. Consecutive gaps on a circle (1949)

The [one-sided proof](early/gaps/PROOF.md) proposes the sharp order $\log r$ for the excess in the longest span and the deficit in the shortest span in the de Bruijn–Erdős problem. [Korsky](https://arxiv.org/abs/2609.07196v2) proved divergence with order at least $\sqrt{\log r}$ for these two quantities and settled the order for the ratio. The draft combines a moving interval estimate with a positive Riesz product. The [moment extension](early/gaps/moments.md) gives the sharp order $\min(\sqrt{p\log r},\log r)$ for every one-sided $L^p$ error in the count and span models, averaging over a block of prefixes. Two reported forum proofs could not be checked.

## 55. The Erdős book problem (1962) and the Edwards threshold

The [gap theorem](early/books/PROOF.md) proposes that a graph with at least $\lfloor n^2/4\rfloor$ edges, a triangle and at most $(1/6+o(1))n$ triangles on any one edge has just three possible limiting triangle counts divided by $n^3$, namely $4/432$, $5/432$ and $6/432$. The first two force approximate blow-ups of the triangular prism and the complement of the icosahedron respectively. This is a structural refinement of a classical theorem. Section 65 adds the family at the highest density.

## 56. Empty convex polytopes in even dimensions (2002)

[Valtr](https://doi.org/10.1007/s00454-002-2898-x) proved the planar and odd-dimensional cases. The [even-dimensional draft](early/holes/valtr.md) proposes that for fixed $d,k,n$, every sufficiently large point set in general position in $\mathbb R^d$ with at most $k$ other points in any simplex on its points contains an empty convex polytope with $n$ vertices. It uses two triangulations to isolate which simplex vertices determine the interior points. A [second proof](early/holes/nongeneric.md) extends Theorem 6 to all dimensions under a closed-hull condition.

## 57. Large gaps between sums of two squares

The [sieve and matching argument](early/squares/PROOF.md) proposes $\liminf g(X)/\log X\ge585/578$, where $g(X)$ is the largest consecutive gap up to $X$. The [2023 bound](https://doi.org/10.1093/imrn/rnac130) has coefficient $390/449$. A medium prime can cover two remaining positions when their difference equals that prime. The proof uses the Green–Tao counting theorem and a hypergraph matching theorem.

## 58. Diagonal wheel Ramsey numbers

For $W_{2n}=K_1+C_{2n}$, the [neighborhood argument](early/wheels/PROOF.md) proposes $R(W_{2n},W_{2n})\le(6+o(1))n$. [Mao et al. (2019 preprint)](https://arxiv.org/abs/1905.12414v1) discuss the general question. The [previous bounds](https://arxiv.org/abs/2604.11937) include an upper bound $8n+664$ and a lower bound $5n-O(1)$. The sharp coefficient remains open.

## 59. Rare small periods in the Guibas–Odlyzko counting problem

The [expansion](early/periods/hierarchy.md) refines §51 by counting sets with a given quotient $\lfloor n/p\rfloor$ for basic period $p$. For each fixed $j\ge2$, conditional on $p\le n/j$, the period concentrates just above $n/(j+1)$ with an exponential limit after scaling. This is a distributional extension of the classical problem.

## 60. Discrepancy of digital nets and polynomial lattices (2014)

For [Larcher’s Problems 2–3](https://arxiv.org/abs/1407.2380), the [digital argument](early/larcher/digital.md) proposes the typical lower bound $ND^*\gg_{q,d}m^{d-1}\log m$ at $N=q^m$ for fixed prime base $q$ and dimension $d\ge2$. For random matrices we also give a [bound uniform in the confidence parameter](early/larcher/uniform.md). We interpret Problem 2 with one sample size per matrix size. For polynomial lattices the typical estimate holds uniformly over monic degree-$m$ moduli. The [real lattice argument](early/larcher/PROOF.md) concerning Problem 1 supplies the pair-counting method. Its priority is uncertain because [an earlier paper](https://doi.org/10.1090/spmj/1886) could not be fully checked. We leave that result unranked. See the [literature notes](early/larcher/sources.md).

## 61. Averaging the permutation order collision probability (2016)

Let $P(n,n)$ be the chance that two independent uniform permutations of $n$ letters have equal order. The [dyadic argument](early/orders/PROOF.md) proposes a constant plus $O_\epsilon(X^{-1/2+\epsilon})$ for the mean of $n^2P(n,n)$ over $n\le X$. [Godin’s original conjecture](https://mathoverflow.net/q/230276) was disproved in 2018. We count only the quantitative refinement. The qualitative law can also be obtained from [Beker’s estimates](https://arxiv.org/abs/2605.15063).

## 62. Increasing subsequences and monotone restrictions (2014–16)

For Angel, Balka and Peres, Question 5.1, the [occupation estimate](early/walks/PROOF.md) and [refinement](early/walks/extra.md) propose an upper bound $O_X(\sqrt n\log^2 n)$ in expectation. Their simple-walk lower bound has order $\sqrt n\log n$. Section 70 below improves both sides.

For Question 5.2 and the related Brownian questions the [fixed-dimensional argument](early/walks/exponent.md) identifies a common exponent $\gamma_d$ for simple walks and the maximum Hausdorff dimension of a coordinatewise nondecreasing restriction of Brownian motion. The [strict Gaussian gap lemma](early/walks/shear.md) and [block construction](early/walks/universality.md) extend this to all centered walks with a common nonsingular finite covariance, with the exponent depending on the covariance. Strict and weak order give the same exponent. With exponential moments the bounds agree up to powers of $\log n$. The [high-dimensional argument](early/walks/high.md) gives $\gamma_d\sim 1/d$ and matching first-order exponent bounds for general centered walks with identity covariance. The exact values in dimensions $d\ge2$ remain open here. See the [source notes](early/walks/PRIOR.md).

## 63. Graphical partitions and dominance probabilities (2016)

[Pittel, p. 3](https://arxiv.org/pdf/1603.00923v1#page=3) asks for convergence rates after the earlier vanishing conjectures of Wilf and Macdonald. The [Durfee-square argument](early/partitions/PROOF.md) proposes $p(2n)=n^{-\theta/2+o(1)}$ and $r(n)=n^{-\theta+o(1)}$ for graphicality and comparability respectively. This addresses the explicit exponent questions in [Melczer, Michelen and Mukherjee (2020), Problems 15–16](https://arxiv.org/abs/2003.12872). The constant is characterized by Gaussian persistence, with $1/(4\sqrt3)\le\theta\le1/4$. The [endpoint argument](early/partitions/equivalent.md) upgrades both estimates to equivalents with finite positive leading constants. It also shows that almost every partition of even size dominated by its conjugate is graphical.

## 64. Gaps between values of binary quadratic forms (1982, 2018)

The [cofactor and ramified-prime sieve](early/forms/PROOF.md) refines the discriminant dependence in the Richards and Dietmann–Elsholtz line of work. For a single genus of typical fundamental discriminant $-D$ it gives a gap in $[X,2X]$ of length at least $(\log D)^{\log 2-1/2-o(1)}\log X$ up to constants, uniformly for $D\le(\log X)^C$. This does not improve the order in $X$ for fixed discriminant.

## 65. Edwards’ book bound (1977) and edge-regular graphs (2004)

The [dense proof](early/regular/PROOF.md) and [boundary proof](early/regular/BOUNDARY.md) propose a classification at $n=3(d-\lambda)$ for edge-regular graphs of degree $d\ge n/2$ with positive codegree $\lambda$. Combined with §55 this gives a [finite list of equality patterns](early/regular/EQUALITY.md) for Edwards’ bound. The [stability extension](early/regular/STABILITY.md) forces every limiting density $2m/n^2$ at near equality to be $1/2$, $2/3$ or $2(s-1)/(3s)$ for an integer $s\ge5$, with $o(n^2)$ edits to a corresponding pattern. This gives no quantitative edit rate. The older literature is incompletely accessible.

## 66. The planar increasing subsequence exponent (2014–16)

[Angel, Balka, Máthé and Peres](https://arxiv.org/abs/1504.04789) ask whether the planar Brownian dimension $1/3$ from their construction is best possible. We propose **$1/3<\gamma_2<1/2$**. The [lower argument](early/walks/planar-lower.md) inserts chains inside long excursions. The [upper argument](early/walks/planar-upper.md) forces gaps or changes of slope at a positive frequency of scales. Together with §62 these bounds apply to simple random walks as well. More generally the [cone lower bound](early/walks/wedge.md) and the upper argument give $p/2<\gamma_K(\Sigma)<1/2$, with $p$ the Brownian exit parameter of the complement of the transformed cone. Neither gain is numerically optimized. See the [source notes](early/walks/PRIOR.md).

## 67. The minimum booksize function (1994)

For each $s\ge5$, write $\alpha=(s-1)/(3s)$, $\lambda=(s-2)/(3s)$ and $C_s=3s(s-1)(3s-8)/(8(s-2)^2)$. The [grid optimization](early/booksize/PROOF.md) proposes
$$
 \beta(n,\alpha n^2+u)=\lambda n+\sqrt{u/C_s}+O_s(1)
$$
for $0\le u\le\epsilon_s n^2$, together with an exact integer test for all sufficiently large $n$. This uses the stability draft in §65. The intervals are nonexplicit and the global problem remains open. See the [finite checks](early/booksize/check.py).

## 68. The one-dimensional star discrepancy constant (1972, 2014)

The [envelope argument](early/star/PROOF.md) proposes $c^*>0.06659$, improving the lower bound $0.065664679\ldots$ of Larcher and Puchhammer. This is a numerical improvement for Larcher’s Open Problem 16. The exact constant is unknown. See the [source comparison](early/star/sources.md) and [rational check](early/star/check.py).

## 69. Curved boundary patches and discrete Helly numbers (2016)

A [partial extension](geom26/curved.md) of the planar argument for Averkov et al., Question 1, treats higher-dimensional polytopes with a positive proportion of separated vertices on smooth uniformly curved patches. For ellipsoids the separation condition after normalization is $n\delta^{d-2}\to\infty$. The unrestricted question in dimensions three and higher remains open.

## 70. Logarithmic corrections for increasing subsequences (2014, 2016)

The [combined result](early/walks/logarithms.md) proposes $L_n=\sqrt n(\log n)^{\theta+o(1)}$ almost surely and the analogous expectation estimate. For the simple walk with weak order $\theta=3/2$ by the [forest construction](early/walks/forest.md) and [occupation estimate](early/walks/clock.md), improving §62. For Gaussian, uniform and Laplace increments we obtain $\theta=3/4$ by [fine-bin counting](early/walks/fine.md) and [sampling the crossings](early/walks/continuous.md). This contradicts the $\sqrt n\log n$ prediction in [Mendonça](https://arxiv.org/abs/1610.02709). The [sharper upper](early/sharpwalk/upper.md) and [lower](early/sharpwalk/lower.md) estimates remove the iterated-log losses in expectation and give tightness in both directions in probability for these examples. The [extension](early/sharpwalk/extensions.md) covers all centered finite positive variance laws supported on a lattice through zero and all centered spread-out laws of finite positive variance. The [Fourier extension](early/sharpwalk/fourier.md) gives the $3/4$ power even for some discrete and singular walks. See the [source checks](early/sharpwalk/PRIOR.md). See the [historical notes](early/walks/one-sources.md).

## 71. Constant union and constant intersection (1989)

The [product theorem](early/acz/PROOF.md) and [equality classification](early/acz/equality.md) address the full Ahlswede–Cai–Zhang problem, closing the gap between Wave 36.3 and the sufficiently large intersection regime of Alon–Lubetzky. An entropy bound controls the overlap of the two systems of unexposed coordinates. The [rational check](early/acz/check.py) is part of the proof for $9\le t\le255$. The [small search](early/acz/equal_small.py) tests the classification independently through $n=7$. See [sources](early/acz/PRIOR.md).

## 72. Factorial speeds of permutation tuples (2017)

The [sign-change construction](early/tuples/PROOF.md) gives infinitely many exponents outside the list in [Gunby–Pálvölgyi, p. 20](https://arxiv.org/pdf/1707.07809#page=20). Already five forbidden patterns of length two on four permutations give speed $(n!)^{10/3}(c+o(1))^n$ for some $c>0$. The exponent uses only the first two sections. Existence of the limiting factor uses replication near almost-everywhere tangent planes. See the [scope and priority checks](early/tuples/PRIORITY.md).

## 73. The first correction at the book threshold (1994)

For the Erdős–Faudree–Rousseau function the [threshold argument](early/threshold/PROOF.md) gives $\beta(n,m)=n/6+\sqrt u/3+O(1+u^{3/2}/n^2)$ for $0<u=m-n^2/4=o(n^2)$. The proof uses the [earlier stability theorem](early/regular/STABILITY.md) and [43 integer identities](early/threshold/grid.py). For $u=o(n^{4/3})$ a bounded number of integer variables suffices to find the exact minimum for sufficiently large orders. There is also a closed formula for the maximum edge count at even order and even cap in that range.

## 74. Hybrid discrepancy (2012–2014)

The [metric argument](early/hybrid/PROOF.md) gives a proposed exact convergence and divergence test for Halton–Kronecker sequences. The [finite argument](early/hybrid/PROOF.md#5-a-finite-corollary) improves Kritzer’s bound for Hammersley–lattice point sets to $pD_p^*\ll(\log p)^{s+t}\log\log p$. These address [Larcher’s questions 11 and 9](https://arxiv.org/abs/1407.2380), respectively. The special resonance for 11 is already implicit in Bugeaud–Haynes–Velani, as described in the [historical notes](early/hybrid/sources.md).

## 75. Arithmetic and oscillation for walk subsequences

The [long-gap proof](early/walks/heavy.md) and [mixture argument](early/walks/spread.md) extend §70 to every centered, finite positive variance law that is supported in a multiple of $\mathbb Z$ or has a convolution power with a nonzero absolutely continuous component. For centered Bernoulli walks, [almost every slope](early/walks/rotation.md) by Lebesgue measure has exponent $3/4$. A [Baire category construction](early/walks/oscillation.md) gives every exponent between $0$ and $3/2$ along subsequences for a residual set of slopes. It also gives the same oscillation for a residual set of centered laws on $[-1,1]$ with atomless singular convolution powers. These are extensions of the historical walk problem.

## 76. The ultra-fat-tailed exponent (2016)

The [composition argument](early/ultra/ultra.md) addresses [Pemantle–Peres §7](https://arxiv.org/abs/1602.02207). It proposes an almost sure exponent and $\mathbf E L_n\asymp n^\beta$ in the ordered-group model. The fair-sign bounds use a [finite lower certificate](early/ultra/certificate.py) and an upper differential inequality for the branching process. The [variational analysis](early/ultra/profile.md) narrows the fair-sign exponent to $[0.7155,0.7160]$, using a separate [Arb check](early/ultra/profile_check.py) requiring python-flint 0.9.0. The real symmetric stable laws remain a separate question. See [sources](early/ultra/ultra-prior.md).

## 77. Linear extensions and graph polytope volumes (2016–2017)

The [entropy argument](early/extensions/entropy.md) proposes both extremal exponential rates at every fixed interior density of comparable pairs. It also gives sharp bounds for clique relaxations and stable set polytopes of arbitrary graphs. The [stability theorem](early/extensions/stability.md) forces the corresponding extremal patterns up to a vanishing fraction of pair changes. The separate [finite inequalities](early/extensions/mpi.md) give the sharp counts and equality cases for McDiarmid, Penman and Iliopoulos 12(b) and 13(b). Their 13(a) follows. The formula in 12(a) holds at the balanced layered construction’s density $1-1/k$, and fails at the printed $1/k$ for $k>2$. See the [source comparison](early/extensions/PRIOR.md) and [prior ingredients](early/extensions/entropy-priority.md).

## 78. Typical extension counts (1992, 2016)

For intersections of $d$ independent uniform orders the [replication proof](early/extensions/typical.md) gives an almost sure positive limit of $e(P_n)^{1/n}/n^{1-1/d}$, sharpening [Brightwell’s bounds](early/extensions/typical-notes.md). The constant is unspecified. For the independent-endpoint [random interval order](early/extensions/interval.md), the limit of $(e(P_n)/n!)^{1/n}$ is $1/4$ by logarithmic energy. This addresses the last question in [McDiarmid–Penman–Iliopoulos §7](https://arxiv.org/abs/1603.02901).

## 79. Packing higher-dimensional rooks (2018)

The [random face marking](early/rooks/PROOF.md) addresses [Sawhney and Stoner, Conjectures 24 and 25](https://arxiv.org/abs/1801.10607). For $1\le t\le\ell\le k$ the proposed simultaneous maximum for all splits of radius $t$ is asymptotic to $\binom kt n^{k-t}/\binom\ell t$. The argument uses a near-perfect matching after recording partial direction sets on a small fraction of faces. The covering questions are separate. See [sources](early/rooks/PRIOR.md).

## 80. A scaling limit for the ultra-fat-tailed walk

Beyond the exponent in §76, [comparison of divergence times](early/ultra/limit.md) gives a proposed distributional limit of $L_n/n^\beta$ and convergence of all positive moments for recursive separable permutations at every fixed sign bias $0<p<1$. A [martingale argument](early/ultra/coupling.md) gives the same almost sure limit for the growing tree and for nested samples from its limiting permuton at every bias. There is also a [second proof for fair signs](early/ultra/fair.md). Almost sure convergence of this normalization fails in the original infinite walk. See the [earlier sources](early/ultra/ultra-prior.md).

## 81. First edges above higher Turán thresholds

For the 1994 booksize function, the [complement argument](early/turanjump/PROOF.md) proposes the exact limiting value throughout $m>t_r(n)$ with $2m/n^2\le 1-1/r+r^{-4}$ for every sufficiently large fixed $r$. The limiting jump in booksize divided by $n$ is $(6+O(1/r))/r^4$. The proof also gives a stability conclusion for the core and exceptional vertices. It leaves small fixed indices outside its range.

## 82. High-dimensional grids and the choices at each step

The [grid proof](early/grids/PROOF.md) proposes a uniform asymptotic for the logarithm of the number of linear extensions of $[m]^d$ as $d\to\infty$, even when $m$ grows arbitrarily fast. The profile of the number of available choices in a random extension addresses [Cooper's 2006 question](https://arxiv.org/abs/math/0602509). A [quantitative window](early/grids/window.md) gives exact unimodality with high probability after three interval averages. After one average the high-dimensional draft gives convergence to a strictly concave profile and leaves exact unimodality open in growing dimension. Separately, a [negative answer on squares](early/grids/single.md) shows that in dimension two no deterministic width $W=o(m^2)$ gives unimodality with high probability. See [sources](early/grids/PRIOR.md).

## 83. Uniform quadratic discrepancy and fixed perturbations

The [uniform metric estimate](early/quadratics/PROOF.md) addresses the shifted-window problem studied by [Chen and Shparlinski](https://arxiv.org/abs/1903.07330). For almost every quadratic coefficient, arbitrary linear and constant terms are allowed simultaneously, with $ND_N\ll\sqrt N(\log N)^d$ in dimension $d$. In one dimension, for each fixed sequence $c_n$, the drafts give upper and lower bounds within logarithms of $\sqrt N$ for all large $N$ for [a random quadratic plus $c_n$](early/quadratics/perturbation.md), even with [only the leading coefficient random](early/quadratics/onereal.md). [Harmonic selection](early/quadratics/harmonics.md) reduces the lower-bound losses. The [optimization argument](early/quadratics/harmonic-optimum.md) concerns those estimates alone. See [scope and priority](early/quadratics/sources.md).

## 84. Avoiding leadership among Brownian walkers

The [laggard proof](early/laggard/laggard.md) concerns a tagged walker avoiding first place among $N$ independent Brownian walkers. It proposes $\gamma_N\sim C(\log N)/N$ for the survival exponent, identifying $C$ through the expected number of extremal paths of a Brown–Resnick process. The [lower](early/laggard/laggard-lower.md) and [upper](early/laggard/laggard-upper.md) bounds $6/5\le C\le17/10$ would correct the leading coefficient in the [2002 prediction, Eq. (11)](https://arxiv.org/pdf/cond-mat/0210501#page=6). The [twelve-rival bounds](early/laggard/trials.md) give $1.422036\le C\le1.449329$ by [exact integration](early/laggard/check.py) of two polynomial tests. See [scope and priority](early/laggard/laggard-prior.md).

## 85. Covering a cube with two-direction rooks

For [Sawhney and Stoner's Question 5.2](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p009.pdf#page=22) the [construction](early/rooks/covering.md) and [six-vertex certificate](early/rooks/flags.md) narrow the published interval from about $[0.583567,0.707107]$ to $[0.66885591165,0.706262468]$. The [elementary lower estimate](early/rooks/lower.md) gives $3/5$ without computation. This is partial progress on covering, separate from the packing conjectures in §79.

## 86. Erdős and Straus on common prime supports

[Erdős (1970), p. 144](https://users.renyi.hu/~p_erdos/1970-20.pdf) asks for estimates of the smallest $r$ for which every $k$-element subset of $[n]$ has more than $r$ members supported on some $r$ primes. For $k=\pi(n)+n^{\theta+o(1)}=o(n)$ the [main proof](early/support/PROOF.md) proposes the exact polynomial exponent, including a change of formula at $\theta=7/15$. The [small-excess supplement](early/support/sharp.md) gives $f\sim2\pi(\sqrt n)$ when $k-\pi(n)=o(n^{1/3}/\log n)$, with stronger errors further inside that range. The [uniform bound](early/support/moderate.md) and [transition analysis](early/support/critical.md) give an equivalent for $\log f$ throughout. For $U=\log(n/(k-\pi(n)))$ with $\limsup U/\sqrt{\log n\log\log n}\le (2\sqrt2+\sqrt6)/4$, the [quantile theorem](early/support/quantile.md), [dense construction](early/support/dense.md) and [transition bound](early/support/transition.md) also give equivalents for $f$ itself by taking subsequences. The [threshold proof](early/support/threshold.md) and [crossover estimate](early/support/crossover.md) locate the departure from order $\pi(\sqrt n)$ at excess of order $\pi(n^{1/3})$. The crossover and the [later polynomial ranges](early/support/later-scales.md) have upper and lower bounds within one logarithmic factor up to $k-\pi(n)\le n^{1-\epsilon}/\log n$. The [global approximation](early/support/global.md) gives a factor $O(\log f)$ throughout by combining these with [alteration](early/support/alteration.md) and [tilted sampling](early/support/tilted.md). The former also determines the leading constant for all fixed $0<c<\sqrt2$ when $U/\sqrt{\log n\log\log n}\to c$. The [inner window](early/support/window.md) has further two-sided bounds. An [exact center constant](early/support/reservoir-obstruction.md) applies with an additional restriction on the prime supports of the witnesses. See [additional source notes](early/support/transition-prior.md). This is progress on [Erdős 983(ii)](https://www.erdosproblems.com/983). The general asymptotic equivalent remains open. See the [priority discussion](early/support/PRIORITY.md) on the excess-one case and the prior fixed-excess and quantile bounds linked by Liam Price.

## 87. The high-density booksize profile

The [complement decomposition](early/densebooks/PROOF.md) gives the correction $w(1-w)(3+w)/r^3$ to the normalized booksize lower bound $4m/n^2-1$ across a whole Turán interval, where $w=r\sqrt{2m/n^2-1+1/r}$. The error is $O(r^{-13/4})$ for $n\ge r^8$. The [stability proof](early/densebooks/STABILITY.md) describes the nearly extremal graphs away from either endpoint. The [exact limiting formula](early/densebooks/EXACT.md) extends the [first-edge result](early/turanjump/PROOF.md) across $0\le w\le1-\epsilon$ above the threshold for each sufficiently large fixed $r$ depending on $\epsilon$. The remaining upper endpoint region is unresolved.

## 88. Constant intersections with positive real weights

The [weighted extension](early/acz/weighted.md) gives the sharp universal product bound and the equality cases when every cross intersection has weight $T$ for given positive element weights. The parameter $t$ is the minimum number of elements in any subset of weight $T$. The proof uses the earlier finite check in §71. There is also an independent [small-instance enumeration](early/acz/weighted_check.py).

## 89. Rank persistence for competing random walks

The [rank proof](early/ranks/ranks.md) treats the two scaling questions in [Ben-Naim and Krapivsky (2010)](https://arxiv.org/abs/1009.0239). The circular-cone formula is asymptotically exact for bulk leadership ranks. For origin crossings the limit instead uses a stationary Gaussian process with arcsine covariance, and at the median exceeds $1/(2\log 2)$. The [joint survival curves](early/ranks/crossover.md) treat Brownian and sequential lattice walks. See [scope and priority](early/ranks/PRIOR.md).

## 90. Rare and majority events for the number of positive walkers

The [rare-event argument](early/ranks/rare.md) gives a proposed asymptotic equivalent for the exponent of avoiding the negative orthant, $K(1)N^2 2^{-N}$ with $0<K(1)<\infty$, and a joint limit in time and dimension. It covers the whole lower tail of the rank problem. An [all-time relative estimate](early/ranks/orthant.md) handles arbitrary nonnegative starts with at least one positive coordinate and unequal variances. The [sum of standardized starts](early/ranks/start-scale.md) gives a sharper relative error $O(\beta_1(N))$. For signed starts the long-time formula retains an initial survival factor. On the other side the [majority proof](early/ranks/majority.md) gives the variational limit and its precise behavior down to the central window. See [prior work](early/ranks/PRIOR.md).

## 91. Prime supports when almost every integer is present

The [deletion argument](early/support/near-full.md) addresses the last paragraph of [Woett’s October 2025 post](https://www.erdosproblems.com/forum/thread/983#post-936), a separate question about the 1970 function. With $g=n-k=o(n)$ the proposed criterion for divergence is $g\log n/n\gg (\log\log n)^A$ for every fixed $A>0$. The proof gives leading constants for each fixed support threshold. In the divergent regime the [upper endpoint estimate](early/support/upper-end.md) locates $f$ within $O(\log r)$ of the $k$th largest prime-factor count $r$ on $[n]$.

## 92. Linear extensions beyond exponential rates

The [volume argument](early/extensions/polynomial.md) gives proposed relative equivalents for both McDiarmid–Penman–Iliopoulos extrema at every fixed interior density. See the [reciprocal case](early/extensions/reciprocal.md), [three or more parts](early/extensions/profile.md) and [two parts](early/extensions/two.md). In the last case the two normalized counts can have product tending to $27/25$ along a residue class. See the [example check](early/extensions/resonance.py) and [sources](early/extensions/prefactor-prior.md). This refines the earlier [rate result](early/extensions/entropy.md). For $0<p\le1/2$ the [exact classification](early/extensions/exact.md) gives all eventual maximizers at density $1-p$ and minimizers at density $p$ by comparing a polynomial number of explicitly counted orders.

## 93. Brownian motion avoiding the lowest ranks

The [bottom-rank proof](early/laggard/bottom.md) extends §84 from a single rank to every $k=o(n)$, allowing any fixed positive ratio of tag to rival variances. At equal variances the exponent is asymptotic to $(k/n)\log(n/k)$ for growing $k$, with a strictly larger coefficient for fixed $k$. The [next term](early/laggard/crossover.md) for the limiting coefficients takes population size to infinity first. See [prior work](early/laggard/bottom-prior.md).

## 94. The linear regime for the maximum number of extensions

[Fishburn and Trotter (1992), p. 40](https://trotter.math.gatech.edu/papers/76.pdf#page=16) ask for simple patterns maximizing linear extensions with exactly $an+b$ comparable pairs. The [classification](early/extensions/sparse.md) proposes all eventual maximizers for every fixed feasible pair of parameters. For $m=3n-6$ the maximum is eventually $3!(n-3)!/4$. The [uniform version](early/extensions/linear.md) treats all $0\le m\le Cn$ and a further exact switch at $(c+1)(c+r+1)=n-r$ for $m=r(n-r)+c$ with growing sublinear $c$. The proof gives no onset bound. See the [priority notes](early/extensions/sparse-prior.md) for prior exact ranges and the [finite checks](early/extensions/sparse_check.py) for small exceptions.

## 95. Brownian occupation of an orthant

The [occupation argument](early/ranks/occupation.md) and [first correction](early/ranks/occupation-sharp.md) give the lower tail at every threshold as dimension grows. The [uniform profile](early/ranks/occupation-profile.md) gives the next term via a two-sided Poisson cloud and identifies the inverse-moment formula for $K(1)$ in §90. The [comparison notes](early/ranks/PRIOR.md) explain the fixed-dimensional priority issue. For the separate first-hitting problem a [direction-dependent estimate](early/ranks/direction.md) sharpens the relative error in §90 to $o(\beta_1(N))$.

## 96. The one-sided fractional Brownian survival probability

The [compact transition proof](early/fractional/FBM.md) addresses [Aurzada and Baumgarten (2013), p. 2](https://arxiv.org/pdf/1301.0424#page=2). It proposes $C_HT^{-(1-H)}(1+O_H(T^{-\delta_H}))$ with $C_H,\delta_H>0$ for every fixed $0<H<1$. Molchan proved the exponent and Mönch already gives the equivalent for $H<1/2$. The [barrier argument](early/fractional/moving.md) includes integer monitoring and subcritical moving boundaries. See [the historical comparison](early/fractional/PRIOR.md).

## 97. Inversions and the first reversal of a particle ordering

The [central-window proof](early/inversions/inversion.md) identifies the limiting persistence exponent in [Ben-Naim (2010), Eqs. (27)–(29)](https://arxiv.org/abs/1010.2563). The proposed circular-cone function is strictly too small at every finite standardized threshold. At $z=-1$ this changes the conclusion about finiteness of the mean passage time for large particle counts. The [lower thresholds](early/inversions/hard.md) include a variational principle and the ordered-chamber equivalent for sublinear inversion budgets. The sparse regime includes limits for linear budgets and a sharp constant for intermediate ones. The [upper tail](early/inversions/upper.md) gives a logarithmic equivalent, sharpened to a [relative Gaussian estimate](early/inversions/relative.md) when $z\to\infty$ and $z=o((N/\log^3 N)^{1/4})$.

For [first reversal](early/inversions/reversal.md) the proposed equivalent for the exponent is $K(1)N^4/(4N!)$ with the orthant constant from §90. The [linear budget formula](early/inversions/linear.md) also handles orderings within $m\sim cN$ inversions of reversal. A [surface estimate](early/inversions/separate.md) separates the coefficient strictly from (30). A [separate calculation](early/inversions/cone.md) evaluates the circular cone of exactly equal solid angle. See [sources and checks](early/inversions/PRIOR.md).

## 98. Combinatorial batch codes with a fixed excess of items

The [construction](early/batch/PROOF.md) treats the minimum number of copies of $m+s$ items on $m$ servers when every $k$ distinct items must be retrievable with at most one read per server. It gives the leading correction to $m+k$ for every fixed $s\ge3$ as $k,m-k\to\infty$. For $s=3$, $m-k\ge\sqrt{2k}$ and all sufficiently large $k$, the [exact formula](early/batch/exact.md) is $m+k+\lceil2\sqrt{2(k-1)}\rceil$. For $s\ge4$ with $m-k\ge\sqrt{(s-1)k}$ a [weighted graph reduction](early/batch/four.md) gives the next term, with [bounded error](early/batch/sharp.md) at $s=4,5$. The [historical comparison](early/batch/PRIOR.md) discusses the 2008 question, the 2011 lower bound and remaining uncertainty about a 2026 paper. The [finite check](early/batch/check.py) covers the construction only.

## 99. The Erdős–Rothschild problem for books below the Turán threshold

The [proof](early/deficit/PROOF.md) addresses [Erdős (1988), §10](https://users.renyi.hu/~p_erdos/1988-27.pdf#page=10) and the request to determine $\sigma(c)$ in [Bollobás and Nikiforov, §4](https://arxiv.org/pdf/math/0405080#page=7). Every edge must be in a triangle. At more than $n^2/4-cn$ edges the minimum booksize divided by $n$ first drops below $1/6$ when $c>13/6$. The formula includes a square-root correction already for $2<c\le13/6$. See [prior estimates](early/deficit/PRIOR.md). The fixed-density logarithmic problem remains separate.

## 100. Integrated fractional Brownian motion on the positive half-line

The [strict comparison](early/fractional/IFBM.md) addresses [Molchan and Khokhlov (2002)](https://arxiv.org/abs/math/0212281). The persistence exponent satisfies $\theta(H)>\theta(1-H)$ for $0<H<1/2$. This contradicts the formula $H(1-H)$ and leaves the exact exponent open. The [historical notes](early/fractional/integral-prior.md) distinguish the conclusion from an earlier objection conditional on strict monotonicity in a different parameter.

## 101. Exactly eleven divisors in a long interval

The [reviewed 2008 estimates of de la Bretèche](early/ford/PRIORITY.md) already imply failure of polynomial dependence at ten divisors. The stronger [eleven-divisor counterexample](early/ford/PROOF.md) addresses [Ford (2008), final remarks of §5, p. 399](https://arxiv.org/pdf/math/0401223#page=33). For $y=(\log\log z)^{100}$ the normalized count $H_{11}(x,y,z)/x$ at $x=z^4$ exceeds that at $x=z^2$ by a factor asymptotic to a positive constant times $\log\log z$. The [extension](early/ford/family.md) covers every multiplicity $3\cdot2^k-1$ with $k\ge2$. See the [constants](early/ford/precise.md) and the [comparison with prior work](early/ford/PRIORITY.md).

## 102. Fractional Brownian conditioning

The [meander proof](early/fractional/meander.md) addresses [Aurzada, Buck and Kilian (2019 preprint)](https://arxiv.org/abs/1907.07608v2). Conditioning above a vanishing negative barrier and weighting by any fixed inverse power of the exponential integral give the same rescaled path limit. Section 1 gives an elementary objection to the limit law printed in their v2 preprint. See the [version and priority notes](early/fractional/conditioning-prior.md).

## 103. Endpoint near an absorbing wall

The [two-endpoint estimate](early/fractional/wall.md) gives the fractional Brownian case of [Zoia, Rosso and Majumdar (2008 preprint)](https://arxiv.org/abs/0811.1951). It also gives an excursion limit when both endpoints of a surviving bridge approach zero at arbitrary relative rates.

## 104. Which boundary comes first?

The [exit theorem](early/fractional/splitting.md) gives the fractional Brownian case of [Majumdar, Rosso and Zoia (2009 preprint)](https://arxiv.org/abs/0911.3815). From $x$ near zero the probability of hitting one first is asymptotic to $c_Hx^{(1-H)/H}$, with relative power saving. The proof gives a limiting conditional exit time in total variation.

## 105. Two-sided persistence and generalized arcsine laws

The [two-sided proof](early/fractional/bilateral.md) strengthens known exponents to equivalents with power savings for fractional Brownian motion and its integral. For the [three arcsine functionals](early/fractional/arcsine.md) the probability of a value below $x$ is $c x^{1-H}(1+O(x^\delta))$. We obtain density estimates for the time of the maximum, last zero and [positive occupation](early/fractional/occupation-density.md), including [differentiated asymptotics](early/fractional/occupation-smooth.md) for the latter, and a relative local limit for the grid maximum time. See the [comparison with earlier results](early/fractional/bilateral-prior.md).

## 106. Sparse comparability and incomparability graphs

For [Fishburn and Trotter (1992)](https://doi.org/10.1016/0012-365X(92)90036-F) the [component theorem](early/extensions/components.md) treats the maximum number of linear extensions with few incomparable pairs. It also treats the minimum with few comparable pairs. For linearly many such pairs a bounded exceptional set suffices to classify all optimizers. The enumeration bound is theoretical. See the [earlier sparse regime](early/extensions/linear.md) and [source notes](early/extensions/component-prior.md).

## 107. Forcing a prescribed order on an antichain

The [entropy proof](early/extensions/antichain.md) treats the failure probability in [Fishburn's antichain problem](https://doi.org/10.1023/A:1006191313973) up to polynomial factors for every fixed antichain size. For three marked points and $N$ additional points the minimum failure probability is $(4/(3\sqrt3))^{N+O(\log N)}$. See the [scope and priority notes](early/extensions/component-prior.md).

## 108. An order formula in the range of Ford’s conjecture

The [integral formula](early/ford/order.md) gives the order up to constants depending on $r$ for every fixed $r$ when $y^{10}\le z\le\sqrt x$ and $y$ is sufficiently large. The [evaluation rules](early/ford/fixed.md) remove the integrals and give two explicit monomial lists at fixed powers, one for the square and one for all fixed higher powers. The proof uses [transfer to a fixed power](early/ford/largea.md) and a [reciprocal mass estimate](early/ford/mass.md). For $y=(\log\log z)^A$ with $A\ge3r+3$, the [finite criterion](early/ford/criterion.md) detects a gap in exponents between $x=z^2$ and every fixed higher power. For eleven divisors the [transition formula](early/ford/transition.md) resolves the narrow range above the square. For $x=z^a$ with fixed $a>\max(2,r-1)$ the order already follows by combining Ford and de la Bretèche. See the [priority and scope notes](early/ford/PRIORITY.md).

## 109. The height and time of a fractional Brownian maximum

The [joint law](early/fractional/joint.md) retains the height and final position along with the time of the maximum, with a conditional grid estimate. For the zero bridge the [endpoint argument](early/fractional/bridge.md) gives a maximum-time density asymptotic to $c_H t^{1-2H}$ near zero. See [Delorme and Wiese (2016)](https://arxiv.org/abs/1605.04132) for the perturbative prediction and the end of the proof for the comparison with prior work.

## 110. Agreement of vectors on mixed alphabets

The [weighted prefix argument](early/agreements/PROOF.md) gives [Pach and Tardos, Conjecture 3](https://arxiv.org/abs/1405.2805) for arbitrary numbers of required agreements when every alphabet has at least 512 letters. It characterizes all maximizing pairs in this range. See the [product measure extension](early/agreements/weighted.md) and [prior results](early/agreements/PRIOR.md). A separate [boundary argument](early/mixed/PROOF.md) also handles sorted alphabet sizes $q_1\ge3$ with $s\le2q_{r+s}-3$ for all $1\le s\le n-r$. We obtain the maximum product for [one nonbinary coordinate](early/mixed/ONE.md) or [at least $2r$ binary coordinates](early/mixed/MANY.md). The [binary formula](early/mixed/BINARY.md) is due to Matsumoto and Tokushige (1989). See [additional sources](early/mixed/PRIOR.md). The general mixed case remains open.

## 111. Where the square-array booksize formula breaks down

In the [Erdős–Rothschild triangle problem](early/deficit/PROOF.md) let the edge count exceed $n^2/4-fn$. The [transition theorem](early/transitions/PROOF.md) gives the minimum booksize up to a factor tending to one for $f\asymp n^{2/3}$, with infinitely many pieces in its limiting curve. The next two ranges have leading terms $n/(4\sqrt f)$ and $n/\sqrt{32f}$. The second transition at $f\asymp n^{3/4}$ remains open. See the [entropy extension](early/transitions/ENTROPY.md) for lower bounds beyond those ranges and [sources](early/transitions/PRIOR.md) for previous estimates.

## 112. Exactly a prescribed number of divisors near the complementary point

For [Ford, §1.6(iii)](https://arxiv.org/pdf/math/0401223#page=14), the [complementary range proof](early/ford/complement.md) and [extension](early/ford/above.md) give the order when $x\asymp yz$ and $z\ge y^{1+\delta}$ for fixed $\delta>0$. At fixed powers $z=y^a$, $a>1$, the normalized count has order $1/\log z$ for odd $r$, with an additional factor $(\log\log y)^{1+v_2(r/2)}$ for even $r$. See the [scope and priority notes](early/ford/complement-prior.md).

## 113. No real roots for finite Gaussian Kac polynomials

For even degree $n$ and independent standard real Gaussian coefficients, the [polynomial proof](early/kac/PROOF.md) gives a probability asymptotic to $C n^{-3/4}$ with $0<C<\infty$. It includes generalized power weights and a [stationary persistence theorem](early/kac/blocks.md). The proposed advance is convergence of the normalized probability for finite polynomials. See [Schehr and Majumdar (2008), (51)–(56)](https://arxiv.org/pdf/0803.4396#page=10) and the [comparison with prior work](early/kac/PRIOR.md), including the known infinite-series prefactor.

## 114. Strict spacing of integrated Brownian persistence exponents

The [comparison proof](early/fractional/order.md) strengthens [Aurzada and Dereich, Theorem 1.4 and Corollaries 1.5–1.6](https://arxiv.org/pdf/1008.0485#page=5). For $n$ integrations the persistence exponent exceeds $3/16$ by order $1/n$ and drops by order $1/n^2$ at the next integration. The proof also gives strict decrease for real orders and separates Riemann–Liouville and fractional Brownian exponents throughout $0<H<1$ except at $H=1/2$. Exact values for higher integer orders remain open. See [prior results and search limitations](early/fractional/order-prior.md).

The [fractional noise extension](early/fractional/multiplicity.md) proposes the strict decrease assumed by [Molchan in September 2025](https://arxiv.org/pdf/2509.10265v1#page=4), with quantitative spacings in reciprocal self-similarity index.

## 115. The Erdős–Rothschild triangle problem across powers of the deficit

The [entropy formula](early/patterns/PROOF.md) gives a common limit of $8f\gamma(n,f)^2/n^2$ for all $f=n^{a+o(1)}$ outside a countable set of powers $0<a<1$, and identifies the two attainable extremes at each exceptional power. The same finite patterns give a variational exponent for missing pairs in dense bipartite packings of induced matchings. The [diagonal reduction](early/patterns/diagonal.md) shows that the only positive universal limits are reciprocals of integers. It gives the missing-pair lower bound without an exponent error and controls approach from below to each transition. The resulting threshold for $\gamma=o(n/\sqrt f)$ is implicit. This leaves its numerical value, the shapes within later transition windows and the fixed-density question open. With [linear laws](early/patterns/LINEAR.md), the threshold is exactly $1/2$ by a sharp inequality for complementary subspaces. A [finite certificate](early/patterns/KINSER.md) separates the five-pair inequality from all union substitutions in Kinser's family. See [sources and scope](early/patterns/PRIOR.md) and the [additional comparison](early/patterns/NOVELTY.md).

## 116. Real-root avoidance for iid coefficients

The [iid proof](early/kac-iid/PROOF.md) proposes $C n^{-3/4}$ for centered coefficients and $C n^{-3/8}$ for nonzero mean, with ratio tending to one through even degrees. It assumes positive variance and a finite second moment weighted by $\log^\gamma(2+|a|)$ for some $\gamma>3$. It allows discrete distributions and random drops in degree. The constants can depend on the law. This sharpens the power estimates of [Dembo, Poonen, Shao and Zeitouni](https://arxiv.org/abs/math/0006113) in the iid setting under their moment assumptions. See [sources and scope](early/kac-iid/PRIOR.md), including the application to Poonen and Stoll’s archimedean density. The general normal domain of attraction remains open.

## 117. Fractional integration and small Hurst parameters

The [spectral comparison](early/fractional/abundo.md) contradicts the [Abundo–Pirozzi (2023) prediction](https://doi.org/10.3390/fractalfract7020107) for every integration order $0<\alpha\le1/8$. A [spectral integral and certificate](early/fractional/abundo_sim.md) extend the contradiction through $3/10$, including the simulated order $1/4$. The [short-interval proof](early/fractional/rough.md) gives order $H^{-2}$ for both Riemann–Liouville and fractional Slepian persistence as $H\downarrow0$, with Slepian-to-Riemann–Liouville ratio tending to $\pi^2/2$. It addresses the bounds of [Molchan (2012)](https://arxiv.org/abs/1203.2446) and [Aurzada and Kilian (2020)](https://arxiv.org/abs/2007.01254). See [scope and credit](early/fractional/order-prior.md#additional-comparisons).

## 118. Typical size of a positive Kostka number

For independent uniform partitions of $n$ conditioned on $K_{\lambda,\mu}>0$, the [weighted tableau bound](early/partitions/kostka.md) gives order $n^{7/8}$ in probability for $\log K_{\lambda,\mu}$, with bounded positive moments after normalization. This addresses [Melczer, Michelen and Mukherjee, Question 17](https://arxiv.org/abs/2003.12872). A limiting law remains open.

## 119. Strong Bruhat comparability

The [four-corner proof](early/bruhat/PROOF.md) addresses [Hammett and Pittel (2006)](https://arxiv.org/abs/math/0605490) and proposes the [Christo–Michelen (February 2026) constant](https://arxiv.org/abs/2602.16625) in the negative logarithm of the comparability probability, with $O(\log n\log\log n)$ error. A [typical principal ideal](early/bruhat/typical.md) has a strictly larger decay constant than the mean. See the [priority notes](early/bruhat/PRIOR.md).

## 120. Discrepancy of nested perfect necklaces

The [difference argument](early/necklaces/PROOF.md) addresses [Hofer and Larcher, Remark 5](https://epub.jku.at/obvulioa/content/titleinfo/10338080/full.pdf). It gives matching discrepancy order for all binary constructions of Becher and Carton and the affine family at every prime base. General higher-base necklaces remain open. See [sources and scope](early/necklaces/sources.md). Separately, a [rotation construction](early/necklaces/semi.md) answers the existence question in [Remark 1](early/necklaces/semi-prior.md) for all alphabet sizes, without classifying the admissible parameter pairs.

## 121. Relative expansion by short affine maps

The [full-family proof](early/affine/PROOF.md) addresses [Ma, Tang and Xu, Remark 1.3](https://arxiv.org/abs/2605.13454) with sharp simultaneous and averaged bounds. The [sparse version](early/affine/affine.md) gives the optimal order $\log p/\log K$ for a fixed positive gap in its stated range of short coefficients. In particular $(\log p)^{o(1)}$ maps suffice. This quantifies a question of [Manners (2012)](https://mathoverflow.net/q/91657) after Tao's negative answer for bounded size. The unrestricted optimal number remains open. See [prior comparisons](early/affine/affine-prior.md).

## 122. Star discrepancy for every digital net in fixed base

For [Larcher (2014), Open Problem 17](https://arxiv.org/abs/1407.2380), the [first-difference proof](early/netlower/general.md) gives the sharp order for the class of digital sequences with bounded quality parameter. For arbitrary linear generating matrices in dimension $d\ge2$ it proposes $ND_N^*\gg(\log N/(\log\log N)^2)^d$ infinitely often. The iterated-logarithm loss in this general case remains. See the [distinction from adaptive digit constructions](early/netlower/sources.md).

## 123. Minimal strong digraphs

For [Galvin’s 2020 question](https://mathoverflow.net/q/368346) the [counting argument](early/digraph/digraph.md) sharpens [Wave 46.8](../partials/wave-46-8-minimally-strong-digraph-log-asymptotics/PROOF.md) to
$$
 \log A_n=2n\log n-2n\log\log n+(\log 2-2)n+o(n).
$$
The [block decomposition](early/digraph/triangle-fans.md) gives a relative equivalent for deficit $r=2n-2-m\le(2-\epsilon)\log n$ and a change of dominant structure at $2\log n$. Above that transition, the [typical graph](early/digraph/typical.md) has an ordered set of high-degree vertices. In the unrestricted model, their joint degree profile converges after scaling to the uniform law along a line segment. A relative equivalent for the unrestricted count is still open here.

The [C++17 checker](early/digraph/check.cpp) compares direct enumeration with the block formula at every arc count through six vertices, including the first case with two nontrivial blocks. It also checks the totals against [OEIS A130768](https://oeis.org/A130768).

## 124. Nonrepetitive chromatic roots

[Sivaraman’s 2017 question](https://web.math.princeton.edu/~pds/barbados17/openproblems2017.html) asks about these roots for planar graphs. The [density proof](early/thue/DENSITY.md) uses the polynomial formula of Wave 12.3 to give a sharp diameter threshold for trees. The [source notes](early/thue/SOURCES.md) distinguish this conclusion from the separate question of computing the polynomial for arbitrary trees.

## 125. Random and extremal tanglegrams

The [random crossing number](early/tangle/PROOF.md) refines the 2016 order estimate of Czabarka, Székely and Wagner. The correction after optimizing both layouts has a limit law given by two independent Brownian excursion areas. A [deterministic construction](early/tangle/extremal.md) with Walsh matrices removes the logarithmic factor in the extremal deficit for powers of two. A [randomized rounding construction](early/tangle/arbitrary.md) gives the sharp linear order for every size. See [sources and scope](early/tangle/PRIOR.md).

## 126. Limit cycles of randomly perturbed centers

The [fixed disk argument](early/cycles/cycles.md) gives exponential moments in a coupling and the critical asymptotic for the limiting series, addressing two conjectures of [Lundberg (2020)](https://arxiv.org/abs/2007.00724v1). The [extension](early/cycles/beyond.md) counts actual limit cycles at and beyond radius one under an explicit smallness condition. The [literature notes](early/cycles/cycles-prior.md) separate this from earlier work on bifurcating cycles.

## 127. Frequently visited boundary sites

The [boundary argument](early/boundary/PROOF.md) treats [Okada’s 2016 Open Problem 1](https://arxiv.org/abs/1606.03787) for a fixed nonempty pattern. It also gives a Poisson approximation with lattice oscillations for the ordinary inner boundary and a joint limit recording visit counts, times and locations. The [literature notes](early/boundary/PRIOR.md) identify the earlier first-order results. Moving targets remain outside this result.

## 128. Full chains in small set families

For [Johnson–Leader–Russell (2013)](https://arxiv.org/abs/1309.4643), the [two/three inequality](early/towers/PROOF.md) and [three/four inequality](early/towers/four.md) characterize all equality cases. The [intervening sizes](early/towers/add.md) and [boundary cases](early/towers/boundary.md) give exact maxima through $1+7n/3$ for both Questions 1 and 8. The [literature notes](early/towers/PRIOR.md) credit prior counterexamples to the general conjectures. Two finite calculations support the proofs. Reproduction commands appear at the end of the first note.

## 129. Clique coloring grid paths

The [one-orientation construction](early/cliquegrid/PROOF.md) addresses the two-color complexity question in [Bonomo, Mazzoleni and Stein (2016)](https://arxiv.org/abs/1602.06723). The three-color question remains open here. The [source notes](early/cliquegrid/SOURCES.md) credit previous subcubic hardness and describe the [optional drawing check](early/cliquegrid/check.py).

## 130. Variance of the number of harmonic zeros

[Hauenstein, Lerario, Lundberg and Mehta (2014)](https://arxiv.org/abs/1406.5523) conjectured quadratic variance at equal degrees in the Li–Wei model. A [fourth Hermite polynomial test](early/liwei/harmonic.md) and a [two-point integral estimate](early/liwei/harmonic-upper.md) give the proposed order $n^2\log n$. The [prior-work notes](early/liwei/harmonic-prior.md) distinguish the truncated-model mean question.

## 131. Fluctuations of distinct factors

The [joint normal approximation](early/palindrome/PROOF.md) for the numbers of distinct palindromes and squares in the same word separates nested palindromes from overlapping runs of squares. Both variances oscillate on the square-root scale. This is a [refinement](early/palindrome/PRIOR.md) of the expectation problem of Rubinchik and Shur (2015).

## 132. Simultaneous Hamming weights

The [moment comparison](early/bands/mixtures.md) gives a sharp asymptotic minimum for the intersection of central bands, uniform in any fixed number of affine bases. The [converse](early/bands/converse.md) characterizes the set of possible limit laws. For [Green 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) this treats coverings by any fixed number of Hamming balls with radius deficit at least $c\sqrt n$ and one additional set. The [source notes](early/bands/PRIOR.md) explain the narrower deficit range compared with the two-ball result. The general partition question remains open here.

## 133. The random-walk Robbins problem

For the direction raised by [Allaart and Allen (2018)](https://arxiv.org/abs/1811.07096), the [rank argument](early/rankwalk/PROOF.md) reconstructs the Brownian path from its relative orders and proves equality of the asymptotic stopping values. The [source notes](early/rankwalk/PRIOR.md) credit Allen’s earlier Gaussian full-information statement. The approximation algorithm has no claimed efficiency bound.

## 134. Small balls in vertex-transitive graphs

[Pilipczuk’s 2018 problem](https://web.math.princeton.edu/~pds/barbados18/openproblems2018.html) asks for small balls with two exclusions on induced subgraphs. The [Cayley construction](early/balls/PROOF.md) gives ball sizes asymptotic to $n/\log_2^{(r)} n$ through every radius where the final iterated logarithm tends to infinity, at orders $n=2^m$. See the [scope and sources](early/balls/SOURCES.md) for the distinction from the motivating question on $C_5$-free graphs.

## 135. Avoiding layered partitions

The [counting proof](early/layered/PROOF.md) addresses the exponential factor question of [Gunby and Pálvölgyi (2017), §10](https://arxiv.org/abs/1707.07809) for layered patterns with the number of elements minus the number of blocks at least two. The [extended relative equivalent](early/layered/singletons.md) includes singleton blocks and is invariant under reordering the layers.

## 136. Volumes of high-dimensional Poisson cells

The [zero-cell analysis](early/poisson/poisson.md) treats the variance ranges left open in [Hörrmann et al. (2014), Corollary 3.16](https://arxiv.org/abs/1403.8017) and identifies a lognormal transition. A [linear-exponent argument](early/poisson/voronoi.md) gives a Gaussian limit for the volume of the typical Poisson–Voronoi cell. The [shape extension](early/poisson/partial.md) gives partial-volume limits and a joint approximation of centroid and trace-free covariance by a Gaussian vector and a Gaussian orthogonal ensemble matrix. The [literature notes](early/poisson/poisson-prior.md) credit previous variance estimates.

## 137. Supermarket queues in heavy traffic

For [Eschenfeldt and Gamarnik (2016), §3](https://arxiv.org/abs/1610.03522), the [stationary estimates](early/queues/PROOF.md) give the short-queue limits and the shifted profile with the lattice correction. The [Gaussian limit](early/queues/CLT.md) for the total number of jobs has an explicit phase-dependent scaling. The [stationary profile](early/queues/profile.md) fluctuates along one direction, with an Ornstein–Uhlenbeck limit for the total on a longer time scale. See the [scope and sources](early/queues/PRIOR.md) for previous traffic regimes.

## 138. Cutsets of Boolean lattices

The [uniform threshold](early/cutsets/PROOF.md) addresses Bajnok–Shahriari Conjecture 11. The [width proof](early/cutsets/width.md) gives Bajnok Conjecture 3 and Conjecture 1 except for the symmetric width lower bound. The [proportional construction](early/cutsets/percent.md) treats Haines–Shahriari Conjecture 2. A [differential equation](early/cutsets/constant.md) gives the asymptotic constant. The [literature notes](early/cutsets/PRIOR.md) flag a related 2002 proceedings paper whose text we could not check.

## 139. A parity obstruction for triangle-free multiple covers

For [Stein’s 2018 question](https://web.math.princeton.edu/~pds/barbados18/openproblems2018.html), [counting triples](early/multicover/PROOF.md) and [comparing with cuts](early/multicover/stability.md) give the bound $(270/113)s+O(1)$ on the odd subsequence. It rules out the all-integer reading of a statement following Theorem 1.4 in [Conlon et al., version 2](https://arxiv.org/abs/2305.14132v2). The theorem itself stands. The [five-cycle construction](early/multicover/SEPARATION.md) separates the maximum from the binary code bound by a fixed factor for infinitely many $r=2s-1$.

## 140. Extra cube vertices in random spans

The [random span argument](early/cubespan/PROOF.md) gives the first two exponential terms for the probability of an extra sign vector up to $n-2$ samples in dimension $n$. It also gives an expectation expansion and four terms for rectangular rank deficiency. The hyperplane case and square matrix expansion remain open here. The [literature notes](early/cubespan/PRIOR.md) discuss the earlier leading-term claim.

## 141. Pairing roots and critical points of random polynomials

The [local limit calculation](early/weyl/PROOF.md) proves the Weyl case of [Kabluchko and Seidel (2018), Conjecture 4.1](https://arxiv.org/abs/1807.02140v1) and identifies the heavy tail they observed numerically. The [matrix argument](early/weyl/char.md) proves the characteristic-polynomial case under the indicated entry hypotheses and explains how the independent-root case follows from O'Rourke and Williams.

For [complex Ginibre matrices](early/weyl/ginibre.md), the empirical fluctuation limit has tail $\Pr(|W|>t)\sim1/(2t^4)$. This contradicts the numerical Gaussian prediction **after** Conjecture 4.2. The numbered conjecture concerns independent roots. A [microscopic entire-function limit](early/weyl/universal.md) extends the tail law to a class of non-Gaussian matrices matching four moments. See [scope and sources](early/weyl/PRIOR.md).

## 142. Sequential couplings and the union-closed sets problem

The [reversible construction](early/union/PROOF.md) limits the full union entropy achievable by adaptive sequential couplings of general uniform inputs. It allows a prescribed list of orders and, locally, batches of growing size. See the [two-variable optimization](early/union/optimization.md) and [scope notes](early/union/PRIOR.md). The examples are not union-closed.

## 143. Extreme gaps of random walks

The [sharp total variation rate](early/walkgaps/PROOF.md) answers the optimality question of [Pitman and Tang](https://arxiv.org/abs/2007.13991v2). For centered walks with finite positive variance the rate is $\Theta(n^{-1/2})$ for each fixed number of gaps and each fixed positive window, including increment laws with ties. The proof uses the larger of the two endpoint heights in their nested coupling. See [source notes](early/walkgaps/PRIOR.md).

## 144. Repetitions and discrete frame energies

The [row bound and stability argument](early/frames/PROOF.md) give the minimum sum of absolute inner products for every size and dimension, and prove [Glazyrin–Park Conjecture 5.2](https://arxiv.org/abs/1901.06096v3) on repeated regular simplices and equiangular tight frames. For Conjecture 5.1 the gap to exponent two has order $1/k$ uniformly in dimension and excess. The exact transition remains open here. See [source notes](early/frames/SOURCES.md).

## 145. Missing primes of central binomial coefficients

The [Poisson limit](early/nondivisor/PROOF.md) gives a phase-dependent distribution for the least nondivisor in [Erdős #731](https://www.erdosproblems.com/731), also in typical short intervals. [Li](https://arxiv.org/abs/2606.29062v2) had already resolved the dyadically regular formulation. The new claim concerns the bounded-window law and a correction to the April heuristic reported by Li. See the [priority notes](early/nondivisor/PRIOR.md).

## 146. Covering subspaces meeting a fixed flat

The [weighted incidence proof](early/qcover/PROOF.md) determines the exact cost and equality cases for covering subspaces projecting to dimension at most one. For the lifted rank-metric construction of line covers, any strict improvement must omit at least $q^{2\lfloor k/2\rfloor}/20$ original graphs. The unrestricted covering problem in [Etzion](https://arxiv.org/abs/1111.4319) remains open in general.

## Reproduction and overlap checks

From the repository root, run the following with Python 3.10 or later. The Cayley packing verifier, the polyhedral checks, the identity and Ehrhart checks, the fresh check and the last two scripts also need SymPy (tested with 1.14.0). The subquadratic construction check and the Kinser certificate use NumPy. For the Alzer–Berg certificate run `python3 research/newanalysis/verify.py` with `python-flint==0.9.0` and assertions enabled.

```sh
python3 research/extremal/checks/identities.py
python3 research/ehrhart/check.py
python3 research/fresh/check.py
python3 research/early/patterns/kincheck.py
python3 research/early/mixed/check.py
python3 research/algebra/hafcheck.py
python3 research/early/necklaces/semi-check.py
python3 research/early/fractional/abundo_check.py
python3 research/polyhedral/check.py
python3 research/polyhedral/check_fibers.py
python3 research/polyhedral/check_matching.py
python3 research/newprob/check.py
python3 research/algebranew/check.py
python3 research/algebranew/check_window.py
python3 research/algebranew/check_hitting.py
python3 research/spectral26/verify.py
python3 research/geom26/check.py
python3 research/early/periods/check.py
python3 research/early/periods/oscillation.py
python3 research/early/books/check.py
python3 research/early/regular/check.py
python3 research/early/booksize/check.py
python3 research/early/star/check.py
python3 research/early/acz/check.py
python3 research/early/acz/equal_small.py
python3 research/early/acz/weighted_check.py
python3 research/early/tuples/check.py
python3 research/early/threshold/check.py
python3 research/early/threshold/grid.py
python3 research/early/ultra/certificate.py
python3 research/early/extensions/check.py
python3 research/early/extensions/resonance.py
python3 research/early/extensions/sparse_check.py
python3 research/early/extensions/switch_check.py
python3 research/early/grids/check.py
python3 research/early/grids/check_single.py
python3 research/early/laggard/check.py
python3 research/early/batch/check.py
python3 research/early/rooks/checkcover.py
python3 research/early/rooks/verify_flags.py
python3 research/asymptotic/cayley/verify.py
python3 research/early/partitions/check.py
python3 research/early/periods/hierarchy.py
python3 research/early/squares/check.py
python3 research/early/larcher/check.py
python3 research/matroid/check_panzer.py
python3 research/words/check.py
python3 research/folded-cubes/checks/replay.py
python3 research/additive/checks/rounding.py
python3 research/additive/quadratic/check_subquadratic.py
python3 research/fresh/timer_check.py
python3 research/dynamics/check.py
python3 research/horizon/check.py
python3 research/incidence/check.py
python3 research/incidence/verify_boxes.py
python3 research/numbers/check.py
python3 research/analytic/check.py
python3 research/enumeration/checks/replay.py
python3 research/enumeration/checks/laudone.py
python3 research/algebra/check.py
python3 research/probability/checks/replay.py
python3 research/graphs/check_four.py
python3 research/probability/checks/trinomials.py
python3 research/probability/checks/four.py
```

The [fractional integration extension](early/fractional/abundo_sim.md) uses the integer checker above with Python 3.11 and assertions enabled. The six-point Helly result, Alzer–Berg concavity result, two strongest grid estimates, enumeration and three-point probability drafts rely on finite calculations identified in the proofs. The edge-regular check tests the constructions. The partition check compares the Durfee reductions with Havel–Hakimi and direct dominance tests. Other scripts test identities or small instances. None of the scripts verifies an entire mathematical argument.

The comparison used [Kiwi at 6e2487a](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/6e2487a6fa9776e64747021a3c648353eadae6fa) and [solved-conjectures at 8b9b411](https://github.com/1337isnot1337/solved-conjectures/tree/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea). Checks vary by topic and include searches in the comparison repository, arXiv, citation indexes and GitHub. Section 14 illustrates the limitations of these searches. Earlier work may cover further claims.
