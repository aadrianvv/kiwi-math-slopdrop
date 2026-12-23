# The Makai–Martini conjecture on antipodal simplices is false for all k ≥ 2 and d − k ≥ 4

AI-generated research draft. It has not been peer reviewed.

## Source question

E. Makai Jr. and H. Martini, *On the number of antipodal or strictly antipodal pairs of points in finite subsets of R^d, II*,
Period. Math. Hungar. 27 (1993), 185–198, p. 187 (https://www.renyi.hu/~makai/antipod2.pdf):

> "Let S^k = {s_1^k,…,s_n^k} be a finite set of k-simplices in R^d. We call S^k (strictly) k-antipodal if for any i ≠ j there are
> different parallel supporting hyperplanes H′, H″ of the convex hull P of the union of the simplices belonging to S^k, such that
> s_i^k ⊂ H′, s_j^k ⊂ H″ (resp. s_i^k = P ∩ H′, s_j^k = P ∩ H″). One can conjecture that, analogously to the Danzer–Grünbaum
> theorem holding for the case k = 0, a k-antipodal set of k-simplices has at most 2^{d−k} elements […] (Formerly, also I. Bárány
> and V. Soltan have formulated this conjecture.)"

It is repeated as Question 1 of Bárány–Makai–Martini–Soltan (https://www.cas.mcmaster.ca/~deza/fic2013b.pdf; first for segments,
then for k-simplices, 1 ≤ k ≤ d−2) and in Makai–Martini–Nguyên–Soltan–Talata, arXiv:2103.13182, pp. 8–9.
Known before: k = 0 (Danzer–Grünbaum), k = d−1 (trivial), k = 1, d = 3 (Talata; Csikós–Kiss–Swanepoel–de Wet), and (earlier unrefereed notes
of this repository) k = d−2.

## Verdict: SOLVED — the conjecture as stated (all k, d) is DISPROVED; two ranges of (k,d) remain open

Let N(k,t) be the maximum size of a k-antipodal set of k-simplices in R^{k+t} (t = d−k). The conjecture says N(k,t) = 2^t.

**Theorem.** There are 17 pairwise antipodal triangles in R^6, so N(2,4) ≥ 17 > 16. More generally
N(k,t) ≥ (17/16)^r · 2^t with r = min(⌊k/2⌋, ⌊t/4⌋); in particular the conjecture fails for **every** k ≥ 2 and d ≥ k+4, and the
ratio N(k,t)/2^t is unbounded.

**Not claimed.** Nothing is claimed for segments (k = 1, d ≥ 4) or for codimension three (d = k+3, k ≥ 1); these cases stay open here.
The families for r ≥ 1 are antipodal, not strictly antipodal. Conjecture III of arXiv:2103.13182 (whole affine k-flats) is a
different, true, statement and is not affected.

## 0. Conventions

A family of compact convex sets A_1,…,A_m in R^n, of possibly different dimensions, is *antipodal* if for each pair i ≠ j there is a
linear functional f_ij, constant on A_i and constant on A_j, with f_ij(A_i) < f_ij(A_j) and f_ij(A_i) ≤ f_ij ≤ f_ij(A_j) on every A_l. The level
sets through A_i and A_j are then distinct parallel supporting hyperplanes of the hull of the union, and conversely; so for simplices of one
dimension k this is the definition above.

(a) *Shrinking.* If ∅ ≠ A_i′ ⊂ A_i for all i, then (A_i′) is antipodal with the same f_ij. So k-dimensional convex sets may always be
replaced by k-simplices inside them.

(b) *Products.* If (A_i) in R^n and (B_j) in R^p are antipodal, so is (A_i × B_j) in R^{n+p}: for (i,j) ≠ (i′,j′) use the functional of
the first factor if i ≠ i′, that of the second if i = i′. It is constant on both sets and between the two values on all the others.
Hence N(k+k′, t+t′) ≥ N(k,t)·N(k′,t′).

## 1. Seven sets in R^4 with codimensions 2, 2, 3, 3, 3, 3, 4

The idea: pairwise disjoint faces of a cube satisfy Σ 2^{−codim} ≤ 1, and by the refinement in Section 2 any antipodal family violating this inequality
yields a counterexample to the conjecture. The following family has Σ 2^{−codim} = 2/4 + 4/8 + 1/16 = 17/16.

Take the points p_i and the direction vectors (coordinates multiplied by 1000 for the p_i)

| i | p_i | directions V_i | dim A_i |
|---|---|---|---|
| 0 | (0, 0, 0, 0) | (0,0,1,0), (0,0,0,1) | 2 |
| 1 | (1000, 350, −495, −70) | (0,1,0,0), (0,0,0,1) | 2 |
| 2 | (999, 173, 640, −600) | (−275, −30000, 136, 1000000) | 1 |
| 3 | (9, 873, 124, −973) | (−480, −83, −6200, 10000) | 1 |
| 4 | (122, 892, 1000, −170) | (1000, 160, 569, −12) | 1 |
| 5 | (818, 1000, 720, 910) | (100, −3, −41, −90) | 1 |
| 6 | (973, 995, 652, −1000) | none | 0 |

and for i < j the integer functionals f_ij (coefficient vectors), with their values at p_0,…,p_6:

| ij | f_ij | values at p_0, …, p_6 |
|---|---|---|
| 01 | (1, 0, 0, 0) | 0, 1000, 999, 9, 122, 818, 973 |
| 02 | (1200, -11, 0, 0) | 0, 1196150, 1196897, 1197, 136588, 970600, 1156655 |
| 03 | (-83, 480, 0, 0) | 0, 85000, 123, 418293, 418034, 412106, 396841 |
| 04 | (-4, 25, 0, 0) | 0, 4750, 329, 21789, 21812, 21728, 20983 |
| 05 | (3, 100, 0, 0) | 0, 38000, 20297, 87327, 89566, 102454, 102419 |
| 06 | (2, 1, 0, 0) | 0, 2350, 2171, 891, 1136, 2636, 2941 |
| 12 | (136, 0, 275, 0) | 0, -125, 311864, 35324, 291592, 309248, 311628 |
| 13 | (-155, 0, 12, 0) | 0, -160940, -147165, 93, -6910, -118150, -142991 |
| 14 | (-569, 0, 1000, 0) | 0, -1064000, 71569, 118879, 930582, 254558, 98363 |
| 15 | (41, 0, 100, 0) | 0, -8500, 104959, 12769, 105002, 105538, 105093 |
| 16 | (4, 0, 9, 0) | 0, -455, 9756, 1152, 9488, 9752, 9760 |
| 23 | (-969832, 576920, 94825, 17028) | 0, -816040335, -818583808, 490112728, 488223376, -132633096, -324813236 |
| 24 | (-160528, 865483, 39300, 25915) | 0, 121123500, -1035913, 733779812, 787320870, 786049746, 704670441 |
| 25 | (-3848, 107425, -24325, 3225) | 0, 45565875, -2762627, 87593168, 70480394, 89698086, 84058871 |
| 26 | (672, 3685, -1950, 111) | 0, 2919230, -5767, 2873250, 1400134, 2931706, 2938031 |
| 34 | (-5281, -12240, 12884, 7633) | 0, -16476890, -3727279, -16562342, 24028, -337348, -16549845 |
| 35 | (2919, -640, 2910, 1939) | 0, 1118820, 3504361, -2058256, 2365608, 5607432, 2161707 |
| 36 | (4593, 320, 224, 362) | 0, 4568780, 4569927, -3753, 1008246, 4567774, 4571437 |
| 45 | (3483, 3588, -6984, 6932) | 0, 7710640, -4528719, -4447181, -4537018, 7716734, -4526549 |
| 46 | (93, 205, -224, -138) | 0, 285290, 67812, 286300, -6334, -5786, 286416 |
| 56 | (-63, -61, 123, -124) | 0, -136555, 79630, 82084, 81982, -136814, 82202 |

**Check (finite, integer arithmetic).** In each row ij:
(i) f_ij · v = 0 for every v in V_i ∪ V_j; (ii) the value at p_i is strictly the smallest and the value at p_j strictly the largest
of the seven values.
Example, row 02: (1200, −11, 0, 0) kills (0,0,1,0), (0,0,0,1), and 1200·(−275) − 11·(−30000) = 0; the values are
0 < 1197 < 136588 < 970600 < 1156655 < 1196150 < 1196897, with p_0 at 0 and p_2 at 1196897. The tightest rows have relative gaps of about 3·10^{−4}.

For ε > 0 put A_i = conv{p_i, p_i + εv : v ∈ V_i}. By (i), f_ij is constant on A_i and on A_j. By (ii) and continuity, for small ε every f_ij
takes values strictly between f_ij(p_i) and f_ij(p_j) on every other A_l (only finitely many strict inequalities; ε = 10^{−7} is enough,
see the script). So A_0,…,A_6 is an antipodal family in R^4 with dimensions 2, 2, 1, 1, 1, 1, 0.

## 2. Seventeen triangles in R^6

In R^6 = R^4 × R^2 let Q = [0,1]^2 and take the 2-dimensional sets

* A_i × {(a,b)}, i = 0, 1, a, b ∈ {0,1}: 8 sets;
* A_i × ({a} × [0,1]), i = 2, 3, 4, 5, a ∈ {0,1}: 8 sets;
* A_6 × Q: 1 set.

These 17 sets are pairwise antipodal. Two sets with different i, j: the functional f_ij of the R^4 coordinates is constant on both, and all 17
sets project into A_0 ∪ … ∪ A_6, so it lies between its two values everywhere. Two sets with the same i differ in the
fixed value of the coordinate a or b of R^2; that coordinate is constant on both sets, with values 0 and 1, and lies in [0,1] on all 17 sets.
By 0(a), choose a triangle in each. Hence N(2,4) ≥ 17 > 2^{6−2}. ∎

(Explicit triangles with ε = 10^{−7} are built and checked in `verify.py`.)

## 3. All k ≥ 2, d ≥ k+4

N(1,0) ≥ 1 (a segment in R^1) and N(0,1) ≥ 2 (two points in R^1). With r = min(⌊k/2⌋, ⌊t/4⌋), 0(b) gives
N(k,t) ≥ N(2,4)^r · N(1,0)^{k−2r} · N(0,1)^{t−4r} ≥ 17^r · 2^{t−4r} = (17/16)^r 2^t.
For k ≥ 2 and t ≥ 4 we have r ≥ 1, so N(k,t) > 2^t. For k = 2r, t = 4r the ratio is (17/16)^r → ∞. ∎

## 4. Consistency with known theorems

* Danzer–Grünbaum volume packing gives N(k,t) ≤ 2^{k+t}; here 17 ≤ 64. The usual attempt to gain the factor 2^k needs
  vol(½(K + A_i)) ≥ 2^{−(d−k)} vol K, which has no reason to hold when the A_i are small; the sets A_i above are tiny.
* Codimension ≤ 2 (where the conjecture holds) is not contradicted: the family uses codimension 4, and the base family uses members of
  codimensions 2, 3 and 4 together.
* If the seven sets were faces of a cube, disjointness would force Σ 2^{−codim} ≤ 1. The base family is not of this kind: the functionals
  take values strictly between the extremes on the other members.

## 5. What was checked, and what to check first

* `python3 verify.py` (standard library, exact integers and rationals, under a second) checks the table, the admissible size of ε, and then
  *directly* the 17 triangles from their 51 rational vertices in R^6: each is 2-dimensional, together they span R^6, and for all 136 pairs the
  functional is constant on the two triangles, takes different values there, and lies between them at all 51 vertices. Its last line is
  `OK: 17 triangles in R^6, all 136 pairs antipodal; conjectured maximum was 2^(6-2) = 16`.
* The steps a referee should look at first: the table (the only non-formal input), and the reading of the definition: the supporting hyperplanes
  are those of the hull of the *whole* family, and each contains the *whole* simplex. Both are used in this strong form.

## 6. Novelty search (22 December 2026)

Searched the web, arXiv, Crossref, OpenAlex, zbMATH Open, DataCite/Zenodo and hexagonmath.org for antipodal simplices / families / flats with the names above.
Found only: Conjecture III on whole affine flats settled by a quotient argument (Zenodo 10.5281/zenodo.25037004), which states explicitly that compact simplices are a
different problem; and Naszódi–Szilágyi–Weiner, *Higher rank antipodality* (arXiv:2307.16857), a different notion. No earlier solution of the
k-simplex conjecture was found.

---

## Remarks added after the review

An independent AI referee found **no mathematical gap** ([report](../makai-review/REPORT.md)): the certificate, the
product step and the general statement are correct. Its own exact program (`../makai-review/check.py`, which parses this
file) confirms all 21 functionals and 147 printed values, the 17 triangles (non-degenerate, distinct, spanning ℝ⁶) and
all 136 pairs at all 51 vertices; an exact rational linear program that does not use the printed functionals finds a
witness for every pair; and changing one coefficient by 1 makes the check fail. The coordinating session verified the
table with a third script. This is not human peer review.

1. **Which conjecture is refuted.** The conjecture is printed for the non-strict notion (k-antipodal), and that is the
   one refuted here. That notion is not degenerate: choosing one point in each simplex gives at most 2^d simplices by
   Danzer–Grünbaum. **The strictly antipodal version is not disproved.** The seven-set family of Section 1 is strictly
   antipodal, but the 17 triangles are not: for the referee's triangles 120 of the 136 pairs have no strict witness,
   and a sketch (not a proof) suggests that no first-order perturbation repairs this.
2. **Source not opened.** The 1993 paper could not be opened by the referee (renyi.hu refuses automated access), so the
   quotation of p. 187 above is unconfirmed by the referee. It agrees in content with arXiv:2103.13182, pp. 8–9, and
   with Question 1 of the 2013 collection, both of which were read. A person should compare the quotation.
3. **Affine span.** The 2021 text adds the condition that the simplices affinely span ℝ^d. Section 0 omits it; it holds
   for the 17 triangles and is preserved by products.
4. **Deleted citation.** The Zenodo record 10.5281/zenodo.25037004 cited above for the affine-flat statement
   (Conjecture III of arXiv:2103.13182) has been deleted by Zenodo (tombstone of 18 December 2026). The statement is
   not used in the proof; a short proof of it by a quotient argument is in Section 4 of the referee's report.
5. **Segments in ℝ³.** For k = 1, d = 3 cite Theorem 4.1 of arXiv:2103.13182: at most 4 antipodal and at most 3
   strictly antipodal segments.
6. **Consistency.** No conflict with Danzer–Grünbaum, with k = d−1, k = d−2, (k,d) = (1,3), or with Makai–Martini's
   separate conjecture on families of arbitrarily large sets.
7. **Priority.** No earlier counterexample or proof for k ≥ 2 was found (arXiv, OpenAlex, Crossref, zbMATH Open,
   DataCite, Zenodo, web). MathSciNet and Google Scholar were not tried.
