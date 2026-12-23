# Referee report on `kleek19/PROOF.md` (Klee K19, second problem, J. W. Green)

**Verdict: CORRECT.** I looked for an error in every step and found none. The Theorem (for every n ≥ 1 and every nonempty bounded open
U ⊂ Eⁿ, some intersection of translates of U is an arbitrarily small convex open set) is proved as written, with no repair needed.
Under Klee's wording the answer to the question is YES in every dimension, and Grünbaum's conjecture for n ≥ 3 is refuted.

- **Section 5** (finite intersections do not suffice) is also correct. A sharpening to countable intersections is in section 6 below.
- **New source information.** zbMATH has reviews of both papers the author could not reach. Eggleston's planar theorem is exactly the case n = 2 of the
  Theorem, and his review states that the higher-dimensional case was not known in 1971. Section 7 of PROOF.md should be updated.
- **Limits.** This is one AI-generated referee report, not human peer review. Novelty for n ≥ 3 rests on a limited search (section 7).

*AI-generated referee report.*

## 1. The source

Read in the retyped edition, printed pp. 52–53. Klee:

> PROBLEM: Study the class of plane convex bodies C in terms of the θ-diameter D_θ(C) and the θ-width W_θ(C). In particular, determine the greatest
> lower bound of the quotient D_{π/2}/D_0.

> Let us mention here another problem, related to those above only in that it too was proposed by Green [2]:
> PROBLEM: Suppose F is a family of subsets of Eⁿ which includes each intersection of a subfamily of its members, each translate of one of its members,
> and each point-reflection of one of its members. Then if F includes some nonempty bounded open set, must F include some nondegenerate convex sets?

Comments by Grünbaum (K19):

> The only paper I was able to find that appears to be (rather remotely) related to Problem K-19 is Santaló's [San55]. It is not completely clear what is
> established; in the review by H. Busemann (MR0082692) an equation is said to be an inequality.
> On the other hand, the problem from Green [Gre52] mentioned at the end has had an affirmative solution in the 2-dimensional case, see Eggleston [Egg71].
> The higher-dimensional case seems still to be open; I conjecture that the answer is negative for all dimensions ≥ 3.

PROOF.md and STATUS.md quote this correctly.

**zbMATH reviews** (machine-converted scans, which the site says may contain errors):

- Eggleston 1971, Zbl 0217.46701: "Let G be an open bounded set in the real Euclidean plane and G(x) the set obtained from G by applying the translation x to it.
  Then it is shown that there is a set of translations X such that the set ∩G(x) [x ∈ X] is a convex set with interior points. It is not known whether the
  corresponding result is true in higher dimensional spaces. This problem was first suggested by J. W. Green […]."
- Green 1952, Zbl 0048.08605: F is "a collection of sets such that the intersection of any two elements of F belongs to F and that every translate and point
  reflection of a set in F is in F". Results listed include "(2) Every non-null family F contains a group" and "(3) […] it contains a member of interior measure zero".

**Finite or arbitrary subfamilies?** Arbitrary, for three reasons.

1. Klee writes "each intersection of a subfamily" with no finiteness condition.
2. Eggleston's theorem speaks of an unrestricted set X of translations, and it would be false for finite X by Section 5 of PROOF.md with n = 2.
3. Green's review does say "any two elements". But his result (2) would fail under that reading: a bounded open set generates, under finite intersections, only
   bounded open sets, and no nonempty bounded open set is a subgroup of Eⁿ. So the review's wording is probably loose.

If someone insists on the literal "any two elements", the answer is trivially NO in every dimension by Section 5. The write-up should say this.

**"Nondegenerate."** Under any reading (more than one point, or interior points) the set C qualifies. Eggleston's "convex set with interior points" is the strong reading.

## 2. Hand tests of the statement on hard sets

Reformulation used: an open convex C is an intersection of translates of U iff for every p ∉ C there is a with C + a ⊂ U and p + a ∉ U.

- **(a) Ball minus a discrete set accumulating on the whole sphere.** Let q be an isolated point of K. For any e, a small (n−1)-disc D ⊥ e centred at q meets K only at q, in its
  relative interior, so k = n − 1, h ≡ 0 near 0 and S_T is locally a half-space. Hence C can be a small polytope. The accumulation is irrelevant because one isolated point serves every
  direction. The same argument works for any K with an isolated point.
- **(a′) No isolated point usable at the starting contact.** In E² let K contain 0 and the points (±2^{-j}, −4^{-j}), with e = (0,1). The start D = {0} is a contact set, but h is not concave at any scale.
  Claim A moves the contact to a segment touching one of the points (±2^{-j}, −4^{-j}). So the contact set really must be allowed to move, and in the proof it is: maximality is over **all** contact sets for e.
- **(a″) Cantor dust, needles.** The dichotomy is the same: either the first-hit height is concave near 0, or a blocked segment D + I exists and the dimension goes up.
- **(b) Fractal or nowhere locally convex boundary.** Let K = {z ≥ f(y)} locally, with f lower semicontinuous. For n = 2: if f is not concave near a point, some chord lies above the graph
  somewhere, and lowering it to first contact gives a segment touching the graph only at inner points. Then k = 1 = n − 1 and S_T is locally a half-plane. This covers nowhere differentiable f, dense inward cusps, and
  f(p/q) = −1/q, f = 0 at irrationals. Dense *outward* tentacles of U would be f(p/q) = +1/q, which is not lower semicontinuous, so K would not be closed. Tentacles must be open, and a flat D simply bridges their mouths.
  Saddles in E³ give k = 1 with h concave and not linear.
- **(c) Infinitely many components.** Every contact set lies in the closure of one component, but different directions e may use different components. Lemma 1 uses all of them. Nothing in the proof assumes connectedness.

No obstruction was found.

**Is each S_{T_e} exactly convex near 0, and not merely contained in a half-space?** Yes. Display (9) is an "if and only if": S_T ∩ B(0,δ) = {w + se ∈ B(0,δ) : s < h(w)} with h concave.
This is where the thickening by −θe is needed, and it is done correctly.

## 3. Step-by-step verification

**Lemma 1: correct.** T_ε = {dist(·,K) ≥ ε} is a compact subset of U, nonempty for small ε. In the contradiction, each u ∈ U lies in T_{ε_j} eventually, so u + x ∈ cl U,
hence cl U + mx ⊂ cl U for all m, which is impossible for bounded U and x ≠ 0. Thin parts and infinitely many components do no harm, since the argument is pointwise in u and needs no rate.

**Contact sets: correct.**
- Existence: the first hit q from a point of U in direction e gives D = {q}. For k = 0, relint D = {q} and relbd D = ∅, so the condition on relbd D is vacuous.
- dim D ≤ n − 1: a point of K in int D would lie in D − τe for small τ.
- The maximum is over all contact sets for the fixed e, with τ₀ allowed to depend on D. That is what Claim A needs.

**Constants: correct.** The order r, τ₀, η, ρ is legitimate; each is a positive distance from a compact free set to K. ρ depends on η, and may have to be far smaller. (A first version of my own program tied ρ to η by a fixed
ratio and failed. The proof does not make that mistake.)

**Facts (1)–(5): correct.** (3) needs h(w) < τ₀, which is assumed. (4) uses D ∩ K ≠ ∅ and D − τe free. In (7), the value s_i − σ = −τ₀ is covered by (2).

**Claim A: correct.**
- |b| < η + (τ₀ + η) ≤ 2r for b ∈ I − σe, so the **whole** of relbd D + b is free, for all σ ∈ [0, σ₀]. This is the point the author flags.
- Case 1 (I parallel to D): the point d(μ) leaves D, so it crosses relbd D, and a − μ(a − a₁) stays in I. This contradicts (6) at σ = 0.
- Case 2: σ* is a maximum of a compact set not containing σ₀. D* − τe is free for 0 < τ ≤ σ₀ − σ*. The relative boundary of the (k+1)-dimensional prism consists of the lateral part (free by (6)) and the two ends
  (free by (7)). For k = 0 the lateral part is empty and the ends are the two endpoints. So D* is a contact set of dimension k + 1, a contradiction. If k = n − 1, Case 2 cannot occur, so Claim A holds there outright.

**Claim B: correct.** With κ = m − s′ ∈ (0, η/4): s_i ≥ −η/8 − κ > −3η/8 > −τ₀, s_i < h(w_i), and |s₁ − s₂| ≤ η/4 < η because g takes values in [−η/8, η/8]. So the restriction |s₁ − s₂| < η in Claim A costs nothing after the truncation
g = min(h, η/8). The convex combination of the s_i is s′, and Claim A applies.

**Display (9) and the conclusion: correct.** If s < h(w): −3η/8 < s − θ < h(w), free by (2). If s ≥ h(w): θ = s − h(w) < η/4 is an admissible thickening value and D + w + h(w)e meets K by (3).
The supergradient p exists because h is concave on a neighbourhood of 0 in e^⊥. Then x·n_e = s − p·w < 0 on S_T ∩ B(0,δ), and n_e·e = 1.

**Special cases.** Flat boundary: h ≡ 0, half-space. k = n − 1: only Case 1 arises. Isolated points of K: k = n − 1 as in 2(a). n = 1: e^⊥ = {0}, g(0) = 0, p = 0.

**Section 4: correct.** For a unit vector y take e = y: y·n_y = 1. Compactness gives a finite E and c > 0 in (10). The order δ (from E), then ε (from Lemma 1 with δ/2), then t < min(δ/2, cε) is consistent, because c and E do not depend on ε.
- C′ is convex and open: B(0,δ/2) − te ⊂ B(0,δ), where S_e is convex, and S_e is open since T_e is compact.
- 0 ∈ C′ since −te ∈ S_e.
- C′ ⊂ B(0,ε) ⊂ N ⊂ B(0,δ/2), so C = N ∩ C′ = C′. The erosion N only removes far-away parts and never cuts C, so its shape is irrelevant.
- S_e + te = ⋂_{u∈T_e}(U − u + te), so C is an intersection of translates of U.

**Section 5: correct, including n = 1, 2.** Q exists for every n. G is open, bounded and convex, and ∂G is not covered by finitely many sets of dimension ≤ n − 2. Hence some x ∈ ∂G lies on exactly one of the distinct spheres, points of Q′ ⊂ G accumulate
at x, and any q ∈ Q′ is the midpoint of two points of V. Repeated balls with different signs ε_i do no harm.

## 4. My computation (`construct_exact.py`, output in `construct_exact_output.txt`)

Independent of the author's script. K is a finite union of rational polytopes and all incidence tests are exact (fractions). For each direction e the program starts from a deliberately bad point (corner, needle end, accumulation point), evaluates h exactly on
a grid, finds a violation of concavity, sweeps the blocked segment to first contact as in Claim A, **verifies exactly** that the result is a contact set, and repeats. It then assembles the sets S_e + te and tests membership exactly.

| U | seeds | dimensions k that occurred | convexity failures (midpoints; boundary pairs) |
|---|---|---|---|
| Quadratic Koch island, level 3 (2048 edges), E² | 1, 2 | 0, 1 | 0/1000; 0/1000 |
| Square minus points (±2^{-j}, ±4^{-j}) and swapped, j ≤ 21, and 40 random needles, E² | 1 | 1 | 0/500; 0/500 |
| Random 5×5×5 voxel solid, contacts at corners, E³ | 1, 2 | 0, 1, 2 | 0/1000; 0/1000 |
| Cube minus 25 random needle stars, E³ | 1, 2, 3 | 1, 2 | 0/1500; 0/1500 |

Every sampled member satisfied x·n_e < t for all e, and 0 ∈ C every time. Every sampled point outside the local box (465 in all) was excluded by an exact erosion witness. In most cases the initial S_{q} was not convex and the dimension had to be raised, so the mechanism was really exercised.

*What this shows.* The dimension-raising step and the assembly behave as claimed on several truly nonconvex sets, at finitely many exactly tested points.
*What it does not show.* The sets are finite truncations, not true fractals or infinite accumulations. Concavity and convexity are tested only at sampled points, on samples with few interior members in some E³ cases (as few as 1 of 500, so there the boundary-pushed pairs carry the test).
The erosion check is sampled. The positive-spanning check of the normals uses floating-point linear programming.

*Harness problems met on the way.* Early versions failed because of my own choices: ρ tied to η, too large a sweep interval, too few or badly tilted directions, and too short a witness list for large |x|. All were fixed in the program; none pointed to an error in the proof.

## 5. Suggested edits to the write-up (not repairs)

1. Section 5, last sentence, and Section 7: replace the inference about Eggleston by the statement from Zbl 0217.46701 (translations only, arbitrary X, convex set with interior points).
2. Mention that the review of Green's paper says "intersection of any two elements", and that under that literal reading Section 5 gives the answer NO.
3. After the definition of contact sets, say explicitly that the maximum of dim D is over all contact sets for e, anywhere in Eⁿ.

## 6. Optional sharpening of Section 5: countable intersections do not suffice either

*Referee's remark; not checked by anyone else.* **For every n ≥ 1 there is a nonempty bounded open U such that no countable intersection of translates of U and −U is a convex set with more than one point.** So uncountable subfamilies are unavoidable in the Theorem.

*Proof.* Let B = B(0,1) and Q = ⋃_{j≥1} Q_j, with Q_j a finite (2^{-j}/j)-net of the sphere |x| = 1 − 2^{-j}; U = B∖Q is open.

(*) *For each r > 0 there is d₀ > 0 such that every convex W ⊂ B containing a ball B(c,r) and a point y with 1 − |y| < d₀ meets both Q and −Q.* Put d = 1 − |y| > 0 and choose j with 2d ≤ 2^{-j} < 4d. For small d₀ we have 4d < r and j > 4/r.
On the segment from y to c the norm goes from 1 − d to at most 1 − r, so some y_λ = (1−λ)y + λc has |y_λ| = 1 − 2^{-j}. As |y_λ| ≥ 1 − d − 2λ, λ ≥ (2^{-j} − d)/2 ≥ 2^{-j}/4. W contains B(y_λ, λr), and λr ≥ r2^{-j}/4 > 2^{-j}/j, so this ball
contains a point of Q_j. The same holds for −Q_j.

Let V = ⋂_{i∈ℕ}(ε_iU + a_i) be convex with points x ≠ y, |x − y| = ℓ, and midpoint z. By the parallelogram law |z − a_i|² < 1 − ℓ²/4 for all i, so some B(z,ρ), ρ > 0, lies in every B + a_i. Hence B(z,ρ)∖V ⊂ ⋃(ε_iQ + a_i) is countable. Every point of B(z,ρ) is
the midpoint of uncountably many disjoint pairs in B(z,ρ), and only countably many pairs contain a point outside V, so B(z,ρ) ⊂ V. Now (*) with r = ρ, applied to W = V − a_i, which misses ε_iQ, shows that V − a_i has distance ≥ d₀ from the unit sphere, for all i. So the open
d₀-neighbourhood V′ of V lies in every B + a_i, and V′∖V ⊂ ⋃(ε_iQ + a_i) is countable. But V is bounded, convex and nonempty, so V′∖V contains a nonempty open set, a contradiction. ∎

## 7. Priority

- **Eggleston 1971** proves n = 2 (review quoted above). The full text was not found, so his method was not compared.
- **Green 1952**: review only. It lists no result on convex members.
- **Related but different papers** (all start from convex, compact or star-shaped sets): Brøndsted, *Intersections of translates of convex sets* (Mathematika 1977) and a 1978 sequel; McMullen, *Sets homothetic to intersections of their translates*
  (Mathematika 1978; only the publisher's page, seen through an automatic summary); Wilker (Canad. Math. Bull. 1975); Lassak (Fund. Math. 1984). The last two were seen only as search results. None appears to treat arbitrary bounded open sets.
- **Danzer–Grünbaum–Klee**, *Helly's theorem and its relatives*: a text search for Green and "point reflection" found only a different paper (Green–Gustin) and an unrelated remark.
- **Recent venues.** Web searches, general and restricted to zenodo.org and hexagonmath.org (its /search page was not queried), found only an item on K19's *first* problem (zenodo.org/records/25437962).
- **OpenAlex and Crossref** title and phrase searches: no solution for n ≥ 3.

**Not reached or not checked:** full texts of Green and Eggleston; Croft–Falconer–Guy; MathSciNet; a citation search for Eggleston 1971 (OpenAlex lists 0 citations); arXiv (one query returned no titles, one was refused with status 429, and I did not retry).

## 8. What was not checked

No formal (proof-assistant) verification. The author's `check_saddle_example.py` was read but not rerun. The remark in section 6 has had no second reader.
