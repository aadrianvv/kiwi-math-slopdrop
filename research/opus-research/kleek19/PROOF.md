# Klee's K19, second problem (J. W. Green): an affirmative answer in every dimension

**Verdict: SOLVED, answer YES for every n ≥ 1.** The convex member found is open, bounded and has nonempty interior, so the
answer is yes under every reading of "nondegenerate" (more than one point, or nonempty interior). Point-reflections are
not needed. Intersections of arbitrary (infinite) subfamilies are used, as in the statement; for finite intersections
only, the answer is no in every dimension (Section 5).

*AI-generated research draft, not peer reviewed.*

**Source question** (V. Klee, *Unsolved Problems in Intuitive Geometry*, 1960, K19, second problem, due to J. W. Green;
[retyped edition, printed p. 52](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=56)):

> Suppose F is a family of subsets of Eⁿ which includes each intersection of a subfamily of its members, each translate of
> one of its members, and each point-reflection of one of its members. Then if F includes some nonempty bounded open set,
> must F include some nondegenerate convex sets?

Grünbaum's comments there (printed p. 53) credit the affirmative answer for n = 2 to Eggleston (1971), call the
higher-dimensional case open, and conjecture a negative answer for all n ≥ 3. The theorem below refutes that conjecture.

## Theorem

> Let U ⊂ Eⁿ (n ≥ 1) be nonempty, bounded and open, and let ε₀ > 0. Then some intersection of translates of U is a convex
> open set C with 0 ∈ C ⊂ B(0, ε₀).

So every family F as in the question contains nonempty open convex sets of arbitrarily small diameter.

## 1. Notation

B(x, r) is the open ball; K := Eⁿ∖U, a closed set, nonempty since U is bounded. A set A is **free** if A ∩ K = ∅, that is, A ⊂ U.
If A is compact and free, then A + B(0, r) is free for some r > 0.
For a nonempty T ⊂ Eⁿ put

  S_T := {x : x + T ⊂ U} = ⋂_{u∈T} (U − u).

S_T is an intersection of translates of U. If T is compact, S_T is open. Any translate of S_T, and any intersection of such
translates, is again an intersection of translates of U.

relint D and relbd D are the relative interior and relative boundary of a compact convex set D in its affine hull; for a
point D, relbd D = ∅.

## 2. Arbitrarily small members

**Lemma 1.** For every δ > 0 there are ε > 0 and a compact T ≠ ∅ with B(0, ε) ⊂ S_T ⊂ B(0, δ).

*Proof.* Let T_ε := {u ∈ Eⁿ : dist(u, K) ≥ ε}. It is a subset of U, compact because U is bounded, and nonempty for small ε. If |x| < ε and
u ∈ T_ε then dist(u + x, K) > 0, so B(0, ε) ⊂ S_{T_ε}. Suppose that for some δ > 0 there were ε_j → 0 and x_j ∈ S_{T_{ε_j}} with
|x_j| ≥ δ. The x_j are bounded (x_j moves a point of U to a point of U), so we may assume x_j → x, and |x| ≥ δ. Each
u ∈ U lies in T_{ε_j} for all large j, so u + x_j ∈ U and u + x ∈ cl U. Hence U + x ⊂ cl U, so cl U + x ⊂ cl U, and by iteration
cl U + mx ⊂ cl U for all m ≥ 1. This contradicts boundedness since x ≠ 0. ∎

## 3. A member that is convex near 0, with a prescribed direction

**Lemma 2.** For every unit vector e there are a nonempty compact T ⊂ Eⁿ, a δ > 0 and a vector n_e with n_e·e = 1 such that

 (a) S_T ∩ B(0, δ) is convex;
 (b) x·n_e < 0 for all x ∈ S_T ∩ B(0, δ);
 (c) −te ∈ S_T for 0 < t < δ.

*Proof.* **Contact sets.** Call D a *contact set* if D is nonempty, compact and convex, D ∩ K ≠ ∅, relbd D ∩ K = ∅, and for some
τ₀ > 0 the set D − τe is free for all 0 < τ ≤ τ₀.

Contact sets exist: start at a point of U and move in direction e until K is met for the first time, at q (this happens because U is bounded and K is closed).
Then D = {q} is a contact set.

A contact set has dimension at most n − 1. Indeed if dim D = n, take q ∈ D ∩ K; then q ∈ int D, so q ∈ D − τe for small
τ > 0, a contradiction. Now **fix a contact set D of the largest possible dimension** k, and let L be the linear space parallel to aff D.

**Constants.** Choose in this order

* r > 0 such that relbd D + B(0, 2r) is free (no condition if k = 0);
* τ₀ ∈ (0, r] such that D − τe is free for 0 < τ ≤ τ₀;
* η > 0 with η ≤ τ₀, η ≤ r/2, and D − τ₀e + B(0, 2η) free;
* ρ ∈ (0, η) such that D + w + se is free whenever |w| < ρ and −τ₀ ≤ s ≤ −η/8 (possible since the union of the sets D + se over these s is
  compact and free).

Write points of Eⁿ as w + se with w ∈ e^⊥, s ∈ ℝ. For w ∈ e^⊥, |w| < η, define

  h(w) := sup{ s ∈ [−τ₀, τ₀] : D + w + s′e is free for all s′ ∈ [−τ₀, s] }.

The choice of η gives the first of the following facts; the others are immediate from the definitions and compactness of D.

 (1) If |w| < η and |s + τ₀| < η then D + w + se is free. (Here |w + (s+τ₀)e| < 2η.)
 (2) If |w| < η and −τ₀ ≤ s < h(w), then D + w + se is free.
 (3) If |w| < η and h(w) < τ₀, then D + w + h(w)e meets K. (Otherwise D + w + se would be free also for s slightly larger than h(w).)
 (4) h(0) = 0.
 (5) h(w) ≥ −η/8 if |w| < ρ.

**Claim A.** Let |w₁|, |w₂| < η, −τ₀ < s_i < h(w_i) (i = 1, 2), |s₁ − s₂| < η, and a_i := w_i + s_i e. Then D + a is free for every a in the segment
I := [a₁, a₂].

*Proof of Claim A.* Let σ₀ := τ₀ + max(s₁, s₂) > 0. We look at the sets D + I − σe for 0 ≤ σ ≤ σ₀. Every point b ∈ I − σe has the form
w + se with |w| < η and −τ₀ − η < s ≤ τ₀, so |b| < τ₀ + 2η ≤ 2r. Therefore

 (6) relbd D + b is free for every b ∈ I − σe, 0 ≤ σ ≤ σ₀;
 (7) D + a_i − σe is free for i = 1, 2, 0 ≤ σ ≤ σ₀: the e-coordinate s_i − σ of a_i − σe is either in [−τ₀, s_i], and (2) applies, or in
   (−τ₀ − η, −τ₀), and (1) applies;
 (8) D + I − σ₀e is free, by (1), since on I − σ₀e the e-coordinate lies in (−τ₀ − η, −τ₀].

*Case 1: a₁ − a₂ ∈ L.* If k = 0 then a₁ = a₂ and (7) with σ = 0 is the claim. Let k ≥ 1 and suppose z = d + a ∈ K with d ∈ D, a ∈ I. The points
d(μ) := d + μ(a − a₁), 0 ≤ μ ≤ 1, lie in aff D; d(0) ∈ D, while d(1) ∉ D, because z = d(1) + a₁ and D + a₁ is free by (7). So
d(μ) ∈ relbd D for some μ, and z = d(μ) + (a − μ(a − a₁)) with a − μ(a − a₁) ∈ I. This contradicts (6) with σ = 0.

*Case 2: a₁ − a₂ ∉ L.* Suppose D + I is not free. The set of σ ∈ [0, σ₀] for which D + I − σe meets K is closed and nonempty, and does
not contain σ₀ by (8). Let σ* < σ₀ be its maximum and D* := D + I − σ*e. Then D* is compact and convex, of dimension k + 1; D* meets K; and
D* − τe is free for 0 < τ ≤ σ₀ − σ*. As D + I is the image of the prism D × [0,1] under an injective affine map,

  relbd D* = (relbd D + I − σ*e) ∪ (D + a₁ − σ*e) ∪ (D + a₂ − σ*e),

which is free by (6) and (7). So D* is a contact set of dimension k + 1, contradicting the choice of D. ∎(Claim A)

**Claim B.** The function g := min(h, η/8) is concave on {w ∈ e^⊥ : |w| < ρ}.

*Proof.* By (5), −η/8 ≤ g ≤ η/8. Let |w₁|, |w₂| < ρ, 0 ≤ λ ≤ 1, w = λw₁ + (1−λ)w₂ and m = λg(w₁) + (1−λ)g(w₂) ≤ η/8. We must show h(w) ≥ m.
It suffices that D + w + s′e is free for all s′ ∈ [−τ₀, m). For s′ ≤ −η/8 this is the choice of ρ. For −η/8 < s′ < m put κ := m − s′ ∈ (0, η/4)
and s_i := g(w_i) − κ. Then s_i < h(w_i), s_i > −3η/8 > −τ₀, |s₁ − s₂| ≤ η/4 < η, and λs₁ + (1−λ)s₂ = s′. By Claim A,
D + w + s′e is free. ∎(Claim B)

**Conclusion.** A finite concave function on an open ball of e^⊥ is continuous, and g(0) = 0 by (4). So there is ρ′ ∈ (0, ρ] with |g| < η/8,
hence h = g, on {|w| < ρ′}; there h is concave. Let p ∈ e^⊥ be a supergradient of h at 0: h(w) ≤ p·w for |w| < ρ′. Put

  T := D + {−θe : 0 ≤ θ ≤ η/4}, δ := min(ρ′, η/8), n_e := e − p.

T is compact and n_e·e = 1. We show

 (9) for x = w + se ∈ B(0, δ): x ∈ S_T if and only if s < h(w).

Note |w| < ρ′, |s| < η/8. If s < h(w), then for 0 ≤ θ ≤ η/4 we have −τ₀ < −3η/8 < s − θ < h(w), so D + w + (s−θ)e is free by (2); thus x + T ⊂ U.
If s ≥ h(w), then θ := s − h(w) satisfies 0 ≤ θ < η/4, and D + x − θe = D + w + h(w)e meets K by (3), since h(w) < η/8 < τ₀; thus x + T ⊄ U.

By (9) and concavity of h, S_T ∩ B(0, δ) is convex, which is (a). If x = w + se is in it, then s < h(w) ≤ p·w, that is x·n_e = s − p·w < 0, which is (b).
Since h(0) = 0, (9) gives (c). ∎

## 4. Proof of the Theorem

For each unit vector e take T_e, δ_e, n_e from Lemma 2 and write S_e := S_{T_e}. For every unit vector y we have y·n_y = 1 > 0, so the open sets
{y : y·n_e > 0}, over all unit vectors e, cover the unit sphere. By compactness there is a finite set E of unit vectors with
max_{e∈E} y·n_e > 0 for every unit y, and by compactness again there is c > 0 with

 (10) max_{e∈E} x·n_e ≥ c|x| for all x ∈ Eⁿ.

Let δ := min(2ε₀, min_{e∈E} δ_e) > 0. By Lemma 1 there are ε > 0 and a compact set T with B(0, ε) ⊂ N ⊂ B(0, δ/2), where N := S_T. Fix t with
0 < t < min(δ/2, cε), and define

  C := N ∩ ⋂_{e∈E} (S_e + te).

C is an intersection of translates of U. Put C′ := B(0, δ/2) ∩ ⋂_{e∈E} (S_e + te).

*C′ is convex and open, and 0 ∈ C′.* If x ∈ B(0, δ/2) then x − te ∈ B(0, δ), so B(0, δ/2) ∩ (S_e + te) = B(0, δ/2) ∩ ((S_e ∩ B(0, δ)) + te), which is convex by
Lemma 2(a). It is open, and contains 0 since −te ∈ S_e by Lemma 2(c).

*C′ ⊂ B(0, ε).* Let x ∈ C′. For e ∈ E, x − te ∈ S_e ∩ B(0, δ), so by Lemma 2(b) (x − te)·n_e < 0, i.e. x·n_e < t e·n_e = t. By (10), c|x| < t < cε.

Therefore C′ ⊂ B(0, ε) ⊂ N. As N ⊂ B(0, δ/2), C = N ∩ C′ = C′. So C is convex and open, and 0 ∈ C ⊂ B(0, δ/2) ⊂ B(0, ε₀). ∎

**Remarks.** (i) Using reflections as well, C ∩ (−C) is a centrally symmetric convex open member of F.
(ii) The local step (a "first contact" with a flat disc of maximal dimension) is what replaces planar arguments: in E³, if ∂U is a saddle near a contact point, D is a
segment along the direction in which U^c curves away, and {x : x + D ⊂ U} is locally convex although U is not. `check_saddle_example.py` tests this case.

## 5. The word "each": finite intersections do not suffice

The proof uses infinite intersections (S_T with T infinite), as the statement permits ("each intersection of a subfamily"). This is essential, in every dimension.

**Proposition.** For every n ≥ 1 there is a nonempty bounded open U ⊂ Eⁿ such that no finite intersection of translates of U and −U is a convex set with more than one point.

*Proof.* Let B = B(0, 1) and let Q ⊂ B be a countable set with no accumulation point in B such that every point of the unit sphere is an accumulation point of Q. Let U := B∖Q,
which is open. Let V = ⋂ (ε_i U + a_i) be a finite intersection and G := ⋂ (B + a_i), an open convex set with V ⊂ G. If G = ∅, V = ∅. Otherwise V = G∖Q′, where Q′ is the set of points of G in
⋃ (ε_i Q + a_i), and Q′ has no accumulation point in G. Two distinct spheres of radius 1 whose balls meet intersect in a set of dimension at most n − 2 (empty if n = 1), and finitely many
such sets do not cover ∂G. So there is x ∈ ∂G lying on exactly one of the spheres, say of the ball B + a_i, and near x the set G coincides with B + a_i.
Points of ε_i Q + a_i accumulate at x, so Q′ ≠ ∅. Take q ∈ Q′. For small v ≠ 0 the points q ± v lie in G∖Q′ = V while q ∉ V. So V is not convex. ∎

Hence, if only finite intersections were allowed, the answer would be no already for n = 1, 2. This agrees with the literal wording and with the affirmative planar theorem
that Grünbaum attributes to Eggleston, which must concern arbitrary intersections.

## 6. Checks

* `check_saddle_example.py` (floating point; a sanity check, not part of the proof): U ⊂ E³ is a bounded open set with saddle-shaped "faces". The recipe above predicts C = {|x_i| < t − x_{i+2}²/2},
  and brute-force membership in finitely many of the translates is compared with this set at random points. Command and output are in STATUS.md.
* Special cases: k = 0 (U locally convex at the contact point), n = 1 (e^⊥ = {0}, h is a constant), and contact at a point where U is locally a half-space were read through the proof separately.

## 7. Not claimed

* Nothing is claimed about K19's first problem (the quotient D_{π/2}/D₀).
* No statement about unbounded U, or about nonempty bounded sets U that are not open.
* The full texts of Green (1952) and Eggleston (1971) were not accessible to us; no comparison with their methods is made, and n = 2 (Eggleston) is not claimed as new.
* Novelty for n ≥ 3 rests on Grünbaum's comment and on a web, OpenAlex and Crossref search that found no solution. MathSciNet was not searched and zbMATH Open returned server errors.

## 8. Credits

Problem: J. W. Green, *On families of sets closed with respect to products, translations, and point reflections*, Anais Acad. Brasil. Ci. 24 (1952), 241–244; V. Klee (1960), K19.
Planar case: H. G. Eggleston, *Intersections of open plane sets*, in: Studies in Pure Mathematics (presented to Richard Rado), Academic Press, 1971, pp. 53–57 (as cited by Grünbaum).
Status in higher dimensions and the opposite conjecture: B. Grünbaum's comments in the retyped edition.

## Remarks added after the review

An independent AI referee, instructed to be hostile because the result contradicts Grünbaum's conjecture, found the
text **correct as written, with no repair needed** ([report](../kleek19-review/REPORT.md)). The coordinating session
also verified every step of Sections 1–4 by hand (Lemma 1; the constants and facts (1)–(5); both cases of Claim A;
Claim B; display (9); Section 4) and found no error. This is not human peer review.

1. **Sources found by the referee** (zbMATH reviews; the papers themselves were not read). H. G. Eggleston 1971
   (Zbl 0217.46701): his theorem is exactly the case n = 2 of the Theorem above (translations only, an arbitrary set
   of them, a convex set with interior points), and the review says the higher-dimensional case was not known.
   J. W. Green 1952 (Zbl 0048.08605): the review words the closure as "the intersection of any two elements". That
   is probably loose wording, since Green's own listed result that every such family contains a group would fail for
   finite intersections; but under that literal reading Section 5 makes the answer NO, trivially. Section 7 should
   cite both reviews and Section 5 should mention this wording.
2. **The weakest step, Claim A, Case 2 (the sweep that raises the dimension), holds.** The whole relative boundary
   of D stays free during the sweep because |b| < τ₀ + 2η ≤ 2r; the relative boundary of the prism is the lateral
   part plus the two ends, and both are free; maximality is over all contact sets for the direction e, anywhere in
   Eⁿ, which is what the argument needs (the text should say so explicitly). Display (9) is a true "if and only if",
   so S_T is exactly convex near 0. In Section 4 the erosion only removes far-away parts and never cuts C.
3. **Tests by the referee** (exact rational incidence tests on finite truncations; evidence, not proof). The
   construction was run on a level-3 Koch island, a square minus accumulating points and needles, random voxel
   solids in E³ and a cube minus needle stars in E³ (8 runs); contact sets of dimension 0, 1 and 2 occurred; 0
   convexity failures in 4,000 midpoint tests and 0 in 4,000 boundary-pair tests. Some E³ samples had very few
   interior points. The coordinating session reran this script.
4. **An addition by the referee** (its report, Section 6; checked by no one else): for every n ≥ 1 there is a
   nonempty bounded open U such that no *countable* intersection of translates of U and −U is a convex set with
   more than one point. So uncountable subfamilies are unavoidable in the Theorem.
5. **Priority.** No solution for n ≥ 3 was found (general web search, zenodo.org, hexagonmath.org, OpenAlex,
   Crossref). Because the proof is short, an earlier solution cannot be excluded. Not checked: the full texts of
   Green and Eggleston, Croft–Falconer–Guy, MathSciNet; one arXiv query returned nothing and one was refused.
