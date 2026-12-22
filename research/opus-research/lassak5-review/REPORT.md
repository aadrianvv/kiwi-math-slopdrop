# Referee report on `lassak5/PROOF.md`

*AI-generated review. It has not been peer reviewed. Date: 22 December 2026.*

## Verdict

- **Theorem** (0 < ω < π/2; every reduced spherical polygon of thickness ω other than the regular triangle has strictly smaller perimeter than the regular triangle): **correct, as far as I can determine.** I rederived every step of Sections 0–9 by hand and found no gap. Only cosmetic fixes are suggested below.
- **Computer-assisted Lemmas 10 and 11: correct.** `verify_boxes.py` encodes the inequalities the text needs, and its boxes cover the whole parameter domain. It reruns as stated (I: 1717/629/2345, depth 29; P: 3053/539/3591, depth 32). My own program, written from the text with a different method, proves the same inequalities, with room to spare.
- **Numerics:** no counterexample.
- **Priority:** no earlier solution found. Lassak's 2015 paper and the journal text of Liu–Chang were not accessible to me.

The proof depends on one external input, (L1); see section 1.

## 1. Statement and quoted facts

Read directly: arXiv:2012.13652v3 (Section 8) and arXiv:2204.06317v1 (through Section 3).

- Problem 5 is quoted correctly (survey p. 24; first two of its three questions).
- (L1) is survey Theorems 12 and 13, and Liu–Chang Lemma 2.1. Confirmed.
- (L2) is survey Corollary 8 plus the remark before Corollary 9, and Liu–Chang Lemmas 2.3 and 2.5. Confirmed.
- (L3) is survey Corollary 10. (L4) is survey Corollary 6. Confirmed.
- The formula perim = 2ΣF(φ_j) is Liu–Chang Lemma 3.1, for any reduced polygon of thickness < π/2. I checked that (0.2) gives the same F, by hand and against a direct solution of the right triangle (error below 1e-28).
- **(L2) and (L3) follow from (L1).** The right triangles v_i t_i v_{i'} and v_{i'} t_{i'} v_i share their hypotenuse and have equal legs ω < π/2, so they are congruent; this gives (L2), and summing arcs gives (L3). Only (L1), and (L4) for n = 3, are truly imported.
- **Not confirmed at source:** Lassak, Colloq. Math. 138 (2015), is paywalled (publisher, OpenAlex: no open copy). The number "Corollary 3.8" given for (L3) and any number for (L4) in that paper are therefore unverified. The mathematical content is confirmed by the author's own survey.

## 2. Step-by-step check

| Step | Result |
|---|---|
| Section 0: chord order, crossing order, (0.1)–(0.3), alternating σ, reversal after n turns | correct |
| Lemma 1, φ_j ≤ π/3 | correct; the proof is self-contained given (L1)–(L3) |
| Lemma 2 | correct. (2.1), U', G and its logarithmic derivative rederived; the three bounds sum to at most 2 − 2/(1−U) < 0. Grid check agrees |
| Corollary 3 | correct. Φ = π + E with E ≥ 0; sign right |
| Lemma 4 | correct |
| Lemma 5 | correct; details below |
| Lemma 6 | correct |
| Lemma 7 | correct. Angle sum at the vertices, Φ < √3π, cap radius ≤ P/4 and the iteration (limit 1.035897) all rederived |
| Lemma 8 | correct. The margin in k'(0) is small (8.6e-5) but real; discriminant −47 is right |
| Lemma 9 and (6.1) | correct |
| Lemma 10 | correct; details below |
| Lemma 11, 8.1–8.4 | correct. Each of (i)–(iv), the choice of route in G₁₂, G₂₃, G₁₃, and the hand case μ ≤ 0.2 rederived |

**Lemma 5.** With counterclockwise turning N×N' = +o_j on every interval, so all Λ_j > 0. The set D is an intersection of open half-spaces with the sphere and is connected, so the total is constant on D. At a centre p₀ of a hemisphere containing V, the endpoint P meets the 2n points v_i, t_i in cyclic order and goes round once in 2n turns. The direction stays within an open half-turn of the edge direction, so the total over n turns is exactly π. Nothing here needs V to be near-regular. What it does need is that V is truly convex. Locally convex star polygons with winding number 3 satisfy the same distance equations and have total 3π; they appeared in my numerics when I forgot to impose global convexity. They are not convex bodies, and the proof uses convexity exactly where it must ("arg e(P) increases by 2π").

**Lemma 10.** The parity bookkeeping (σ_A = +1, σ_B = −1, B contributing +y_B cos b) is right and is consistent when continued round to Z + n. The hypothesis b ≤ C − a ≤ π for the cosine step holds. The endpoint argument is valid: g is a sinusoid, an interior local minimum would have a negative value and lie more than π/2 from any point where g > 0, and the interval is shorter than π/2. The projection centre p need not be the centre of a hemisphere containing V; only p·o_j > 0 is used, which holds.

**Equality.** The final argument assumes perim ≥ that of the triangle and n ≥ 5 and reaches a contradiction, so strictness is automatic. The degenerate limit (small angles tending to 0) is covered: Lemma 11 treats all 0 < μ ≤ 0.2 by a bound linear in μ on both sides (E < 0.0493μ against E > 0.141μ).

## 3. The script `verify_boxes.py`, line by line

- **Domain.** e_i ∈ [0, 1.0625] contains [0, π/3]; μ ≤ 3.5 exceeds the largest possible μ = π + 0.1132. Run P starts at μ = 0; run I starts at μ = 0.1875, overlapping the hand case μ ≤ 0.2. Bisection keeps both closed halves. The corners φ_3 = 0 and μ = 0 are handled because m, r and S(m)/m are always taken at an upper bound for m, which is positive.
- **Discards** are only for: wrong order; E < 0; E > 0.1132 (Lemma 7); φ_3 ≤ 0; upper bound of X below 2.12 (Lemma 8); lower bound of E above the cap bound (Lemma 7); upper bound of E below the lower bound of ΣS (contradicts the hypothesis). Each is a necessary condition proved in the text, and each comparison is a certified ball comparison in the safe direction.
- **Monotonicity.** x increasing, x(m)/m increasing, S(m)/m decreasing, S concave (minimum at an end): all used in the right direction. The factor K is applied only where the cosine is ≤ 0. Both ends and all three choices of Z are tested, and the side conditions (length < π/2; g > 0 at one end; angle < π) are certified.
- **W** in `certify_I` agrees term by term with 8.2.
- Floating point is used only to choose which side to bisect.

## 4. Independent proof of the two inequalities: `indep_boxes.py`

Variables (φ_1, φ_2, φ_3, E) instead of (e_i, μ); vectorised double intervals inflated by 1e-13 relative and 1e-15 absolute at every operation, so it is rigorous provided numpy's elementary functions are accurate to that level. For Lemma 10 the angle a is a fifth variable over its whole interval, so the endpoint argument is not used at all.

```
python indep_boxes.py I        I slack 1.0 VERIFIED; boxes 1725 depth 21
python indep_boxes.py P        P slack 1.0 VERIFIED; boxes 4165 depth 25
python indep_boxes.py I 1.15   VERIFIED (3335 boxes)     python indep_boxes.py I 2   STUCK (exit 1)
python indep_boxes.py P 1.6    VERIFIED (15409 boxes)    python indep_boxes.py P 3   STUCK (exit 1)
```

"Slack" multiplies the unfavourable side. So both inequalities hold with a margin of at least 15% (I) and 60% (P), and the failures at 2 and 3 show the test is not vacuous.

`spot_checks.py` checks the numerical constants, Lemmas 2 and 8(a) on grids, and the small-pivot sums of 8.1(ii) and (iv) on 20000 random configurations (no violation).

## 5. Independent numerics: `indep_geom.py`, `mp_polish.py` (evidence only)

**Construction.** Unknowns are the n vertices. The equations say each vertex is at distance ω from the great circle of its opposite side; the inequalities say every foot is inside its side and the polygon is globally convex. By Theorem 13 of the survey these are the reduced n-gons of thickness ω. I walk at random on this (n−3)-parameter family starting from the regular n-gon, then climb the perimeter by projected gradient with a vanishing barrier. The thickness was also checked directly as π − diam(polar polygon).

| n | ω | polygons | best perimeter ratio − 1 |
|---|---|---|---|
| 5 | 0.05 | 147 | −1.3e-4 |
| 5 | 1.0 | 149 | −6.0e-5 |
| 5 | 1.5 | 147 | −6.2e-5 |
| 5 | 1.57 | 147 | −3.0e-4 |
| 7 | 0.05 | 98 | −3.4e-4 |
| 7 | 0.6 | 98 | −3.1e-4 |
| 7 | 1.3 | 100 + 97 | −2.3e-4 |
| 7 | 1.57 | 98 | −2.9e-3 |
| 9 | 1.5 | 50 | −3.0e-4 |

- Every ascent heads for the degenerate limit: a regular triangle with extra vertices at a corner or at a side's midpoint. The ratio approaches 1 from below. No counterexample.
- Lemmas 1, 2, 4(a), 5, 6, 7, the value Σφ_j ≥ π, the total longitude π and the bounds on Λ_j all hold on these polygons. The largest E/ΣS seen is 0.068 (the proof needs < 1). All polygons with X ≥ 2.12 had three even gaps, as Lemma 10 says.
- Two apparent anomalies were followed up. (a) A first run at n = 7, ω = 1.3 gave "ratios" up to 3.4: these were the non-convex star polygons described in section 2, removed by testing convexity at every edge. The n = 9 row comes from the run before that fix; its total longitude was π, so it was not affected. (b) Near ω = π/2, double precision shows small apparent violations of Lemmas 2 and 4 when two chords nearly coincide. `mp_polish.py` repolishes the same kind of polygon (n = 5, 7; ω = 1.57, 1.5707), including polygons after ascent, to residual below 1e-42: all inequalities then hold.

## 6. Consistency

- **ω → 0.** F becomes ω tan(φ/2), which is convex, and the statement becomes the known planar one. The proof is uniform in ω and gives strict inequality for each ω > 0; it does not by itself give strictness in the plane.
- **ω = π/2.** The statement agrees with Chang–Liu–Su (survey Theorem 14). In the proof ω = π/2 is the extreme case of Lemma 2 and of the bound s ≤ s₀x. The proof is not claimed at ω = π/2, since the quoted facts are for ω < π/2.
- **Hyperbolic plane.** The argument does not transfer. The first failure is Lemma 2 / Corollary 3 with S ≥ 0. The hyperbolic F satisfies sinh 2s = sinh ω tan²(φ/2), tanh²(F/2) = tanh(ω/2) tanh s; it is still convex at φ = π/6 for ω ≤ 2 but not at ω = 4, where 5F(π/5) = 1.19·3F(π/3). So S changes sign and no bound on E can rescue the reduction. Positive curvature enters through this comparison, through the bound s ≤ ½arcsin(1/3) uniform in ω, and through the spherical identities of Lemmas 5–7. At small hyperbolic ω the F-comparison still holds, so the proof does not "prove" anything known to be false. Sagmeister (arXiv:2410.03666, Conjecture 4.3) indeed conjectures that the regular n-gon maximises there.

## 7. Priority

No solution of the maximum question was found. Searched: web; arXiv API; OpenAlex (title search and works citing the 2015 paper, Chang–Liu–Su 2020, Liu–Chang, and the 2022 Arch. Math. paper); Semantic Scholar (citations of 2204.06317); Crossref; zbMATH Open; Zenodo; hexagonmath.org (three queries: none on this topic).

- Liu–Chang, journal version: Rocky Mountain J. Math. 56 (2026), no. 3, 727–739. Its abstract states the same results as the preprint (minimum perimeter, maximal diameter, covering disk) and does not mention the maximum perimeter. The full text was blocked, so this rests on the abstract.
- Works citing arXiv:2204.06317: Sagmeister (hyperbolic perimeter), Lassak (reduced hyperbolic polygons), and *Diameter and circumradius of reduced spherical polygons* (2023/2025). By title and, for the first two, text, none treats this question.
- Not reached: full texts behind paywalls (including *Extremal problems for spherical convex polygons*, Arch. Math. 118 (2022)), MathSciNet, Google Scholar.

## 8. Suggested fixes (none affects correctness)

1. The docstring of `verify_boxes.py` says "Lemmas 9 and 10"; it should say 10 and 11.
2. State that (L2) and (L3) follow from (L1) in two lines, which removes most of the dependence on the paper that was not opened.
3. In Lemma 5, say explicitly that global convexity gives the edge turning 2π, and that this is where star polygons are excluded.
4. In 8.3 the total 4.09 + 5.52 + 0.29 equals 9.90 exactly; the strict inequality comes from the strict summands (the unrounded total is about 9.89).

## 9. Not checked

- The proof of (L1)/(L4) in Lassak 2015: taken from the survey.
- The correctness of python-flint/Arb and numpy themselves.
- I did not rerun the author's `check_geometry.py` or `search_max.py`; I only read them.
