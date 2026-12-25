# Referee report: the (perimeter, diameter, inradius) diagram (`../perim-diam-inradius/PROOF.md`)

*AI-generated independent review. Not a substitute for journal peer review.*

## Verdict

| part | verdict |
|---|---|
| Theorem | **Correct**, conditional only on IEEE arithmetic and libm accuracy. I found no error affecting it. |
| Mathematical reduction (§§2–6) | **Correct**; every displayed step was rederived by hand. Three small wording repairs are listed below. |
| Computation | **Sound as read, and fully rerun from the final sources.** All parts VERIFIED, box counts identical to the logs. |
| Novelty | **Not established.** The zbMATH summary of Hernández Cifre–Salinas (2002) announces results on extremal perimeter for the pair (d,r). The paper must be read before the result is called new. |

## 1. Statement

- The four families have the stated (D,r,p). S = I at r\* = 0.2635553227, common value 2.8099871485. I(√3/6) = C(√3/6) = 3 and C(1−1/√3) = π.
- The lower bound agrees with Theorem 4.1 of arXiv:2309.07772 after rescaling (read in the source).
- Named competitors:
  - Off-centre strip sections of the disc: the centred one is best at all ten r tried.
  - Circular sector (isosceles triangle with rounded base): below U by at least 0.067 for the tested r ≤ 0.32. For r > 1/3 its angle exceeds 60° and its diameter exceeds 1, so the positive numbers `comp.py` prints there are not counterexamples.
  - Reuleaux 3-, 5-, 7-, 9-gons and the disc, cut by 150 random rotated or shifted triangles per r: never above U. The Reuleaux triangle reaches U in regime 3, as claimed.
  - An isosceles triangle with a rounded apex and cap bodies were not run as separate families; the LP in point (a) below covers them for each T sampled.

### Own optimisers

(a) `opt.py`, `scan.py`: for a fixed contact triangle T, an LP in edge lengths. It gives true convex polygons, rescaled to D ≤ 1, so any excess over U would be a counterexample. The author's LP is an outer one, in the support function.
For each of 16 values of r up to 400 random T with ℓ₃ ≥ 1 were tried, then a local refinement:

| r | best p − U over triangles, 240 directions |
|---|---|
| 0.06, 0.12, 0.20, 0.25 | −1.8e-2, −1.4e-2, −7.6e-3, −6.3e-3 |
| 0.2637, 0.268, 0.28, 0.2886 | −4.9e-3, −2.3e-3, −7.5e-3, −3.5e-4 |
| 0.29, 0.30, 0.32, 0.35 | −4.5e-6, −1.6e-4, −2.1e-4, −2.7e-4 |
| 0.38, 0.41, 0.42265, 0.46 | −2.3e-4, −1.2e-4, −8.9e-5, −9.0e-5 |

For two parallel contacts the LP gives S(r) minus discretisation error (1e-4 to 3e-4) for r < r\*.

(b) `slsqp.py`: 20 free vertices and 3 free contact normals, 8 starts per r. It reaches U to 1e-12 at r = 0.2637, 0.272 and 0.284 (isosceles triangle) and stays 2e-4 to 2e-3 below at r = 0.1, 0.2, 0.255.
For r ≥ 0.295 it stops in poor local optima (up to 5e-2 below), so it is no evidence there; (a) is.

**No polygon beats the bound at any r.**

## 2. Reduction

There is no claim that the extremal body is T ∩ (constant width body). The proof bounds p = ∫w from above by window lemmas.

- **Contacts.** The normals at the contact points of an incircle have 0 in their convex hull. Hence either there are two antipodal ones (w ≤ 2r in one direction, so p ≤ S), or three with 0 in the interior (K ⊂ T). This is complete.
- **Tools.** (W), its convexity in w₀, (3.1), the overlap lemma, (H), (Ch), (P), (F) and the Fermat length formula were all rederived. (P) needs α_i, α_j ≤ π/2; wherever it is used this holds.
- **Coverage.**
  - r ≤ √3/6: ℓ₃ ≤ 1 (5.1); T ∈ N (5.3); t₁ ≤ 0.04 (5.4 for r ≤ 0.27, L6 above); r < 0.08 (5.4); everything else engine B.
  - r ≥ √3/6: E ≤ 0.05 (6.2); t₁ ≤ 0.05 (L7); r ≥ 0.38 (6.3); everything else engine A.
  - The regions meet with no gap. The engines' `skip` conditions match the analytic regions exactly (ETA0 = 0.03, B0 = 0.75, Q0 = 0.05, T1MIN = 0.04 and 0.05).
- **Tight cases** are all analytic: isosceles triangle in 5.1 and 5.3, strip in 5.4, equilateral shape in 6.2. No engine box contains an extremal configuration.

**§5.3 rederived.** The windows fill J₃ and J₂ exactly. The bound is piecewise linear in ε with its break at ε₁ = η/(1−η), and slope E₁+χ_m(2−η) beyond. Convexity of I, the formula r₀I′(r₀) = 1/g(b̃), and the equivalence of condition 0 with ρ(β) ≤ r₀ are right. The η-derivative coded in `niso` is correct.

**§5.4 rederived.** The formula for e₁/s₂+e₂/s₁, the bounds x and X, both overlaps, t₂ < ω/(2κ), and the derivatives in `case1` and `case2` are right.

**§6.2 constants, all rederived:** 16|T|² = 3(1−2q−8m); F² ≤ 3−q−6m; |m| ≤ q^{3/2}/√54; 0.1450; 0.2358; 0.1283; 1.1161; 1.3161; k ≥ 0.2329; u ≥ 0.2212; 0.056; 0.2227; 2.296; 1.023; 0.0896 > 0.0512. The conclusion holds with margin about 1.7.

**§6.3 rederived,** including the monotonicity in k.

**Diagram is filled (§2): correct.** (1−t)K + tK₁ lies between K₁ and K, which have the same D and r, so D and r are exactly constant along the path. The usual objection to Minkowski combinations does not apply. The slide of the segment and the lower bound are also correct.

### Small repairs (none affects the result)

1. §6.3, L8: "f(x)/x³ is decreasing, so r = 0.38 suffices" needs one more line. With φ = f/x³, f(1.45θ)/f(θ) ≥ 1.45³·6φ(1.45θ(0.38)) ≈ 3.02 > 3, because φ ≤ 1/6.
2. §5.4, last remark: the formula with f⁺ terms is not obviously monotone in a_i. The correct reason is that the extreme w_i may be put into (W) itself, since P is monotone in w₀; the formula is then applied to those values.
3. §7, "State of the runs", is out of date: engine A has now been completed from the final sources (section 3 below).

## 3. Computation

**Code read in full** (`ia.h`, `engine.cpp`, `lemmas.cpp`).

- +, −, ×, /, √ are widened by one ulp each side; libm calls by 4 ulps. Division by an interval containing 0 returns (−∞,∞); square roots clamp at 0.
- A NaN or an infinite bound cannot cause acceptance.
- `ubound` implements the linearised dual bound correctly for any cuts and any μ ≥ 0, including the chord part, and compares with U at the left end of the r-interval (U is increasing).
- `centred` is a correct mean-value form: the maxima over w_i are enclosed by concavity, the envelope gradient has the right derivatives, the 120° condition is checked on the box, and both ends of the r-interval suffice because C is concave.
- Bisection covers the whole root box t₁ ∈ [T1MIN, 0.578], t₂ ∈ [T1MIN, 1]. A box leaves only by `skip` (justified), by a strict verified inequality, or as a counted failure. There were no failures.
- Blemish: μ is computed in floating point and could come out as about −1e-17, which formally breaks μ ≥ 0. The effect is about 1e-17 against a smallest margin of 1.3e-8. Clamping μ at 0 would remove it.

**Rerun from the final sources** (compiled with the flags in `run.sh`; the same commands, started one by one rather than through `run.sh`):

| job | result | time |
|---|---|---|
| `lemmas` (L1–L9) | all VERIFIED, output identical to the log | < 1 s |
| engine A, √3/6 ≤ r ≤ 0.31 | VERIFIED, 234,851 boxes, 0 fails | 5 min 22 s |
| engine A, 0.31 ≤ r ≤ 0.3801 | VERIFIED, 71,046 boxes, 0 fails | 1 min 4 s |
| engine B, 0.08 ≤ r ≤ √3/6 | VERIFIED, 818,621 boxes, 0 fails | 55 s |

Every per-interval line equals the author's log. **No part of the computation remains unverified from the final build**, so the caveat about engine A is removed. Logs are in `logs/`.

**Extra tests.**

- `cross.py` with `pt.cpp`: at 500 random (r,T), 250 per mode, the engine's bound on a tiny box was compared with my inner LP. It was never below it (minimum difference +1.7e-4), and no `centred` verdict was contradicted.
- libm on this machine: at most 0.52 ulp error for sin, cos, atan, acos on 40,000 random points each, against 160-bit values. This is a sample, not a proof, of the 4-ulp assumption.

## 4. Literature

- **M. A. Hernández Cifre, G. Salinas, *Some optimization problems for planar convex figures*, Suppl. Rend. Circ. Mat. Palermo (2) 70 (2002), 395–405, Zbl 1113.52005.** Not reachable: no online copy found, and the author's publication page lists it without a file. The zbMATH summary reads: "We determine the planar convex sets which have maximum or minimum area and perimeter when another two geometric measures are fixed. In particular, we study the cases of given values for the pairs (d,r), (ω,R), (ω,r) and (R,r)."
  - Taken literally this includes the maximum perimeter for given (d,r), which is the theorem under review.
  - Against that: Delyon–Henrot–Privat cite this paper for the *minimum* area for (D,r) only, solve the maximum area themselves, say it contains "several interesting inequalities for (P,D,r)", and still list (P,D,r) as unknown. So the paper does not settle every case its summary names.
  - The *minimum* perimeter for (d,r) may well be there. arXiv:2309.07772, which proves that lower bound as new, does not list the 2002 paper in its references, so its "unsolved" label is weak evidence.
- arXiv:2309.07772 §4 was read: it treats (p,D,r) as one of six unsolved diagrams, with sharp lower bound and non-sharp upper bounds (p ≤ 2D+4r and Corollary 4.2).
- arXiv:2005.05749: the relevant passages were read; the source quotation in PROOF.md is accurate.
- Searched without finding a solution: arXiv API, OpenAlex, zbMATH Open, Zenodo, general web search. G. Chambers's Zenodo deposit 25583937: only the description and file names were seen; neither names this problem.
- Not reached: Crossref (empty reply), hexagonmath.org (a site-restricted web search returned nothing from it), Santaló 1961, the JIPAM papers of Scott–Awyong (2000) and Hernández Cifre–Salinas–Segura Gomis (2001), and the text of Böröczky–Hernández Cifre–Salinas (its title concerns fixed circumradius and inradius). No list of papers citing arXiv:2309.07772 was obtained.

**Recommendation.** State the result as "determines the upper boundary; listed as open in 2020 and 2023", quote the zbMATH summary, and obtain the 2002 paper (library request or its authors) before claiming priority.

## 5. Not checked

- Uniqueness of extremal sets (not claimed by the author).
- The author's `lp_check.py` was read but not run.
- libm accuracy beyond the sample above; compilers or platforms other than g++ on x86-64.
- No second implementation of the interval engine was written. The evidence is reading, the rerun and the 500-point LP comparison.

## Files

`opt.py`, `scan.py`, `slsqp.py`, `comp.py`, `cross.py`, `pt.cpp` (compile next to the author's `engine.cpp` and `ia.h`), `logs/`. The scripts need numpy and scipy; `cross.py` also mpmath and the compiled `pt`.
