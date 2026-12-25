# Referee report on `univalent-wiener-osgood/PROOF.md` (Hayman–Lingham, Problem 6.19)

*AI-generated referee report, not peer reviewed. The text under review was not edited.*

## Verdict

| Part | Verdict |
|---|---|
| Lemma 1 (coefficients, Σ\|a_k\| < ∞) | correct |
| Lemma 2 (tail) | correct |
| Lemma 3, incl. (3.4), (3.5) | correct |
| Lemma 4, incl. the detour | correct |
| Lemma 5 (positions) | correct |
| Section 5 (injectivity on the closed disc) | correct |
| Section 6 (area ≥ 4√2) | correct |
| Theorem; answer "yes" to 6.19(a), hence (b) | **correct**; no repair needed |

I looked for an error and rederived every displayed inequality; I found none. Priority is a separate matter: the full texts of the 1952
papers closest to the question could not be reached (see Literature).

## The numbered points

**1. Lemma 3, (3.4).** Multiplying by ū_σζ_σ turns the mother term into ε_{m−1}s_{m−1}·(−ixω)[1/(l_m+τ_−) − 1/(δ_{m−1}+τ_−)], because
ū_σu_{σ^−} = −ix. With τ_−/l_m = −ix+t, |t| ≤ ½+l_m, one gets Re(−ix/(1−ix+t)) = (1−x Im t)/|1−ix+t|². The numerator is ≥ ½−l_m and
the denominator ≤ (√2+½+l_m)² < 3.67, so the value exceeds 1/8. Replacing ω by 1 costs ≤ l_m < 1/40, which leaves 1/10. All negative
terms (own term −ε_ms_m/δ_m, second mother fraction r_{m−1}/l_m, z, earlier ancestors, other words of length ≤ m), times l_m, sum to at
most 2ε_m/η_m + 2r_{m−1} + 2r_{m−1} + ε_m. By ε_m ≤ q_m^{10}ε_{m−1}, η_m = q_m³ and r ≤ ε² this is far below ε_{m−1}s_{m−1}/20. For
m = 0 only f′_0 = 1 + g′_∅ occurs, and 2ε_0/η_0 < 1. The bound holds on all of V\*_σ, including points of T.

**2. Lemma 4 and (3.3).** For |σ′| > m there are two cases. (a) σ′ = σx or a descendant of it: with d = |z−ζ_{σx}| > μl,
|z−ζ_σ′| ≥ d/2 and |1+T| ≤ 3d/(μl). (b) Otherwise |z−ζ_σ′| ≥ l_m/2 and |1+T| ≤ l_m/l. Both give (3.3), constant 144 included. In
the detour, ∂B_x∩D̄ is one arc of opening 2arccos(ρ/2) < π, where ρ is the radius of B_x, so it stays in D̄. It also stays in V\*_σ
and off the other disc, since the two discs are disjoint and lie in V_σ. Arc/chord ≤ π/2 and (π/2)(2.1/1.9) = 1.74 < 2. The arc lies on
the excluded boundary, but E_m is continuous and the derivative bound extends there. The lower bound for f_m is the Noshiro–Warschawski
integral over a segment in the convex set V\*_σ; only E_m uses the detour. So the non-convexity is handled.

**3. Case C2.** The split is complete: either z′ ∈ V\*_{σx}, and Lemma 4 applies to σx, or |z′−ζ_{σx}| > l/2 and (i)–(iii) cover all |T|.
 (i) From |log ρ−½log 2| ≤ .04, φ ≥ π/4−.04 and ρcos φ ≥ 1 one gets φ < .825 < π/4+.04, hence |T+ix| < .09, a contradiction. This is the
 delicate step: the unknown y′ ≥ 0 is bounded only through Re(1+T) ≥ 1, i.e. through z′ ∈ D̄.
 (ii) The right side is convex in X. At X = 4 it is < −1, and at X = 1/r_m it is ≤ log 2+.01−1/(2ε_m), using K ≤ 1/(2ε_m).
 (iii) Correct. For m = 0 the term Π = z−1 has real part ≤ 0, which is what is needed, since V_∅ is the whole disc.
 Cases A, B and C1 are also correct. C1 uses s_m−X_m = (6/7)2^{−3m/2} > 0 against errors that are super-exponentially small.

**4. The problem.** I read 6.19 in arXiv:1809.07200v2. The wording is as quoted, with the update "No progress on this problem has been
reported to us". It refers to no earlier problem, and, unlike its neighbours, names no proposer. S is the normalised univalent class.
F = (f−f(0))/f′(0) is in S, has no constant term, has Σ|a_n| divided by |f′(0)| ≠ 0, and has area(F(T)) = area(f(T))/|f′(0)|² > 0. A Jordan
curve of positive area is a "curve of positive two-dimensional measure" in the literal sense. (b) follows from (a).

**5. Lemma 1.** ζ_σ = exp(iΣσ_jl_j) and u_σ = iⁿΠσ_j, so Σ_σu_σζ_σ^{−k} = iⁿΠ_j(e^{−ikl_j}−e^{ikl_j}) = Π_j2 sin(kl_j) exactly. The k-th
coefficient of level n is ε_ns_nw_kΠ_j2 sin(πk/Q_j), with w_k = (p^k−q^k)/k = ∫_q^p x^{k−1}dx.
 *Independence is not assumed; it is built in.* The scales are l_j = π/Q_j with Q_j | Q_{j+1}. Writing k = a+Q_{n−1}b, the average over b is exactly
 cos(π(y−½)/R)/(R sin(π/2R)) ≤ 2/3 for R ≥ 3. So the mean of Π|sin| over a full period Q_n is ≤ (2/3)ⁿ exactly. The weights w_k are
 decreasing, so each block after the first is ≤ (2/3)ⁿ times the weight of the block before. The first block, k ≤ Q_n (the "not random" range), costs
 ≤ δ_nQ_n(2/3)ⁿ = πη_n(2/3)ⁿ. With Σw_k ≤ 1/ε_n the level costs ≤ s_n(4/3)ⁿ(1+ε_n) ≤ 4(2√2/3)ⁿ.
 *Product or weights?* The product does the work. The weights alone (quadratic mean) give s_n2^{n/2} → 1 per level, a divergent sum. The area
 needs s_n²2ⁿ bounded below, and s_n ≈ 2^{−n/2} gives exactly that, so the two requirements are compatible. Numerically
 (`level_cost.py`, Q_j = 3^j, 1/ε = 5, n = 1..8): cost 1.212, .944, .780, .676, .602, .543, .494, .452. The ratio of successive costs rises
 towards 2√2/π ≈ .900 or somewhat above (it is .913 at n = 8), and it must stay on average below .943. The quadratic-mean column tends to
 1.00. Direct coefficients agree with the product formula to 1e−16.

**6. Closed disc and limit.** Section 5 is carried out for two arbitrary points of D̄ and for the limit function f itself, not for the f_m. No
 passage to the limit and no prime-end argument is needed. The quantitative separation is Lemma 4 (|ΔE_m| < |Δf_m|, uniform in the
 level) together with (4.6). Points lying in infinitely many patches (q = ∞) are covered by A and C1, and two distinct points share only finitely many
 patches. Continuity follows from Σ|a_k| < ∞.

**7. Area.** The rectangles are not claimed to lie in f(T), and nestedness is not needed. The closed ρ_n-neighbourhood N_n of f(T),
 ρ_n = 5·2^{−n/2}, contains the whole union of the 2ⁿ rectangles, so area(N_n) ≥ 4√2. The N_n decrease to the compact set f(T), and continuity
 of measure from above gives area(f(T)) ≥ 4√2. (For a compact set, being ε_n-dense in sets A_n of area ≥ c with ε_n → 0 always suffices, by this
 argument.) Disjointness: for σ, σ′ splitting at κ, (4.6) at z = ζ_σ, q = n, leaves exactly the tail X_n or X_{n−1} of the same parity as room for the
 rectangle, with margin ½M_{m+1}. Area 4X_nX_{n−1} ≥ 4√2·2^{−n} is right.

**8. Sanity.** The area of f(D) is finite, as the channels have area O(2ⁿε_ns_n²). The part of f(T) of positive area is the image of the Cantor
 set of infinite words. That set has length 0 and, as log(1/l_{n+1}) ≥ 1/ε_n grows much faster than 2ⁿ, logarithmic capacity 0. This is
 consistent with the known fact that positive boundary area can come from a null set of T. Hardy's inequality (f′ ∈ H¹ ⇒ Σ|a_n| < ∞) is only
 sufficient. I know of no theorem bounding the dimension or area of f(T) under Σ|a_n| < ∞ for univalent f, and I found none. For non-univalent
 f there is no obstruction either (lacunary Peano series).

## Remarks for the author (none affects correctness)

- Say in Lemma 4 that the detour arc also stays in V\*_σ and avoids the other disc.
- The introduction's "(4/π)ⁿ" is heuristic; the proved mean is (4/3)ⁿ.
- Attribute the two Michigan papers: Lohwater–Piranian (1–4) and Piranian–Titus–Young (69–72).

## Scripts (floating point is exploration only)

Interpreter: the shared venv (numpy, mpmath, python-flint); each run takes under a minute or so.

- `level_cost.py`: point 5.
- `constants.py`: ball arithmetic, 4000 bits. Every numerical constant and parameter inequality of Lemmas 2–5 and Section 5, levels m = 0..12,
  at the largest ε allowed by (1.1). Output `failures: 0`. For general m the inequalities were checked by hand.
- `winding.py`: f_2 (levels 0–2, mild parameters), independent of the author's test. Winding numbers of f_2(T) about f_2(z_0) are 1 for all 900
  sample points, and (3.4) holds at all samples. `winding.py bad` breaks the mouth condition on purpose: 111 of 900 winding numbers are 2 and (3.4)
  fails. So the test has power and the condition is needed.

## Literature

- Read: arXiv:1809.07200v2, Problem 6.19 and neighbours. Younsi, *Peano curves in complex analysis* (Monthly 2019, NSF copy): only the passage
  on the history.
- Records or reviews only (zbMATH Open, Crossref):
  Salem–Zygmund 1945; Schaeffer, *Power series and Peano curves*, Duke 21 (1954), 383–389;
  Belov, *Power series and Peano curves*, Izv. 1985, translated in Math. USSR Izv. 27 (1986), 1–26. This one paper and its translation are the
  "1985–86 papers"; its review concerns lacunary series, not univalence;
  Lohwater–Piranian, *Conformal mapping of a Jordan region whose boundary has positive two-dimensional measure*, Michigan 1 (1952), 1–4;
  Piranian–Titus–Young, *Conformal mappings and Peano curves*, ibid. 69–72;
  Erdős–Herzog–Piranian, *Schlicht Taylor series whose convergence on the unit circle is uniform but not absolute*, Pacific J. Math. 1 (1951), whose
  review concerns the convergence of univalent series, not area;
  Twomey 1984, on absolute convergence for close-to-convex functions.
- Searches for an answer to 6.19: web (general, and restricted to arxiv.org, zenodo.org, hexagonmath.org), zbMATH Open, OpenAlex, arXiv API.
  Nothing found.
- **Not reached:** the full texts of Lohwater–Piranian and Piranian–Titus–Young (Project Euclid returned an empty page), Belov, Salem–Zygmund,
  Schaeffer; MathSciNet; Pommerenke's book. The Crossref free-text search failed (HTTP 429). Two OpenAlex queries, one zbMATH query and the
  Zenodo API gave errors or no hits. Kahane–Weiss–Weiss was not looked up. The two 1952 papers should be read before any novelty claim: their topic is the
  boundary area of a Jordan region and Peano curves, and I could not see whether they discuss absolute convergence. The proposer of 6.19 was not identified.

## What was not checked

- The proof's actual parameters (l_1 < exp(−2^{100})) cannot be simulated; numerics cover only mild parameters and three levels.
- No formal verification. The author's `check.py` was read but not rerun.
