# Scouting list: earlier partial results closest to a full solution

AI-generated draft, not peer reviewed. Triage only: nothing is proved here. Dated 22 December 2026.

**How it was made.** Phrase searches over about 2100 notes in the folders geometry, convex-geometry,
stochastic-geometry, probability and analysis, plus `partials/`. About 100 note openings were read, and the
candidates below were read more closely. No note's proof was re-checked, so "proves" below means "the note claims a proof of".

**Bottom line.** No candidate is as close as the Tsuchiya case (one explicit inequality plus a finite range).
Targets 1 to 4 are worth an agent each. Targets 5 to 7 have a concrete gap but a less certain route.
Targets 8 to 10 are fallbacks. The chances given are guesses.

**Novelty pre-check.** Run on 22 December 2026 with a web search engine, the arXiv listing, the hexagonmath.org
query interface and Zenodo (restricted to 2026). The last three match all the words given, so an empty result there is weak
evidence. "Not found" means only that these searches found nothing; each agent should search again before writing up.

Note paths are relative to `/home/user/kiwi-math-slopdrop/research/major-open-problems-2026-12-16/`.

---

## 1. Lassak: do orthogonally supporting lunes force constant width?

- **Area:** spherical convex geometry. **Chance:** medium.
- **Note:** `geometry/lassak-orthogonally-supporting-lunes-converse.md`
- **Source:** M. Lassak, *Width of spherical convex bodies*, Aequationes Math. 89 (2015), p. 563; repeated as Problems 9
  and 10 of the survey arXiv:2012.13652v3, p. 33 (text checked): "Problem 10. Is the contrary true? More precisely, is a convex
  body C ⊂ S^d of constant width provided every supporting hemisphere G of C determines at least one hemisphere H
  supporting C such that G ∩ H is a lune with the centers of G/H and H/G in the boundary of C?"
- **Proved in the note:** yes for d = 2 with no regularity. For all d ≥ 2, yes if the thickness is below π/2, if the polar
  is C¹ (equivalently C is strictly convex), or if C is a polytope.
- **Missing piece (quoted):** "The general higher-dimensional case with nonsmooth polar and thickness at least π/2 is not asserted."
- **Why closable:** the dual form is one clean statement. Let D be the polar, and suppose every boundary point of D is an
  endpoint of a double normal; show that all double normals have the same length. In the open case all of them have length at most π/2.
  The C¹ proof lifts to the normal bundle through an outer parallel body, moves along Lipschitz paths, and uses that the
  length has zero derivative. What fails without C¹ is that only some normals at a point may carry a double normal, so the
  set of admissible pairs may be disconnected. Try connectedness of that set, a Sard-type argument on the
  parallel body, or a mix of the smooth and polytope arguments on faces. Also look for a counterexample in d = 3 with
  ridges, since the polytope case forces the special value π/2.
- **Pre-check:** not found. Web: "Lassak spherical convex body constant width every supporting hemisphere orthogonally
  supporting lune". Listings: "lune constant width", "spherical constant width", "Lassak spherical", "double normals convex".

## 2. Banerjee–Budhiraja: strong attraction from the deterministic basin, nonzero drift

- **Area:** probability (infinite rank-based diffusions). **Chance:** medium to low.
- **Note:** `probability/banerjee-budhiraja-atlas-deterministic-rate-basin.md`
- **Source:** arXiv:2207.08331v2, Remark 3.9, p. 10 (page checked). After asking to identify the set V_b of starting
  gaps for which E L*_k(t)/(kt) − (2/k)(g_0+…+g_{k−1}) → b for each k, the authors write: "In this case, we conjecture
  that any γ ∈ P(R_+^∞) supported on V_b is in the strong domain of attraction of π_b^g."
- **Proved in the note:** V_b is exactly the set with log N(R)/R → b, for every square-summable drift vector g, where N(R)
  counts initial particles up to R. For g = 0 and b > 0, strong attraction holds, and so does its converse for deterministic starts.
- **Missing piece (quoted):** "strong attraction for nonzero rank drift remains open here."
- **Why closable:** the basin is known exactly and the rates converge, so what remains is to upgrade convergence of rates to
  convergence of the gap law. Try coupling with a stationary copy, monotonicity of gaps in the starting point,
  and vanishing of the local-time difference. Start with finitely many nonzero drifts (the standard Atlas model). The g = 0 case
  reduces to free Brownian particles, so that argument does not carry over directly.
- **Watch out:** the first conjecture in the same remark (absolutely continuous starts) is false according to
  `probability/banerjee-budhiraja-atlas-local-time-attraction-and-speed.md`, so test the second for a similar failure.
  See also `probability/banerjee-budhiraja-atlas-positive-tilt-spectral-gap.md`.
- **Pre-check:** not found. Web: "infinite Atlas model rank dependent drifts strong domain of attraction product exponential
  gaps deterministic initial configuration". Listings: "Banerjee Budhiraja rank", "rank-based diffusions attraction",
  "infinite Atlas". A May 2026 paper on the reflected model (arXiv:2605.17677) came up; only its search summary was seen.

## 3. Ryabogin–Yaskin–Zvavitch Question 16 in dimension three

- **Area:** convex geometry. **Chance:** medium to low, but a clean result either way.
- **Notes:** `geometry/ryabogin-yaskin-zvavitch-symmetric-maximal-sections-rough-three-dimensional.md` and
  `geometry/ryabogin-yaskin-zvavitch-congruent-maximal-sections-all-dimensions.md` (section 2)
- **Source:** survey by the three authors, section 8 (https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf, p. 9),
  credited there to Bianchi and Gruber: "Question 16. Let K be a convex body and t a continuous function on the sphere
  S^{n−1}. Assume that for every ξ ∈ S^{n−1} the (n−1)-dimensional body K ∩ {x ∈ R^n : ⟨x,ξ⟩ = t(ξ)} has a center of
  symmetry. Is then K centrally symmetric?"
- **Proved in the notes:** the analogue for maximal sections (Question 17) in every dimension from three, with no regularity. For
  dimension at least four, Question 16 itself when t is odd, i.e. t(−ξ) = −t(ξ) (one plane per unoriented direction).
- **Missing piece (quoted):** "The proof does not address the broader, nonmaximal Question 16 in dimension three."
- **Why closable:** the last step of the three-dimensional proof needs only that a centred copy of half the central section
  of K − K fits in K in each direction. So it is enough to show that opposite boundary points of each symmetric section have
  opposite supporting normals; maximality was used there. Tools: false-centre arguments and rotation of planes about a line.
- **Watch out:** the printed question does not require t to be odd, and the dimension-four remark needs it. An agent must
  say which version it treats. The version with odd t is the natural first aim; without oddness, look for a counterexample too.
- **Pre-check:** not found. Web: "Bianchi Gruber question centrally symmetric sections continuous family of hyperplanes",
  "Question 16 Ryabogin Yaskin Zvavitch Montejano". Listings: "centrally symmetric sections convex", "Bianchi Gruber
  symmetric sections". Read arXiv:2501.06337 (shaken false centre theorem) and arXiv:2307.07624 first. Montejano (2004) covers
  strictly convex bodies whose sections meet pairwise.

## 4. Karasev's test case of Petty's conjecture: finitely many dimension pairs

- **Area:** geometry of normed spaces. **Chance:** medium to low; depends on the size of the cutoff.
- **Notes:** `geometry/petty-two-euclidean-sums-fourier.md`, companion `geometry/petty-karasev-hilbert-block-graph-spectra.md`
- **Source:** Karasev's question, recorded in Swanepoel, arXiv:1702.00066, section 3, and Lin, *Equilateral sets in the ℓ₁ sum
  of Euclidean spaces* (doi 10.1007/s13366-019-00455-w): does E^a ⊕₁ E^b contain a+b+1 equidistant points for all a, b?
- **Proved in the notes:** yes for all sufficiently large a+b. The companion adds explicit families from prime powers.
  Lin covers min(a,b) ≤ 27 and, up to swapping, b ≥ a²+a.
- **Missing piece (quoted):** "The result here reduces it to finitely many dimension pairs. We make **no claim** about resolving
  any specific low missing pair, a numerical universal cutoff, maximum cardinality, or Petty's general normed-space conjecture".
- **Why closable:** make the constants in the random Fourier partition and the fixed-point step explicit. Then, for each
  remaining pair with 28 ≤ a ≤ b < a²+a, find an approximate configuration and certify it by a fixed-point test.
- **Risk:** the first explicit cutoff may be far too large to compute. **Do first:** estimate the cutoff, and stop if it is
  beyond a few hundred. Structured partitions (quadratic residues, difference sets) may lower it.
- **Pre-check:** not found for this family. Web: "Petty conjecture equilateral sets ℓ1 sum of two Euclidean spaces Karasev".
  Listings: "equilateral Petty", "Karasev equilateral". Nearby in 2026: arXiv:2610.39967 (dimension five) and a
  preprints.org manuscript, 202610.2426, reported to treat subspaces of L_p for 2 ≤ p ≤ 4; it was not read.

## 5. Goodey–Kiderlen–Weil: does the mean of k-dimensional projections determine a body?

- **Area:** integral geometry; the gap is arithmetic. **Chance:** low to medium.
- **Notes:** `geometry/goodey-kiderlen-projection-means-finite-kernel-sharp-stability.md`,
  `geometry/goodey-projection-means-opposite-parity-injectivity.md`
- **Source:** Goodey–Kiderlen–Weil, Example 3 (https://pure.au.dk/ws/files/34827990/imf_thiele_2007_11.pdf, p. 7). According to
  the note it records injectivity for k ≥ d/2, for k = 3, and for k = 2 except d = 14, leaving 3 < k < d/2.
- **Proved in the notes:** injectivity whenever k and d have opposite parity; a finite computable kernel for every pair.
- **Missing pieces (quoted):** "The unresolved arithmetic question whether E_{d,k} is empty for all the remaining pairs is not
  claimed."; "This is a new single-k parity criterion, not a claim about all same-parity dimension pairs."
- **Exact target:** for k ≡ d and n = 2r+p ≢ k (mod 2), with λ = (d−2)/2, show that
  Σ_i (−1)^i C(r,i) (r+λ+p)_i ((k+1+p)/2)_i / [ (p+1/2)_i ((d+1+p)/2)_i ] ≠ 0 for 3 < k < d/2.
- **Evidence from this scan:** modulo the prime 2^61−1, for 5 ≤ d ≤ 240, 2 ≤ k < d/2 and harmonic degree 2 to 321, the only zero is
  the known one, d = 14, k = 2, n = 5. A nonzero residue proves that value nonzero, so there is no other exception in that box.
- **Method:** p-adic valuations at odd primes, or a sign or size argument for fixed k from the three-term recurrence.
  Nonvanishing of such sums for all parameters can be very hard; fixed k = 4 or 5 is a realistic partial goal.
- **Pre-check:** not found. Web: "Goodey Kiderlen Weil mean of projections Minkowski average k-dimensional projections
  determines convex body". Listings: "Goodey projections".

## 6. Tanner's Conjecture 1 after the caps overlap

- **Area:** convex geometry, isoperimetric type. **Chance:** low to medium.
- **Note:** `geometry/tanner-equal-intersection-shell-caps.md`
- **Source:** R. M. Tanner, Pacific J. Math. 52 (1974), p. 615, Conjecture 1. As described in the note: if an arbitrary simplex and a
  regular simplex centred at the origin have equal integrals of shell content from 0 to r₀, the regular one has no larger
  shell content at r₀. (The available scan has garbled formulas; copy the statement from the page image.)
- **Proved in the note:** the whole planar case. For d ≥ 3, the case where the regular simplex has inradius
  b ≥ √((d−1)/(2d)) in the unit ball, which is exactly the range before its complementary caps overlap.
- **Missing piece (quoted):** "No claim is made for 1/d < b < √((d−1)/(2d)) in dimensions d ≥ 3."
- **Why closable:** one parameter is left, and d = 3 alone would be a good result. The cap-partition inequality loses
  exactness once caps overlap; replace full caps by caps cut by the regular simplex's own cells, with a
  convexity argument in cell area, as in Fejes Tóth's moment-type inequalities.
- **Pre-check:** not found for Conjecture 1. Web: "Tanner conjecture regular simplex content maximizing ball intersection shell".
  Listings: "Tanner simplex sphere". The note says the weaker Conjecture 2 is proved in arXiv:2612.06442, so this area
  is active. Also check arXiv:2607.14087 (weak simplex conjecture).

## 7. Schäffer's Problem 11 without smoothness

- **Area:** convex geometry. **Chance:** low to medium.
- **Note:** `geometry/schaffer-connected-congruent-surface-intersections-c2-rigidity.md`
- **Source:** 1976 Durham problem collection, Problem 11; Croft–Falconer–Guy, Problem A13, second paragraph, p. 26. As given in
  the note: must a convex surface whose intersection with every congruent copy is empty or connected be a sausage (a circular
  cylinder with hemispherical caps, allowing the sphere)?
- **Proved in the note:** for C² surfaces only the sphere has the property.
- **Missing piece (quoted):** "No claim is made for the original unrestricted nonsmooth class".
- **Why closable:** a sausage is C^{1,1} but not C², so the natural next class is C^{1,1}, where second-order
  data exist almost everywhere and the saddle-tangency argument may be adapted. General bodies need a separate step that
  excludes edges and corners.
- **Watch out:** the note does not say whether sausages themselves are verified to have the property; check that first.
- **Pre-check:** not found for this question. Web: "Schäffer problem convex surface intersection with every congruent copy
  connected sausage". Listings: "Schaffer connected congruent", "sausage convex congruent", "congruent copy sphere connected
  intersection". A Zenodo record of 21 December 2026 (25467023) answers a *different* question, on three concentric
  congruent surfaces, which appears to be A13's first question.

## 8. Barker–Larman in the plane: even-denominator rotation numbers (flagged)

- **Area:** planar convex geometry and dynamics. **Chance:** low.
- **Note:** `geometry/barker-larman-poncelet-parity.md`
- **Question:** do the lengths of all chords tangent to an interior disk determine a planar convex body?
- **Proved in the note:** yes, unless the associated Poncelet map has rational rotation number with even denominator.
- **Missing piece (quoted):** "not a solution at even-denominator rotation numbers".
- **Method:** in the open case the two bodies differ on periodic intervals with alternating sign. Seek a contradiction
  from an invariant measure or area identity, or build a counterexample at rotation number 1/4.
- **Pre-check: flagged, very active.** Counterexamples to the constant-section problem have appeared in dimension three (hexagonmath.org,
  14 November 2026) and four (arXiv:2612.32525, December 2026). No planar solution was found. Web: "Barker Larman
  problem planar convex body chord lengths tangent to disk". Listings: "Barker Larman".

## 9. Aldous–Fill 6.14 for regular graphs of odd order

- **Area:** random walks on graphs. **Chance:** medium, but the result is a refinement.
- **Note:** `probability/kemeny-aldous-fill-regular-parity.md`
- **Source:** Aldous–Fill, Open Problem 6.14, p. 217 (maximal mean hitting parameter τ₀ over regular n-vertex graphs).
- **Proved in the note:** the constant 1/4 is sharp for even orders; for odd orders the upper limit is at most 7/30.
- **Missing piece (quoted):** "The sharp odd-order constant is not claimed."
- **Method:** on odd orders every degree is even, so there are no bridges. The problem becomes an optimization over
  tree-like chains of 4-regular blocks.
- **Weakness:** the sharp odd constant is the note's own question; the printed asymptotic is already settled by parity.
- **Pre-check:** not found for τ₀. Web: "Aldous Fill open problem 6.14 regular graphs mean hitting time odd order".
  Listings: "Kemeny regular graphs". arXiv:2610.25800 is reported to settle the maximum *commute* time for both parities; its odd-order
  extremal graphs are the obvious starting point.

## 10. Brezis Open Problem 5.4: degree-one circle maps (not recommended now)

- **Area:** analysis. **Chance:** low.
- **Note:** `analysis/brezis-circle-degree-one-global-beyond-four.md`
- **Proved in the note:** disk automorphisms are the unique minimizers for 4 < p < 4+δ; the local threshold is p = 8.
- **Missing piece (paraphrased):** the range 4+δ ≤ p ≤ 8. It is an explicit interval, but the known result is perturbative.
- **Pre-check:** not found, on listings only ("Brezis fractional degree minimizers circle"); no web search was made.

---

## Dropped after the pre-check, or because the notes themselves settle it

- **Sundberg's reciprocal problem in the Drury–Arveson space, dimensions 4 to 6**
  (`analysis/sundberg-drury-arveson-dimension-seven.md`): solved by others. The abstract of arXiv:2612.28532 (December 2026) states closure
  under reciprocals if and only if d ≤ 6.
- **Ebenfelt–Khavinson–Shapiro Conjecture 3.24, band −d−1 < α < −d** (`analysis/ebenfelt-khavinson-shapiro-radial-harmonic-measure.md`):
  looks like a clean gap but is not. The note's branch for ℓ = 2 starts at α = −d−1 and gives nonballs at every exponent in a
  punctured open interval around it, so rigidity already fails near the bottom of the band. The conjecture is
  false for d ≥ 3, and what remains is an unknown threshold. Do not send an agent to prove rigidity on the whole band.

## Near misses

**Closed by a companion note**
- Ryabogin–Yaskin–Zvavitch Questions 5, 6 and 17.
- Georgakopoulos–Kolountzakis Problem 1: `analysis/georgakopoulos-kolountzakis-full-equilibrium-rigidity.md`.
- Faber polynomial norms at zero angles: `analysis/mina-diaz-rubin-wennman-faber-norm-exact-zero-angle-cusps.md`.
- Foss's half-loaded queue at index two: `probability/foss-half-loaded-queue-exact-index-two-tail.md`.
- Besau–Gusakova–Thäle ties: `probability/besau-gusakova-thale-block-beta-facet-variance-and-clt.md`.
- Zamfirescu Problem 1 in class C¹: `geometry/zamfirescu-hering-c1-shadow-counterexample.md`.

**Fails one of the criteria**
- Gupta–Osogami Conjecture 1 (`probability/gupta-osogami-all-high-moment-parities.md`): already disproved; only n = 4, 5 moments
  with K > 2 servers remain. A small random light-traffic search here (3000 trials per case, K ≤ 12) found violations for n = 5
  with K = 3, 4, and none for n = 4 with K ≥ 3 or n = 5 with K ≥ 5. So the easy extension is not automatic.
- Fejes Tóth–Heppes enclosure formula (`geometry/fejes-toth-heppes-dido-eventual-full.md`): finite range left, but the
  threshold is not effective and rests on a recent preprint.
- König–Koldobsky surface problem, odd-k endpoint: the note's own question, not a printed one.
- Projection constant in dimension four: the number of points is unbounded, so there is no finite check.
- Kolountzakis–Papageorgiou Question 3 on the line: generic periods done; no reduction for rationally dependent ones.
- Brannen's coefficients in dimensions 6 to 8: conjecture already false; only leftover cases.

**Too far from a full solution**
- Lyons–Pemantle–Peres speed monotonicity; monotonicity of face numbers of random polytopes for all n; Lassak's
  planar projection constant; Kuperberg's cross-polytope cover; shadow covering for general bodies; illumination.

**`partials/`**
- Mostly combinatorics and number theory, which are out of scope. The geometric and probabilistic entries (star discrepancy, equilateral sets,
  rendezvous numbers, Letac) are asymptotic or incremental, with no single missing step.

## Notes added by the coordinating session after the list was used

- **Entry 2 (Banerjee–Budhiraja, Remark 3.9) is superseded:** settled by Zhiyuan Liu, Zenodo,
  doi:10.5281/zenodo.25512368 (22 December 2026, unrefereed). See [../atlas/STATUS.md](../atlas/STATUS.md).
- **Entry 4 (Karasev's case of Petty's conjecture):** a full solution is claimed in [../pettysum/PROOF.md](../pettysum/PROOF.md).
- Zenodo's own search found the preprint above when arXiv and web searches did not; query it directly for every target.
- **Entry 7 (Schäffer's Problem 11) was settled in 1986:** P. Mani-Levitska, Israel J. Math. 54 (1986), 71–80,
  doi:10.1007/BF02764878, for all convex bodies in R³. See [../schaffer/STATUS.md](../schaffer/STATUS.md).
- **Entry 1 (Lassak, Problem 10):** a full solution, refereed, is in [../lassak/PROOF.md](../lassak/PROOF.md).
- **Entry 3 (Question 16, d = 3):** partial result in [../ryz16/PROOF.md](../ryz16/PROOF.md).
- Old journal literature (1980s–1990s) is not covered by searches centred on arXiv; query zbMATH, Crossref and OpenAlex too.
