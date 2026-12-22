# Fourth scouting list: drafts one described step short of an answer

*AI-generated working note, 22 December 2026. Not peer reviewed. Nothing is proved here. "Chance" is a guess, "suggested method" is a suggestion, and "no solution found" means only that the searches listed did not show one.*

## How this was made

- **Table.** All 215 rows of `research/DOT-RESEARCH.md` were read, plus the titles of the 147 `research/` folders that are not in the table.
- **Drafts.** A script pulled the limitation sentences ("does not", "remains open", "no claim", ...) from 223 research folders inside the allowed areas. The drafts whose sentence names one specific case were then opened in the relevant parts only.
- **Partials and README.** The titles of all 84 `partials/` folders and README tiers 9–14 were read. Those tiers are almost entirely number theory and combinatorics, so they gave no target.
- **Topology and logic.** The limitation script was run on 101 topology and 63 logic notes. No candidate there was better than those below.
- **Not repeated.** Items on the three earlier scouts' lists, or already in `research/opus-research/README.md`, are left out.
- **Sources.** Every open statement quoted below was read in the source itself. The proofs in the drafts were **not** refereed.

**Pre-check services.** arXiv API (all-fields words), Zenodo, OpenAlex (title search), Crossref (title query), zbMATH Open, general web search, and web search restricted to hexagonmath.org. That site's own `/search` page was not queried. Word queries are blunt: many returned nothing or only noise, so a proof agent should repeat the search with its own wording before claiming novelty.

## Overview

| # | Problem | What is left | Chance |
|---|---|---|---|
| 1 | Johansson–Viklund Conjecture 1.10 (Coulomb gas on Jordan curves) | sufficiency for 2 < β < 4 | medium |
| 2 | Bárány's uniqueness conjecture (maximal affine surface area) | dimensions n ≥ 4 | medium |
| 3 | Bárány–Reitzner two-scale cap conjecture | d = 3, 4, 5 | medium |
| 4 | Sheng–Trudinger–Wang, Remark (3) | ambient dimension ≥ 4 | medium/low |
| 5 | Kobayashi's 1986 zero-set problem | two nonsymmetric bodies, n ≥ 3 | low/medium |
| 6 | Brezis Open Problem 5.5 (Hölder scale) | 3 − 2√2 < α ≤ 1/3 | low/medium |
| 7 | Kuperberg's maximum of the filled join | n ≥ 3 | low/medium |
| 8 | Horizon monotonicity of the k-unit i.i.d. prophet ratio | all horizons, all k | low/medium |
| 9 | Blumenthal's conjecture for polynomials | ramified, not doubly transitive case | low |

Targets 2 and 4 share a mechanism. Give them to one agent, or run 2 first.

---

## 1. Johansson–Viklund Conjecture 1.10 for 2 < β < 4

- **Area:** probability / complex analysis. **Chance:** medium.
- **Draft:** `research/johansson-viklund-finite-temperature/PROOF.md`. Companion: `research/circular-beta-form-factor/PROOF.md`.
- **Source:** K. Johansson, F. Viklund, *Coulomb gas and the Grunsky operator on a Jordan domain with corners*, [arXiv:2309.00308](https://arxiv.org/pdf/2309.00308v2#page=8), p. 8 (same text in v1 and v2; the draft cites the journal version, Invent. Math. 2026, which was not opened here):
  > "Conjecture 1.10. Let η be a Jordan curve of unit capacity. Then lim_{n→∞} log Z_{n,β}(η)/Z_{n,β}(T) < ∞ if and only if η is a Weil-Petersson quasicircle, in which case the limit exists and (1.26) holds."
- **Proved in the draft:** necessity and the lower bound for every β > 0; the full statement for 0 < β ≤ 2; counterexamples for every fixed β ≥ 4. So the conjecture as stated for all β is already refuted there. What remains is the exact range of truth.
- **Missing piece:** "No sufficiency claim for $2<\beta<4$ is made here."
- **Why it looks closable:** the β ≥ 4 counterexamples come from a resonance of the power sum p_m at m near n. The companion note says "in particular, $V_{m,n}\le C_\beta m$ for **all** $m,n$ if $0<\beta<4$", where V_{m,n} = E|p_m|², and proves the H^{1/2} central limit theorem for β < 4. That is the linear bound whose failure drives the counterexample.
- **Suggested method:**
  1. The draft writes the ratio as an expectation of |F|² with F = exp(quadratic in p_k with Grunsky coefficients + linear). Split the Grunsky data into finitely many modes and a tail of small Hilbert–Schmidt norm.
  2. Finitely many modes: use the known smooth-curve asymptotics.
  3. Tail: linearise the quadratic part by an auxiliary Gaussian field, which reduces it to a bound E exp(Σ f(θ_j)) ≤ exp(C_β‖f‖²_{H^{1/2}}), uniform in n. Because the tail is small, any finite C_β should do.
  4. So the single lemma is that uniform exponential-moment bound for 2 < β < 4. Try the Jack expansion directly, or the Verblunsky-coefficient coupling of [arXiv:2610.01803](https://arxiv.org/abs/2610.01803).
- **Pitfalls:** only variances are controlled so far. Products of modes, or exponential moments, may resonate below β = 4. Then the threshold moves, and a counterexample for some β in (2,4) is an equally good answer. Test E|p_m|⁴ and E|p_m p_k|² near m = n first. The finite-mode/tail splitting also needs a Hölder step whose exponents must stay inside the good range.
- **Pre-check:** no solution found. Queries: "planar beta ensemble Jordan curve partition function"; "Coulomb gas Jordan curve Weil-Petersson"; "Weil-Petersson quasicircle"; "circular beta Jack"; "Coulomb gas curve"; web "Johansson Viklund Coulomb gas Jordan curve Weil-Petersson quasicircle conjecture general beta ..."; hexagonmath-restricted "Coulomb gas Jordan curve Weil-Petersson finite temperature beta ensemble". Nearby papers: [arXiv:2609.20675](https://arxiv.org/abs/2609.20675) (all β, with an external potential; its introduction announces results for "sufficiently regular" curves and potentials, not for all Weil–Petersson curves; the theorems were not read, so **check their hypotheses first**); arXiv:2504.19887 (arcs; seen in search results only).

## 2. Bárány's uniqueness conjecture in dimensions n ≥ 4

- **Area:** convex geometry. **Chance:** medium.
- **Draft:** `research/lattice-affine-area/UNIQUENESS-3D.md` (related: `research/lattice-affine-area/PROOF.md`).
- **Source:** K. Böröczky's survey in the Bárány 70 volume ([real.mtak.hu/86263](https://real.mtak.hu/86263/)), p. 130 (Ω is affine surface area):
  > "Unfortunately, the higher dimensional analogue of Theorem 7 is still not known. Conjecture 9 (Bárány). For any d ≥ 3 and convex body K in R^d, there exists a unique convex body K_0 ⊂ K such that Ω(K_0) = max{Ω(C) : C ⊂ K is a convex body}."

  The survey adds that Schneider verified it "for convex bodies with elliptic type, in which case K_0 = K".
- **Proved in the draft:** uniqueness, with a stability estimate, in dimension three. The plane is Bárány's theorem.
- **Missing piece:** "Formula (4) is dimension-specific; the argument does not assert uniqueness in ambient dimensions four or higher."
- **Why it looks closable:** the draft matches horizontal sections and uses concavity of an integrand. The scout's rough computation (to be rechecked) gives the integrand det(A)^{n/(n+1)}(−h_ss)^{1/(n+1)} with A of size n−2, homogeneous of degree (n−1)²/(n+1). That is 1 at n = 3 and 9/5 at n = 4, so exactly one ingredient fails: pointwise concavity.
- **Numerical hint (floating point, not evidence of proof):** for bodies of revolution with profile r, Ω is a constant times ∫ r^{n(n−2)/(n+1)}(−r'')^{1/(n+1)} dx. Maximising this under r ≤ R from five random starts, for six container profiles, gave the same maximiser to about 0.002 for n = 3, 4, 6. For n = 12 and 30 some starts stopped at lower values and different profiles; those runs look unconverged and decide nothing. Script (scratch, may be deleted): `/tmp/claude-0/s/312268495144/scratchpad/swarm/scout4/s/rev2.py`.
- **Suggested method:** start with bodies of revolution, a one-variable problem.
  1. Replace matching at equal height by a free matching of the two profiles (transport or Knothe type), and look for one along which a power of the functional is concave.
  2. If found, lift it to sections.
  3. If the one-variable functional has two separated local maximisers for some container, a one-parameter family of containers should make their values equal. That would disprove the conjecture in that dimension.
- **Pitfalls:** plain Minkowski addition fails for n ≥ 3, because Ω is then an L^p norm with p = n(n−1)/(n+1) > 1 of a concave quantity, and Minkowski's inequality goes the wrong way. The conjecture may be false in high dimension. Maximisers need not be smooth, so follow the draft's treatment of nonsmooth bodies.
- **Pre-check:** no solution found. Queries: "affine surface area maximal uniqueness convex body"; "affine area maximizer"; "inner affine surface area"; "Bárány affine surface"; web "uniqueness of convex body of maximal affine surface area contained in a convex body higher dimensions Bárány conjecture proof 2026"; hexagonmath-restricted "affine surface area maximal body enclosed unique". Look also at [arXiv:1908.07897](https://arxiv.org/abs/1908.07897) (Giladi–Huang–Schütt–Werner, extremal affine surface areas), which was not opened.

## 3. Bárány–Reitzner two-scale cap conjecture in d = 3, 4, 5

- **Area:** convex geometry / random polytopes. **Chance:** medium for one dimension, low for all three.
- **Draft:** `research/two-scale-cap-overlap/PROOF.md` (and `GENERIC.md`).
- **Source:** I. Bárány, M. Reitzner, *On the variance of random polytopes*, Adv. Math. 225 (2010) 1986–2001, [p. 1998](https://www.renyi.hu/~barany/cikkek/121.pdf#page=13):
  > "Conjecture. For every d ⩾ 2 there are numbers T_0 > 0 and q > 1 such that for all convex bodies K ⊂ R^d of volume one, and for all T ∈ (0, T_0], and for all t ∈ (0, qT] the following holds."

  The displayed claim is that ΣV(K(v⩽t) ∩ D_i), summed over the large caps, has the same order as ΣΣV(C_j ∩ D_i), summed over both coverings. The paper adds that "the question is the upper bound" (p. 1999).
- **Proved in the draft:** the conjecture fails for every d ≥ 6, by a factor log(1/T).
- **Missing piece:** "We do not settle $2\le d\le5$ here."
- **Correction to the draft: d = 2 is already a theorem.** I. Bárány, W. Steiger, *On the variance of random polygons*, Comput. Geom. 46 (2013) 173–180, Theorem 1.4 ([p. 3 of the PDF](https://people.cs.rutgers.edu/~steiger/comgeo1160-1.pdf#page=3)); p. 4 of the PDF says "this conjecture is true in dimension 2" and "If the conjecture holds for d ⩾ 3, a different proof idea is needed." The draft does not mention this paper. So the open cases are d = 3, 4, 5.
- **Why it looks closable:** the draft says where its dimension count comes from: a three-dimensional ball variable, several flat variables, and "A second logarithm is useful in dimension six." So d = 5 is one variable short, not a different problem.
- **Suggested method:** for d = 5, redo the count with other cross-sections: a two-dimensional ball variable with a power weight, or a non-round smooth part. For d = 3, try the positive direction: bound Σ_i |C_j ∩ D_i|/|C_j| by summing Macbeath regions over dyadic distances to the boundary. Tabulate the exponents for all (ball dimension, flat dimension) pairs before anything else.
- **Pitfalls:** three dimensions may have three different answers. A failure must hold for **every** choice of coverings, as in the draft. The source prints "q > 1" while the 2013 paper prints q ∈ (0,1); the second is what the statement needs.
- **Pre-check:** nothing found for d ≥ 3. Queries: "cap covering random polytopes variance convex"; "economic cap covering"; web "Bárány Reitzner conjecture covering caps two scales intersections ..."; hexagonmath-restricted "cap covering random polytopes variance Bárány Reitzner". [arXiv:2611.29013](https://arxiv.org/abs/2611.29013) (cap coverings for log-concave measures) was searched for "conjecture" and "Reitzner" and does not treat this question.

## 4. Sheng–Trudinger–Wang, Remark (3), in ambient dimension ≥ 4

- **Area:** PDE / affine geometry. **Chance:** medium/low (follows target 2 if that is solved positively by a concavity argument).
- **Draft:** `research/affine-mean-curvature-three/PROOF.md`; also `PRIOR-ART.md`, `NEAR-SPHERE.md`, `CLOSED-HIGHER-DIMENSION.md`.
- **Source:** W. Sheng, N. Trudinger, X.-J. Wang, *Enclosed convex hypersurfaces with maximal affine area*, Math. Z. 252 (2006) 497–510, [manuscript p. 15](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=15):
  > "For example we do not know whether M_max coincides with ∂U if ∂U is uniformly convex and the affine mean curvature of ∂U is nonnegative everywhere."
- **Proved in the draft:** yes in ambient dimension three; a near-sphere case in higher dimensions. The folder also answers Remark (4) negatively.
- **Missing piece** (`PRIOR-ART.md`): "We do not claim the ambient dimension four and higher cases, or nonsmooth distributions as curvature hypotheses."
- **Suggested method:** the hypothesis says ∂U is stationary from inside. Any path from U to a competitor along which a power of Ω is concave finishes the proof, so the matching sought in target 2 is enough. For a negative answer, look among bodies of revolution for a uniformly convex U with nonnegative affine mean curvature and a better body strictly inside. This is a one-variable search and can be made rigorous with interval arithmetic.
- **Pitfalls:** the source notes that for minimal surfaces the analogue fails under positive mean curvature alone, so a counterexample is plausible. The sign convention for affine mean curvature must match the source.
- **Pre-check:** no solution found. Queries: "enclosed convex hypersurfaces maximal affine area"; "affine mean curvature"; "affine area maximizer"; web "Sheng Trudinger Wang enclosed convex hypersurfaces maximal affine area remark nonnegative affine mean curvature ..."; the hexagonmath query of target 2.

## 5. Kobayashi's 1986 problem: two nonsymmetric bodies, n ≥ 3

- **Area:** harmonic analysis / convex geometry. **Chance:** low/medium.
- **Draft:** `research/kobayashi-fourier-zero-set/` (`PROOF.md`, `PLANE.md`, `SYMMETRY.md`).
- **Source:** G. Bianchi, *The covariogram and Fourier–Laplace transform in C^n*, [arXiv:1312.7816](https://arxiv.org/pdf/1312.7816#page=2), p. 2:
  > "Problem 2. Does the zero set Z(K) = {ζ ∈ C^n : 1̂_K(ζ) = 0} determine the convex body K, among all convex bodies, up to translations?"
- **Proved:** in the draft folder, the plane, one body a polytope, and one body centrally symmetric in every dimension. A 2026 preprint on hexagonmath.org (2611.00679) covers bodies of class C²₊ and, more generally, pairs with a positive-density condition.
- **Missing piece** (`SYMMETRY.md`): "The argument does not address all pairs of nonsymmetric bodies."
- **Why it looks closable:** the draft shows that no component D of the zero divisor satisfies D + D* ≤ div F. So self-conjugate components are simple, and only the multiplicity of non-self-conjugate components is unknown. If multiplicities agree, the draft's quotient argument applies.
- **Suggested method:** exclude 2D ≤ div F for D ≠ D*. Restrict to complex lines through real directions: the transform becomes that of a one-dimensional marginal A with A^{1/(n−1)} concave. Show that for almost every direction the large zeros are simple, or at least that the two bodies have equal multiplicities.
- **Pitfalls:** the draft's obstruction uses positivity of F·F*. A squared factor alone gives no positivity, so a new input is needed. Bodies whose surface area measure is singular but not discrete are the hard case.
- **Pre-check:** no full solution found. Queries: "Fourier zero set convex body determines"; "Kobayashi Fourier zeros convex"; "covariogram convex"; web "Kobayashi problem convex body determined by zero set of Fourier transform ... 2026 ..."; hexagonmath-restricted "Kobayashi Fourier zero set convex body covariogram" (found only the C²₊ preprint above).

## 6. Brezis, Open Problem 5.5: Hölder range 3 − 2√2 < α ≤ 1/3

- **Area:** harmonic analysis. **Chance:** low/medium.
- **Draft:** `research/brezis-hearing-degree/TRANSLATED-WAVES.md`.
- **Source:** H. Brezis, *Some of my favorite open problems*, Rend. Lincei Mat. Appl. 34 (2023) 307–335 ([EMS file](https://ems.press/content/serial-article-files/40170)), §5. Theorem 5.5 says that equal Fourier moduli force equal degree in W^{1/3,3}, hence in C^{0,α} for α > 1/3. Then:
  > "Open Problem 5.5. What happens to Theorem 5.5 when f, g ∈ W^{1/p,p}(S¹;S¹) with p > 3 (resp., f, g ∈ C^{0,α}(S¹;S¹) with α ≤ 1/3)?"
- **Proved in the draft:** pairs with equal moduli and different winding numbers in C^{0,α} for α ≤ 3 − 2√2 ≈ 0.1716.
- **Missing piece:** "It does not cover the whole open range, the mixed-regularity question or the coefficientwise sign question of Bourgain–Kozma."
- **Suggested method:** the exponent comes from one iteration step, with error δ → δ^a and bandwidth δ^{−a}, a = 1 + 1/√2. Improve the step: correct the modulus error at several frequencies at once, as in Onsager-type convex integration, where 1/3 is also the natural limit. A first useful result is any exponent above 3 − 2√2. The endpoint α = 1/3 is a separate problem.
- **Pitfalls:** the Fourier moduli must be preserved exactly at every step, which rules out many standard correctors. A full answer needs every α < 1/3, so partial improvement is the likely outcome.
- **Pre-check:** still listed as open in [arXiv:2607.25862](https://arxiv.org/abs/2607.25862), which settles the related summation-formula question at 1/3. Queries: "winding number Fourier coefficients absolute value circle maps"; "hear winding number"; "Brezis degree Fourier"; web "Brezis open problem degree of circle maps moduli of Fourier coefficients ..."; web search restricted to hexagonmath.org and zenodo.org, "winding number Fourier moduli Hölder Brezis open problem 5.5". See also arXiv:2607.23598 (not opened).

## 7. Kuperberg: maximum volume of the filled join, n ≥ 3

- **Area:** convex geometry. **Chance:** low/medium.
- **Draft:** `research/kuperberg-planar-filled-join/PROOF.md` and `HANNER.md`.
- **Source:** G. Kuperberg, *From the Mahler conjecture to Gauss linking integrals*, [arXiv:math/0610904](https://arxiv.org/pdf/math/0610904#page=9), §5.1, p. 9 (C_n is the cube):
  > "In light of the Mahler conjecture, we conjecture that K^♦ has the most volume when K = C_n. (We do not even know this when n = 2.)"
- **Proved in the draft:** |K^♦| ≤ 8 in the plane, with equality for parallelograms; K^♦ = K × K° exactly for Hanner polytopes.
- **Missing piece:** "It does not assert the maximum in dimensions $n\ge3$."
- **Suggested method:** first try unconditional bodies in dimension three, where the volume product is understood. In general, seek an n-dimensional version of the planar identity that expresses |K^♦| through the volume product plus a determinant term, and bound that term separately.
- **Pitfalls:** |K^♦| ≤ |K||K°|, and the right side is *minimised* by the cube, conjecturally. So the bound cannot come from the volume product alone. A counterexample in dimension three should be searched for numerically first.
- **Pre-check:** nothing found. Queries: "filled join Mahler volume convex"; "Kuperberg Mahler necks"; web "Kuperberg filled join K^diamond volume maximum cube Hanner polytope conjecture"; web search restricted to hexagonmath.org and zenodo.org, "Kuperberg necks filled join symmetric convex body Mahler volume maximum".

## 8. Horizon monotonicity of the k-unit i.i.d. prophet ratio

- **Area:** probability / optimal stopping. **Chance:** low/medium.
- **Draft:** `research/adjacent-prophet/PROOF.md`.
- **Source:** [ORdős Problems](https://ordos-problems.github.io/), entry ORDOS-058, which attributes it to Will Ma's course notes, Appendix C (notes not opened):
  > "Show that for each fixed k, val(k,T) is decreasing in T (more arrivals make the gambler's task relatively harder). For k=1 this monotonicity was established by Correa et al."
- **Proved in the draft:** strict decrease for k = 2,...,10 for all sufficiently large horizons.
- **Missing piece:** "No claim is made about all finite horizons or all capacities."
- **Suggested method:** make the threshold explicit for k = 2 and close the finite range with exact arithmetic. For general k, look for a direct coupling: from an instance with T arrivals build one with T+1 arrivals and no larger ratio.
- **Pitfalls:** k = 2 alone is not the stated problem. Check that the draft's ratio (against the prophet) is the ratio val(k,T) of the entry, which is defined through a linear program.
- **Pre-check:** no full solution found. Queries: "prophet inequality iid multiple choice horizon monotone"; "multi-choice prophet"; web "k-unit i.i.d. prophet inequality ratio decreasing in number of arrivals ..."; web search restricted to hexagonmath.org and zenodo.org, "prophet inequality k-unit iid adjacent horizon monotonicity". Seen in results, not opened: [zenodo 24596109](https://zenodo.org/records/24596109) (k = 2: every finite horizon beats the limit) and [zenodo 23404235](https://zenodo.org/records/23404235) (fixed-capacity limits). **Read both before starting.**

## 9. Blumenthal's conjecture for polynomials

- **Area:** complex analysis. **Chance:** low.
- **Draft:** `research/blumenthal-maximum-modulus/PROOF.md` and `MONODROMY.md`.
- **Source:** W. Hayman, E. Lingham, *Research Problems in Function Theory (New Edition)*, [arXiv:1809.07200](https://arxiv.org/pdf/1809.07200#page=29), Problem 2.15, PDF p. 29. After asking whether entire functions with equal M(r,f) are equivalent up to rotations and reflections:
  > "The corresponding problem for polynomials (of degree higher than about 6) is also open."

  The update there credits Hayman, Tyler and White with polynomials having at most four nonzero terms.
- **Proved in the draft:** an unramified case, and the case where zf'/f has doubly transitive monodromy.
- **Missing piece** (`MONODROMY.md`): "This still does **not** settle the problem for all polynomials or all entire functions."
- **Suggested method:** the draft reduces to a multiplicative relation XX* = YY* between algebraic branches. Treat primitive but not doubly transitive groups by character theory (multiplicity of the trivial character in products of permutation characters), then imprimitive groups through decompositions of zf'/f.
- **Pitfalls:** the imprimitive case may contain genuine counterexamples; search low degrees by computer first. "Polynomials" here is one clause of a problem on entire functions.
- **Pre-check:** nothing found. Queries: "maximum modulus Blumenthal entire functions"; "Blumenthal conjecture"; "maximum modulus polynomial determines"; web "Blumenthal conjecture polynomials same maximum modulus function ... 2026"; web search restricted to hexagonmath.org and zenodo.org, "Blumenthal conjecture maximum modulus polynomials entire functions equivalent".

---

## Do not assign

**Settled or largely taken elsewhere**
- **Joós–Lángi, §5, Problems 1–3** (zonotopes with d+1 generators). A public repository (FlareZ123/sniper, `problems/zonotope-few-generator-isoperimetry`) states solutions of Problems 1 and 3, and of Problem 2 for k = 1 and k = 2 in every dimension. Its proofs were not checked here. Only k ≥ 3 of Problem 2 is left, and it is not one step.
- **Bárány–Reitzner cap conjecture, d = 2.** Theorem of Bárány–Steiger (2013); see target 3.
- **Universal Fourier summation at Hölder exponent 1/3** (Brezis 5.6). Claimed in arXiv:2607.25862.

**Already complete according to a draft in this repository** (not refereed here): Karlin's endpoint conjecture (`karlin-penultimate/COMPLETION.md`); Newman's constant 4 (`newman-muntz-constant/SHARP.md`); the Goldberg constant A₂ (`goldberg-one-two/GENERAL-A2.md`); the Fekete-point version, Johansson–Viklund Conjecture 1.12 (`johansson-viklund-fekete/COUNTEREXAMPLE.md`); Sheng–Trudinger–Wang Remark (4) (`affine-mean-curvature-three/CLOSED-HIGHER-DIMENSION.md`).

**Out of scope by the selection rules:** all targets from README tiers 9–14 that are number theory, graph theory, extremal combinatorics, coding or complexity; `partials/r183` and `partials/r184`.

## Near misses

- **Meckes, small moments of random crosspolytopes** (arXiv:math/0305410, p. 5): the draft treats only high moments; small moments need a different idea.
- **Fáry–Rédei sharp constant** (`fary-redei-order/`): order and local result proved; the draft says "We do **not** prove the sharp constant or equality conjecture". Looks hard.
- **Busemann–Petty Problem 7, all n ≥ 4** (`busemann-petty-seventh/HIGH.md`): settled only for large, non-explicit dimension.
- **Symmetric homothetic floating bodies, n ≥ 3** (`floating-homothety-higher/SYMMETRIC.md`): needs a global rigidity idea.
- **Ben Yaacov, Question 4.5(i)** (`topology/ben-yaacov-roelcke-nondiscrete-no-transitive-actions.md`): "Part (i) is not addressed." Source not opened.
- **Approximation on nonrectifiable arcs** (`turan-arbitrary-arcs`): hard.
- **Homothetic intersections, arbitrary displacement** (`gardner-homothetic-intersection`): no route found.
- **Schneider–Janson, small m and n ≥ 4** (`schneider-janson-leading/UNIFORM.md`): conditional on unrefereed preprints about Petty's conjecture.
