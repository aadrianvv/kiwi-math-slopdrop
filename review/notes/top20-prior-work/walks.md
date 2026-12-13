# Novelty audit: bundle "walks"

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Scope: longest (weakly) increasing / coordinatewise monotone subsequences of random walks, monotone restrictions of Brownian motion, and the ultra-fat-tailed (recursive separable) model.
Date of audit: 12 December 2026. This is a novelty check only. Proofs were not checked.

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R009 `walks/logarithms.md` (LEAD) | NEW, CLOSE PRIOR ART | medium-high | Angel–Balka–Peres (ABP), arXiv:1407.2860 (upper bound n^{1/2+o(1)}; simple-walk lower bound c√n log n; Q5.1) | No rigorous polylogarithmic upper bound, and no sharp log exponents (3/2 for lattice laws, 3/4 for spread-out laws), found anywhere. The only post-2016 work is numerical (Mendonça et al.), and the 2026 numerics fit √n log n, which is a different exponent. |
| R006 `walks/universality.md` (LEAD) | NEW, CLOSE PRIOR ART | medium | ABP §4 and Q5.2 (greedy lower bound n^{1/3} in d=2); Angel–Balka–Máthé–Peres (ABMP), arXiv:1504.04789, Thm 1.7 and Q1.8; Balka–Peres, arXiv:1406.2789, Q1.10 | Nobody has published a result that identifies the walk exponent with the Brownian monotone-restriction dimension, or that proves the exponent exists. Both source questions are still listed as open, and no paper citing them answers either one. |
| R008 `walks/planar-upper.md` (LEAD) | NEW | medium | ABMP Cor. 1.4 / Balka–Peres Thm 1.2 (bound 1/2); ABMP Q1.8 | ABMP state Q1.8 as open, with known bounds [1/3, 1/2]. No paper citing ABMP or Balka–Peres improves the 1/2 bound. |
| R010 `walks/fine.md` (secondary) | NEW (part of R009) | medium | Mendonça arXiv:1610.02709 (conjecture, numerics); ABP | This is the continuous-density upper bound (log exponent 3/4) that refutes Mendonça's numerical conjecture (1/e)√n ln n. No rigorous competitor was found. |
| R013 `ultra/limit.md` (secondary) | NEW, CLOSE PRIOR ART | medium | Adhikari–Borga–Budzinski–Da Silva–Sénizergues, arXiv:2506.19123 (a.s. limit for the *Brownian* separable permuton); Féray–Rivera-Lopez arXiv:2306.04278 | A limit law for LIS/n^β in the *recursive* separable model was not found. ABBDS explicitly name this model as future work. |
| R056 `ultra/ultra.md` (secondary) | NEW, CLOSE PRIOR ART | medium | Pemantle–Peres arXiv:1602.02207 §7 (asks whether the exponent exists; bounds 0.690 and 0.815); Mendonça arXiv:2006.00366 (numerics n^{0.716}) | Existence of the exponent and the bracket [0.7155, 0.7160] are not in the literature. The bracket agrees with Mendonça's numerical 0.716. |
| R098 `walks/oscillation.md` (secondary) | NEW | medium-low (light pass) | ABP; Pemantle–Peres (non-universality) | No result was found showing that logarithmic exponents oscillate for Baire-generic laws. The method (dense G_δ from open/dense perturbations) is a standard Baire-category argument built on the bundle's own two extreme cases. |

Competing collection (`repos/solved/`) and the older collection (`repos/kiwi-main/`): I grepped both for Angel/Balka/Pemantle/ultra-fat/Mendonça/"increasing subsequence" with "walk"/"Brownian ... restrict". I found **no overlapping result** in either.

---

## Sources verified (all OPENED unless marked)

- O. Angel, R. Balka, Y. Peres, *Increasing subsequences of random walks*, arXiv:1407.2860 (v1 10 Jul 2014; v2; v3), Math. Proc. Cambridge Philos. Soc. (DOI 10.1017/S0305004116000797). OPENED: abstract, v1, v2 and v3 PDFs.
  - v1, p.4, Question 1: is LIS ≤ √n log^c n w.h.p.?
  - v2, p.15, §5: Q5.1 (centered finite-variance walk; "Does this upper bound hold at least when S is a simple random walk?") and Q5.2 (d-dimensional *simple* random walk: order of magnitude; "Can we find a non-trivial lower bound in dimensions d > 2?").
  - v3, p.17, §5: Q5.2 adds "A greedy construction gives … n^{c_d+o(1)} … with c_2 = 1/3. Can this be improved? Can we find an upper bound of the form n^{C_d+o(1)}, with C_d → 0 as d → ∞?"
  - Results: E L ≤ n^{1/2+o(1)} (finite variance); E L ≥ c√n log n for the simple walk.
  - Acknowledgement credits Simon Griffiths with proposing the problem.
  - The repository's page and version citations for all of this are **correct**.
- R. Balka, Y. Peres, *Restrictions of Brownian motion*, arXiv:1406.2789, C. R. Math. 352 (2014) (DOI 10.1016/j.crma.2014.09.023). OPENED: Theorem 1.2 (no increasing restriction of dimension > 1/2) and Question 1.10 (maximal γ such that d-dim BM is increasing on a set of dimension γ).
- O. Angel, R. Balka, A. Máthé, Y. Peres, *Restrictions of Hölder continuous functions*, arXiv:1504.04789, Trans. AMS 2018 (DOI 10.1090/tran/7126). OPENED: Cor. 1.4 (upper Minkowski bound max{1−α, α}, i.e. 1/2 for BM), Theorem 1.7 (planar BM non-decreasing on a compact set of dimension ≥ 1/3), Question 1.8 ("remains open in all dimensions d ≥ 2"; abstract: "It remains open whether 1/3 is best possible").
- R. Pemantle, Y. Peres, *Non-universality for longest increasing subsequence of a random walk*, arXiv:1602.02207, ALEA 14 (2017) (DOI 10.30757/alea.v14-18). OPENED: abstract (bounds n^{0.690} and n^{0.815}); §7 p.10: "One natural question is to prove that the exponent lim log L(n)/log n exists."
- J. R. G. Mendonça, *Empirical scaling of the length of the longest increasing subsequences of random walks*, arXiv:1610.02709, J. Phys. A (2017). OPENED: abstract only. Simulations; conjectured leading term. The equation and table numbers come from repository notes: UNVERIFIED.
- J. R. G. Mendonça, H. Schawe, A. K. Hartmann, arXiv:1907.00486, PRE 101 (2020). OPENED: abstract (numerics, E L_n ~ √n ln n for finite variance).
- J. R. G. Mendonça, M. V. Freire, *Longest weakly increasing subsequences of discrete random walks on the integers with heavy tailed distribution of increments*, arXiv:2603.29047, Physica A (2026) (DOI 10.1016/j.physa.2026.131732). OPENED: abstract. Numerical fits give ⟨L_n⟩ ~ √n log n for finite variance, **including the simple random walk**.
- J. R. G. Mendonça, *Records, drift, and the LIS of biased Gaussian random walks*, arXiv:2605.29185 (May 2026). OPENED: abstract. Numerical, positive drift; states that at p = 1/2 the LIS "returns to the finite-variance √n log n regime". **Not cited by the repository notes.** It is numerical only and not a competitor.
- J. R. G. Mendonça, arXiv:2006.00366, Phys. Lett. A (2020). OPENED: abstract. Ultra-fat-tailed walk, numerical ⟨L_n⟩ ~ n^{0.716}.
- J. Börjes, H. Schawe, A. K. Hartmann, arXiv:1901.05235 (2019). OPENED: abstract. Numerical large deviations; "no analytical results are known to us". Not cited by the repository notes (minor).
- V. Féray, K. Rivera-Lopez, arXiv:2306.04278 (2023). OPENED: abstract. I grepped the full text for "increasing subsequence/longest/Pemantle": it contains no LIS result.
- A. Adhikari, J. Borga, T. Budzinski, W. Da Silva, D. Sénizergues, arXiv:2506.19123 (2025). OPENED: abstract and p.8, which reads: "some of the ideas in our paper could be adapted to study the length of the longest increasing subsequence in random recursive separable permutations [FRL23]". The repository's citation is correct.
- J. Borga, W. Da Silva, E. Gwynne, arXiv:2303.17030 (2023). OPENED: abstract (power-law bounds for Brownian separable permutons). Not cited by the repository notes. It concerns a different model.
- A. Yu. Zaitsev, arXiv:math/0304373. OPENED: abstract (strong approximation input).
- P. E. Francis, P. Winkler, arXiv:2312.09368; J. Borga, V. Féray, P. Winkler, *Permutons*, arXiv:2611.12104 (Nov 2026). Existence and topic OPENED (abstracts). Neither contains an LIS result for these models.
- Zenodo records cited by the repository all exist (OPENED via the Zenodo API). All are by the same author (Z. He), created 10 Dec 2026:
  - 25030287 (drifted Gaussian walk LIS, μ > 0)
  - 25025281 (Martin capacities)
  - 25026920 (permuton LIS dimension criterion)
  - 25026472 (Brownian separable LIS limit tails)

  None treats the centered walk, Brownian monotone restrictions or the recursive separable model.

---

## R009 — `research/early/walks/logarithms.md` (LEAD)

**1. Claim.** Let the walk have centered iid increments with finite positive variance, and let L_n be the longest weakly increasing subsequence.
- If the increment law is supported in a lattice through zero (finite support or general lattice; simple walk included), then L_n = √n (log n)^{3/2+o(1)} a.s. and in mean.
- If the law has a bounded density with summable unit-interval suprema (Gaussian, Laplace, uniform; extended in `spread.md` to laws with an absolutely continuous component in some convolution power), the exponent is 3/4.
- The o(1) absorbs powers of log log n. The cross-referenced `sharpwalk/` notes claim E L_n ≍ √n (log n)^θ, with no log log loss, and tightness of the ratio.
- No leading constants are claimed.
- Extensions: `heavy.md` (all lattice laws), `rotation.md` (a.e. Bernoulli parameter gives 3/4), `oscillation.md` (see R098).

**2. Source problem.** ABP Q5.1 (v2 p.15, v3 p.17), originally Question 1 in v1 p.4. Problem credited by ABP to Simon Griffiths. The source asks a yes/no question: is there an a with LIS ≤ √n log^a n w.h.p.? It is not a conjecture, and the repository does not overstate it. OPENED.

**3. Earlier results.**
- ABP: upper n^{1/2+o(1)}; simple-walk lower c√n log n (OPENED).
- Pemantle–Peres: the infinite-variance regime (not overlapping).
- The rest is numerical physics literature: Mendonça 2016/17, Mendonça–Schawe–Hartmann 2020, Börjes–Schawe–Hartmann 2019, Mendonça–Freire 2026, Mendonça 2026 (drift).
- OpenAlex lists 14 works citing ABP; I opened that list. Apart from the ABMP/Balka–Peres companion papers, all are numerical studies or unrelated (Mansour–Yıldırım on pattern-avoiding permutations; Walters/Ng concentration). **None proves any polylog upper bound or log exponent.**
- Inference: the claim answers Q5.1 affirmatively (with a = 3/2 + ε, or a = 3/2 in mean via `sharpwalk`) and determines the log exponent. This goes well beyond the source.
- **Point to flag for the authors:** the most recent numerics (Mendonça–Freire 2026, the simple walk explicitly; Mendonça–Schawe–Hartmann 2020) fit √n log n, i.e. log exponent 1. The claim says 3/2 for lattice walks and 3/4 for continuous ones. This does not refute the claim (log corrections cannot be resolved numerically, and the fits do not test 3/2 against 1). But a referee will raise it, and the drafts should address it. `logarithms.md` mentions Mendonça–Freire only "for overlap".

**4. Method.** The drafts use occupation-time / clock bounds, an "ordered forest" Galton–Watson-type lower construction, and a Brownian skeleton coupling. These are nonstandard combinations; the result would not be regarded as a routine consequence of ABP.

**Verdict: NEW, CLOSE PRIOR ART** (ABP's n^{1/2+o(1)} and √n log n bounds are the direct predecessors). Confidence medium-high.

---

## R006 — `research/early/walks/universality.md` (LEAD)

**1. Claim.** Let d ≥ 2, the increments be centered with finite positive-definite covariance Σ, and the order be strict or weak coordinatewise. Then
- log L_n / log n → γ(Σ) a.s. and in mean, where γ(Σ) is the supremal Hausdorff dimension of monotone restrictions of Brownian motion with covariance Σ; this supremum is attained by a compact strictly increasing set;
- γ has a finite Gaussian dyadic characterization with error O(log m / m);
- under exponential moments: log L_n = γ log n + O(log log n);
- γ_K(Σ) is continuous in Σ, and the results extend to closed convex pointed cones K;
- γ(I_d) ~ 1/d via `high.md`.

Exact fixed-dimension values are left open.

**2. Source problems.**
- ABP Q5.2 (v2 p.15; v3 p.17 adds the c_d and C_d → 0 sub-questions), stated for the *simple* walk.
- Balka–Peres Q1.10 and ABMP Q1.8 (the Brownian supremal dimension).

All OPENED. The repository's description is accurate. One small nit: ABP Q5.2 is posed for the simple walk, and the draft generalizes it to general covariance (an extension, not a misstatement).

**3. Earlier results.**
- ABP §4: n^{1/3} lower bound for the planar simple walk, n^{c_d} in general.
- ABMP Thm 1.7: dimension ≥ 1/3 in the plane; upper bound 1/2 from ABMP Cor. 1.4 / Balka–Peres Thm 1.2.
- ABMP p.2 only remarks that "related results in the discrete setting … can be found in [ABP]". No equivalence between the two exponents is stated.
- OpenAlex citers of ABMP (7) and of Balka–Peres (6), all OPENED as a list:
  - Héra–Keleti–Máthé, *A Fubini-type theorem for Hausdorff dimension*
  - Buczolich, *Monotone and convex restrictions of continuous functions* (generic continuous functions)
  - Buczolich, *Upper Minkowski dimension estimates for convex restrictions*
  - Balka–Peres, *Uniform dimension results for fBm*
  - Buczolich–Maga–Vértesy
  - Maga thesis
  - Bishop–Peres book
  - Santambrogio (unrelated)

  From titles and abstracts, none addresses multidimensional monotone Brownian restrictions or walk exponents (content of the Bishop–Peres book on this point is UNVERIFIED).
- WebSearch (extended) also found nothing answering Q1.8/Q1.10.
- Inference: existence of the walk exponent, its identification with the Brownian dimension, attainment, and γ(I_d) → 0 (which answers the v3 "C_d → 0" sub-question) all appear new.

**4. Method.** Supermultiplicative block concatenation, FCLT transfer, KMT/Zaitsev coupling and mass-distribution trees. Each ingredient is standard, but the combination and the gap lemma are specific to this problem.

**Verdict: NEW, CLOSE PRIOR ART.** Confidence medium. Coverage of the general-cone extension is weaker.

---

## R008 — `research/early/walks/planar-upper.md` (LEAD)

**1. Claim.** There is an absolute η > 0 such that a.s. every E ⊂ [0,1] on which planar BM is coordinatewise nondecreasing has upper Minkowski dimension ≤ 1/2 − η. Hence γ(I_2) < 1/2, and γ_K(Σ) < 1/2 for every cone and covariance. No numerical η is given. Together with `planar-lower.md` (not in this bundle), 1/3 < γ(I_2) < 1/2.

**2. Source.**
- ABMP Q1.8: "What is the supremum …"; the abstract says "It remains open whether 1/3 is best possible".
- Balka–Peres Q1.10.

Both OPENED.

Attribution nit: the draft calls 1/2 "the elementary one-coordinate bound in [Balka and Peres, Question 1.10]". The bound is Balka–Peres **Theorem 1.2** (Hausdorff) and ABMP **Corollary 1.4** (upper Minkowski, which is the dimension used in the draft). Question 1.10 is where the problem is posed. The draft's ABMP citation (Q1.8) is fine.

**3. Earlier results.** Only the trivial 1/2 (BP Thm 1.2; ABMP Cor 1.4) and the lower bound 1/3 (ABMP Thm 1.7). Citation searches (OpenAlex citers of both papers), arXiv abstract searches ("monotone/non-decreasing" + "Brownian" + "Hausdorff"; "restrictions" + "Brownian" + "dimension"), WebSearch, and Zenodo title and description searches found no strict improvement. The ordered-segment non-tracing lemma is classical-flavored (annulus hitting estimates); the multiscale counting is new.

**4. Method.** Non-routine: it uses multiscale lineage regularity, a "bend or gap" Lipschitz-graph counting lemma, and Borel–Cantelli.

**Verdict: NEW.** Confidence medium. A negative search cannot rule out an unpublished or unindexed improvement; this is a natural target for Balka or Máthé.

---

## R010 — `research/early/walks/fine.md` (secondary)

**Claim.** E L_n ≤ √n (log n)^{3/4} (log log n)^{O(1)} for centered finite-variance laws with a density whose unit-interval essential suprema are summable. This gives L_n/(√n log n) → 0, contradicting the conjectured (1/e)√n ln n of Mendonça (2016/17) and the restatement in Mendonça–Schawe–Hartmann 2020.

**Source.** Mendonça's numerical conjecture (abstract OPENED; the Eq. (10)/(11) and Table 2 details are UNVERIFIED by me).

**Prior art.** ABP upper n^{1/2+o(1)}. No rigorous refutation of Mendonça's conjecture found; its citers are all numerical.

**Verdict: NEW** (as a component of R009). Confidence medium.

---

## R013 — `research/early/ultra/limit.md` (secondary)

**Claim.** In the recursive separable model with sign bias p ∈ (0,1) (p = 1/2 is the Pemantle–Peres ultra-fat-tailed walk), n^{−β} L_n → D_p in distribution and in all moments, with D_p positive and nonconstant. Hence E L_n ~ (E D_p) n^β. The constant is not identified.

**Prior art.**
- ABBDS 2025 prove a.s. convergence of LIS/n^α for the *Brownian* separable permuton, a different model. On p.8 they say their ideas "could be adapted" to the recursive separable model (OPENED).
- Féray–Rivera-Lopez construct the model but have no LIS results (OPENED).
- Pemantle–Peres give the recursion and NBU.

**Verdict: NEW, CLOSE PRIOR ART** (the ABBDS method is a neighbour, and ABBDS flagged this case). Confidence medium.

---

## R056 — `research/early/ultra/ultra.md` (secondary)

**Claim.** For the ultra-fat-tailed walk (and any bias p), the exponent β exists and E L(n) ≍ n^β, with 5/7 < β ≤ √(73/24) − 1 < 0.745. An interval computation gives 0.7155 ≤ β ≤ 0.7160.

**Source.** Pemantle–Peres §7 p.10: "One natural question is to prove that the exponent … exists" (OPENED). It is a question, not a conjecture, and the repository words it correctly. Their bounds 0.690/0.815 are confirmed from the abstract.

**Prior art.**
- Mendonça 2020: numerical ≈ 0.716 (OPENED). This agrees with the claimed bracket and supports it. It is numerical only.
- No rigorous existence proof or improved bounds found (OpenAlex citers of Pemantle–Peres: 6, all numerical; arXiv "recursive separable" search; Zenodo).

**Verdict: NEW, CLOSE PRIOR ART** (Pemantle–Peres's recursion and NBU machinery are the base). Confidence medium.

---

## R098 — `research/early/walks/oscillation.md` (secondary, light pass)

**Claim.**
- On a dense G_δ of centered laws on [−1,1] (atomless, with singular convolution powers), the subsequential limits of log(L_n/√n)/log log n fill [0, 3/2] a.s. and in mean, for strict and weak order.
- The same holds for a dense G_δ of irrational Bernoulli parameters.

**Prior art.**
- Nothing found on genericity or oscillation of LIS exponents for walks.
- Francis–Winkler (cited) concern a different notion.
- The Baire-category scheme is standard. Novelty depends entirely on the two extreme cases (R009 lattice 3/2; the trivial lower 0).

**Verdict: NEW.** Confidence medium-low because of the light search.

---

## Searches run

- **arXiv API** (abstract searches, sorted by date):
  - "increasing subsequence" + "random walk"; "increasing subsequences" + "random walks"
  - "Brownian motion" + "non-decreasing" + "Hausdorff dimension"; monotone + Brownian + restriction; monotone + Brownian + Hausdorff + dimension
  - "longest increasing" + Brownian + walk; increasing + "random walk" + logarithmic + subsequence
  - restrictions + Brownian + dimension; "recursive separable"; "separable permuton" + increasing
  - id lookups of all cited papers
- **OpenAlex citation lists** (works citing): ABP (14), ABMP (7), Balka–Peres CR (6), Pemantle–Peres (6), Mendonça 2017 (7), Mendonça–Schawe–Hartmann (6).
- **WebSearch** (extended/standard): ABP question solved; polylog upper bound 2024–2026; planar BM non-decreasing dimension improvement; Q1.8/Q1.10 answered; MathOverflow LIS simple walk.
- **Zenodo API:**
  - Phrase and title/description searches ("increasing subsequence(s)", "ultra-fat", "recursive separable", "Balka", "Pemantle AND Peres", "coordinatewise nondecreasing", etc.).
  - A title listing of about 4,600 December 2026 records by Z. He. The API caps results, so some date windows were truncated at 1,500.
  - Titles in that listing relevant to the bundle are only those already cited by the repository, plus 24765769 (iid discrete-law LIS, not walks), 24871418 / 24959113 / 25038079 (butterfly / wreath permutation LIS) and 25067285 (Brownian separable products). None overlaps.
- **Local:** grep of `repos/solved/` and `repos/kiwi-main/` (catalog.tsv, results, partials). No overlap.

## Limits of this check

- I could not search Google Scholar, and Semantic Scholar is rate-limited. OpenAlex citation coverage of 2026 preprints and theses is incomplete.
- Zenodo search syntax is unreliable for boolean title queries, and author listings were capped.
- I did not open the full text of the Mendonça papers or the Bishop–Peres book.
- No search can exclude an unindexed thesis or a result buried inside a paper on a related topic. Of the bundle's topics, coordinatewise monotone Brownian restrictions is the one most likely to have quiet folklore progress.
- I did not assess correctness. In particular, I did not test whether the claimed log exponent 3/2 for the simple walk is consistent with the numerical √n log n fits (see the note under R009).
