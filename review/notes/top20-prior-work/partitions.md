# Novelty audit: bundle "partitions"

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Audit date: 12 December 2026. Scope is novelty only; proofs were not checked and are assumed correct.

Statement files (read-only):
- `research/early/partitions/PROOF.md` (exponent theorem) together with `research/early/partitions/equivalent.md` (the "leading constants" strengthening). Together these are the LEAD result R007.
- `research/early/partitions/kostka.md` (secondary R086).

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R007 (graphical / dominance rates) | NEW, CLOSE PRIOR ART | medium | Melczer–Michelen–Mukherjee, IMRN 2021 (arXiv:2003.12872): polynomial upper bounds n^-0.0033 for both rates, obtained by comparing to a Brownian functional and a Gaussian process; Erdős–Richmond 1993 lower bound p(2n) ≥ c n^-1/2 | No paper or preprint found that identifies the exponent of p(n) or r(n), gives a matching lower bound, or gives asymptotic equivalents. Pak–Robichaux (2025) still say the bounds "remain far apart". The method sharpens MMM's Gaussian-process comparison. |
| R086 (positive Kostka numbers) | NEW | medium (lighter pass) | MMM Question 17 (the source, an open-ended question). No later work on it found. | No result on the typical size of K_{λ,μ} given K_{λ,μ}>0 for uniform partitions was found. The claim gives the scale n^{7/8} of log K and leaves the limit law open. |

Key findings:
1. MMM's open problems exist as cited (OPENED). Problem 15 asks whether p(2n) = n^{-α+o(1)} and for the value of α. Problem 16 asks the same for comparability, with a typo: its display reads p(n) where r(n) is meant. The repository notes and corrects this typo, correctly. These are questions, not conjectures. The repository gives the exponent only as a Gaussian persistence constant θ, with bounds 1/(4√3) ≤ θ ≤ 1/4. It does not give a closed form, so "what is α equal to?" is answered only in this characterised sense. Its own wording ("without claiming a closed form") is accurate.
2. No overlap was found in the 2020–2026 literature. Every work that cites MMM, found through OpenAlex, was checked: BDGJS 2025, Jain–Kwan–Michelen 2026, Christo–Michelen 2026, Pak–Robichaux 2025 and Wang 2023. None proves an exponent or a lower bound of matching order. BDGJS (Trans. AMS 2025) explicitly lists the asymptotics of graphical partitions of N as open. Pak–Robichaux (Algebraic Combinatorics 2025) write that "the lower and upper bounds remain far apart" for P[λ ◁ μ].
3. There is no overlap with the competing collection (`solved/`) or with `kiwi-main` (its only nearby item is a separate weighted-dice graphicality algorithm). The repository's attributions are essentially correct, with minor imprecisions listed below.

---

## R007: graphical partitions and dominance comparability (LEAD)

### 1. The claim
Let p(n) be the probability that a uniform partition of n is graphical, and r(n) the probability that two independent uniform partitions of n are comparable in dominance order. Let θ be the persistence exponent of the centred stationary Gaussian process with covariance R(t) = (1+|t|/2)e^{-|t|/2}. This is a Matérn-3/2-type covariance in the time variable t/2 (an observation of this audit, not of the repository).
- `PROOF.md` claims 0 < θ < ∞, p(2n) = n^{-θ/2+o(1)} and r(n) = n^{-θ+o(1)}, with explicit bounds 1/(4√3) ≤ θ ≤ 1/4. Those bounds come from Slepian's inequality against the Lamperti transform of integrated Brownian motion, whose exponent of 1/4 is cited from Aurzada–Kilian.
- `equivalent.md` strengthens this to p(n) ~ C_g n^{-θ/2} for even n and r(n) ~ C_d n^{-θ}, with 0 < C_g, C_d < ∞. It also claims that the probability that λ is dominated by its conjugate is ~ C_g n^{-θ/2}, with the same constant, for all n. The constants are not evaluated, and no closed form for θ is claimed.

### 2. Source problem
- **Pittel**, "Asymptotic joint distribution of the extremities of a random Young diagram and enumeration of graphical partitions", arXiv:1603.00923, published in Adv. Math. 330 (2018) 280–306, DOI 10.1016/j.aim.2018.03.013 (OPENED, arXiv v1, pp. 1–3). On p. 3 he writes that his 1999 solution "left open a fundamental question about the actual convergence rates for both Macdonald's and Wilf's probabilities". He proves the upper bound exp(-0.11 log n / log log n), and asks whether that form with a constant near 0.25 is an asymptotic formula. He also notes that the same bound applies to P(λ ⪰ λ′), the conjugate-domination event that also appears in `equivalent.md`.
- **Melczer, Michelen, Mukherjee (MMM)**, "Asymptotic bounds on graphical partitions and partition comparability", arXiv:2003.12872, published in IMRN 2021(4) 2842–2860, DOI 10.1093/imrn/rnaa251 (OPENED, full text). Problem 15 asks whether p(2n) = n^{-α+o(1)} and what α is. Problem 16 asks the same for r(n); its display misprints p(n) for r(n). Both are phrased as questions.
- Earlier history (OPENED through Pittel's and MMM's introductions only): Macdonald (1979; Pittel calls it a question, MMM call it a conjecture), Wilf's 1982 conjecture, and Pittel, "Confirming two conjectures about the integer partitions", JCTA 88 (1999) 123–135, DOI 10.1006/jcta.1999.2986 (Crossref metadata OPENED), which proves p(n), r(n) → 0.

### 3. Best earlier results
- **Erdős–Richmond**, "On graphical partitions", Combinatorica 13 (1993) 57–63, DOI 10.1007/BF01202789 (metadata OPENED; content UNVERIFIED, as described by MMM and BDGJS): p(2n) ≥ c n^{-1/2}.
- **Pittel 2018** (OPENED): max(p, r) ≤ exp(-0.11 log n / log log n).
- **MMM 2021** (OPENED): p(n), r(n) ≤ C n^{-0.003297…}. Their method has several parts:
  - Pittel's local limit theorem for the first n^{1/4-ε} rows and columns (exponential variables);
  - the Erdős–Gallai criterion;
  - KMT coupling to Brownian motion;
  - an analysis of the Gaussian process Z_n = Σ_{k≤n} B_k/k (their Lemma 11 gives its covariance), with a Li–Shao bound in place of an exact persistence exponent.

  The repository's process G is essentially a continuum, log-time (Lamperti) normalisation of this kind of process, so the framework is MMM's. What the repository adds is:
  - the full logarithmic range (using Durfee-square coordinates and Boltzmann sampling instead of Pittel's n^{1/4} window);
  - a matching lower bound;
  - identification of the exponent as a persistence exponent;
  - in `equivalent.md`, asymptotic constants.
- **Balister–Donderwinkel–Groenland–Johnston–Scott**, "Counting graphic sequences via integrated random walks", arXiv:2301.07022, published in Trans. AMS 2025, DOI 10.1090/tran/9403 (OPENED, full-text grep). This concerns a different model: a fixed number of vertices and a varying degree sum, giving G(n) ~ c 4^n n^{-3/4}. In its introduction and concluding section it says the best upper bound for p(N) is MMM's, and lists the asymptotics of graphical partitions of N as an open direction. The repository's characterisation of this paper is correct.
- **Pak–Robichaux**, "Signed combinatorial interpretations in algebraic combinatorics", Algebraic Combinatorics 2025, DOI 10.5802/alco.413 (OPENED, preprint PDF from the author's page). Section remark: "Only recently, it was shown that P[λ ◁ μ] = n^{-Θ(1)} [MMM21], but the lower and upper bounds remain far apart." So as of 2025 the comparability exponent was regarded as open. Their "Θ(1)" phrasing slightly overstates MMM, which proves only the upper bound for r(n).
- **Jain–Kwan–Michelen**, "Entangled states are typically incomparable", arXiv:2406.03335, Comm. Math. Phys. 2026 (OPENED abstract and the relevant passage). They cite MMM and Pittel only as a methodological analogy (majorisation persistence, integrated random walks). Their model is different: Wishart spectra and uniform simplex vectors. The repository's description is correct.
- **Christo–Michelen**, "Realizability of hypergraphs and high-dimensional contingency tables with random degrees and marginals", arXiv:2408.11116, IMRN 2026 (OPENED abstract). This covers 3-uniform hypergraphs and contingency tables. It does not give rates for graphs.
- **Gilad Levy**, "On graphical partitions with restricted parts", arXiv:2510.00007 (2025) (OPENED abstract). This gives upper bounds when the parts are restricted to a prescribed set, not the unrestricted exponent.
- **Kelsey Blum**, "Bounds on the number of graphical partitions", arXiv:2103.03196 (2021) (OPENED abstract): generating-function bounds, no exponent.
- **K. Wang and T. Purvis**, "Simulating asymptotic orders of the number of graphical partitions and graphical degree sequences", CSCI 2018, DOI 10.1109/CSCI46756.2018.00037 (Crossref metadata OPENED; content UNVERIFIED): numerical only. Also K. Wang, "Improved implementation and analysis of an algorithm to count graphical partitions", CSCI 2023, DOI 10.1109/CSCI62032.2023.00074 (metadata only): computational.
- **Kopitzke–Phillippi–Scheiderer**, arXiv:2611.23536 (Nov 2026) (OPENED abstract): dominance-monotone statistics and antichains, unrelated to the comparability rate.

No source found states p(2n) = n^{-α+o(1)} for any α, a lower bound for r(n) of polynomial order, or an equivalent of the form C n^{-β}.

### 4. Is the method standard?
The ingredients are standard in probability: Boltzmann sampling with Durfee coordinates, KMT coupling, persistence exponents of stationary Gaussian processes with nonnegative correlations (existence via subadditivity or Slepian; cf. Dembo–Mukherjee arXiv:1208.2382 and Feldheim–Feldheim–Nitzan arXiv:1709.00204, titles OPENED), Harris/FKG, and local CLTs. MMM had already set up the Gaussian comparison for the upper bound. Still, getting the sharp exponent with a matching lower bound, and especially the leading constants in `equivalent.md`, needs a non-trivial new construction (handling the final block and the exact-size constraint). Experts would not see it as a routine corollary. Three steps look like natural but real extensions:
- the jump from MMM's suboptimal exponent to an identified one;
- the equality C_g for graphicality and for conjugate domination;
- the relation r(2n)/p(2n)^2 → const.

The exponent θ is not computed. The answer to "what is α?" is therefore an identification through a persistence constant, and only numerical bounds (θ/2 ∈ [0.072, 0.125]) are given. These bounds are consistent with MMM's 0.0033 and with Erdős–Richmond's 1/2.

### Flags on the repository's notes
- The citation of Pittel's p. 3 is accurate: he does ask about the actual convergence rates. He also speculates on an exp(-c log n / log log n) form, which MMM already ruled out; the repository mentions MMM's exclusion of slower rates.
- "Macdonald (1979) conjecture": Pittel calls it a question, MMM call it a conjecture. This is minor and consistent with MMM.
- The correction of the Problem 16 typo is correct.
- "Levy (2025)": the author is Gilad Levy. The citation is otherwise accurate.
- `PRIOR-WORK.md` contains no entry for this bundle; `PLACEMENTS.md` ranks it #1. The notes do not cite Pak–Robichaux 2025, which is useful independent evidence that the question was open as of 2025. Nothing they cite is mischaracterised.
- The "dominated by its conjugate" event is already named in Pittel 2018 as covered by his bound. The repository does not credit Pittel for introducing this event; this is a minor attribution point.
- Competing collection: a grep of `solved/` for Melczer, Pittel, 2003.12872, 1603.00923, "graphical partition", "dominance order" and "Kostka" turned up only unrelated items (Alexandersson's graphical-dist orientation conjecture, Macdonald/Jack polynomial items). No overlap.

### Searches run
- arXiv API: all:"graphical partitions"; abs:graphical AND partition AND random; abs:dominance AND partitions AND comparable; abs:persistence AND partitions AND graphical; abs:Macdonald AND dominance AND probability; abs:Wilf AND graphical AND conjecture.
- OpenAlex: citing works of MMM (W3013138006), Pittel 2018 (W2292418413) and Erdős–Richmond (W2017999900). Every 2020–2026 citing item was inspected.
- Crossref: DOI checks for all cited papers.
- WebSearch (extended), three queries on exponents, persistence, Problem 15 and 2025–2026 follow-ups.
- Full-text greps of MMM, Pittel v1, BDGJS, Jain–Kwan–Michelen and Pak–Robichaux.

### Limits
- Zenodo's API returned non-JSON responses from this machine, so AI-preprint deposits on Zenodo were not searched. This matters because other AI collections publish there (see `PRIOR-WORK.md`).
- Google Scholar and Semantic Scholar citation lists were not used.
- GitHub was not searched beyond the two local collections.
- Erdős–Richmond 1993 and Pittel 1999 were not opened beyond their metadata.
- A negative search does not establish priority.

---

## R086: typical size of positive Kostka numbers (secondary, lighter pass)

### 1. The claim
Let λ, μ be independent uniform partitions of n, conditioned on K_{λ,μ} > 0. Then log K_{λ,μ} / n^{7/8} is tight and bounded away from 0 in probability, and all fixed positive moments are bounded. Convergence in law is left open.

### 2. Source
MMM, Question 17 (OPENED): "What is the typical behavior of the conditioned random variable (K_{λ,μ} | K_{λ,μ} > 0)?" It is an explicitly open-ended question, not a conjecture. The repository describes it correctly and claims only to determine the scale.

### 3. Earlier results
None found on this conditional typical size. Searches turned up only unrelated Kostka work:
- Kostka cones and semigroups: Burcroff, arXiv:2310.11437; Gao–Kiers–Orelowitz–Yong, arXiv:2102.00935;
- volume approximation: Narayanan–Srivastava, arXiv:2503.06459;
- weight multiplicity asymptotics for fixed stretched shapes: Huang–McSwiggen, arXiv:2305.04131;
- bounds on structure constants: Pak–Robichaux, arXiv:2002.10956; Panova, arXiv:2305.02553.

All titles were OPENED through arXiv API results. None treats random uniform λ, μ conditioned on positivity. The result depends on R007's `equivalent.md` for the conditioned-law estimates.

### 4. Method
The upper bound uses a weighted-cost counting argument; the lower bound uses block balancing together with Schur weight monotonicity and the Weyl dimension formula. These are standard tools. The n^{7/8} scale, which comes from balancing blocks of length n^{3/8} against a surplus of order n^{3/4}, is new as far as found.

### Searches and limits
- arXiv API: abs:Kostka AND asymptotic; abs:"Kostka numbers" AND typical; abs:"positive Kostka".
- One extended WebSearch for conditioned or typical Kostka numbers.
- OpenAlex citing works of MMM (none address Question 17).
- Zenodo could not be queried.
- This was a lighter pass, so confidence is medium.
