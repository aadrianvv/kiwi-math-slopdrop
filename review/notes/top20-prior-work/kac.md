# Novelty audit, bundle `kac`: leading constant for P(Kac polynomial has no real root)

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Date of check: 12 December 2026. This is a novelty audit only. The proofs were not checked and are assumed correct.

## Summary

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R031 (finite Gaussian Kac, weights `σ_j = j^{α/2}(1+O(j^{-δ}))`: `P(no real root) ~ C_σ n^{-2b_α-2b_0}` with `0<C_σ<∞`) | NEW, CLOSE PRIOR ART | medium | FitzGerald–Tribe–Zaboronski 2021/22 (sharp constant for the gap of the **infinite** Gaussian power series and for the stationary sech process; only the log-exponent 3/4 for finite polynomials). Dembo–Mukherjee 2015 (exponent with `n^{o(1)}`). Schehr–Majumdar 2008 and Poplavskyi–Schehr 2018 (physics scaling forms that **predict** a pure power law without proving it). | I found no rigorous source that removes the `n^{o(1)}` factor for finite polynomials. The pure power law was predicted heuristically in physics, and the infinite-series and stationary constants are already published. |
| R033 (iid mean zero with `E a² log^γ(2+|a|) < ∞` for some γ>3, including Bernoulli: `P ~ C n^{-3/4}`; nonzero mean: `~ C n^{-3/8}`) | NEW, CLOSE PRIOR ART | medium | Dembo–Poonen–Shao–Zeitouni 2002 (log-exponent b and b/2, all moments). Ghosal–Mukherjee 2024 (log-exponent, finite variance, mean zero). Poonen–Stoll 1999 (exponent-only conjecture). | Every published iid result is at the level of `n^{-b+o(1)}`. I found no statement with a positive finite prefactor for any non-Gaussian law. |

**Answers to the two specific questions.**

(a) **Does any published source explicitly pose the question of the leading constant or pure power law for finite Kac polynomials?** I found none that poses it as an open problem. The closest items are physics predictions, which assume the answer rather than ask the question:
- **Schehr and Majumdar 2008** (arXiv:0803.4396, eqs. (51), (54), (56); OPENED). The half-line scaling forms are `P0([0,x],n) = A⁻_{d,n} n^{-θ(d)} h⁻(n(1−x))` with `lim log A⁻_{d,n}/log n = 0`. The amplitudes are therefore explicitly allowed to be subpolynomial. The paper then writes "the exact asymptotic result for the probability of no real root as `P0([−∞,∞],n) ∝ n^{−2(θ(d)+θ(2))}`" (eq. (56)). This is a proportionality claim, heuristic and based on asymptotic independence of the four intervals. It does not pose a question.
- **Poplavskyi and Schehr 2018** (arXiv:1806.11275, eq. (3); OPENED). "one can show that `q̃0(x,n)` takes the scaling form `q̃0(x,n) ∼ n^{−b} h̃(n(1−x))`, with `h̃(u) → c2`, a constant, for `u → 0`". The paper adds: "Clearly, `q0(n) ∼ [q̃0(1,n)]^4` for large n." This again implicitly predicts a pure power law with a constant, heuristically.
- **Bray, Majumdar and Schehr review 2013** (arXiv:1304.1195, §9.2, eqs. (244)–(247); OPENED). It repeats the Schehr–Majumdar scaling forms with subpolynomial amplitudes and the `∝` statements.
- **Gebert, Poplavskyi and Schehr, 2018 poster** (Brunel RMT workshop; OPENED). It concerns the **stationary** sech process, not the finite polynomial. It says Γ_T = e^{o(T)} "is enough for calculating persistence constant but we are working now on getting next order corrections to persistence probability." This is the nearest thing I found to a stated research aim, but it is not a published problem.
- The following give only exponents and pose no prefactor question: the Poonen–Stoll conjecture (§9.1), Dembo–Poonen–Shao–Zeitouni's conjecture, the open problems in Aurzada–Simon's survey (§4.2), Gebert–Poplavskyi's open problems (§7), and Mukherjee's 2025 ICERM "Future scope" slide. All OPENED.

(b) **Is the positive-prefactor statement already proved anywhere?** I found no proof for finite polynomials, Gaussian or iid. The proved constants nearby are:
- The stationary sech process: FTZ Corollary 6 at p=1/2 gives `log Pf = −κ1 L + κ2 + o(1)` with explicit κ2.
- The gap of the infinite Gaussian power series on `[−1+2ε, 1−2ε]`: FTZ §1 gives the explicit `ε^{3/8} e^{κ2}(1+o(1))`.
- For finite polynomials FTZ Proposition 5 gives only `lim log p/log n = −3/4`.
- Gebert–Poplavskyi give only `lim log p_{2n}/log n = −3/8` for rank-one truncated orthogonal matrices.
- Otte (2022) improves the Hilbert-matrix determinant error to O(1) but explicitly excludes β=1, the persistence case (abstract only).
- The same-day Matuzas preprints (12 Dec 2026) are described by the repository as giving `n^{o(1)}` precision for finite-n zero counts. I could only read their DataCite abstracts, not the PDFs, so that description is UNVERIFIED.

## R031: finite Gaussian Kac polynomials, prefactor

### 1. The claim
Statement file: `research/early/kac/PROOF.md`. Take `P_n(x)=Σ σ_j ξ_j x^j` with iid standard Gaussians, `σ_j>0`, `σ_j = j^{α/2}(1+O(j^{-δ}))`, α>−1 and δ>0. Then as n→∞ through even integers,
`P(P_n has no real root) ~ C_σ n^{-2b_α-2b_0}` with `0<C_σ<∞`.
- Here `b_α` is the persistence rate of the stationary Gaussian process with correlation `sech^{α+1}(t/2)`.
- In particular the ordinary Kac polynomial gives `~ C n^{-3/4}`.
- The file also claims constant-prefactor equivalents on `[0,1]`, `[1,∞)` and `[0,∞)`, with exponents `b_α`, `b_0` and `b_α+b_0`, valid for odd degree too.
- What stays open: arbitrary independent coefficients, general slowly varying weights, and any formula for `C_σ`.
- The draft relies on `blocks.md`, an "endpoint theorem" for Gaussian moving averages. It gives `Z_T ~ c e^{-bT}` for general positive smooth exponentially decaying kernels. That is a general stationary-prefactor statement in its own right, which I did not audit separately (see limits).

### 2. Source problem
- No numbered or explicitly posed open problem was found (see (a) above).
- The problem lineage is as follows:
  - Littlewood–Offord: `O(1/log n)`, cited in Poonen–Stoll and DPSZ.
  - Poonen–Stoll 1999, §9.1: exponent conjecture.
  - DPSZ 2002: exponent exists.
  - Schehr–Majumdar 2008: generalized Kac polynomials and heuristic proportionality (56).
  - Dembo–Mukherjee 2015: regularly varying variances.
  - Poplavskyi–Schehr 2018: b_0 = 3/16, heuristic scaling form with constant.
  - FTZ 2021/22: rigorous b_0 = 3/16 and constants for infinite and stationary objects.
- The repository's notes describe Schehr–Majumdar correctly. They say (56) predicts proportionality while (51) and (54) allow subpolynomial amplitudes; I verified this in the text. The notes do not overstate the source problem: they never call the prefactor question a conjecture of anyone.

### 3. Prior results (all OPENED unless marked)
- **Dembo, Poonen, Shao, Zeitouni**, "Random polynomials having few or no real zeros", J. Amer. Math. Soc. 15 (2002), arXiv:math/0006113, DOI 10.1090/S0894-0347-02-00386-7. Theorem 1.1: `log P_{2n+1}/log n → −b`, and `−b/2` for nonzero mean, assuming all moments. Exponent only.
- **Dembo and Mukherjee**, "No zero-crossings for random polynomials and the heat equation", Ann. Probab. 2015, arXiv:1208.2382. The abstract states probability `n^{−2b_α−2b_0+o(1)}` for regularly varying variances. This exactly matches R031's exponent, at log level.
- **Schehr and Majumdar**, "Real roots of random polynomials and zero crossing properties of diffusion equation", J. Stat. Phys. 2008, arXiv:0803.4396. Eqs. (51)–(56), quoted above. This is a heuristic prediction of the pure power law.
- **Poplavskyi and Schehr**, "Exact persistence exponent for the 2d-diffusion equation and related Kac polynomials", PRL 121, 150601 (2018), arXiv:1806.11275. It gives `θ(2)=3/16` and `q0(n) ∼ n^{−3/4}`, where "∼" is used loosely. The scaling form (3) assumes a constant `c2`. This is a physics paper, not a proof of the prefactor.
- **Gebert and Poplavskyi**, arXiv:1905.03154 (2019). Theorem 1.4 proves `lim log p^{(1)}_{2n}/log n = −3/8` for rank-one truncated orthogonal matrices. Remark 1.2(ii) says this "strongly indicates" 4θ_Kac = 3/4. Log level only.
- **Dornic**, arXiv:1810.06957 (2018): Painlevé VI derivation of 3/16 for the stationary sech kernel.
- **Dornic and Conte**, arXiv:2603.28632 (2026): the full stationary persistence distribution via Painlevé VI. The abstract concerns the stationary sech kernel only, not finite polynomials.
- **FitzGerald, Tribe, Zaboronski**, "Asymptotic expansions for a class of Fredholm Pfaffians and interacting particle systems", arXiv:2107.14504, Ann. Probab. (2022; OpenAlex lists it as cited 16 times).
  - Corollary 6 (sech kernel, p=1/2) gives `−κ1 L + κ2 + o(1)` with explicit κ2. That is the sharp constant for the stationary process's no-zero probability.
  - The §1 example gives a sharp constant for the gap of the infinite power series.
  - Proposition 5, eqs. (17)–(21), gives only `lim log p/log n = −3/4` for finite iid polynomials, citing DPSZ for the reduction.
  - The repository's description of this paper is accurate.
- **FitzGerald, PhD thesis**, "Exactly solvable interacting particle systems", University of Warwick, DOI 10.82444/warw.33819226. The DataCite record exists (deposit dated 2026). I did not open the thesis text, so the repository's "Corollary 32, §3.7.2" pinpoint is UNVERIFIED.
- **Feldheim, Feldheim, Mukherjee**, "Persistence and ball exponents for Gaussian stationary processes", Comm. Pure Appl. Math. (2025), DOI 10.1002/cpa.22255. Abstract via OpenAlex: existence and continuity of exponents only, no prefactors.
- **Matuzas**, two Zenodo preprints dated 12 Dec 2026, both AI-assisted per their abstracts. I read the DataCite metadata and abstracts; Zenodo returned 403 for the PDFs.
  - "Smoothness and curvature of the diffusion persistence exponent" (10.5281/zenodo.25109913): derivatives of the exponent θ(d,u).
  - "From persistence to exact crossing counts in diffusion and Gaussian Kac polynomials" (10.5281/zenodo.25131036): the abstract states log-asymptotics for exactly k real roots with log n = o(k), plus a relative expansion for stationary counts near d=2.
  - The repository's specific claims (Corollary 3.1 gives a multiplicative equivalent for stationary zero counts near d=2; Theorem 5.2 and Corollary 5.3 allow `n^{o(1)}` for finite polynomials) are UNVERIFIED by me.
  - If the stationary multiplicative equivalent is as described, it is a further neighbouring stationary constant, not the finite-polynomial one.
- **Searched with no overlap found:**
  - The competing collection `repos/solved/`, grepped for Kac, persistence, Dembo, Poonen, "no real", "real zero": only unrelated real-rootedness results.
  - The older collection `repos/kiwi-main/`: no hits.

### 4. Method
- The reduction to four nearly independent end regions, the stationary sech process, and Slepian/association comparisons are standard from DPSZ and Dembo–Mukherjee.
- What a logarithmic-level argument does not give is control of the `n^{o(1)}` cross-terms: the coupling of the four boundary tests and convergence of the probability ratio. The draft does this via its endpoint theorem (`blocks.md`): conditioned noises converge to independent half-line laws, and `Z_T ~ c e^{−bT}`.
- I know of no published general theorem giving `P(min_{[0,T]} X ≥ 0) ~ c e^{−bT}` for general smooth stationary Gaussian moving averages with positive kernels. Exact constants are known for integrable kernels such as sech via Pfaffians (FTZ).
- The result therefore does not look like a routine corollary of known work. The novelty lies in the finite-n coupling and the endpoint theorem, not in the rates.
- **Inference:** someone combining FTZ-style Pfaffian asymptotics with a finite-n Pfaffian kernel for Gaussian Kac polynomials might reach the α=0 Gaussian case by integrable methods. I found no such paper.

### Searches run
- arXiv API, sorted by date:
  - abs "Kac polynomial" AND "no real"
  - abs "persistence" AND "Kac"
  - abs "random polynomial" AND "no real zeros"
  - all "random polynomials" AND "real zeros" AND persistence
  - abs persistence AND "stationary Gaussian"
  - abs "real zeros" AND persistence
  - abs sech AND persistence
  - author listings for Poplavskyi, Zaboronski and Dornic
- WebSearch (extended), 6 queries on: no-real-root probability with constant `n^{-3/4}`, prefactor, Fredholm Pfaffian at finite degree, exact asymptotics 2024–2026, and det(I−H_n) constants.
- OpenAlex lists of works citing DPSZ (72), FTZ (16) and Schehr–Majumdar (54). I scanned every 2023–2026 title in them. The only relevant new items were Ghosal–Mukherjee, Feldheim–Feldheim–Mukherjee, Dornic–Conte, Do–Nguyen–O'Rourke 2026 (arXiv:2605.26402, variance/CLT only) and the FitzGerald thesis.
- DataCite for the Matuzas and FitzGerald DOIs.

### Limits
- Zenodo PDFs were blocked (403). Semantic Scholar was not used. Google Scholar was not accessible.
- I did not open the FitzGerald thesis or the published AoP version of FTZ.
- I did not separately audit whether the general endpoint theorem in `blocks.md` (stationary prefactor for general positive kernels) is known. A specialist in Gaussian persistence, for example via Feldheim–Feldheim or Aurzada and coauthors, might know such results for special kernels.
- A negative search is not proof of novelty.

## R033: iid coefficients (log-moment), including Bernoulli; nonzero mean

### 1. The claim
Statement file: `research/early/kac-iid/PROOF.md`. Take iid real `a_j` with mean 0, variance 1 and `E a² log^γ(2+|a|) < ∞` for some γ>3. This covers any `2+δ` moment and Bernoulli/Rademacher laws, with no density needed and atoms at 0 allowed. Then for even n, `P(P_n has no real root) ~ C n^{−3/4}` with `0<C<∞`, and C depends on the law.
- With nonzero mean, variance 1 and the same log moment: `~ C n^{−3/8}`.
- Unit weights only.
- It does not cover the full normal domain of attraction.
- It gives no formula for C.
- It uses the R031 endpoint theorem and the known b=3/16.

### 2. Source problem
- **Poonen and Stoll**, "The Cassels–Tate pairing on polarized abelian varieties", Ann. of Math. 150 (1999), arXiv:math/9911267, §9.1, pp. 1127–1128 (OPENED). They define `q_n` for uniform `[−1,1]` coefficients and conjecture "there exists α > 0 such that `q_n = n^{−α+o(1)}`, and α is unchanged" for any X with mean zero, `P(X≠0)>0` and X in the normal domain of attraction. This is exponent-only.
- The repository's description is accurate, including `s_{g,∞} = q_{2g+2}/2` for even g.
- DPSZ also state a conjecture: the exponent holds under the domain-of-attraction assumption (p. 2). It is exponent-only too.
- No source poses the iid prefactor question.

### 3. Prior results
- **DPSZ 2002**, Theorem 1.1 a) and b), OPENED: `log P/log n → −b` (mean zero) and `−b/2` (nonzero mean), with finite moments of all orders. This proves the exponents 3/4 and 3/8 of R033 once b=3/4 is known (FTZ Prop. 5 and the Remark after it).
- **Ghosal and Mukherjee**, "Universality of Persistence of Random Polynomials", arXiv:2410.20714 (2024), OPENED. Theorem 1.1: `lim −log p^{(α)}_{2n}/log n = 2b_α+2b_0` for `a_i = R(i)ξ_i`, ξ iid with mean 0 and variance 1. The abstract's "asymptotically `n^{−2(b_α+b_0)}`" is a log-level statement, as the repository notes correctly say. It covers mean zero only.
- **FTZ Proposition 5**, OPENED: only the log-exponent 3/4 for iid coefficients.
- I found no non-Gaussian prefactor result anywhere. For Bernoulli coefficients nothing beyond the log level appeared.
- The competing collection (`repos/solved/`) has no overlap.

### 4. Method
- Coupling to Gaussians in dyadic blocks (KMT/Berry–Esseen quantile coupling) is standard and goes back to DPSZ.
- The new ingredients are control of the conditional law under survival conditioning (deletion and local domination estimates) and an explicit positivity construction for atomic laws.
- The novelty depends entirely on the finite-n prefactor machinery of R031. Given R031, R033 would still be regarded as a nontrivial extension rather than a routine corollary: conditioning on survival interacts with the coupling errors. That is my inference.

### Searches run
The same searches as for R031, plus OpenAlex works citing DPSZ, scanned for non-Gaussian refinements. None found beyond Ghosal–Mukherjee.

### Limits
The same as for R031. I did not check the conference talks of Ghosal or Mukherjee beyond the ICERM 2025 slides, which list only exponent questions as "Future scope".

## Flags on the repository's notes
- **Attributions checked and accurate:**
  - DPSZ Theorem 1.1
  - Dembo–Mukherjee Theorem 1.3 (abstract level)
  - Schehr–Majumdar (51)–(56)
  - Poonen–Stoll §9.1
  - Ghosal–Mukherjee Theorem 1.1 (log level)
  - FTZ §3.1, (17)–(21) and Proposition 5
  - Poplavskyi–Schehr (the 3/16 identification)
- **Missing from the notes, though not damaging:**
  - Gebert–Poplavskyi arXiv:1905.03154: rigorous log-level 3/8 for truncated orthogonal matrices, and the remark linking it to Kac.
  - The Gebert–Poplavskyi–Schehr 2018 poster: a stated intention to get next-order corrections for the stationary sech process.
  - Poplavskyi–Schehr eq. (3), which already writes the finite-n scaling form with a constant `c2`. This is a physics prediction of the R031 statement for α=0 and should be credited alongside Schehr–Majumdar (56).
  - Dornic 2018 and Dornic–Conte 2026 (stationary Painlevé VI).
  - Feldheim–Feldheim–Mukherjee CPAM 2025.
- **Unverifiable here:** the FitzGerald thesis pinpoint and the Matuzas theorem numbers.
- **Description of the source problem:** not overstated. The notes call the prefactor question a strengthening of the Poonen–Stoll prediction, not a posed conjecture.
- **Overlap with the competing collection:** none found.
