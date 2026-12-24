# Novelty audit: bundle "ehrhart"

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Audit date: 12 December 2026. This audit checks novelty only; it does not check the proofs.

## Summary

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| Wave 3.7 (every period sequence (p_0,...,p_{d-1},1) has a convex realisation) | **KNOWN**: the same theorem appeared independently and concurrently in Z. He, Zenodo 10.5281/zenodo.25038504, 10 Dec 2026. Cases d <= 2 were already known in 2015/2020. | high on the overlap; low on priority | He 2026 (Zenodo); McAllister–Moriarity 2015, Thm 1.4 (d=2); McAllister 2020, Thm 1.1 (convex (p_0,p_1,1,...,1)) and Thm 1.2 (nonconvex, all sequences) | He's Theorem 1 states exactly the Wave 3.7 theorem. The record is timestamped 08:01 UTC on 10 Dec 2026. The repository says it released 35 minutes earlier, but I could not verify that. Neither side came first in any meaningful sense. |
| R001 (prescribing coefficient fluctuations up to a common scale, with exact face indices and central symmetry) | **NEW, CLOSE PRIOR ART** | medium-low | He 2026 (implicit minimal-index period case, as the draft itself concedes); Beck–Sam–Woods 2008 (indices plus tight McMullen bounds); McMullen's bound; Machado–Robins facet formula | I found no work that prescribes the periodic parts (rather than only their periods) together with the indices. The corollary on periods given indices goes beyond He only where the indices are not minimal. |

## Wave 3.7: every period sequence has a convex realisation (LEAD)

Statement file: results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md

### 1. Claim
For every d >= 1 and every tuple of positive integers (p_0,...,p_{d-1}), there is a full-dimensional convex rational d-polytope whose Ehrhart coefficient functions c_0,...,c_d have minimum periods exactly (p_0,...,p_{d-1},1).
- The method uses rational-apex caps, a wedge lift, moment-matched packages, a smooth-corner cut for p_{d-1}, and a convex grafting lemma.
- The file says explicitly that this is not a classification of Ehrhart quasi-polynomials, and it does not treat lower-dimensional polytopes.

### 2. Source problem
- **McAllister–Rochais, "Periods of Ehrhart coefficients of rational polytopes"**, Electron. J. Combin. 25(1) (2018) #P1.64, doi:10.37236/6059.
  - The paper was also posted to arXiv late, as arXiv:2601.22992 on 30 Jan 2026; the posting carries the EJC journal reference and the manuscript is dated 31 Jan 2018. **OPENED** (arXiv PDF).
  - On p. 2: "Our question is thus: What are the possible period sequences of rational polytopes?" Polytopes are convex by default (footnote 1), and nonconvex balls are handled separately.
  - It is posed as a question, not a conjecture. The repository describes it accurately.
- The same question appears earlier, for polygons, in **McAllister–Moriarity**, "Ehrhart quasi-period collapse in rational polygons", arXiv:1509.03680 (2015). **OPENED.** It asks "What are the possible period sequences (s_0,s_1,s_2)?" and answers it.
- It is restated in **McAllister**, "Rational polytopes with Ehrhart coefficients of arbitrary period", arXiv:2002.03257 (2020). **OPENED.** A ScienceDirect version exists (J. Comput. Appl. Math., pii S0377042720304465; **UNVERIFIED**, search snippet only). The repository cites only the arXiv version.
- Background on period collapse:
  - **Beck–Sam–Woods**, "Maximal periods of (Ehrhart) quasi-polynomials", JCTA 115 (2008) 517–525, arXiv:math/0702242. **OPENED.** Their §6 says that the extent of period collapse is "still a mystery to us"; this is not a formal question.
  - **McAllister–Woods**, arXiv:math/0310255 (2003/2005). **OPENED**, abstract only.
  - **Fernandes–de Pina–Ramírez Alfonsín–Robins**, "On the period collapse of a family of Ehrhart quasi-polynomials", arXiv:2104.11025 (2021). **OPENED**, abstract only. It concerns the quasi-period of Liu–Osserman polytopes of {1,3}-graphs, which is 1, 2 or 4, so it has no bearing on period sequences.

### 3. Prior and concurrent results
All of the earlier results below are cited correctly by the repository, except that it does not credit McAllister–Moriarity for d=2.

- **d = 1**: trivial.
- **d = 2**: McAllister–Moriarity 2015, Theorem 1.4: "Given positive integers r and s, there exists a polygon P with period sequence (r, s, 1)." **OPENED.** So the d=2 case of Wave 3.7 has been known since 2015. The repository does not credit this paper for d=2.
- **Divisor chains**: Beck–Sam–Woods 2008 realise p_{d-1} | ... | p_0 convexly. This is attributed via MR Theorem 1.2. **OPENED.**
- **McAllister–Rochais 2018**:
  - Theorem 1.3: convex (1,p,1,...,1).
  - Theorem 1.4: nonconvex (1,...,1,p,1) for 3 <= n <= 11 or n = 13, via ideal Prouhet–Tarry–Escott solutions.
  - **OPENED.** MR did **not** realise all sequences, convex or not.
- **McAllister 2020**:
  - Theorem 1.1: convex (p_0,p_1,1,...,1), by gluing the BSW and MR constructions.
  - Theorem 1.2: **every** (p_0,...,p_{n-1},1) is realised by a not-necessarily-convex polytopal ball, in every dimension, using Liu's cyclic-polytope theorem.
  - **OPENED.**
  - So the answer to the specific question is: all period sequences were realised for nonconvex polytopes in 2020 (McAllister alone, not McAllister–Rochais). Convexly, all sequences were known only in d <= 2, together with the patterns (p_0,p_1,1,...,1), (1,p,1,...,1) and divisor chains.
- **Concurrent: Zixuan He (University of Glasgow), "Every Ehrhart coefficient-period sequence has a convex realisation"**
  - Zenodo, DOI 10.5281/zenodo.25038504 (concept DOI 10.5281/zenodo.25038503), version 1.0.
  - Created 2026-12-10T08:01:57Z.
  - **OPENED**: DataCite metadata and the full abstract. The PDF was **not** opened because Zenodo returned 403 to this machine. It is not on arXiv; my arXiv searches found no copy.
  - Its Theorem (per the abstract): for every n >= 1 and all positive p_0,...,p_{n-1} there is a full-dimensional convex rational polytope in R^n with exact minimum coefficient periods (p_0,...,p_{n-1},1).
  - **This is the same statement as Wave 3.7, neither stronger nor weaker.**
  - He also gives a closed-form family that isolates a period in the penultimate coefficient (cube times triangle T_p with an interval J_p), addressing MR Theorem 1.4 convexly.
  - Method: one piece per nontrivial period, built from a lattice-preserving piecewise shear, a rational "shadow" whose fluctuation sits in the constant term, and i coordinate lattice segments that move the fluctuation to degree i (cf. He, "Exact lattice counts for a compact convex set plus integral segments", Zenodo 10.5281/zenodo.25029500, created 2026-12-10T02:10Z, **OPENED** abstract). The pieces are then assembled convexly by unimodular placements under an integral hull, with a polynomial correction.
  - This differs from the Wave 3.7 construction, but both follow the same high-level plan: one periodic local piece per degree, glued convexly with polynomial error.

**Which came first.** I could not establish a clear order.
- He's record was created 2026-12-10 08:01:57 UTC (DataCite).
- The repository's review notes (kiwi-main/review/ZENODO-OVERLAPS.md, line 19) say the collection's "initial public-release snapshot is timestamped 10 December 2026, 07:26 UTC", which is 35 minutes earlier. The same notes say this time "is not evidence of when the repository first became readable".
- The proof file's header "Private proof draft | 5 December 2026" is self-reported.
- Both local clones are **shallow** (`git rev-parse --is-shallow-repository` = true). The oldest commit available in kiwi-main is 75aa8a0 (2026-12-11 08:09 +0100), so I could not check either the 07:26 UTC release time or the 5 December drafting date from git.
- For the other entries of this collection that have a record by the same author, see `review/ZENODO-OVERLAPS.md`.

**Inference.** For an outside reader the theorem now exists in two independent, unrefereed public sources posted on the same day. From what I could check, neither record can be dated ahead of the other with confidence. The repository's current wording ("same theorem in He ... after this collection's public release, by another construction") is fair as far as I can verify, but "after" rests on an unverified 35-minute margin.

### 4. Is the method standard?
The tools are standard in this area:
- unimodular gluing along integral facets (already used in McAllister 2020, Theorem 1.1);
- Bernoulli/Faulhaber computations of fluctuations;
- Brion's theorem.

The difficulty was keeping the result convex. No earlier paper found does this in general, so the result is not a routine consequence of published work before 10 Dec 2026. Two independent solutions on the same day suggest the problem was within reach.

### Searches run
- arXiv API:
  - au:McAllister_T;
  - all:"period collapse";
  - abs:Ehrhart AND abs:"period sequence";
  - abs:Ehrhart AND quasi-polynomial AND periods AND coefficient;
  - au:Robins AND au:Ramirez;
  - abs:Ehrhart AND index AND period;
  - abs:"coefficient functions";
  - abs:McMullen AND Ehrhart AND periods;
  - the id_list lookups behind every arXiv id cited above.
- DataCite API (covers Zenodo and arXiv DOIs):
  - Ehrhart AND (period OR quasipolynomial), all dates (184 hits, scanned);
  - Ehrhart, created Nov–Dec 2026 (223 hits, top 100 scanned);
  - He, Zixuan AND (period OR index OR quasipolynomial).
- WebSearch (extended) for convex arbitrary period sequences and for "2601.22992". This found He's Zenodo record and a lefttosolve GitHub issue about formalising MR Theorem 1.3; neither changes the picture.
- Competing collection (repos/solved): grep for Ehrhart, McAllister, "period sequence" and quasi-polynomial. **No overlap**: its Ehrhart entries concern Ferroni–Higashitani and HKM, and its period entries concern unrelated questions.

### Limits
- I could not open He's PDF (Zenodo 403), so the comparison rests on his full abstract.
- I could not verify the repository's release time.
- Lower-dimensional polytopes are outside both statements.

### Flags
- **Missing attribution**: the d=2 case is McAllister–Moriarity 2015, Theorem 1.4. It is not cited in the Wave 3.7 credit line.
- The repository's attributions to MR (Theorems 1.3, 1.4) and McAllister 2020 (Theorems 1.1, 1.2) are **correct**. Calling MR's sentence a "question" is accurate.
- No overlap with the competing collection.

## R001: Prescribing Ehrhart coefficient fluctuations and face indices together (LEAD)

Statement file: research/ehrhart/PROOF.md. It was added in commit ae0ccce, 2026-12-12 11:25 +0100.

### 1. Claim
Fix d >= 2 and indices 1 = m_d | m_{d-1} | ... | m_0. Write f_i = c_i − c_i(0). Rational functions g_0,...,g_{d-1} arise as f_i = N·g_i for some convex rational P with exactly these i-indices and some single positive integer N **if and only if** both of the following hold:
- for i <= d−2, g_i is m_i-periodic with g_i(0) = 0;
- g_{d-1}(k) = −Σ_{r=1}^{m-1} a_r {rk/m}, where m = m_{d-1}, the a_r are nonnegative rationals, and the denominators of r/m with a_r > 0 have lcm m.

The other claims:
- P can additionally be taken centrally symmetric.
- What stays open, as stated in the file: the polynomial part (the values c_i(0)) and the least achievable scale N.
- Corollary: for given indices, the attainable least periods are exactly p_{d-1} = m_{d-1} and arbitrary p_i | m_i for i <= d−2. In particular, minimal indices m_i = lcm_{j>=i} p_j can be attained together with any period sequence.

### 2. Source problem
There is no posed problem with this exact statement. The file cites three sources:
- **Beck–Sam–Woods §6, first paragraph.** **OPENED.** It says period collapse can happen for coefficients other than the top two (McAllister–Woods), "however, it is still a mystery to us to what extent." The draft's phrase "resolves the extent of simultaneous period collapse in the sense of the first paragraph of BSW §6" is a defensible reading of that sentence. It slightly overstates it, since BSW posed no precise question.
- **McAllister–Moriarity 2015, p. 2**, on determining all coefficient functions. **OPENED.** They say "Determining all possible coefficient functions c_{P,i} seems out of reach at this time."
- **MR 2018** (the general characterisation problem). **OPENED.**

R001 addresses a weakened form of that characterisation problem: the periodic parts, modulo constants and a common scale.

### 3. Prior results
- **Necessity is classical.**
  - McMullen's bound p_i | m_i (McMullen 1978, as quoted in MR Theorem 1.1; **OPENED** via MR).
  - The degree-(d−1) facet formula f_{d-1}(k) = −Σ_F vol*(F){k b_F}. The draft cites Machado–Robins, arXiv:1912.08017, Theorem 6.3. **OPENED** abstract only, which confirms local formulas for the codimension-one and codimension-two quasi-coefficients. I did not check the theorem number.
  - Beck–Sam–Woods 2008, Theorem 3: c_{d-1} always has period equal to the (d−1)-index. **OPENED.** BSW also realise every index chain with all McMullen bounds tight.
- **Sufficiency of the minimal-index period corollary.** The draft itself concedes this is implicit in He's construction (Zenodo 25038504, §§3–5), and the repository's PRIOR-WORK.md says the same. I could not open He's PDF to confirm the index argument (**UNVERIFIED**). His abstract does not mention indices.
- **Earlier dimension-2 work.**
  - McAllister 2009, "Coefficient functions of the Ehrhart quasi-polynomials of rational polygons", arXiv:0906.0674 (**OPENED**, abstract).
  - McAllister–Moriarity 2015 (**OPENED**).
  - Both treat polygon periods and pseudo-integral polygons. They do not prescribe fluctuation values.
  - Bohnert 2024, arXiv:2405.13404 (**OPENED**, abstract): classification for half-integral polygons with period collapse; a different question.
  - Herrmann (cited in MR, footnote 2; **UNVERIFIED**): characterises Ehrhart quasi-polynomials of half-integral nonconvex polygons. This is a different (exact, nonconvex, denominator-2) setting.
- **Recent preprints.** None found that prescribes fluctuation values, or that prescribes periods together with non-minimal indices:
  - Liu–Tang–Tao, arXiv:2612.08810 (Dec 2026): algorithm for the minimum period. **OPENED** abstract.
  - Fares, arXiv:2601.14090: Markov triangles. **OPENED** abstract.
  - Cao–Chen, arXiv:2605.10514: real dilations. **OPENED** abstract.
  - Zenodo record by "hiler, lando", 10.5281/zenodo.25070684 (10 Dec 2026): "detection depth" of weighted Ehrhart quasi-polynomials, about recovering periods hidden by collapse. **OPENED** abstract. Unrelated to R001.
  - He's other Ehrhart records of 10–12 Dec 2026 (GCD property, q-Ehrhart series, Reeve tetrahedra, four-polytopes, and so on): titles and abstracts scanned via DataCite, none relevant.
  - Competing collection: no overlap.

### 4. Is the method standard?
- The local building blocks reuse Wave 3.7's grafting lemma and corner cut, and add caps with Bernoulli-function fluctuations.
- The new ingredient is showing that the nonnegative cone of available fluctuations is the whole space at each exact order. The argument uses discrete Fourier coefficients equal to L(1,χ), L(2,χ) (Dirichlet nonvanishing) plus a sign argument.
- The ingredients are standard. Combining them into a full "up to scale" realisation theorem is not routine, though a specialist who knows Wave 3.7 or He's construction would find it a natural extension.

**Inference.**
- The headline "the polynomial part is left free and only a common scale is achieved" is a substantial weakening of the full characterisation problem.
- The genuinely new content compared with He and Wave 3.7 is:
  - arbitrary residue values up to scale;
  - exact non-minimal indices;
  - central symmetry.
- The period-only corollary at minimal indices is not new relative to He; the draft says so itself.

### Searches run
The same arXiv and DataCite queries as for Wave 3.7, plus:
- arXiv: abs:Ehrhart AND abs:index AND abs:period;
- arXiv: abs:quasi-polynomial AND rational AND polytope AND "prescribed";
- arXiv: "coefficient functions" AND Ehrhart;
- DataCite: He, Zixuan AND (period OR periodic OR index OR quasipolynomial).

The DataCite search returned 3,782 records, and only the newest 50 were scanned (all 12 Dec, none Ehrhart-related). He's Ehrhart records of Nov–Dec 2026 were picked up instead by the general Ehrhart query, which returned 223 records, of which I scanned the newest 100 (back to 7 Dec). Neither He-related scan is exhaustive.

### Limits
- I did not read He's PDF.
- The DataCite listing of He's records was only partly scanned.
- The draft is from today (12 Dec), so very recent Zenodo postings may not yet be indexed.
- The verdict therefore has medium-low confidence.

### Flags
- The repository's own credit to He for the minimal-index case is appropriate.
- The draft refers to McAllister–Rochais through arXiv:2601.22992 (the 2026 posting) in one place and as the 2018 EJC paper elsewhere. These are the same paper; the wording "McAllister–Rochais discuss characterizing" is fine.
- The "resolves ... BSW §6" phrasing is mildly overstated: BSW expressed puzzlement and did not pose a problem.

## Key references (all retrieved)
- Z. He, "Every Ehrhart coefficient-period sequence has a convex realisation", Zenodo 10.5281/zenodo.25038504, created 2026-12-10T08:01:57Z (DataCite).
- T. B. McAllister, H. O. Rochais, "Periods of Ehrhart coefficients of rational polytopes", EJC 25(1) (2018) P1.64; arXiv:2601.22992.
- T. B. McAllister, "Rational polytopes with Ehrhart coefficients of arbitrary period", arXiv:2002.03257 (2020).
- T. B. McAllister, M. Moriarity, "Ehrhart quasi-period collapse in rational polygons", arXiv:1509.03680 (2015).
- M. Beck, S. Sam, K. Woods, "Maximal periods of (Ehrhart) quasi-polynomials", JCTA 115 (2008); arXiv:math/0702242.
- T. B. McAllister, K. Woods, "The minimum period of the Ehrhart quasi-polynomial of a rational polytope", arXiv:math/0310255.
- C. G. Fernandes, J. C. de Pina, J. L. Ramírez Alfonsín, S. Robins, "On the period collapse of a family of Ehrhart quasi-polynomials", arXiv:2104.11025 (2021).
- F. C. Machado, S. Robins, "Coefficients of the solid angle and Ehrhart quasi-polynomials", arXiv:1912.08017.
- Z. He, "Exact lattice counts for a compact convex set plus integral segments", Zenodo 10.5281/zenodo.25029500 (2026-12-10).
- F. Liu, J. Tang, S. Tao, arXiv:2612.08810; M. Fares, arXiv:2601.14090; M. Bohnert, arXiv:2405.13404; T. B. McAllister, arXiv:0906.0674.
