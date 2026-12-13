# Novelty audit, bundle `fbm`: persistence of fractional Brownian motion (fBM) and integrated fBM (IFBM)

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Audit date: 12 December 2026. Scope: novelty only. I assumed every proof is correct and did not check any of them.
Statement files are under `research/early/fractional/`.

Markers: OPENED means I read the abstract or the relevant text myself. UNVERIFIED means I am going only on a search snippet, a secondary description, or memory.

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R024 (IFBM.md): strict asymmetry θ(H) > θ(1−H) for H<1/2, local strict decrease near 1/2, which refutes θ = H(1−H) | NEW, CLOSE PRIOR ART | medium | Molchan, arXiv:2509.10265 (v1 Sep 2025 to v12 Nov 2026); Molchan, arXiv:1806.04949 (2018), Prop. 1(a) | The non-strict inequality θ(H) ≥ θ(1−H) has been published since 2018. Molchan 2025/26 publicly says the hypothesis is "dispelled", but his argument needs *strict* monotonicity in the integration order, which he only calls a "natural assumption". I found no unconditional proof of strictness. |
| R020 (FBM.md): P(sup_{[0,T]} B_H ≤ 1) = C_H T^{−(1−H)}(1+O(T^{−δ})) for every H in (0,1) | PARTLY KNOWN | high (on what is known); medium (on novelty of the rest) | Mönch, arXiv:2607.21374 (Jul/Aug 2026), Theorem B; Aurzada–Guillotin-Plantard–Pène, arXiv:1606.00236, Thm 12 | The equivalent C_H T^{−(1−H)}(1+o(1)) for 0<H<1/2 is Mönch 2026. For H>1/2 the best published bounds I found are c T^{−(1−H)}(log T)^{−1/(2H)} ≤ p ≤ C T^{−(1−H)}. No pure-power equivalent for H>1/2 and no power-saving remainder for any H≠1/2 surfaced. |
| R028 (arcsine.md): x^{1−H}(1+O(x^δ)) laws for argmax, last zero and positive occupation | NEW, CLOSE PRIOR ART | low–medium | Molchan 1999 Thm 2 (exponent); Aurzada–Baumgarten 2013 Prop. 8 (log-factor bounds); physics scaling predictions (Sadhu–Delorme–Wiese) | Only the exponent and log-factor bounds are rigorous in what I found. The equivalent with a rate looks new but builds on R020. |
| R026 (meander.md): fBM meander limit common to killing, moving barriers and the I_T^{−p} penalization | NEW, CLOSE PRIOR ART | low | Aurzada–Buck–Kilian, arXiv:1907.07608 (penalization limit); Mönch 2026, Thm A.2 (hard-wall tangent laws, H<1/2) | Penalization limits and (for H<1/2) hard-wall local limits exist. A conditioned macroscopic meander for all H did not surface. The file also asserts an error in ABK's Theorem 2.1, which I did not check. |
| R027 (wall.md): p(x,y) ~ D_H x^α y^α with α=(1−H)/H, plus an excursion limit | NEW, CLOSE PRIOR ART | low | Zoia–Rosso–Majumdar, arXiv:0811.1951 (scaling conjecture, numerics); Wiese et al. perturbative work | The source is a physics scaling conjecture. I found no rigorous proof, but this item got only a light search. |

## The findings that matter most

1. **R024 (IFBM).** Molchan has already publicly claimed that the Molchan–Khokhlov hypothesis is refuted. The abstract of arXiv:2509.10265 (all versions to v12, 14 Nov 2026) says the identity e(α,H) = e(α+2H−1, 1−H) "dispels the long-standing hypothesis that e(2,H)=H(1−H)". In the body, however (v12, Consequence 1.4; v1 also), the conclusion is drawn *only* under "the natural assumption that the function α ↦ e(α,H) is strictly decreasing". What he proves (Statement 1.3(b)) is only "decreases".
   - The repository note `integral-prior.md` describes this correctly. But the statement file IFBM.md opens with an unqualified "We disprove the Molchan–Khokhlov conjecture" and mentions the 2025 preprint only in its last line.
   - The unconditional strict inequality, and the quantitative ±cη statement (1), did not surface anywhere else.
   - Novelty therefore rests on *strictness*, not on the idea that the hypothesis fails.
2. **R020 (fBM).** Mönch's Theorem B (arXiv:2607.21374, v1 23 Jul 2026, v2 19 Aug 2026) already gives the sharp equivalent for 0<H<1/2, with an explicit formula for C_H, but with only an o(1) error.
   - Mönch's own literature review (OPENED, pp. 2–3) states the H>1/2 state of the art as c T^{−(1−H)}(log T)^{−1/(2H)} ≤ p_H(T) ≤ C_H T^{−(1−H)} (Aurzada–Guillotin-Plantard–Pène, Thm 12).
   - So, as of these sources, no pure-power equivalent for H>1/2 is published. The H>1/2 equivalent and the power-saving remainder (for all H≠1/2) appear new.
   - The repository's own description of this (PRIOR.md, PRIOR-WORK.md) is accurate.
3. **No overlap with the competing collection.** `solved/` has no fBM, Molchan or persistence results; the only grep hits were "Thurston" matching "Hurst". The older `kiwi-main/` likewise has nothing on this topic.

---

## R024: IFBM persistence exponent is asymmetric (LEAD)

### 1. Claim (as stated in IFBM.md)
Let θ(H) be the exponent in P(∫_0^t B_H ≤ 1, 0≤t≤T) = T^{−θ(H)+o(1)}. The file claims:
- θ(H) > θ(1−H) for every 0<H<1/2;
- θ is locally Lipschitz on (0,1);
- θ is strictly decreasing near 1/2, with θ(1/2−η) ≥ 1/4 + cη and θ(1/2+η) ≤ 1/4 − cη for 0<η<η_0.

Hence θ ≠ H(1−H) at every point of a punctured neighbourhood of 1/2. The file says explicitly that the paired comparison does not show on which side of H(1−H) a general pair lies. It does not identify θ for any H≠1/2.

### 2. Source problem
- **Molchan–Khokhlov, 2002 preprint** "Small values of the maximum for the integral of fractional Brownian motion", arXiv:math/0212281 (OPENED abstract). Published in J. Stat. Phys. 114 (2004), DOI 10.1023/B:JOSS.0000012512.18060.A5 (Crossref metadata OPENED). The abstract says the data "do not reject the hypothesis" θ = H(1−H) on (0,T), and θ = 1−H on (−T,T).
- **Molchan–Khokhlov, 2003** "Unilateral small deviations for the integral of fractional Brownian motion", arXiv:math/0310413 (OPENED abstract). It gives "new computational evidence in favor of ... θ = H(1−H)", with estimates accurate to 0.01 for 0.1≤H≤0.9.
- **Molchan, 2018** arXiv:1806.04949 (OPENED, pp. 1–3) labels it "Hypothesis: θ_I = H(1−H) for (0,T)".
- **Aurzada–Kilian**, arXiv:2007.01254 (OPENED, p. 2), call it a "conjecture" and note that its symmetry is surprising.

So "conjecture" is an acceptable label. The source itself is a numerically supported hypothesis, not a claim made with a proof sketch.

### 3. Prior results (all OPENED unless marked)

**Molchan 2018, arXiv:1806.04949**
- Prop. 1(a): θ_I(H) ≥ θ_I(1−H) for 0<H<1/2 (non-strict).
- Prop. 2(a): the covariance inequality between the Lamperti-dual stationary processes. Item 4 after Prop. 2 gives θ_I(H) ≤ θ_I(1/2) = 1/4 for 1/2<H<1.
- Prop. 1(b): ½·min(H,1−H) ≤ θ_I ≤ min(H,1−H).
- IFBM.md's attribution ("Props 1(a), 2(a) gave the non-strict comparison") is correct.

**Aurzada–Kilian, arXiv:2007.01254 (v2 2022)**
- Continuity of θ_I.
- θ_I(H) ~ H as H→0 and θ_I(H) ~ 1−H as H→1, "in accordance with the conjecture".
- They summarise the known facts min(H,1−H)/2 ≤ θ_I ≤ min(H,1−H) and θ_I(1−H) ≤ θ_I(H) for H<1/2.

**Molchan, arXiv:2509.10265, "Persistence probabilities for fractionally integrated fractional Brownian noise"** (12 versions: v1 12 Sep 2025 to v12 14 Nov 2026; history OPENED; v1 and v12 PDFs OPENED)
- Proves the identity e(α,H) = e(α+2H−1, 1−H) via a spectral symmetry.
- Proves that α ↦ e(α,H) is non-increasing (Statement 1.3(b), "decreases").
- Consequence 1.4 (v12): e(α,H) ≥ e(α+2H−1, H) ... "provided H<1/2. Consequently, the natural assumption that the function α ↦ e(α,H) is strictly decreasing rules out the equality ... and, in particular, the long-standing e(2,H)=H(1−H) hypothesis". v1 has the same wording ("The assumption on the strict decrease ... excludes the equality").
- I grepped v12 for "strict": no proof of strict decrease appears.
- The abstract nonetheless states flatly that the hypothesis is dispelled.

**Kilian's dissertation (TU Darmstadt, DOI 10.26083/tuprints-00022949):** cited by the repository. I did not open it (UNVERIFIED). Its content is reportedly continuity and endpoint asymptotics.

**Abundo–Pirozzi 2023**, Fractal Fract. 7(2):107, DOI 10.3390/fractalfract7020107 (Crossref metadata OPENED). This is about fractionally integrated BM (the Riemann–Liouville process), not IFBM, so it is not directly relevant to R024.

**Searches 2018–2026** found nothing proving strict asymmetry, a strict decrease of θ near 1/2, or another refutation. Searches: arXiv API (abs "integrated fractional Brownian motion"; persistence AND "fractional Brownian"; Molchan AND persistence; "persistence exponent" AND asymmetr*), sorted by date to Dec 2026; WebSearch (extended).
- The Nov 2026 "counterexample to Molchan's orthant persistence conjecture" (Novikov, arXiv:2611.24520, abstract OPENED) concerns the isotropic fBM *field* on [0,R]^d. It is a different conjecture.

### 4. Method
- The comparison is Slepian's lemma applied to Lamperti-dual covariances, as in Molchan 2018.
- Continuity and Lipschitz control of exponents under covariance perturbation is the same circle of ideas as Aurzada–Kilian's continuity lemma and Molchan 2025's "lemma on continuity" and generalized Slepian lemma.
- The new ingredients are a time-dilation ("speed up") to convert a non-strict Slepian comparison into a strict one, and a Prékopa log-concavity bound giving an exponent loss linear in the perturbation variance. These ingredients are standard.
- I would regard the result as a genuine but technical strengthening of known comparisons. It is not routine, because it closes exactly the gap Molchan left open.

### Verdict
**NEW, CLOSE PRIOR ART, medium confidence.**
- Already known: the non-strict comparison (2018).
- Publicly claimed but conditional: the refutation of H(1−H) (Molchan 2025/26, conditional on an unproved strict monotonicity).
- New as far as I found: unconditional strictness, and the quantitative local decrease.

Attribution flags:
- IFBM.md's opening sentence ("We disprove ...") should credit Molchan 2509.10265 up front as the first (conditional) public claim of refutation. Currently that appears only via the link at the end.
- Molchan's abstract (v1–v12) says "dispels" unconditionally. A referee could treat the hypothesis as already refuted in the literature, which lowers the headline value.

Limits: I did not access published journal versions (if any) of 2509.10265, or Kilian's thesis full text. arXiv full-text search is not available, so a paper proving strict monotonicity under another name could be missed.

---

## R020: power-saving asymptotic for one-sided fBM survival (LEAD)

### 1. Claim (as stated in FBM.md)
For every fixed 0<H<1 there are C_H, δ_H > 0 with

P(B_H(t) ≤ 1, 0≤t≤T) = C_H T^{−(1−H)}(1+O(T^{−δ_H})).

Constants are non-explicit ("spectral"), and no uniformity in H is claimed. A companion file (moving.md, not in my bundle) extends this to moving barriers and integer sampling.

### 2. Source problem
- **Sinai** raised the question, and **Molchan 1999** solved it at the exponent level: Comm. Math. Phys., "Maximum of a fractional Brownian motion: probabilities of small values", DOI 10.1007/s002200050669 (Crossref OPENED). Bounds: T^{−(1−H)} e^{∓k√log T}; I read these as quoted in Mönch p. 2 (OPENED).
- **Aurzada & Baumgarten 2013**, arXiv:1301.0424, p. 2 (OPENED): "it is still an open problem to show that p(T) ≍ T^{−(1−H)}". The repository's citation of this is accurate.

### 3. Best earlier results (answer to the specific question)

| Source | Range of H | Result |
|---|---|---|
| Molchan 1999 (Mönch's summary OPENED; paper UNVERIFIED) | all H | T^{−(1−H)} e^{−k√log T} ≤ p_H(T) ≤ T^{−(1−H)} e^{k√log T} |
| Aurzada 2011, arXiv:1101.5072 (abstract OPENED; bounds as quoted by Mönch, OPENED) | all H | c T^{−(1−H)}(log T)^{−1/(2H)−ε} ≤ p ≤ C T^{−(1−H)}(log T)^{(2−H)/H+ε} |
| Aurzada–Guillotin-Plantard–Pène, arXiv:1606.00236 v2 2019, Theorem 12 p. 13 (OPENED) | H in (1/2,1) | c T^{−(1−H)}(log T)^{−1/(2H)} ≤ P(sup_{[0,T]} B_H ≤ a) = O(T^{−(1−H)}). The lower bound holds for all H. |
| Peng–Rao 2023, Chaos Solitons Fractals 177, 114218, DOI 10.1016/j.chaos.2023.114218 (Crossref title OPENED; content per Mönch, OPENED) | H<1/2 | improved upper bound with iterated-log factors |
| **Mönch, arXiv:2607.21374** (v1 23 Jul 2026, v2 19 Aug 2026; abstract and intro OPENED) | 0<H<1/2 | Theorem B: p_H(T) = (C_H + o(1)) T^{−(1−H)}, with C_H = H E[M]/(Γ(1/H) D_H) |
| Mönch's local-time result, arXiv:1811.02417 | all H | sharp equivalent, but for P(local time at 0 ≤ 1), a different event |
| Levernier et al., arXiv:1907.03632 (abstract OPENED) | — | physics derivation of the prefactor S_0 in S(t) ~ S_0 t^{−θ}, with fBM simulations; not rigorous |

**For H>1/2, does anyone give a pure power equivalent?** In nothing I found. As of Mönch's v2 (Aug 2026), his own review gives AGPP Theorem 12 as the best H>1/2 bound. That bound is a pure-power *upper* bound but has a (log T)^{−1/(2H)} gap below. So p ≍ T^{−(1−H)} was not established for H>1/2, let alone an equivalent.

Other 2026 items checked by abstract are all different questions:
- Aurzada–Müller, arXiv:2603.14934 (random Hurst; exponent only);
- Molchan, arXiv:2608.26680 (multivariate time; title only);
- Dębicki–Hashorva–Novikov, arXiv:2609.12321 (Brown–Resnick processes; "exact asymptotics" for a different functional, H in (1/2,1]).

### 4. Method
- The approach is the Lamperti transform to a stationary process with covariance a sum of exponentials, realised as an (infinite) Gaussian Markov system of Ornstein–Uhlenbeck modes, followed by Jentzsch/Krein–Rutman spectral-gap arguments for the killed semigroup.
- OU-superposition representations of fBM are classical. Carmona–Coutin-type representations and Harms–Stefanovits-type affine representations come to mind, but I did not retrieve them in this audit (UNVERIFIED).
- The new technical step for H>1/2 is handling mixed-sign exponential coefficients with filtered coordinates. That is plausibly non-routine, since the H>1/2 equivalent was open and Mönch's method is restricted to H<1/2.

### Verdict
**PARTLY KNOWN, high confidence that the H<1/2 equivalent is known (Mönch 2026); medium confidence that the rest is new.**
- New as far as found: the H>1/2 equivalent, and the relative power-saving error for all H≠1/2.
- The repository's notes (PRIOR.md, PRIOR-WORK.md) describe Molchan, Aurzada, Aurzada–Baumgarten, AGPP and Mönch accurately. I found no misattribution.
- Minor point: FBM.md says the result "answers the order question" of Aurzada–Baumgarten. For H<1/2 Mönch had already answered it in July 2026; FBM.md does say so in the next sentence.

Limits:
- I could not search arXiv full text.
- Mönch cites a companion paper "The horizon problem for fractional Brownian surfaces" (in preparation, 2026). I did not find it on arXiv. It could extend to H>1/2.
- I did not open Molchan 1999 itself.

---

## R028: arcsine-type endpoint laws (secondary, light pass)

- **Claim:** for U = argmax, last zero, and positive occupation of fBM on [0,1], P(U≤x) = c_U x^{1−H}(1+O(x^δ)), together with density asymptotics.
- **Prior work:**
  - Molchan 1999 Thm 2 gives exponent 1−H for these functionals. I am relying on the repository's description and Aurzada–Baumgarten (UNVERIFIED in detail).
  - Aurzada–Baumgarten 2013 Prop. 8 gives bounds with powers of |log x| (abstract OPENED: "improve estimates by Molchan concerning ... the time when a FBM reaches its maximum ... or the last zero").
  - Physics scaling and perturbative predictions: Delorme–Wiese 2015, arXiv:1507.06238; Sadhu–Delorme–Wiese 2017, arXiv:1706.01675; Sadhu–Wiese 2021, arXiv:2103.09032. All cited by the repository; I did not open them (UNVERIFIED).
  - Mönch 2026 studies the local structure at the maximiser, not the small-x law of its location (grep of the text OPENED).
- **Verdict:** NEW, CLOSE PRIOR ART, low–medium confidence. It is a consequence-type extension of R020's machinery.

## R026: fBM meander and inverse exponential penalization (secondary, light pass)

- **Claim:** a common limit law for T^{−H}B(T·) under (i) survival above −1, (ii) survival above moving barriers, and (iii) weighting by I_T^{−p}, with normalisations c T^{−(1−H)}(1+O(T^{−δ})).
- **Prior work:**
  - Aurzada–Buck–Kilian, arXiv:1907.07608 (v2 2020; abstract OPENED; published SPA 2020, DOI 10.1016/j.spa.2020.06.004 per the repository) determine the weak limit under penalization, for p=1 as I understand it.
  - Mönch 2026 Thm A.2 gives hard-wall (two-sided-horizon) tangent laws for H<1/2. These are local, not macroscopic meanders.
- **Flag:** meander.md asserts that ABK's Theorem 2.1 (v2) cannot be the limit. That is a correctness dispute about a published paper, which I did not assess. It should be checked before anything is said publicly.
- **Verdict:** NEW, CLOSE PRIOR ART, low confidence. The search for "fractional Brownian meander" found no rigorous conditioned-meander existence result for general H.

## R027: absorbing-wall endpoint density and fBM excursion (secondary, light pass)

- **Claim:** p(x,y) ~ D_H x^α y^α with α=(1−H)/H as x,y↓0 jointly, plus excursion and meander endpoint-density corollaries.
- **Source:** Zoia–Rosso–Majumdar, arXiv:0811.1951 (abstract OPENED). They "present a conjecture" from scaling arguments and numerics. The repository's description is accurate.
- **Prior work:** Physics follow-ups (arXiv:1011.4807 and arXiv:2012.03142, cited by the repository; not opened, UNVERIFIED). I found no rigorous proof.
- **Verdict:** NEW, CLOSE PRIOR ART, low confidence (light search only).

---

## Searches run

**arXiv API**
- id_list lookups for: math/0212281, math/0310413, 1806.04949, 2007.01254, 2509.10265, 2607.21374, 1101.5072, 1301.0424, 1606.00236, 1907.07608, 0811.1951, 1907.03632, 2611.24520, 2603.14934, 2311.03972, 2201.08784, 2609.12321, 1203.2446, 2608.26680.
- Date-sorted searches:
  - abs:"integrated fractional Brownian motion";
  - abs:persistence AND abs:"fractional Brownian" (40 newest, to Dec 2026);
  - abs:Molchan AND abs:persistence;
  - abs:"one-sided exit";
  - ti:persistence AND abs:Gaussian;
  - abs:"persistence exponent" AND abs:asymmetr*.

**PDFs read (grep and targeted passages)**
- Molchan 2509.10265 v1 and v12;
- Molchan 1806.04949;
- Aurzada–Kilian 2007.01254;
- Mönch 2607.21374 v2 (introduction and references);
- AGPP 1606.00236 (Theorem 12);
- Aurzada–Baumgarten 1301.0424 (p. 2).

**Crossref metadata**
- Molchan–Khokhlov JSP 2004;
- Molchan CMP 1999;
- Abundo–Pirozzi 2023;
- Peng–Rao 2023;
- Mönch SPA 2024.

**WebSearch (extended)**
- MK conjecture refuted/strict;
- exact fBM persistence asymptotics for H>1/2;
- one-sided exit without log factor 2026;
- fBM meander/excursion (standard mode).

**Competing collections:** grep of `solved/` and `kiwi-main/` for Hurst / Molchan / fractional Brownian / persistence / Khokhlov. No relevant hits.

**Not accessed:** zbMATH, Kilian's and Buck's theses, journal versions behind paywalls, arXiv full-text search, Semantic Scholar citation lists.
