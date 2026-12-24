# Novelty audit, bundle "ranks"

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

This is a novelty and prior-art audit only. No proof was checked, and every proof is assumed correct.

## Summary

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R016 (ranks.md) | NEW, CLOSE PRIOR ART | medium | Ben-Naim & Krapivsky 2010 (arXiv:1009.0239) and their 2013 survey (arXiv:1306.2990) | I found no earlier proof of either large-N limit. The non-strict half of the "miss", origin exponent ≥ cone value, already follows from the source's own rigorous Faber–Krahn lower-bound remark. The source authors also already reported numerically that the cone formula fails for the origin problem. |
| R014 (laggard.md) | NEW, CLOSE PRIOR ART | medium | ben-Avraham, Johnson, Monaco, Krapivsky, Redner 2003 (cond-mat/0210501), Eq. (11); Ben-Naim & Krapivsky 2010, Eq. (32); for the leader analogue, Li & Shao 2001 and Molchan 2020 | I found no rigorous large-N result for the laggard exponent, and no paper notes that the coefficient 1 is wrong. The functional H(L) is a known max-stable quantity (expected number of extremal functions). |
| R017 (rare.md, secondary) | NEW, CLOSE PRIOR ART | medium-low | Humbert & Raschel 2024/25 (arXiv:2411.17023, ECP 2025), Theorem 1 / Corollary 2 | Humbert & Raschel already prove the exponential rate log 2 and the bounds c·d/2^d ≤ λ1 ≤ C·d^3/2^d. The sharp equivalent K(1)N^2 2^{-N} and the full rank range appear new. |

No overlap with the competing collection (`solved/`) or with `kiwi-main/`. I grepped both for laggard, Krapivsky, Ben-Naim, orthant, Brown–Resnick, leadership, persistence exponent, Brownian pursuit and capture problem, and checked the folder names of `solved/results/`.

## Which published predictions are confirmed or contradicted

All of the following were OPENED: I read the full text of cond-mat/0210501, 1009.0239 and 1306.2990.

1. **Confirmed (R016, leadership).** Ben-Naim & Krapivsky 2010, Eqs. (28)–(30): γ_n(N) → γ(x) with D_{2γ}(√2 erfc^{-1}(2x)) = 0, and γ_{N/2} → 1/2. Note that √2 erfc^{-1}(2x) = Φ^{-1}(1−x), so this is exactly the R016 limit Λ(Φ^{-1}(1−x)).
   - Status in the source: in 2010 the authors wrote that the numerical results "strongly suggest" the formula is asymptotically exact. They called a proof a challenge, with "a first step toward proving this exactness" being that the cone opening angles tend to a right angle.
   - The 2013 survey (arXiv:1306.2990, §6, Eq. (42)) goes further: "Remarkably, the scaling function specified by equation (42) is exact!" This rests on simulations up to N = 10^4.
   - So this was a numerically supported claim, not a formally posed conjecture. I found no earlier proof.
2. **Confirmed (R016, origin, scaling form).** Ben-Naim & Krapivsky 2010, Eq. (15): β_n(N) → β(z), z = (n − N/2)/√N. R016 proves that such a limit exists.
3. **Contradicted (R016, origin, scaling function).** Eq. (16), D_{2β}(2z) = 0, from the circular-cone approximation, together with the cone median value 1/2 (text after Eq. (19)).
   - The authors themselves never claimed (16) was exact for this problem. Right after Eq. (19) they report the simulated median β_mid = 1.16 against the cone value 1/2. In §VII they say an asymptotically exact framework for the origin problem is still the "other major challenge".
   - The 2013 survey (arXiv:1306.2990, §8) lists this as a counterexample "where the cone approximation correctly predicts the scaling form but fails to predict the actual scaling function [34]", where [34] is the 2010 paper.
   - 2010 §VII (and the 2013 survey abstract) also state that the cone approximation is a rigorous lower bound, because the circular cap minimises the spherical Dirichlet eigenvalue at fixed volume (Faber–Krahn). Passing to the limit gives Θ(2z) ≥ Λ(2z) at once, given that the limits exist.
   - What is new in R016 is the strictness Θ > Λ for every finite level, the quantitative bound Θ ≥ Λ/log 2, and hence a proven median limit > 1/(2 log 2) ≈ 0.721. The paper's 1.16 is not certified.
   - So the contradiction itself was already noted, numerically, by the source authors. Its proof is new as far as I found.
4. **Contradicted (R014, laggard).** Two related heuristic predictions put the leading coefficient at 1:
   - ben-Avraham et al. (cond-mat/0210501 v1, 2002; J. Phys. A 36 (2003) 1789), §V, Eq. (11): γ_N = ln N/N − ln ln N/(2N) + … . This comes from a deterministic moving-wall approximation with a Gaussian ansatz. The abstract says the authors "argue that γ_N → ln N/N".
   - Ben-Naim & Krapivsky 2010, Eq. (32), and the 2013 survey, Eq. (43): γ_{N−1} ≃ (1/N) ln N, from the cone formula at 1−x = 1/N. Both say it agrees with the heuristic of [18,19]/[26,28].
   - Krapivsky 2020 (arXiv:2009.13661, p. 3) restates the formula as ψ_N = ln N/N − … (OPENED: I grepped the text).
   - R014 proves γ_N ~ C ln N/N with C > 1, and bounds 1.422 ≤ C ≤ 1.449 in trials.md.
   - I found no paper that notes or proves that the coefficient 1 is wrong. Weak indirect evidence that the authors saw some drift: Ben-Naim & Krapivsky 2010, Table VI, shows simulated γ_{N−1} above the cone values for N ≤ 10, with the remark that the approximation's quality "declines ever so slightly as N increases".
5. **Already contradicted elsewhere (bears on R017, not a lead result).** Ben-Naim & Krapivsky 2010, Eq. (21), predicts that the smallest origin exponent satisfies β_1 ~ e^{−CN} with C_cone = −ln sin(1/2) ≈ 0.735.
   - Humbert & Raschel (arXiv:2411.17023, Theorem 1, OPENED) prove that λ1 lies between c·d/2^d and C·d^3/2^d. Since β ≈ λ1/(2d), the true rate is ln 2 ≈ 0.693, not 0.735.
   - So that cone prediction is already disproved by Humbert & Raschel, although their paper does not say so explicitly. They cite Ben-Naim & Krapivsky only for "interesting conjectures based on an approximation of cones with spherical caps".

## R016: rank persistence limits (research/early/ranks/ranks.md)

**1. Claim.** Take N independent standard Brownian motions and start inside the cone.
- *Leadership:* the tagged particle stays among the rightmost n. If n/N → x ∈ (0,1), then γ_n(N) → Λ(Φ^{-1}(1−x)), where Λ(a) is the least root of D_{2λ}(a) = 0. In particular the median limit is 1/2.
- *Origin:* at least n particles stay positive. If (n − N/2)/√N → z, then β_n(N) → Θ(2z), the persistence rate above 2z of the stationary Gaussian process with covariance (2/π) arcsin(e^{−|s|/2}). Also Θ(a) > Λ(a) and Θ(a) ≥ Λ(a)/log 2, so the median limit exceeds 1/(2 log 2).
- The exponents transfer to the nearest-neighbour lattice walk.
- Stated scope: the time limit is taken first. The numerical value 1.16 is not certified. Regimes outside these windows are handled in other files.

**2. Source.** E. Ben-Naim and P. L. Krapivsky, "First-passage exponents of multiple random walks", J. Phys. A 43 (2010) 495008, arXiv:1009.0239. OPENED: full text, §§V–VII, Eqs. (15)–(19), (28)–(32).
- The equation numbers the repository cites match the paper.
- The source poses no formal conjecture. It states numerical evidence for exactness in the leadership case and calls the origin case an open challenge.
- The companion 2013 survey (arXiv:1306.2990, OPENED) is stronger: it asserts the leadership formula "is exact" and calls the origin case a counterexample. The repository notes do not cite this survey.
- The general cone exponent–eigenvalue relation goes back to DeBlassie, "Exit times from cones in R^n of Brownian motion", PTRF 74 (1987), doi:10.1007/BF01845637 (UNVERIFIED beyond Crossref metadata). The large-dimension parabolic-cylinder scaling is in Ben-Naim & Krapivsky, "Kinetics of first passage in a cone", arXiv:1009.0238 (OPENED: abstract).

**3. Earlier results.**
- I found no proof of either limit.
- Works citing the 2010 paper (OpenAlex, 29 citing works, all titles read) are physics papers on related problems, plus Humbert & Raschel 2025.
- Partial prior art:
  - (a) The Faber–Krahn lower bound stated in the source gives the non-strict inequality Θ ≥ Λ. The repository's PRIOR.md does not credit this.
  - (b) The finite-horizon Gaussian limit for the equal-start median overlaps J. Swanson, "Weak convergence of the scaled median of independent Brownian motions" (arXiv:math/0507524, existence OPENED via the arXiv API), and Kuelbs & Zinn (arXiv:1308.4194, existence OPENED). The repository notes say this themselves.
- Neither of these gives the persistence exponents.

**4. Method.** Standard ingredients: Gaussian log-Sobolev and spectral comparison, the bracketing empirical-process CLT, Slepian's inequality, and the KMT coupling. Combining them into the dimension-free transfer (1)–(2) and the strictness argument looks like real work, not a routine corollary. The leadership limit is the easier half (a law of large numbers plus a deterministic quantile barrier) and is close to what the source's heuristic suggests.

**Notes on the repository's own notes.** PRIOR.md describes the source correctly: it says leadership exactness was "evidence" and that the origin disagreement was already reported numerically. Missing from it:
- the source's own rigorous cone lower bound;
- the 2013 survey's explicit "exact!" claim and its "counterexample" remark;
- the fact that Humbert & Raschel's theorem already refutes the cone constant 0.735 in Eq. (21).

The bundle prompt's description "another shown to miss by a strict gap" is accurate. But this miss was already known numerically and acknowledged by the original authors, so the proof of the strict gap is the novelty, not the discovery of the miss.

## R014: the laggard exponent (research/early/laggard/laggard.md)

**1. Claim.** N independent Brownian motions; a tagged particle, initially last, must never become the leader. Then γ_N ~ C log N/N for an explicit constant 1 < C < ∞, where C = 2 lim H(L)/L and H is a Brown–Resnick (extremal-function) functional. A two-rival estimate gives 6/5 ≤ C ≤ 17/10, and the twelve-rival estimate in trials.md gives 1.422 ≤ C ≤ 1.449. The exact value of C is not determined.

**2. Source.** D. ben-Avraham, B. M. Johnson, C. A. Monaco, P. L. Krapivsky, S. Redner, "Ordering of random walks: the leader and the laggard", arXiv:cond-mat/0210501 (22 Oct 2002); J. Phys. A 36 (2003) 1789, doi:10.1088/0305-4470/36/7/301. OPENED: full text, §V, Eqs. (5)–(11).
- Their convention: the laggard is initially rightmost and must never become leftmost. This is the reflection of the repository's convention.
- The prediction is an "argue[d]" heuristic, not a conjecture.
- It is repeated in Ben-Naim & Krapivsky 2010, Eq. (32) (OPENED), in the 2013 survey, Eq. (43) (OPENED), and in Krapivsky 2020, arXiv:2009.13661 (OPENED).
- **Attribution error in the bundle prompt:** the authors are ben-Avraham, Johnson, **Monaco**, Krapivsky and Redner. There is no "Monthus". The repository notes have this right. They date the paper 2002 (arXiv) and the journal 2003.

**3. Earlier results.**
- *Rigorous work exists only for the opposite (leader) problem.* For the probability that the leader stays the leader, the exponent is ~ (ln N)/4:
  - Kesten 1992, "An absorption problem for several Brownian motions" (doi:10.1007/978-1-4612-0381-0_6; metadata only);
  - Li & Shao, "Capture time of Brownian pursuits", PTRF 2001 (doi:10.1007/PL00008796; metadata only; the (ln N)/4 content is from memory, UNVERIFIED);
  - Molchan, "Leadership exponent in the pursuit problem for 1-D random particles", J. Stat. Phys. 2020 (arXiv:2003.01550, OPENED: abstract), which proves −log p/(T log n) → 1/d for the leader.
- The capture-problem sources the prompt names concern only the leader/capture problem:
  - Bramson & Griffeath, "Capture problems for coupled random walks" (1991, doi:10.1007/978-1-4612-0459-6_7, metadata only);
  - Ratzkin & Treibergs, Trans. AMS 2009 (arXiv:math/0505274, OPENED: abstract), on finiteness of the expected capture time for 4 predators.
- I found no rigorous result for the laggard at large N in any of these, nor in:
  - the 24 OpenAlex citing works of the 2003 paper (titles read; only Helenbrook & ben-Avraham 2018, arXiv:1801.03453, OPENED: abstract, treats the laggard, at N = 4 only);
  - the 16 citing works of Li–Shao;
  - arXiv searches.
- The functional H(L) is the expected number of extremal functions of the Brown–Resnick process on [0, L]. I confirmed Oesting, Schlather & Zhou, arXiv:1310.1813, Lemma 4.7 (OPENED: text): E|Π⁺_{0,K}| = E∫ sup_K f/Z dH(f). The repository notes say this correctly.
- Dombry & Kabluchko (arXiv:1410.2584, OPENED: abstract plus a grep) study the associated tessellations but give no numerical value for the 1-D Brownian cell intensity. If such a value were published, it would make C/2 explicit. I did not find one.

**4. Method.** The ingredients are standard: Brown–Resnick point-process limits, a stationary OU spectral comparison, and hypercontractive decoupling. Identifying the laggard exponent with the extremal-function rate and proving C > 1 appear new. Since the result corrects a 20-year-old physics prediction, it is non-routine in substance.

**Repository notes.** laggard-prior.md describes the sources accurately: Eq. (11), Eq. (32), Krapivsky 2020 p. 3, OSZ Lemma 4.7. The arXiv:2611.35079 item exists (Biroli, Nov 2026, on lions and lamb; OPENED: abstract). One gap: Molchan 2020, the most relevant rigorous large-N result for the dual (leader) problem, is not cited.

## R017: lower tail and orthant hitting (research/early/ranks/rare.md), lighter pass

**Claim.** In the origin problem, with threshold h = 1 − 2m/N > 0, D = Nh² → ∞ and h → h_0, the exponent satisfies β_n(N) ~ K(h_0) D² p_N. In particular β_1(N) ~ K(1) N² 2^{-N}, equivalently λ1 ~ 2K(1) N³ 2^{-N} for the complement of the orthant. Joint time–dimension limits are also given.

**Prior work.** Humbert & Raschel, "On the first hitting time of a high-dimensional orthant", arXiv:2411.17023; ECP 30 (2025), doi:10.1214/25-ECP688. OPENED: Theorem 1, Corollary 2, open-problems list.
- They prove log λ1 / d → log(1/2) and c·d/2^d ≤ λ1 ≤ C·d³/2^d.
- R017 shows their upper order d³ 2^{−d} is sharp and identifies the constant.
- Their introduction lists the joint d, t limit as an open problem, which §5 of rare.md addresses for restricted starts.

The repository note acknowledges all of this correctly. It does not note that Humbert & Raschel's theorem already refutes the cone constant 0.735 of Ben-Naim & Krapivsky's Eq. (21).

No citing work of Humbert & Raschel was found (OpenAlex: 0 citations). An arXiv search for orthant plus Brownian particles found only Atar 2026 (arXiv:2605.01958, a reflected BM title, not opened) and unrelated items.

Verdict: NEW, CLOSE PRIOR ART (the exponential rate and the order bounds are known), medium-low confidence.

## Searches run

- **arXiv API:** laggard; "leader and the laggard"; leadership + random walks + exponent; independent Brownian + rank + persistence; first-passage + random walks + cone + particles; order statistics + persistence exponent; orthant + Brownian particles; "number of extremal functions"; Brown–Resnick + persistence (found Dębicki–Hashorva–Novikov 2026, arXiv:2609.12321, which treats infima rather than this problem); tagged particle + rank; median + Brownian motions + persistence; Krapivsky + leader; Ratzkin + Treibergs.
- **WebSearch (extended):** about 6 queries on rigorous laggard and leader asymptotics, rigorous cone-approximation exactness, persistence of arcsine-covariance and sum-of-signs processes, and orthant follow-ups.
- **OpenAlex citing-work lists:** the 2003 paper (24), the 2010 paper (29), Li–Shao (16), Humbert–Raschel (0).
- **Crossref metadata:** Li–Shao, Ratzkin–Treibergs, Kesten, Bramson–Griffeath, DeBlassie.

## Limits of this check

- The negative searches do not prove novelty.
- I did not open the full texts of Li–Shao, Kesten, Bramson–Griffeath, DeBlassie or Dombry–Kabluchko; for those I had metadata or abstracts only.
- Persistence literature indexed under other names, such as "global persistence" or "clipped Gaussian processes", was only lightly searched. A physics computation of the arcsine-process persistence rate Θ(0) may exist and would bear on the numerical value, but not on the theorems.
- Results inside longer works or theses could be missed.
