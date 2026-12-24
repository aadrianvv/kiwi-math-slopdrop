---
id: Wave 14.7
rank: 215
path: partials/wave-14-7-equilateral-torus-subgroups/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends Alon / Ge–Xu–Zhou (arXiv:2606.03987 Thm 1.6) prime-power constructions and the Wood / Byrne–Weger prime-power classification of Lee-equidistant codes; Wood 2002 (Trans. AMS) claims the full Z/NZ module classification for Lee and Euclidean weight — full text not accessible, overlap unconfirmed
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: Finite equilateral subgroups of the geodesic ℓ1 and ℓ2 tori satisfy |G| ≤ 1 + (π²/4)n, sharply, and exist exactly when every odd Sylow subgroup has rank ≤ 2 or G is elementary abelian of odd prime exponent; the argument and checks are sound, one citation was misattributed, and Wood (2002) may already contain the module classification.
---

## 1. Statement reviewed

For p ∈ {1, 2}: a finite subgroup G ⊂ (R/Z)^n that is equilateral for the geodesic ℓ_p distance has
|G| ≤ 1 + (π²/4)n; the constant is asymptotically attained by unweighted examples
G = ∏_{p∈S}(Z/p)² (one coordinate per inverse pair of characters nonzero at every p ∈ S); a nontrivial
finite abelian group has such an embedding (some n) iff every odd Sylow subgroup has rank ≤ 2, or G is
elementary abelian of odd prime exponent. Weights are unique given D.

Source: Alon, OWR Report 1/2026, Question 7 (opened; p. 71): is e(T_p^n) ≤ C_p n for finite p? and,
if 2n+1 is prime, is e(T_p^n) = 2n+1? Also Alon's note "Equilateral sets in the torus" (opened;
§3 conjecture). The entry is a partial result (subgroups only; p = 1, 2) and says so; the header
*Scope & Prior-Work Credit* line is accurate. The header link goes to Ge–Xu–Zhou arXiv:2606.03987 although
it is labelled "Alon, OWR 2026 #7" (see §8). Observation added: the 225-point example in T^96 is
equilateral for p = 1, 2 and 2·96 + 1 = 193 is prime, so the second part of Question 7 fails for
p = 1, 2 at n = 96 (stated in the file as a review observation; immediate from the verified example).

## 2. Correctness

Read in full: Fourier set-up (coefficients of f(t) = ‖t‖: −1/(π²k²) for odd k ✓; equilateral ⇔ all
nontrivial coefficients equal −D/|G| ✓), block-triangular structure over cyclic subgroups and
invertibility of diagonal blocks via nonvanishing Euler products ✓, the reduced equations and
b(m) (checked at G = Z/p: recovers Alon's unit weights with D = (p²−1)/(8p) ✓), Möbius inversion on
products of chains, the cover counts (0 → (p^d−1)/(p−1); nontrivial J with generator in pP → p^{d−1})
and the sign analysis ✓, the support bound 2n ≥ (8/π²)|G| using ∏_{p odd}(1−p^{−2}) = 8/π² ✓, the
sharpness count (S = {3,5}: 225·(8/9)(24/25)/2 = 96 ✓), the signed-mixture direct check (mean 1/4,
resp. 1/12) ✓. The p = 2 section was read for coherence (coefficients (−1)^k/(2π²k²), the c(s), B(s)
recursion); its positivity claim is what the p = 2 script evaluates.

## 3. Edge cases and hypotheses

Trivial group excluded; G = Z/2^s and 2-groups unrestricted (positive 2-part factors); elementary
abelian odd groups of any rank give full support and the 2n+1 bound; rank ≥ 3 non-elementary cases
give a negative weight (checked by scripts on (9,3,3), (2,3,3,3), (3,3,3,5,5) for p = 1 and
(9,3,3), (3,6,6) for p = 2).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Alon, "Equilateral sets in the torus" (PDF) | question, 2n+1 construction | opened, §§1, 2.1, 3 read |
| OWR Report 1/2026, Question 7 (Alon) | question | opened, p. 71 read |
| Ge–Xu–Zhou, arXiv:2606.03987v1 | Thm 1.5 (O(n log n), p ≤ 2), Thm 1.6 (odd prime powers), Thm 1.7 | opened; §1.2 and §5.1 read; theorem numbers correct; no v2 exists |
| "Bariffi et al." arXiv:2112.06635 | prime-power Lee-equidistant classification | **misattributed**: the paper is E. Byrne, V. Weger, *Bounds in the Lee metric and optimal codes*, FFA 87 (2023) 102151; §6 read; corrected in the file |
| Wood, Trans. AMS 354 (2002) 1007–1026 | prime-power classification (context) | abstract only (Crossref); full text blocked |
| Dirichlet L(2, η) ≠ 0, Euler products | diagonal invertibility | standard |

Original wording kept for the record: "the odd-prime-power completion by Bariffi et al. (https://arxiv.org/abs/2112.06635)".

## 5. Prior work

Queries: arXiv id lookup 2606.03987 (v1 only); `abs:equilateral AND abs:torus` (only GXZ relevant);
`abs:"constant Lee weight"`, `abs:"constant Lee-weight"`, `abs:"Lee weight" AND abs:"one-weight"`,
`abs:"Euclidean weight" AND abs:constant AND abs:codes`; web search for constant-Lee-weight codes over
Z_m (→ Wood 2002, Byrne–Weger); Zenodo `description:equilateral AND description:torus` (10, none
relevant), `description:"geodesic" AND description:equilateral` (13, none relevant),
`description:"constant Lee weight"` (0), `description:"Lee-equidistant"` (0), `"2606.03987"` (1: Crocker
23569141, a different problem, already checked by the coordinator), `description:Alon AND
description:equilateral` (0).

- On the torus side, the best published lower bounds for p = 1, 2 are 2n+1 at odd prime powers (Alon;
  GXZ Thm 1.6); GXZ Thm 1.7 beats 2n+1 only for special p. Nothing found with a subgroup bound or a
  construction with |G|/n → π²/4.
- On the coding side, equilateral subgroups for p = 1 (p = 2) are linear codes over Z/M of constant
  Lee (Euclidean) weight with repetition allowed. For odd prime-power M, Wood (rank ≤ 2) and
  Byrne–Weger (constructions) already give the classification; the entry says so. **Wood 2002's abstract
  states that it determines exactly which modules underlie linear codes over Z/NZ of constant Lee weight
  and of the two Euclidean weights, with a uniqueness theorem for virtual linear codes** — i.e. probably
  the entry's module classification for general N, and the same uniqueness argument. The full text
  could not be opened (publisher challenge page), so this is unconfirmed; it does not obviously contain
  the sharp π²/4 subgroup bound or the torus consequence. Class NEW-EXTENSION, confidence medium,
  pending Wood 2002.

## 6. Reproducibility

From the entry directory: `python3 checks/equilateral_torus_subgroups.py` — exit 0, 0.54 s, prints the
five examples and `2399 exhaustive nonzero difference checks; 11025 points in 4608 unweighted dimensions, 7
orbit checks`. `python3 checks/equilateral_torus_p2.py` — exit 0, 0.80 s, reruns the first script on
import and prints `p=2 verified 2021 exact nonzero differences`. With `python3 -I` the second script fails
(`ModuleNotFoundError`, sibling import); documented. Code read: closed-form weights in exact Fractions,
sign pattern compared with the classification, constant distance checked on every nonzero difference
(orbit argument for the 11,025-point case). SANITY-ONLY. A `__pycache__` created by the import was
removed. Replay paragraph added to the proof.

## 7. Changes made

- 58c6d4b [Wave 14.7] Fix Lee-metric citation, add source wording and coding-theory credit; document replay
- (this report) [Wave 14.7] Add review report

## 8. Open gaps and coordinator requests

No mathematical gap.
- Obtain Wood, Trans. AMS 354 (2002) 1007–1026 (full text) and check whether its Lee- and Euclidean-weight theorems over Z/NZ contain the module classification for composite N and/or the π²/4 bound; if so the classification part becomes KNOWN-RESULT and the retained novelty is the subgroup bound/torus constructions.
- `catalog.tsv` source URL: the label is Alon's OWR Question 7 but the URL is Ge–Xu–Zhou's arXiv paper; suggest https://doi.org/10.4171/OWR/2026/1 (Question 7, p. 71) or Alon's note https://web.math.princeton.edu/~nalon/PDFS/equitor.pdf.
- `catalog.tsv` credit: "Credits Alon (2026) and Ge–Xu–Zhou (arXiv:2606.03987, Thm 1.6) for prime-power 2n+1 examples and O(n log n) at p=1,2; prime-power Lee-equidistant classification by Wood (Trans. AMS 2002) and Byrne–Weger (FFA 2023); Wood 2002 also treats constant Lee/Euclidean weight codes over Z/NZ (not yet checked against the mixed-modulus classification). Retained: subgroup bound with sharp π²/4 and mixed-prime constructions."
- `catalog.tsv` scope / `RANKING.md` blurb: "Alon's OWR 2026 Question 7 (subgroup case, p=1,2): equilateral subgroups of the geodesic ℓ1/ℓ2 torus satisfy #G ≤ 1+(π²/4)n, sharply, with the groups that occur classified; the 225-point example in T^96 exceeds 2n+1=193 (prime) for p=1,2. Non-subgroup sets are not bounded."
- Rank 215: fine; could move up slightly if Wood 2002 does not contain the mixed-modulus classification (the 193 observation answers a clause of the source question for p=1,2).
