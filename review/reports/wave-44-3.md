---
id: Wave 44.3
rank: 172
path: results/enumerative-combinatorics/wave-44-3-gaussian-quotient-counterexamples/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 430710 unanswered; related Amdeberhan–Callan (arXiv:2304.03395) and Gatzweiler–Krattenthaler / Yang–Zhong single-quotient positivity do not contain it
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The negative answer to MO 430710 (F = f = [b+2 choose 2]_q, G = [4 choose 2]_q, g = [5]_q for b in the stated residue classes, q³ coefficient −1) is Lean-checked; the strict example [27 choose 13]_q vs [33 choose 7]_q is Lean modulo exact-arithmetic premises that replay.
---

## 1. Statement reviewed

Coefficientwise order ≥ on Z[q]. MO 430710 (Amdeberhan, 18 Sep 2022 15:23 UTC; body, comments and
answers fetched through the StackExchange API: 0 answers, 4 comments) asks: if F = [A,B] ≥ f = [a,b],
G = [D,E] ≥ g = [d,e], deg FG = deg fg, and F/g, f/G are polynomials, is (FG − fg)/(Gg) ≥ 0? Entry:
(a) for every b > 0 with b mod 3 ∈ {1,2}, b mod 4 ∈ {2,3}, b mod 5 ∈ {3,4}, F = f = [b+2,2], G = [4,2],
g = [5,1] satisfy all hypotheses and the q³ coefficient is −1; (b) F = [27,13], f = [33,7] with the
same G, g gives a counterexample with both comparisons not equalities. The question allows equality
in both hypotheses, so (a) answers it; (b) removes the degeneracy. A Statement section was added.

Lean (SCOPES.md row 🟢, `KiwiLean/Wave44_3.lean`, statements read): `gaussian_quotient_family (b)
(hb : 0 < b) (h3 …) (h4 …) (h5 …)`: C ≤ B coefficientwise, (F·B).degree = (F·C).degree, C ∣ F,
B ∣ F, B·C ∣ F·B − F·C, ((F·B − F·C) /ₘ (B·C)).coeff 3 = −1, with `gaussian n k` = q-factorial
quotient (divByMonic). This is exactly (a) (F ≥ f is trivial when F = f and is omitted).
`quotient_counterexample` is the b = 14 instance. `strict_quotient_of_certificate` derives all of
(b) (including f′ ≠ F′, C ≠ B) from a `StrictCertificate` hypothesis whose fields (factorial identities,
divisions, degrees 182, coefficientwise comparison on 183 indices, strict at index 8, low coefficients
1,1,2,3) are the finite premises checked by the Python replay. Badge and "Checked scope" text are
accurate.

## 2. Correctness

Lean covers (a) entirely and the deduction in (b). Read and recomputed the non-Lean parts: G = Φ₃Φ₄,
g = Φ₅, G − g = q² ✓; multiplicity of Φ_j in [b+2,2] is 1 iff b mod j ∈ {j−2, j−1} (j ≥ 3) ✓, giving
the residue description, and b ≡ 14 (mod 60) lies in it ✓; q²F/(Gg) = q²(1 + q + …)(1 − 2q + …) =
q² − q³ + … ✓. For (b), cyclotomic multiplicities for [27,13] ⊇ Φ₅ and [33,7] ⊇ Φ₃Φ₄ ✓, equal
coefficients 1,1,2,3 below degree 4 ✓. Recomputed with the script's own Gaussian routine: F − f is
zero exactly at indices 0–7 and 175–182 and positive at 8–174, as the text says.

## 3. Edge cases and hypotheses

Degree condition: deg FG = deg fg is automatic when F = f and deg G = deg g = 4 ✓; in (b) both F, f have
degree 182 ✓. Hypotheses "F/g and f/G polynomials" ✓ (Lean: C ∣ F, B ∣ f).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 430710 | question | opened (API: body, comments, answers) |
| Amdeberhan–Callan, arXiv:2304.03395 (added) | context only | opened; §1 and §4 read |
| Gatzweiler–Krattenthaler, arXiv:2502.06032 (added; was "Gatzweiler–Krattenthaler" without reference) | context only | arXiv metadata |
| Yang–Zhong, arXiv:2611.38489 (28 Nov 2026) | context only | abstract read (single quotient [n,k]/[n,l], not the normalized difference) |

## 5. Prior work

StackExchange API: no answer to 430710; comments: Amdeberhan "I have plenty such" (quadruples), Wolfgang's
exhaustive search for rows below 50 "the numerical evidence for the positivity seems overwhelming".
arXiv: `au:Amdeberhan` (Gaussian inequality 2304.03395 — Vessenes/Bergeron/Zanello difference
inequalities and a Conjecture 4 on differences of reciprocals; none is the normalized difference of
products), `abs:"Gaussian binomial" AND abs:quotient AND abs:positiv` (0), `abs:"Gaussian polynomials"
AND abs:coefficientwise` (1, Prellberg–Stanton, unrelated), `au:Gatzweiler` (3). Zenodo API: `"430710"`
(0), `description:"MathOverflow 430710"` (0), `description:"Gaussian polynomials" AND
description:quotient` (0), `description:Amdeberhan AND description:Gaussian` (2, unrelated),
`description:"Gaussian binomials" AND description:coefficientwise` (0), `title:Gaussian AND
title:quotient` (1: Yang 24913601, a [6m,m]/([2m−1][3m−1]) sign pattern — unrelated). No OEIS
sequence applies. Classification NO-EARLIER-MATCH.

## 6. Reproducibility

`python3 checks/verify_strict_certificate.py` from the entry directory: exit 0, 0.03 s, output
"Wave 44.3: all strict-certificate premises passed (183 coefficients)." (matches baseline). Read: builds
F, f by q-Pascal recursion, verifies them against the q-factorial identities independently by
convolution, exact monic divisions by g and G with zero remainder, length 183, coefficientwise ≥, strict
at 8, first four coefficients — exactly the `StrictCertificate` fields; exact integers throughout.
Theorem-critical for (b) only. Lean not built (per brief). Added expected output, runtime and role.

## 7. Changes made

- 74f9368 [Wave 44.3] State the theorem, credit related work, document the replay role

## 8. Open gaps and coordinator requests

None. The catalog scope/credit text is accurate; optional credit addition: "Related but distinct: Amdeberhan–Callan arXiv:2304.03395; single-quotient positivity Gatzweiler–Krattenthaler arXiv:2502.06032, Yang–Zhong arXiv:2611.38489." Rank 172 is reasonable for a short explicit counterexample.
