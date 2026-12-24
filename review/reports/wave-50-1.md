---
id: Wave 50.1
rank: 257
path: bijections-and-methods/wave-50-1-non-squashing-dyadic-row-polynomials/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — block identity; the power-of-two identity follows from Sloane–Sellers (27) with Epstein's Thm 7.3 (credited); later Zenodo 25117758 (12 Dec 2026) has the same block identity
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Both identities asked in MathOverflow 509248 are correctly proved for all n by a first-difference induction on dyadic blocks; the power-of-two identity was already implied by published results (credited in the file), and a Zenodo note posted two days after the collection's release has the same block argument.
---

## 1. Statement reviewed

R_0 = 1, R_n = R_{n−1} + x R_{⌊n/2⌋}; T(n,k) = [x^k]R_n; Q_n = x^{ℓ(n)+1}R_n(1/x); M = A078121
(M(n,0) = M(n,n) = 1, M(n,k) = Σ_{i=k−1}^{n−1} M(n−1,i)M(i,k−1)). Claims: (i) Q_{2^n} = Σ_k
M(n+1,k)x^k for all n ≥ 0; (ii) for L ≥ 0, 0 ≤ m < 2^L, R_{2^L+m} = Σ_k T(m,k)x^k R_{2^{L−k}},
equivalently Q_{2^L+m} = Σ_{k ≤ ℓ(m)+1} T(m,k) Q_{2^{L−k}}; plus a radix-b analogue.

Source: MathOverflow 509248 (asked 2026-03-18 12:33 UTC by user587997; no answers or comments as
of review, read via the API). It conjectures exactly (i) and (ii) with these conventions
(ℓ(0) = −1, so m = 0 is the trivial case) and asks for a proof. The entry proves both for all n.
The catalog/RANKING wording ("both non-squashing row polynomial identities; new candidate is a
proof of the dyadic block formula, power-of-two identity independently prior-implied") is
accurate. No Lean badge.

## 2. Correctness

Read in full. (ii): RHS differences T(m,k) − T(m−1,k) = T(⌊m/2⌋,k−1) give x·RHS_{L−1}(⌊m/2⌋) =
x R_{2^{L−1}+⌊m/2⌋} by the previous block (⌊m/2⌋ < 2^{L−1}), which equals the LHS difference
x R_{⌊(2^L+m)/2⌋} ✓; base m = 0 ✓; reversal at degree L+1 uses deg R_{2^{L−k}} = L−k+1 ✓.
(i): Q_{2^j} = Q_{2^{j−1}} + x Q_{2^j−1} by reversing the recurrence (degrees j+1 and j) ✓;
expansion of Q_{2^j−1} by (ii) with [x^i] (B_j − B_{j−1}) = T(2^{j−1}−1, j−i) ✓; the telescoping
sum, using b_{i−1,i} = 0, gives B_{j+1} = 1 + x Σ_i b_{j,i}B_i, i.e. the A078121 recurrence ✓
(including the diagonal M(n,n) = 1). The slack-variable comparison with Epstein's coefficient
formula (doubling weights 1,…,2^{k−1} and filling with units) ✓.

Recomputed: Sloane–Sellers' exact counts a(n,k) (their Theorem 5 recurrence) satisfy
T(n,k) = a(2n,k+1) for 1 ≤ n ≤ 40 (scratch), so the A089177 triangle defined by the recurrence is
consistent both with the entry's "total at most n" reading (checked by the bundled script by direct
enumeration for n ≤ 40) and with Sloane–Sellers' exact counts at 2n.

## 3. Edge cases and hypotheses

m = 0 and the L = 0 block; j = 1 start (B_1 = 1+x); ℓ(0) = −1 convention matches the question.
The O((log n)^3) arithmetic-operation remark is not needed for either identity.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MathOverflow 509248 | the question | read via API |
| Sloane–Sellers, arXiv:math/0312418 (Discrete Math. 294 (2005) 259–274), Thm 5, (25)–(27) | context; column g.f. | PDF opened, §4 read |
| OEIS A089177, A078121 | definitions, conjectural coefficient formula | fetched |
| Epstein, oeis-proofs `A000123.md`, Thm 7.3 | prior proof of the A078121 coefficient formula | raw file at the cited commit opened, Thm 7.3 read; commit date could not be retrieved (GitHub API not available here); the page mentions 22 July 2026 |
| Bowles, two requested recurrence proofs | distinct question | URL resolves; JavaScript-rendered, content not read |
| Epstein, `A078121-diagonal.md` | distinct question | raw file resolves; not read |

## 5. Prior work

Queries: OEIS A089177, A078121 entries; arXiv/web search for non-squashing row polynomials and
A078121/A089177 identities (only Sloane–Sellers and OEIS); Zenodo `"non-squashing"`,
`"nonsquashing"`, `A089177`, `A078121`, `"509248"`, `Kurkov AND conjecture`. Zenodo hits:
25117758 "A dyadic remainder formula for non-squashing partition rows" (single version, created
2026-12-12T09:04:33Z, after the public release) — PDF not opened; its abstract states identity (ii)
with the same first-difference proof and obtains (i) from Sloane–Sellers §4 and the A078121
coefficient proof. 25116396 (A078121 diagonals, 2026-12-12) and 24859248 (2026-12-05, a different
Kurkov/Hanna question) are unrelated to (ii). ZENODO-OVERLAPS.md has no row for Wave 50.1.

Classification: NO-EARLIER-MATCH for (ii) (negative search; the only match is the later record).
(i) is prior-implied (ALTERNATIVE-PROOF level), as the file and catalog already say. Added the
later record as "a later record (created …, after this collection's public release)" and
sharpened the Sloane–Sellers citation.

## 6. Reproducibility

`python3 checks/check-non-squashing-dyadic.py` from the entry directory — exit 0, 0.3 s, prints
"PASS: 16,383 binary + 16,384 nonbinary entire blocks/rows; 13 matrix anchors; 40 direct
cumulative partition rows". Read the code: it checks the unreversed block identity on every n ≤
16383 (radix 2) and n ≤ 4096 (radices 3,4,5,7), the anchors against the A078121 recurrence for
j ≤ 13, and the "total at most n" interpretation by direct enumeration. SANITY-ONLY.

## 7. Changes made

- ce31f58 [Wave 50.1] Sharpen Sloane-Sellers credit and add prior-work section
- b072983 [Wave 50.1] Separate a coefficient bracket from its parenthesis
- [Wave 50.1] Add review report (this file)

## 8. Open gaps and coordinator requests

None open. Credit column could add: "Same block identity in a later record, Zenodo 25117758
(created 2026-12-12, after public release)." Rank 257 looks about right (proof request answered by
a short induction).
