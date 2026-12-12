---
id: Wave 53.3
rank: 243
path: removed before inclusion of this review batch
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: KNOWN-RESULT — whole theorem (both parities, Sym² of an n-cycle, same conjugating basis) is B. Zhang, Zenodo 23655610 (created 2026-10-26 04:02 UTC), Thm 1.1; n×n ingredient is Stelzer–Yong arXiv:2410.23009 Prop. 4.3 + Lemma 5.2
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The MO 511647 matrix is the symmetric-square action of Stelzer–Yong's matrix A_n, hence conjugate to Sym² of an n-cycle with the stated characteristic polynomial and A_n^n = I; correct, but the whole theorem is in Zhang's ICLUE report on Zenodo of 26 Oct 2026, and the entry's own prior-work line misdescribed Stelzer–Yong's Lemma 5.2.
---

## 1. Statement reviewed

For the $`\binom{n+1}{2}\times\binom{n+1}{2}`$ integer matrix $`A_n`$ defined by the block scheme of
MO 511647 (taobaozhe, 25 May 2026): $`A_n`$ is integrally similar to the permutation of degree-2
monomials induced by an $`n`$-cycle; hence $`\chi_{A_n}=(t^n-1)^{(n+1)/2}`$ ($`n`$ odd),
$`(t^n-1)^{n/2}(t^{n/2}-1)`$ ($`n`$ even), and $`A_n`$ has exact order $`n`$. The question asks for the
odd case (conjecture and the stronger $`A_n^n=I`$); the entry answers both and adds even $`n`$.
Statement and scope lines accurate. MO question: 0 answers; one comment by the asker.

## 2. Correctness

Read in full. The entrywise identification of $`A_n`$ with the coefficient action of
$`M\mapsto BMB^\top`$ (column blocks = $`\{(a,j+1)\}`$, outputs ordered the same way) ✓; $`SB=PS`$ with
cumulative sums ✓ ($`z'_n=y_1=z_1`$); orbit count ✓. Independent recomputation (sympy, scratch):
built $`A_n`$ from the question's scheme for $`2\le n\le9`$ (the $`n=5`$ case reproduces the
question's printed matrix); it equals the coefficient action of $`B`$ entrywise; characteristic
polynomial = displayed formula; exact order $`n`$. No issue.

## 3. Edge cases and hypotheses

$`n=2`$ ($`3\times3`$, $`\chi=(t^2-1)(t-1)`$) ✓; $`n=1`$ excluded (scheme undefined) ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Stelzer–Yong, arXiv:2410.23009 (v2) | background; (added) Prop. 4.3 and Lemma 5.2 | PDF opened; §§1, 4.2, 5 read |
| Zhang, Zenodo 23655610 (added) | — (same theorem) | PDF downloaded and read in full |

The entry said Stelzer–Yong's Lemma 5.2 concerns "a different, n-dimensional voting-weight
matrix". In fact the entry's $`B`$ *is* that matrix ($`A_d`$, $`d=n`$, Prop. 4.3); corrected by a
note in place (original wording kept).

## 5. Prior work

Queries: arXiv `abs:"RSK as a linear operator"`, `abs:RSK AND abs:eigenvalues` (9; Stelzer–Yong
only relevant), `abs:"Robinson-Schensted-Knuth" AND abs:"linear operator"` (2: Stelzer–Yong;
2504.05510 on diagonal entries, unrelated), `abs:"symmetric square" AND abs:"companion matrix"`
(0). Zenodo: `511647` (0), `"RSK as a linear operator"` (1), `RSK AND "linear operator"` (1),
`Stelzer AND Yong` (2), `RSK AND eigenvalues AND "roots of unity"` (0). MO thread read.
Finding: Zenodo record 23655610, B. Zhang, "Representation theory of general linear groups and
RSK as a linear operator" (ICLUE 2026 report; created 2026-10-26T04:02 UTC). Its Theorem 1.1:
the same $`A_n`$ (Example 1.2, $`n=4`$, checked entrywise equal to the question's scheme) is
similar to the symmetric square of an $`n`$-cycle permutation, minimal polynomial $`t^n-1`$,
characteristic polynomial exactly the entry's two-case formula; Lemma 2.2 uses the same
cumulative-sum basis; §4 proves $`A_n=\mathrm{RSK}_{(2n-2,2),(2^n)}`$. Created before 2 December
2026 → KNOWN-RESULT. Nothing in the entry goes beyond it (integral similarity is implicit in
Zhang's unimodular basis change).

## 6. Reproducibility

No computation in the proof; nothing bundled. Recomputation recorded in a short
Reproducibility section of the proof file.

## 7. Changes made

- f270e62 [Wave 53.3] Credit Zhang's report and correct the Stelzer–Yong citation

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` scope/credit: "MO 511647: the matrix is the symmetric-square action of Stelzer–Yong's A_n, conjugate to Sym² of an n-cycle; characteristic polynomial and A_n^n = I. Known: the same theorem is B. Zhang, Zenodo 10.5281/zenodo.23655610 (26 Oct 2026), Thm 1.1; n×n case Stelzer–Yong Lemma 5.2."
- `RANKING.md` blurb: "MO 511647 matrix is Sym² of Stelzer–Yong's voting-weight matrix, so its characteristic polynomial is cyclotomic and A_n^n = I; the same theorem is in Zhang's Zenodo report of 26 Oct 2026 (exposition)."
- Rank 243: should move down or out of the ranked results (known result, exposition only).
