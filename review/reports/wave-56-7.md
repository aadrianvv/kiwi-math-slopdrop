---
id: Wave 56.7
rank: 57
path: results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — Zhang–Kitaev 2503.22067 Thm 2 (formula, question open); Ma 2611.37621 does n−3 only
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Real-rootedness of W_{n,n-4} for all n is Lean-checked relative to the published Zhang–Kitaev Theorem 2, whose Lean transcription matches the paper and which I brute-forced for n ≤ 8; fixed a wrong section reference and added premise, credit and replay text.
---

## 1. Statement reviewed

$W_{n,t}(x)=\sum x^{\mathrm{des}\,\pi}$ over $\pi\in S_n$ with $s^t(\pi)=\mathrm{id}$ (West
stack-sorting). Claim: $W_{4,0}=1$ and for all $n\ge5$, $W_{n,n-4}$ has $n-1$ distinct negative
zeros (so full degree, real-rooted, simple). Source: Zhang–Kitaev arXiv:2503.22067v3 (13 Sep
2026), opened: Theorem 2 (p. 4) gives the formula; §6 (p. 23) cites Bóna's real-rootedness
conjecture for all $W_{n,t}$ and says it remains unproved, with $n-2$ known. The entry settles
the $t=n-4$ diagonal only, as its header says. The header's "§5" was wrong (v3 §5 proves the pattern-avoiding
Theorems 3–8; the open-problem remarks are §6) — fixed.

**Lean statement**: `west_diagonal (formula : ZhangKitaevFormula) : westDescentPoly 4 0 = 1 ∧
∀ n ≥ 5, DistinctNegativeRoots (westDescentPoly n (n-4)) (n-1)`, where `westDescentPoly`
sums $X^{\mathrm{des}}$ over permutations sorted by $t$ iterations of `westStackSort`
($LnR\mapsto s(L)s(R)n$), and `ZhangKitaevFormula` is, for $n\ge6$,
$6W_{n,n-4}=6A_n-26XA_{n-2}-(15n-30)X(X+1)A_{n-3}-((3n^2-12n+10)(X^3+X)+(12n^2-48n+28)X^2)A_{n-4}$
— term-by-term identical to ZK Theorem 2 (checked against the PDF). Also unconditional
`west6_formula_diagonal` for the explicit polynomial. At this review the badge was 🟡 because
the formula remained a premise; the strict closure addendum below supersedes that status.

## 2. Correctness

Basis `Lean + read`. The uncovered part is the premise. Checked: (i) Lean premise = ZK
Theorem 2 verbatim; (ii) independent brute force of $W_{n,n-4}$ by West sorting for
$n=5,\dots,8$ agrees with ZK's formula ($n\ge6$) and with the stated $n=5$ polynomial;
(iii) sympy check that the writeup's Cayley form $F=C_{m+2}-D(\tfrac{13}3P+5mzQ+cR)$,
$c=(3m^2-4)z^2-m^2+\tfrac83$, equals $(1+z)^{n-1}W_{n,n-4}((z-1)/(z+1))$ for $6\le n\le13$,
and the recurrence $C_{j+1}=DC_j'+2zC_j$. The residue comparison for $m\ge128$ and the
finite bridge are Lean-checked and were read for coherence only. ZK Theorem 2 itself is a
published (arXiv, v3) result taken as a black box, as in Lean.

## 3. Edge cases and hypotheses

$n=4$ ($t=0$, identity only) and $n=5$ (roots via $-5\pm\sqrt7$) handled separately; even $n$
gives the root $-1$. Threshold $m\ge128$ ⇔ $n\ge130$ meets the certificate range $6..129$.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Zhang–Kitaev arXiv:2503.22067v3, Thm 2, §6 | formula for $W_{n,n-4}$; open question | opened and read; brute-forced n ≤ 8 |
| Ma arXiv:2611.37621v1, Cor. 3.4, §4 | Eulerian interlacing, operator method; n−3 prior | opened; Cor. 3.4 and §4 read; no n−4 result |
| P. B. Zhang arXiv:1408.4235; Brändén | n−2 diagonal (credit only) | arXiv listing |

## 5. Prior work

Queries (arXiv API): `abs:"stack-sortable" AND abs:"real-rooted"`, `abs:"stack-sortable" AND
abs:descent`, `abs:"stack-sortable" AND abs:"real zeros"`, `au:Ma_Shi-Mei AND abs:Eulerian`;
full-text grep of Ma 2611.37621 for "n − 4" (only degree counts, no $W_{n,n-4}$ result).
No proof for $n-4$ found. NO-EARLIER-MATCH; ingredients credited (ZK formula, Ma's operators
and interlacing). GitHub not reachable from this environment.

## 6. Reproducibility

Finite bridge is theorem-critical for the paper proof (Lean-checked); the large-$m$ part is
pure proof (Lean-checked) → MIXED. Runs from the clean worktree:
`python3 …/checks/west-n-minus-4-verify.py` → exit 0, 0.5 s, "All 124 finite bridge indices
6–129 verified with 4092 exact sign points." (matches baseline);
`(cd formalization && python3 ../…/checks/replay-lean-finite.py KiwiLean/Wave56_7FiniteHybrid.lean
../…/checks/west-n-minus-4-sign-certificate.txt)` → exit 0, 0.2 s, "WestFiniteCheck replay
passed for 124 rows and 4092 exact dyadic signs." Lean not built. Commands added to the file.

## 7. Changes made

- d80f9b9 [Wave 56.7] Fix source section reference; state the Zhang-Kitaev premise; add prior-work and replay sections

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column for Wave 56.7, replace
"Real-rootedness at n-4 (Kitaev–Zhang v3 §5 leaves n-4 open; known n-2 is distinct)." with
"Real-rootedness at n−4, relative to Zhang–Kitaev's Theorem 2 formula (their v3 §6 leaves real-rootedness open); the n−2 (Brändén; Zhang) and n−3 (Ma, arXiv:2611.37621) diagonals are prior and distinct."
Rank 57 looks reasonable.

## Addendum (25 December 2026): unconditional strict cold closure

A fresh semantics audit confirmed that `westDescentPoly` sums descent monomials over actual permutation words sorted by iterated `westStackSort`, and that `DistinctNegativeRoots` proves nonzero full degree `n−1`, root cardinality `n−1`, nonduplication, and strict negativity. The final `west_diagonal_verified` covers the base value and every `n≥5`. Crucially, `zhangKitaevFormula_verified` now proves the formerly external coefficient identity from the actual map by exact profile classification/tallies and generating-function extraction.

The strict source-hashed 177-module cold replay passed from an empty local olean directory with warnings as errors and `--error=hasSorry`. All 175 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound` (some computational reports use fewer), and the whole-closure scan found no `sorry`, `admit`, `native_decide`, or custom axioms. See `formalization/WAVE56-7-SCOPE.md` and `formalization/replays/check-wave56-7-cold.sh`.
