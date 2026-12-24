---
id: Wave 46.7
rank: 191
path: results/enumerative-combinatorics/wave-46-7-dyadic-simultaneous-core-counts/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — same all-s clipped recursion and total 13 = 1233 stated as the open-math-agents formal target mo-402670 (29 Nov 2026), proved in Lean in PR #215173 (commit 2026-12-06 19:07 UTC); growth law and s-core version only here
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The block-interval hook description, clipped recursion and (ln s)²/ln 2 growth for binary (s,s+1)- and s-cores are correct; the recursion itself was a public Lean target before 2 Dec and was proved in Lean on 6–7 Dec, so only the growth law and single-core version are new; an independent brute-force replay (s ≤ 20) was added.
---

## 1. Statement reviewed

f_s = #binary partitions (parts powers of 2, empty partition included) with no hook s or s+1;
c_s = same with no hook s. (i) f_s, c_s equal explicit nested clipped-multiplicity sums for all s
(an s^{O(log s)} algorithm); (ii) ln f_s, ln c_s = (ln s)²/ln 2 + O(ln s ln ln s).
Source MO 402670 (Amdeberhan, Aug 2021; question and comments fetched via the StackExchange API, no
answers): "What is the total number f_{s,s+1} of (s,s+1)-core binary partitions?" with
f_{1,2..5,6} = 1,2,4,9,19 (empty partition included, consistent with the entry). Stanley's comment
asks for s-cores. The entry gives an algorithmic answer plus growth; no closed form claimed, and the
file says so. Added a Statement paragraph. The old scope line said "sharp logarithmic asymptotic";
it is a leading-order log asymptotic. Rewritten.

## 2. Correctness

Read in full. Block intervals: hook at column c ∈ (L_{i−1}, L_i] of a row of length L_j with r
same-length rows below is L_j − c + 1 + r + S_{ij}; c and r range over intervals, so the hook set
of the block is the full interval [L_j − L_i + 1 + S_{ij}, L_j − L_{i−1} − 1 + S_{ij} + m_j] ✓.
Clipped bound: if ℓ_{ij} ≤ s, the interval must end below s: m_j ≤ s − L_j + L_{i−1} − S_{ij} ✓;
if ℓ_{ij} = s+1 the bound s+1 − L_j + L_{i−1} − S_{ij} = 1 − L_i + L_{i−1} ≤ 0, so no multiplicity
✓; if ℓ_{ij} > s+1 no constraint ✓. Adding longer rows on top leaves earlier hooks unchanged, so the
step-by-step test is exact ✓. i = j term gives m_j ≤ s − (L_j − L_{j−1}) and L_j ≤ 2(s−1) ✓.
Growth: upper s^J, J = log₂ s + O(1) ✓; lower (⌊s/(2J′)⌋+1)^{J′}: at most s/2 rows, longest
row ≤ s/2, so all hooks ≤ s−1 ✓; log = (ln s)²/ln 2 − (ln s ln ln s)/ln 2 + O(ln s) ✓. The Lean
`room` in the public target (column-wise min of s − b, zero at b = s+1) is the same recursion.

## 3. Edge cases and hypotheses

s = 1: only the empty partition (f_1 = c_1 = 1) ✓. Empty partition counted, as in the source's
examples. Single-core formula uses b = s and the test ℓ ≤ s ✓ (replayed).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 402670 + comments (Stanley, Fabian) | question; finiteness remarks; small values | opened (StackExchange API) |
| Left to Solve page mo-402670 | formal target, accepted proof | opened (WebFetch) |
| open-math-agents `statements/mo-402670.lean` | same recursion `total`, value 1233 | raw file read; commit date 29 Nov 2026 from the GitHub history page (one commit, 5d668b5); file present at the PR base commit 06298ba (2026-12-03 05:24 UTC), checked by git |
| PR #215173 `proofs/mo-402670.lean` | Lean proof of the target | fetched refs/pull/215173/head by git: commit 9900f89, 2026-12-06T19:07 UTC, author J. Gadikian; theorem list read, not the proof |
| Anderson (2002) | context only | not re-opened (cited for context) |

## 5. Prior work

OEIS: 1,2,4,9,19,33,62,109,220; 1,3,9,19,53,93,161; 2,8,18,52,92,160 — no match. arXiv:
`abs:"binary partitions" AND abs:core` (3, unrelated), `abs:"core partitions" AND abs:"powers of 2"`
(4, unrelated t-core congruences). Zenodo: `"binary partitions" core`, `title:"binary partitions"`
(He 24804985, 24800522: log-concavity/recurrence, unrelated), `402670` (0 relevant),
`"binary core partitions"` (0), `"multi-core binary"` (0), `"(s,s+1)-core" binary` (noise). Web
search: nothing on binary cores. Closest: the public formal target (pre-2-December assertion of the
exact recursion and of 1233) and its Lean proof (6–7 Dec, inside the parallel-work window). The
entry's previous text said that the record did not identify `total`; it does — `total` is the
recursion. Classification NEW-EXTENSION: exact recursion = publicly stated before 2 Dec, proved in
Lean in parallel; growth law and the s-core version are not in the target, the PR or the thread.

## 6. Reproducibility

No check was bundled although the text said "the included replay gives". Added
`checks/check_binary_cores.py`: independent DFS with full hook recomputation (parts up to 4s) vs.
the clipped formula, plus the growth-bound inequalities. `python3 checks/check_binary_cores.py`
(s ≤ 16): exit 0, 32 s. `python3 checks/check_binary_cores.py 20`: exit 0, 7 min; values equal the
entry's 543, …, 23281 and s-core values 1, 3, 9, 19, 53, …, 65916 (agree with Fabian's comment up to
s = 12). Role SANITY-ONLY. Reproducibility section added.

## 7. Changes made

- d202d03 [Wave 46.7] Credit the public Lean target and proof of the clipped recursion; add statement and replay

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "Same all-s clipped recursion and value 1233 at s=13: formal target of open-math-agents / Left to Solve problem mo-402670 (statement committed 29 Nov 2026), proved in Lean in PR #215173 (6-7 Dec 2026). Finiteness remarks and small values: Stanley and Fabian in the MO thread. Only here: leading growth (ln s)^2/ln 2 and the single-core version."
- `catalog.tsv` scope column: "MathOverflow 402670: paper proof of the all-s clipped-multiplicity recursion for binary (s,s+1)-cores (also a public Lean target); ln f_s = (ln s)^2/ln 2 + O(ln s ln ln s), also for binary s-cores."
- Verification-status icon ⬜→⚙️ (sanity check bundled).
- Coordinator: consider whether the Dec 6–7 Lean proof of the recursion warrants the overlapping-work notice; the recursion itself was a public assertion before 2 Dec.
- Rank 191: the new content is a short elementary growth estimate; consider moving down.
