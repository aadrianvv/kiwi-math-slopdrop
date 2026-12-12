---
id: Wave 43.7
rank: 203
path: results/enumerative-combinatorics/wave-43-7-parity-alternating-321-avoiders/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — same residue-queue recurrence (both patterns, any modulus/shift) with an O(poly(n)(9/5)^n) bound in Z. He, Zenodo 24981967 (created 2026-12-08 17:10 UTC); O*(φ^n) via subsequence pruning and growth > 2.1 only in the entry
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The residue-queue recurrence, its O*(φ^n) state bound via periodic-subsequence pruning, the 123 reversal and the growth bound > 2.1 are correct and replay (A354208 to n = 50, A355089 to n = 42); He's Zenodo note of 8 Dec 2026 has the same recurrence with a weaker (9/5)^n bound.
---

## 1. Statement reviewed

N_m(n,c) = #321-avoiders with π(i) − i ≡ c (mod m). Claims: exact recurrence computing N_m(n,c)
with O*(ρ_m^n) cost (ρ₂ = φ); A354208 = N₂(n,0), parity-preserving 123-avoiders (A355089) =
N₂(n,(n+1) mod 2); growth of A354208 exists and exceeds 2.1. Source MO 424040 (Alexandersson,
June 2022; API: no answers, comments by Albert, Taylor, Zhang, Chow, bof) asks for "some more
efficient way of generating the above sequence? A generating function, or a recursion?" and is
also interested in 123. The entry gives an algorithmic recursion; no generating function claimed.
Statement paragraph and scope/credit header added.

## 2. Correctness

Read in full: bi-increasing characterization (both directions) ✓; queue semantics — X pending
excedance positions (strict, so a value may only consume a previous position), Y pending
nonexcedance values (weak, may be consumed at the same step) ✓; equal lengths ✓; the queue residues
determine all later tests, so merging states is exact ✓. Pruning: pending entries of X (resp. Y)
must be matched at distinct increasing future times with prescribed residues, so X+c and Y−c are
subsequences of the remaining periodic word (necessary, hence safe) ✓. State bound: each queue is a
subsequence of the prefix word and (shifted) of the suffix word; distinct subsequences of a period-m
word of length u number O(ρ_m^u) (greedy embedding ↔ compositions with parts ≤ m) ✓; pairs ≤
ρ^{2min(t,n−t)} ≤ ρ^n ✓. Reversal: σ(i) = π(n+1−i) has σ(i) − i ≡ n+1 (mod 2) ✓. Growth: direct
sums preserve the class (same shift on positions and values), unique indecomposable factorization,
b_j ≥ 0, Σ_{j≤36} b_j(10/21)^j > 1 checked in exact rationals by the script ⇒ subclass growth
> 2.1; supermultiplicativity gives existence of the limit ✓.

## 3. Edge cases and hypotheses

n = 0..3 (counts 1,1,1,1) replayed; empty queues with flags (0,0) require c = 0 ✓ (the code's
`flip` branch). C++ uses 128-bit counts, asserted n ≤ 60 ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 424040 | question; Albert/Taylor terms | opened (StackExchange API, question + comments) |
| OEIS A354208 (b-file to 50, Taylor), A355089 (b-file to 42) | published terms | entries and b-files downloaded |
| Reifegerste, arXiv:math/0212247 (added) | bi-increasing characterization (also proved in text) | cited by He; the entry proves it directly |
| He, Zenodo 24981967 (added) | — (parallel) | PDF opened and read in full (4 pp.) |

## 5. Prior work

Zenodo: `"parity-alternating"` (6, unrelated), `424040` (0), `A354208` (0), `"parity-preserving" 321`
(noise). arXiv: `abs:"parity-alternating" AND abs:avoiding` (0), `abs:parity AND abs:"321-avoiding"`
(2: Amaral–Gil–Weiner 2609.27096 on Riordan permutations; Lin–Liu–Yan 2409.01558 parity statistics —
neither counts this class). Web: OEIS only.
He 24981967 (created 2026-12-08 17:10:06 UTC, inside the parallel-work window), compared in full:
shared — bi-increasing decomposition, two residue queues with the same four transitions (He's table
(1,0) push both; (0,1) pop both; (1,1) replace left head; (0,0) replace right head is the entry's
rule written per flag pair), length pruning, the 123 reversal with shift (n+1) mod 2, arbitrary
modulus q and shift s. Only in He: a deterministic bit-operation count O(poly(n)(9/5)^n) via
4^h ≤ 4^{5n/12} and a history count; the remark that 171238^{1/20} > 9/5. Only in the entry: the
periodic-subsequence pruning and the stronger O*(φ^n) and O*(ρ_m^n) bounds (φ ≈ 1.618 < 1.8), and the
growth bound > 2.1 (He's direct-sum bound gives ≈ 1.83). The (9/5)^n record's bound does not imply
the entry's φ^n bound, but its recurrence is the same. Earlier: Taylor's terms to n = 50 (June 2022)
imply a non-listing method at that time (a(50) ≈ 5·10^15); He cites a "bitmask recursion" by Taylor
that we could not locate, so no pre-December published recursion was found. Classification
PARALLEL-WORK.

## 6. Reproducibility

`python3 checks/replay-parity-avoiders.py` from the entry directory: exit 0, 18.6 s; output
"37 published 321 coefficients and 20 independent brute-force comparisons passed", 123 values
[1,1,1,1,3,3,10,11,37,44], then 30 (468084856, 57567) … 44 (38030408176110, 6752094) — matches
baseline. `g++ -O2 -std=c++20` builds the C++ program (C++20 needed, not stated before); `pf 36 0`,
`pf 44 0` reproduce Python; `pf 50 0` = 5049662543694447 (29.9 s) = A354208(50); `pf n 1/0` for
n = 30, 36, 40, 41, 42 equals A355089 b-file. Brute force is independent (all parity-preserving
permutations, direct pattern test). Role MIXED: SANITY-ONLY for the algorithm, THEOREM-CRITICAL for
the exact coefficients behind the > 2.1 growth claim (checked against OEIS and recomputed).
Reproducibility section with commands and expected output added.

## 7. Changes made

- fce827d [Wave 43.7] Credit He's parallel residue-queue note and earlier counts; add statement and replay commands

## 8. Open gaps and coordinator requests

No gap. Requests:
- Overlap notice: He, Zenodo 10.5281/zenodo.24981967 (created 8 Dec 2026, 17:10 UTC) — same recurrence, weaker (9/5)^n bound.
- `catalog.tsv` credit column (currently empty): "Same residue-queue recurrence for both patterns and any modulus, with an O(poly(n)(9/5)^n) bound: Z. He, Zenodo 10.5281/zenodo.24981967 (created 8 Dec 2026, 17:10 UTC). Terms: Albert, Taylor (A354208 to n=50, 2022), Alexandersson (A355089). Only here: periodic-subsequence pruning giving O*(phi^n), and growth > 2.1."
- `catalog.tsv` scope column: "MathOverflow 424040: exact residue-queue recurrence for parity-preserving 321- and 123-avoiders in O*(phi^n) time (recurrence also in a parallel Zenodo note with a (9/5)^n bound); growth of A354208 exceeds 2.1."
- Rank 203: core recurrence shared with a parallel note; the remaining improvement is a complexity refinement; leave or move slightly down.
