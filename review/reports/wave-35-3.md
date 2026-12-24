---
id: Wave 35.3
rank: 168
path: bijections-and-methods/wave-35-3-restricted-permutations-track-algorithms/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — closest Padhi arXiv:2608.11290 §5 (same residue relabeling and block inclusion–exclusion, for holonomicity; no complexity bound) and Spahn–Zeilberger's inclusion–exclusion
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The track/block inclusion–exclusion with the alternating-suffix recurrence computes a_{r,s}(n) and b_{r,s}(n) exactly in O(n^{2r}) arithmetic operations (O(n^6) for the requested (3,3) cases); correct, replay passes and matches OEIS through n = 40; the same relabeling and block weights in Padhi's August 2026 arXiv paper are now credited.
---

## 1. Statement reviewed

For fixed r, s ≥ 1: a_{r,s}(n) = #{π ∈ S_n : π_{i+r} − π_i ≠ s ∀i}, b_{r,s}(n) also forbidding −s. Claim:
each is computable with O(n^{2r}) arithmetic operations and O(n^{2r−1}) integer cells (integers of
O(n log n) bits). Source: Spahn–Zeilberger arXiv:2211.02550v3 (Enumer. Combin. Appl. 3(2) (2023)
S2R10), PDF opened; end of the Postscript: "design and implement O(n^6) algorithms to compute
a_{3,3}(n) and b_{3,3}(n)". By analogy with Matsuo's O(n^4) per term for (2,2) stated just before,
"O(n^6)" is per term; the entry gives O(n^6) per term for (3,3) and an implementation, so it answers
the request as posed. The entry said "end of §9" and "(2023)" with a 2022 arXiv link; now quoted
with the journal reference. Scope line accurate after the credit update.

## 2. Correctness

Targeted read of the whole file; checked in full:
- Inclusion–exclusion model: positions split into r tracks (residues mod r), values into s chains
  (residues mod s); a bad pair is a chain bond (x, x+s) placed at consecutive track positions i, i+r
  (increasing for a, either order for b). Selected bonds form blocks = runs in a chain; a block of
  length ℓ occupies consecutive positions of one track, in forced order (signed) or 2 orientations
  for ℓ ≥ 2 (absolute: an injective path embedding into a path graph is monotone). Weight
  (−1)^{ℓ−1}ν_ℓ; given loads, a track with z_j blocks has z_j! orders. Correct.
- DP over the concatenated value chains: D(W,Z) = Σ_j Σ_{t≤L}(−1)^{t−1}ν_t D(W − te_j, Z − e_j);
  signed D = Σ F_j, absolute D = Σ(2F_j − D(W − e_j, Z − e_j)); F_j(W,Z) = D(W − e_j, Z − e_j) −
  1_{L>1} F_j(W − e_j, Z), checked by the index shift (when L > 1 the shorter prefix ends in the same
  chain with L − 1). Answer Σ_Z D(h,Z) Π z_j!. Correct.
- Counts: O(n^r) load vectors × O(n^r) block vectors, O(r) work each; two load layers of
  O(n^{r−1}) × O(n^r) cells; coefficient bound (4r)^n before factorials. Correct.
- Base cases n ≤ max(r,s) give n!. Correct.
Code read: `track_count` implements exactly this recurrence (`restart` = chain start ⇔ L = 1, tuple
slot 0 = D, slots 1..r = F_j), exact Python integers.

## 3. Edge cases and hypotheses

Empty chains/tracks (n < r or n < s) handled by the n! base case; z_j = 0 forced when w_j = 0;
r = 1 or s = 1 included (brute-force test covers r, s ∈ {1..4}).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Spahn–Zeilberger arXiv:2211.02550 / ECA 3(2) 2023 S2R10 | request; inclusion–exclusion idea | PDF opened; abstract, Final Challenges, Postscript read; journal data by web search |
| Padhi arXiv:2608.11290 (added) | — (same relabeling and block weights; holonomicity) | PDF opened; §5 read |
| Padhi GitHub repository | holonomicity code | not reachable (github.com blocked in this environment) |
| Zeilberger's page for the paper | acknowledgment of Padhi (added 14 Aug 2026) | opened |
| OEIS A189282, A117574 and b-files | comparison values | opened; n = 10,15,20,25,30,40 compared |

## 5. Prior work

arXiv API: `au:Padhi` (found 2608.11290), `all:2211.02550` (only the paper), `abs:permutations AND
abs:"places apart"` (0), `abs:Matsuo AND abs:permutations` (only SZ), `abs:"forbidden differences"
AND abs:permutations` (0). Web: Zeilberger's page (Padhi acknowledged; no O(n^6) statement) and the
companion page "Neighbors Can't Stay Neighbors…" ("Yet To Be Written", no algorithm). Zenodo API:
`"2211.02550"`, `A189282`, `A117574` (0 each), `"Spahn" "Zeilberger"` (He's WZ/supercongruence notes,
unrelated), `"places apart" permutations` (noise). Local He records: `2211.02550|A189282|A117574|
A189281|A110128` (0), `Spahn|Zeilberger` (18, all on other topics), `places apart|semi-leaper|Matsuo`
(0). Padhi's §5 has the interleaving (residue) bijection, a two-layer inclusion–exclusion with block
factors x/(1+x) and (x − x²)/(1+x), and a holonomicity proof, but no algorithm with a complexity
bound; OEIS terms beyond n = 48 come from Padhi by an unstated method. Classification
NO-EARLIER-MATCH for the O(n^{2r}) algorithm; ingredients credited.

## 6. Reproducibility

`python3 checks/restricted_permutations_tracks.py --check` from the entry directory: exit 0, 0.97 s;
288 brute-force comparisons (n ≤ 8, r,s ≤ 4, both variants) pass; OEIS values at n = 10, 15, 20
asserted; printed n = 25, 30 values agree with the b-files (checked). Extra: `… 40` and
`… 40 --absolute` (≈1 s each) agree with b-file entries a(40). With no arguments the script exits 2
(baseline; ARCHIVE-REQUESTS §C) — now documented. Reproducibility section added.

## 7. Changes made

- 1b56e95 [Wave 35.3] Credit Padhi's arXiv paper for the residue relabeling and block weights; document the replay

## 8. Open gaps and coordinator requests

No mathematical gap. ARCHIVE-REQUESTS §C (Wave 35.3, "exits 2: provide n or --check") can be closed:
the command `--check` is now documented in the proof file. Requests:
- `catalog.tsv` credit column: "Request: Spahn–Zeilberger, Enumer. Combin. Appl. 3(2) (2023) S2R10, postscript. Residue relabeling and block inclusion–exclusion also in J. S. Padhi, arXiv:2608.11290 (Aug 2026), §5 (holonomicity). Retained: the constant-work-per-state DP with an O(n^(2r)) arithmetic-operation bound, signed and absolute, with implementation."
- Rank 168 is reasonable.
