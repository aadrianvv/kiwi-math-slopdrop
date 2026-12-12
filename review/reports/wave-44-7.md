---
id: Wave 44.7
rank: 257
path: bijections-and-methods/wave-44-7-necklace-fixed-max-position/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — count computable via necklace ranking (Sawada–Williams; Kociumaka–Radoszewski–Rytter arXiv:1510.02637, automaton walk counting); explicit formula and asymptotic not found
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The Burnside sum of threshold-automaton traces correctly counts necklaces whose j-th letter (in the least rotation) is k−1, and the fixed-j asymptotic λ^n/n is correct for j, k ≥ 2; the method is close to known ranking automata, so the contribution is an explicit formula rather than a closed form.
---

## 1. Statement reviewed

For k ≥ 1, 1 ≤ j ≤ n: the number of k-ary necklaces of length n (least rotation a_1⋯a_n) with
a_j = k−1 equals (1/n) Σ_{d|n} φ(n/d) Σ_{p ∈ [k]^j, p_j = k−1} (tr B_p^d − tr C_p^d), where B_p
(C_p) is the j×j transfer matrix of the automaton accepting periodic streams all of whose length-j
factors are ≥ p (> p). For fixed j, k ≥ 2 the count is λ^n/n + O(θ^n/n), θ < λ, with λ the positive
root of x^j = (k−1)(x^{j−1}+⋯+x)+1; analogous growth for any nonzero prescribed letter b.

Source: MathOverflow 326691 (asked 29 Mar 2019, no answers; read with comments via the
StackExchange API). It asks for the number of necklaces with a_j = k−1 and whether a closed form
exists. The entry gives an exact finite formula (k^{j−1} matrices of order j) and asymptotics, not
a closed form; the file's scope line says "direct finite matrix expression", which is accurate, and
the catalog text ("exact direct matrix-trace formula … count algorithmically implied by existing
ranks") is accurate too. No Lean badge.

## 2. Correctness

Read in full. Automaton: the set of matched prefix lengths after reading a stream is the border
chain of the longest one below j, so the state set {0,…,j−1} suffices; rejecting a letter below
p_{i+1} for an active i detects exactly a factor < p; the strict variant also rejects a full match ✓.
Closed walks of length d ↔ d-letter words whose periodic stream satisfies the threshold, including
d < j (state determined after j−1 steps) ✓. Least rotation's j-prefix = minimum circular j-factor,
so weak minus strict counts min factor exactly p; Burnside over rotations with the d = gcd(n,r)
reduction ✓.

Asymptotics: for p* = 0^{j−1}M, a factor is < p* iff it is 0^{j−1}a with a < M, giving the zero-run
graph; first-return decomposition gives the displayed equation ✓; λ > 1 and uniqueness of the
positive root (Descartes) ✓; the strict graph is a proper subgraph of an irreducible one, so smaller
Perron root ✓; sandwich between "min factor = p*" and "min factor ≥ p*" (p* is the smallest j-word
ending in M) ✓; proper divisors O(n λ^{n/2}) ✓. j = 1 (count 1, λ = 1) is correctly excluded.
Generalisation to b: last multiplicity k−b ✓.

Recomputed: the bundled formula against an independent necklace generator (FKM algorithm) for
k = 2, n ≤ 16; k = 3, n ≤ 10; k = 4, n ≤ 7; k = 5, n ≤ 6 (positions j ≤ 6 and j = n) — see §6 for the
outcome; the four lefttosolve tables (n,k) = (6,2),(4,3),(5,3),(6,3) are reproduced; k = j = 2 gives
OEIS A000358 as it must (least rotation starts 01 or is 1^n iff no cyclic 00). Normalised ratios
count·n/λ^n at n = 10…40 for (k,j) ∈ {(2,2),(2,3),(3,2),(3,3),(4,2)}: see §6.

## 3. Edge cases and hypotheses

k = 1 (answer 1) ✓; j = n (prenecklaces of length n−1, per the MO comment) covered by the formula;
d < j handled. The asymptotic is for fixed j; uniformity in j is not claimed.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MathOverflow 326691 | the question | read via API (question and comments) |
| Sawada–Williams, "Practical algorithms to rank necklaces, Lyndon words, and de Bruijn sequences" | context (rank differences give the count) | PDF opened (title/abstract) |
| Kociumaka–Radoszewski–Rytter, arXiv:1510.02637 | context, added in review | PDF opened, §1 and §4 skimmed |
| lefttosolve.com/p/mo-326691 | four small cases | page fetched |
| Perron–Frobenius, Burnside | standard | — |

## 5. Prior work

Queries: arXiv search `ranking Lyndon words`, `Kociumaka Radoszewski Rytter Lyndon` (found
1510.02637); OEIS for the k=2, j=2,3,4 and k=3, j=2 count sequences (only j=2,k=2 found: A000358);
lefttosolve page (formal proof of four finite cases only; credited 2026-12-06, the page says the
problem remains open). Zenodo: `"326691"` (unrelated), `"Count necklaces with fixed substring"`
(0), `necklaces AND "fixed position"`, `title:necklace AND title:position`,
`title:necklaces AND (lexicographically OR Lyndon)`, `necklace AND "least rotation"`,
`necklaces AND "at position"`, `Lyndon AND "position j"`, `necklace AND "prescribed letter"` —
several necklace notes from early December 2026, none on letters at a fixed position of the least
rotation. ZENODO-OVERLAPS.md has no row for Wave 44.7.

Classification NO-EARLIER-MATCH for the explicit formula and the asymptotic (negative search). The
counting is algorithmically implied by ranking (Sawada–Williams; KRR), and KRR's walk counting in an
automaton on prefixes of a threshold word is close to the device used; I added this credit.

## 6. Reproducibility

`python3 checks/replay-necklace-max-position.py` from the entry directory — exit 0, 1.4 s, "133
exact position counts across 5674 indexed words". SANITY-ONLY. Independent scratch check results:
189 counts (k = 2, n ≤ 16; k = 3, n ≤ 10; k = 4, n ≤ 7; k = 5, n ≤ 6; positions j ≤ 6 and
j = n) agree between the bundled formula and an FKM necklace generator. Normalised ratios
count·n/λ^n at n = 10, 20, 30, 40: (k,j) = (2,2) 1.220, 1.013, 1.001, 1.0001; (2,3) 0.880, 0.936,
0.980, 0.994; (3,2) 0.879, 0.977, 0.996, 0.9995; (3,3) 0.509, 0.595, 0.691, 0.772 (the gap to 1
shrinks geometrically, by about 0.75 per 10 steps, consistent with θ close to λ); (4,2) 0.657,
0.856, 0.944, 0.979.

## 7. Changes made

- d8154a9 [Wave 44.7] Add prior-work section and replay note
- [Wave 44.7] Add review report (this file)

## 8. Open gaps and coordinator requests

None open. Optional `catalog.tsv` credit column (currently empty): "Count computable from
necklace ranking (Sawada–Williams; Kociumaka–Radoszewski–Rytter arXiv:1510.02637, automaton walk
counting); k=j=2 is OEIS A000358; new: explicit Burnside trace formula over prefixes and the
fixed-j growth constant." Rank 257 looks about right (an explicit formula for an easy-to-compute
count).
