---
id: Wave 13.1
rank: 207
path: bijections-and-methods/wave-13-1-antichain-merging-involution/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — formula and GF proof are Mühle, arXiv 1206.3922 (GF credited to Krattenthaler); no earlier combinatorial proof found
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The sign-reversing involution correctly proves Mühle's alternating-sum count of proper mergings of two antichains for all m, n (checked exhaustively for m, n ≤ 3), and the companion asymptotic expansions agree with exact values to n = 40; the enumeration itself is prior.
---

## 1. Statement reviewed

For disjoint antichains A, B with |A| = m, |B| = n, the proper mergings (partial orders on A ⊔ B
inducing the antichains; Mühle's (R, S) with R ∩ S⁻¹ = ∅) number
Σ_{i+j+k=m} multinomial(m; i,j,k) (−1)^k (2^i + 2^j − 1)^n. The file proves this by a
sign-reversing involution on triples (P, N, Z) of A with, for each b ∈ B, a choice of ∅, a
nonempty subset of P (arcs into b) or a nonempty subset of N (arcs out of b), sign (−1)^|Z|;
the involution toggles the least vertex of Z ∪ (unused part of P) between P and Z. Fixed points
(Z = ∅, P fully used) are in bijection with proper mergings. Companion (self-posed): an
expansion a(n) = 2·2^{n²} − 1 + 2n²2^{(n−1)²} + O(n³2^{n²−3n}) and its generalisation to every
fixed exponential order R.

Source: Mühle's open-problems page (fetched; undated) — "Sequence A215582 counts the number of
proper mergings of two antichains of the same size. The current proof uses a generating function
approach, but I would like to have a bijective one." The paper (arXiv 1206.3922v1, PDF read for
§1, §2.2, §4) adds that no bijection with "any other known mathematical object" was found. The
entry answers the request in the involution sense (a combinatorial proof of the alternating sum
with an explicit fixed-point bijection), for all m, n (the request is m = n). It does not map
mergings to a previously studied family; I recorded that nuance in the new Statement paragraph
rather than changing scope, since an involution proof is a standard meaning of "bijective proof"
for a signed formula. No Lean badge.

## 2. Correctness

Read in full (the file is short). Structure: a 3-element chain alternates sides, so its ends are
comparable elements of one antichain — impossible; hence every vertex is a pure source, pure sink
or isolated, and any cross-arc set with this property is transitively closed. Involution: moving
the least eligible vertex between Z and P keeps all choices valid (Z-vertices are never chosen;
an unused P vertex is unused), leaves the eligible set unchanged, flips the sign; it is an
involution. Fixed points: Z = ∅ and every P vertex has an outgoing arc; inverse map P = vertices
with outgoing arcs, N = the rest; each b's in/out set is determined (empty counted once). ✓.
Positive model and the "no zero row or column" restatement ✓.

Recomputed (scratch script, not bundled): for all 0 ≤ m, n ≤ 3, enumerated all signed objects,
checked the map is a sign-reversing involution, that fixed points map injectively to
(R, S)-pairs, and that #fixed points = signed sum = brute-force count of proper mergings = the
formula (e.g. (2,3) → 151, (3,3) → 1275). Values for m = n match A215582 up to n = 7.

Asymptotics: read the support argument in full. Bound i(k−i)+(n−i)(n−k+i) = n²−nk+2i(k−i) ≤
n²−nk+k²/2 ✓; the three k-ranges and the geometric sums ✓ (for general R: R+2 ≤ k ≤ n/(R+2)
gives O(n^{R+2}2^{n²−(R+3/2)n}), larger k loses ≥ n²/(2(R+2))); the over/under-counts for
supports ≤ R are polynomial ✓. Numerically, (a(n) − main)/(n³2^{n²−3n}) = 13.1, 7.72, 7.60,
7.80 at n = 6, 10, 20, 40 (limit 8, from the next term 4n·C(n,2)·2^{(n−1)(n−2)}), and the
R = 3, 4, 5 remainders normalised by n^{R+1}2^{n²−(R+1)n} stay bounded up to n = 40. g_11 = g_12 = 1
and the displayed next term ✓.

## 3. Edge cases and hypotheses

m = 0 or n = 0 give 1 (the empty-relation merging); the involution has no eligible vertex when
m = 0 ✓. The displayed n-expansion absorbs −2n² and −n²(n−1)² into the error, which is fine.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Mühle, arXiv 1206.3922 (2012), Discrete Math. 327 (2014) 118–129, Thm 4.1 | the formula, definition of proper merging | PDF opened; §1, §2.2, §4 read; journal ref from arXiv API |
| Mühle open-problems page | the request | fetched and read |
| OEIS A215582 (Kotesovec's limit, formula comment) | context, values | fetched |

## 5. Prior work

Queries: arXiv API `abs:"proper mergings"`, `all:"proper merging"`, `abs:mergings AND
abs:antichains` (only 1206.3922 and Mühle's 1301.1654 on stars and chains); Semantic Scholar
citations of 1206.3922 (one: 1301.1654); OEIS `proper mergings` (A215582, A274778 antichain–chain,
unrelated others), and rows 1,7,35,151,611,2407 and 1,15,151,1275 of the m×n table (no
results); MathOverflow and MSE search for "proper mergings", "A215582", "mergings antichains"
(nothing relevant); web search "proper mergings antichains bijective proof" (only Mühle's paper,
his SLC 70 talk slides — which also say "we have no idea of a bijection" — and 1301.1654).
Zenodo: `"A215582"`, `"proper mergings"`, `"proper merging"`, `"1206.3922"`, `mergings`,
`title:mergings`, `description:"mergings" AND description:antichain`, `Mühle antichains`,
`"antichain" "sign-reversing involution"`, `title:antichains AND title:bijective`,
`description:Kotesovec AND description:antichain` — no record on this problem (the Mühle-related
hits concern other Mühle questions). ZENODO-OVERLAPS.md has no row for Wave 13.1.
Classification NO-EARLIER-MATCH for the involution and for the expansion (negative search). The
involution is the natural inclusion–exclusion behind the formula, so its novelty is modest; the
enumeration is credited to Mühle (GF to Krattenthaler) in the file.

## 6. Reproducibility

No bundled check (⬜); the proof needs none. My scratch checks are described in §2 and in a
short Reproducibility paragraph added to the file.

## 7. Changes made

- 68a7365 [Wave 13.1] Add precise statement, credit and review header
- [Wave 13.1] Add review report (this file)

## 8. Open gaps and coordinator requests

None open. Optional `catalog.tsv` credit column refinement: "Formula and generating-function
proof: Mühle, arXiv:1206.3922 (Discrete Math. 2014), Thm 4.1 (GF credited to Krattenthaler);
limit a(n)/2^(n^2) to 2: Kotesovec (OEIS A215582). New: sign-reversing involution proof for all
m, n and a self-posed asymptotic expansion to every fixed exponential order." Rank 207 looks
about right (a requested method for a known count; the involution is elementary).
