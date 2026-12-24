---
id: Wave 32.8
rank: 255
path: results/graphs-and-algorithms/wave-32-8-deaett-hall-affine-plane-minimum-rank/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Deaett–Hall (Discrete Math. 2017) Question 5.3 open; Hesse SIC dependencies (Hughston; Dang–Blanchfield–Bengtsson–Appleby 2013) are the known ingredient
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: An explicit faithful orthogonal representation of the STS(9) incidence graph in C^15 (Hesse SIC vectors plus block coordinates) matches the Deaett–Hall lower bound b + 3 = 15, answering their Question 5.3; checked by hand, by the bundled exact replay and by an independent numeric check (Gram rank 15).
---

## 1. Statement reviewed

G = point–block incidence graph of the unique STS(9) = AG(2,3) (9 points, 12 blocks, 21 vertices).
Claim: G has a faithful orthogonal representation in C^15 (nonorthogonal exactly on edges), so
msr(G) = 15 = b + 3. Source: Deaett–Hall, arXiv:1708.07741 (= Discrete Math. 340 (2017)
3044–3054), PDF read: Question 5.3 asks "Is the Heawood graph the only incidence graph of a Steiner
triple system for which the lower bound of Theorem 4.4 is met? In particular, with G the incidence
graph of the unique Steiner triple system of order 9, does an orthogonal representation of G in
C^15 exist?" The entry answers the "in particular" part affirmatively, which also answers the first
part negatively; "answered in full" is fair. Theorem 4.4 (v ≥ 7, msr ≥ b + 3) is stated for msr
over C with a proof sketch; the entry uses it as a black box. The scope line ("complex minimum
semidefinite rank 15 … real-rank equality unclaimed", "order 3, 9 points — NOT order 9") is
accurate; "order 3" refers to AG(2,3), the STS has order 9 in the source's sense. No Lean entry.

## 2. Correctness

Read in full. Norms 2; |g_pq| = 1 for p ≠ q; each block triple is linearly dependent (same-family
triples lie in a coordinate plane; transversal determinant 1 − ω^{i+j+k} = 0); Gram determinant
of a dependent triple 0 = 8 − 6 + 2 Re(g_pq g_qr g_rp) forces the unimodular triple product to be
−1 ✓. Block coordinates 1, −g_pq, −g_pr cancel the C^3 inner products for the three pairs of the
block (third pair by the triple-product identity) ✓; distinct points share exactly one block ✓;
block vectors are standard basis vectors ✓; point–block entries are nonzero exactly on incidences
✓. Independent numeric check (numpy, own construction from the text): block system is an STS,
all 12 triple products −1, off-diagonal Gram support equals the incidence graph, Gram rank 15.

## 3. Edge cases and hypotheses

Theorem 4.4 requires v ≥ 7 (here 9) ✓. Inner product convention conjugate-linear in the first
argument is used consistently in the text and in the replay ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Deaett–Hall, arXiv:1708.07741, Thm 4.4 and Q5.3 | lower bound; the question | PDF read (§§4–5) |
| Tabia–Appleby, arXiv:1304.8075 | context (qutrit SICs) | abstract read; generic, kept |
| Dang–Blanchfield–Bengtsson–Appleby, arXiv:1211.0215, QIP 2013 (added) | Hesse configuration as SIC dependencies (Hughston) | abstract read |

## 5. Prior work

Zenodo: `"1708.07741"` (0), `"minimum semidefinite rank"` (0), `"orthogonal representation" AND
"Steiner triple"` (0), `+Deaett +Hall` (0), `"Heawood graph" AND "semidefinite"` (1, unrelated),
`"faithful orthogonal representation"` (2: a He Zixuan note of 10 Dec 2026 01:06 UTC on
sparse-complement projectors — description read, it does not treat STS incidence graphs — and an
unrelated Sept 2026 certificate deposit). OpenAlex: the source has one citing work (unrelated).
Web: SIC/Hesse-configuration literature (dependencies, Kochen–Specker), nothing on msr of the
STS(9) incidence graph. Classification NO-EARLIER-MATCH; the geometric ingredient is classical and
is now credited more specifically.

## 6. Reproducibility

`python3 checks/check_affine_plane_rank.py` → "All 210 off-diagonal entries and 21 nonzero norms
verified over Z[omega].", exit 0, 0.05 s; exact arithmetic in Z[ω] (multiplication and conjugation
formulas checked). SANITY-ONLY. Added a Reproducibility section.

## 7. Changes made

- ac0a5f2 [Wave 32.8] Add prior-work and replay sections; credit the Hesse SIC dependencies
- [Wave 32.8] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Optional `catalog.tsv` credit column: "Question: Deaett–Hall (2017) Q5.3; lower bound their Thm 4.4. Hesse SIC / Hesse configuration (Hughston; Dang–Blanchfield–Bengtsson–Appleby 2013). Construction new here; real case not addressed." The catalog's "Stacey triple-products" credit is not reflected in the proof file and I did not locate the specific Stacey reference; the triple products follow directly from the dependencies. Rank 255 fine.
