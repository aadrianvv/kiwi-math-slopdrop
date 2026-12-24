---
id: Wave 17.4
rank: 229
path: partials/wave-17-4-poset-grid-atlas-tradeoff/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — source arXiv 2605.20877 (Felsner–Hodor–Ortali–Wolff) Section 6; its item 2 is settled by Fishburn 1990 (thickness), now credited
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The two growth rates s_j([m]^d) = Θ(m^(⌈d/j⌉−1)) and a_j([m]^d) = Θ(m^(d−j)) and the consequence t(k) = d on large grids are correctly proved by short pigeonhole and construction arguments; an untraceable credit in the scope line was replaced by Fishburn (1990).
---

## 1. Statement reviewed

For P = [m]^d (product order, m ≥ 2) and 1 ≤ j ≤ d: s_j(P) is the least size of a pool of
linear extensions such that every x can pick at most j of them whose common upper set at x is
exactly ↑x; a_j(P) is the least number of maps P → R^j (weak dominance, the source's ≤dom)
whose tight sets cover P. Theorem: s_j = Θ_{d,j}(m^{⌈d/j⌉−1}) and a_j = Θ_{d,j}(m^{d−j}).
Corollary: for fixed d, k and large m, the source's t(k) (pool of size ≤ k·dim(P), certificate
size t(k)) equals d = dim([m]^d), the maximum possible for dimension d.

Source: arXiv 2605.20877v3 (posted 20 May 2026, v3 4 Nov 2026), Section 6 "Open Problems and
Future Directions", PDF text read. Item 1 asks only "Is it interesting to consider higher
dimensions?"; item 3 defines t(k) and calls the class of parameters "worth studying". The
entry treats both on the family of grids, and the scope line, catalog and RANKING row say it
does not compute t(k) for arbitrary posets. The plane-map case j = 2 is exactly the source's
atlas thickness at(P), so the entry also gives at([m]^3) = Θ(m). No Lean badge.

## 2. Correctness

Read in full (the file is short). Section 1: for x_i > 1, a set of extensions certifies ↑x iff
for each active i some order puts u_i(x_i − 1) before x (every y with y_i < x_i lies below
u_i(x_i − 1)); equivalently the coordinatewise max of the t-vectors is x − 1 ✓. Section 2:
some chosen order certifies ≥ q = ⌈d/j⌉ coordinates (pigeonhole); for fixed L and q-set I the
I-part of the t-vector is nondecreasing along L with total rise ≤ q(m − 1), so ≤ q(m−1)+1
values, and it fixes x_I; the counting bound ✓. Section 3: chain-order device (order by the
largest chain index below the point, chain element first in its block) is a linear extension
and certifies every chain element ✓; lifting by projection then a linear extension of the
complementary coordinates is a linear extension; a y not above x fails in some group I and
then precedes x in that group's order ✓; counts Σ m^{|I|−1} ≤ j m^{q−1} and m^{d−j} charts ✓.
Section 4: the j-dimensional version of the source's Lemma 9. I checked the normalization
under weak dominance: ties in a coordinate are broken lexicographically on full tuples, so a
weak dominance between tight points becomes strict in every coordinate order, and a failure of
dominance (some coordinate strictly smaller) is kept; an external p is inserted after its last
tight predecessor, which is before any tight t with p's coordinate strictly below t's. This is
correct, and in fact makes explicit a tie-break that the source's proof of Lemma 9 leaves as
"any linear order extending µ(·)₁". The per-chart bound (d(m−1)+1)^j on tight points ✓.
Corollary: t(k) ≤ d − 1 would need s_{d−1}([m]^d) ≤ kd, but s_{d−1} = Ω(m) for d ≥ 2 ✓;
d = 1 trivial; t(k) ≤ dim always via a realizer ✓.

Independent check (scratch script, not bundled): for [3]² (42 extensions) and [2]³ (48), all
x and 4956 pairs of extensions, the Section 1 criterion agrees with the definition of
certification.

## 3. Edge cases and hypotheses

m ≥ 2 assumed; j = d gives q = 1 and constant bounds ✓; j = 1 gives s_1 = Θ(m^{d−1}), the width
order, consistent with the source's remark that maps into R give the width. The unique minimum
needs a nonempty choice only formally (noted in the file).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Felsner–Hodor–Ortali–Wolff, arXiv 2605.20877v3, §6 items 1–3, Lemma 9 | problem, map definition (≤dom), normalization | PDF text read (§1, §2 Lemma 9 and proof, §6) |
| Source "Lemma 2.13" (chain-order device) | attributed device | no Lemma 2.13 in v3; the device is the proof of v3 Lemma 11 (two chains made tight in one map). Citation corrected to Lemma 11 (v3). The entry proves the device in full |
| Fishburn, *Thicknesses of ordered sets*, SIAM J. Discrete Math. 3(4) (1990) 489–501 (added) | dimension-3 posets of unbounded thickness | Crossref record and abstract read; full text not accessible (403) |
| "explicitly formalized by the Omega Institute" (removed) | — | could not be traced (also untraceable in Wave 17.3) |

Original wording removed from the scope line: "Their separate item 2 (unbounded atlas thickness
in dimension three) was already settled from Fishburn's partition thickness and explicitly
formalized by the Omega Institute; it is not counted here." and in the old "Priority limit"
section "the Fishburn/Omega dimension-three separation". The Fishburn part is correct (tight
sets of a plane map induce subposets of dimension ≤ 2, so at(P) ≥ thickness(P)) and is kept
with a full citation; the Omega Institute part is removed.

## 5. Prior work

Queries. arXiv API: `all:"atlas thickness"`, `abs:mapability AND abs:poset` (only the source),
`abs:"linear extensions" AND abs:"query time" AND abs:poset`, `abs:"principal upset" AND
abs:"linear extensions"` (nothing). Zenodo: `"atlas thickness"`, `description:"atlas
thickness"`, `"Navigating Posets with Few Maps"`, `2605.20877`, `mapability`,
`title:(atlas AND thickness)`, `description:(atlas AND thickness AND poset)`,
`description:(Felsner AND Ortali)`, `description:("linear extensions" AND "query time")`,
`description:("product of chains" AND "linear extensions" AND upset)`: all 0 hits;
`title:atlas AND title:poset*` gave one unrelated record (Gold Partition Conjecture atlas,
Aug 2026). Web: "atlas thickness" with dimension three / Fishburn (found Fishburn 1990),
reachability labelling with linear extensions on products of chains (Boolean dimension and
linear-extension-count papers only). ZENODO-OVERLAPS.md has no row for Wave 17.4.
Classification NO-EARLIER-MATCH for the grid exponents (negative search). The arguments are
elementary; the value is in answering the source's item 3 at the worst case.

## 6. Reproducibility

The proof relies on no computation. `python3 checks/replay_poset_grid_atlas.py` from the entry
directory: exit 0, 1.1 s, output "341278 constructed comparisons; 7980 random certificate
equivalences; 300 arbitrary chart normalizations". It tests the Section 1 criterion, the
Section 3 constructions and the Section 4 normalization on grids up to [3]^5 with a fixed seed.
Replay note added to the file.

## 7. Changes made

- a45b0f0 [Wave 17.4] Credit Fishburn 1990 for the dimension-three separation; add prior-work section
- 8322d93 [Wave 17.4] Correct the source lemma number for the chain-order device
- [Wave 17.4] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Archive request (new row for `review/ARCHIVE-REQUESTS.md`): "Wave 17.4 — The credit
'explicitly formalized by the Omega Institute' for the dimension-three atlas-thickness
separation could not be traced and was removed; the separation is now credited to Fishburn,
SIAM J. Discrete Math. 3 (1990) 489–501. Supply a source to have the removed credit restored."
Catalog/RANKING wording is accurate; no change needed. Rank 229 looks reasonable.
