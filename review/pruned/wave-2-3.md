---
id: Wave 2.3
rank: 101
path: results/posets-and-topology/wave-2-3-rowmotion-full-trapezoid/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: KNOWN-RESULT — same theorem in He, Zenodo 10.5281/zenodo.24668302 (created 30 Nov 2026), Thm 1, with PL and birational extensions; a ≤ 2, a = b by Hopkins (2019), a = 3 by Dao et al. (arXiv:2002.04810v1)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The down-degree homomesy ab/(a+b) for rowmotion on J(T(a,b)) for all a ≤ b is correctly proved (b ≥ a+2 by a folded type-A/AST word model, b = a+1 in 03b); with DWYZ's orbit bijection it settles Hopkins's Conj. 4.9 for trapezoids; fixed the "Dao et al. (a=3,4)" credit to a ≤ 3 and added statement/prior-work sections.
---

## 1. Statement reviewed

For all 1 ≤ a ≤ b, every rowmotion orbit of J(T(a,b)) has average number of maximal elements
ab/(a+b). Source: Hopkins, arXiv:1902.07301v3 (fetched; Exp. Math. 31 (2022) 946–974, DOI checked
via Crossref), Conjecture 4.9: a bijection φ of rowmotion orbits of J(P), J(Q) for minuscule
doppelgänger pairs with (1) equal orbit sizes and (2) equal down-degree sums. For the
rectangle/trapezoid pair, (2) given (1) is equivalent to the trapezoid homomesy (rectangle
homomesy: Propp–Roby), as Dao et al. §6.1 explain; (1) is DWYZ's Main Theorem. So the entry's
theorem is exactly the missing half, and the combination settles Conj. 4.9 for all three pairs
(other two: Hopkins Prop. 4.13). The PROOF and RANKING say this accurately ("does not
independently supply the orbit correspondence"); the old scope line said "answers Conj. 4.9 …
credits Dao et al. (a=3,4)" — the credit was wrong (see §5). Orientation: the PROOF's model
{1 ≤ i ≤ a, i ≤ j ≤ N−i} is the dual of Hopkins/DHPP's trapezoid (filter of Φ⁺(B_b)); homomesy of
|max I| is invariant under duality (argued in §1 of the PROOF; also confirmed numerically).

## 2. Correctness

Read in full: §1 reduction. Checked |F/σ| = ab (|F| = a(2b−1), a fixed roots in F), the sorted-pair
identification with T(a,b), that quotient rowmotion equals rowmotion on σ-invariant ideals
(orbit-minimality argument), that forcing ↓c commutes with toggling (↓c toggled last; covers in
F and Φ⁺ agree), and formula (1) (|A| − g non-forced maxima, fixed roots form a chain). AST
citations (Prop. 2.1, §3.1 inverse map, Thm 3.2, Thm 1.2) opened and match.
§§2–4 (word → noncrossing matching → antichain, marking case analysis, seam crossing, statistic
sums, injectivity): read for coherence; the case analysis was **checked computationally** rather
than line by line. Unbundled scratch script: implements exactly the construction of §2 (cyclic
pairing, P/Q seam blocks starting at b(0) and (a+1)(1), special nested edges, inverse marking rule
with ties to the bottom vertex), and checks for every word, independently of AST: the matching is
a noncrossing perfect matching; the antichain is σ-invariant with c in its ideal; the word rotated
by one (last letter to the front) gives exactly forced rowmotion (full Panyushev rowmotion in
Φ⁺(A_{N−1}), then ↓c re-added); the map is injective on all C(N,a) words; and over N rotations
Σ|A| = a(N−1)+r(a+1), Σf = b, Σg = r. All pass for 1 ≤ a ≤ 4, a+2 ≤ b, N ≤ 11 (20 shapes). Separately,
brute force of the theorem itself on J(T(a,b)) for a ≤ 4, a+b ≤ 12 (32 shapes): every orbit has
mean ab/(a+b), and |J(T)| = C(a+b,a). 03b (b = a+1, diameter argument) read in full; its parity
count rechecked for n = 1, 2 and orbit sizes 2n+1 confirmed by the brute force.

## 3. Edge cases and hypotheses

a = 1 is covered by the main argument (checked); r ≥ 2 is used in the marking claims (P label ≥ b >
a+1). Orbits shorter than N are traversed several times (bijectivity makes rotation orbits map
onto rowmotion orbits). The count C(N,a) = |J(T(a,b))| is Proctor's theorem (cited via Dao et al.
§1; their text confirms "Proctor [Pro83] proved that R(a,b) and T(a,b) have the same order
polynomial").

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Hopkins, arXiv:1902.07301v3 | Conj. 4.9, Thm 3.8, Prop. 4.13, Remark 4.15 | opened, §4 read |
| Armstrong–Stump–Thomas, arXiv:1101.1277 | bijection, rotation = Panyushev | opened; Prop. 2.1, §3.1, Thm 3.2, Thm 1.2 located |
| Dao–Wellman–Yost-Wolff–Zhang, arXiv:2002.04810v1 / EJC 29(2) #P2.29 | Proctor count; prior cases | both versions opened; homomesy section (Thm 6.4, Cor. 6.5: a ≤ 3) only in arXiv v1 |
| Defant–Hopkins–Poznanović–Propp, arXiv:2108.13227 (Combin. Theory 2023) | 03b conventions; toggleability fails for T(a,b) | opened, §3.6.3 read |

## 5. Prior work

Queries: arXiv API abs:trapezoid AND rowmotion; trapezoid AND homomesy; doppelgänger AND rowmotion;
"antichain cardinality" AND rowmotion; web "trapezoid poset rowmotion antichain cardinality
homomesy proof Hopkins conjecture". Found: Hopkins (open conjecture; a ≤ 2, a = b), DWYZ (orbit
structure; homomesy a ≤ 3 in arXiv v1 only; general case conjectured), DHPP (technique fails),
Johnson–Liu arXiv:2311.07133 (birational equivariant map; homomesy listed as future work). No
general proof found. The scope line's "Dao et al. (a=3,4)" was wrong: Dao et al. prove a ≤ 3 (their
Fig. 9 for T(4,b) only illustrates the error term). Corrected. `NO-EARLIER-MATCH` for the general
statement.

## 6. Reproducibility

The proof uses no computation and none is bundled. The scratch checks above were not added to the
entry (review cross-checks only).

## 7. Changes made

- dc776d9 [Wave 2.3] Correct prior-work credit and add statement section
- (this commit) [Wave 2.3] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. `catalog.tsv` credit column replacement: "Proves the down-degree homomesy for all a ≤ b
(condition (2) of Hopkins 2019 Conj. 4.9); with Dao–Wellman–Yost-Wolff–Zhang's orbit bijection
(EJC 2022) this settles the trapezoid case of Conj. 4.9. Earlier: a ≤ 2, a = b (Hopkins), a = 3
(Dao et al., arXiv:2002.04810v1)." `RANKING.md` blurb could add: "With Dao et al.'s equivariant
bijection this completes Hopkins's Conjecture 4.9 for trapezoids." Rank 101 looks low for the
resolution of a published 2019 conjecture open past a ≤ 3; consider moving it up.

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.24668302 (record created 30 November 2026, 05:34 UTC, before this
repository's first commit), Theorem 1, proves the down-degree homomesy $ab/(a+b)$ on $J(T(a,b))$ for all
$a\le b$, and more (piecewise-linear rowmotion at every real cap, birational product, full distribution),
by a different route (Johnson–Liu correspondence and a column-transfer count). The verdict is
unchanged; the prior-work class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.
