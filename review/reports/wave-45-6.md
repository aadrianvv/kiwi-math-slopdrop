---
id: Wave 45.6
rank: 91
path: self-posed/wave-45-6-biordered-restricted-products/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — Nathanson (arXiv:2411.02365 Thm 3) has the bound in ordered abelian groups and (1995/GTM 165) the integer inverse; the nonabelian inverse, threshold 6 and n ≤ 5 table are added
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The rank-saturation bound, the nonabelian inverse theorem for increasing products (n ≥ 6, 2 ≤ k ≤ n−2), the n ≤ 5 equality systems and the all-orders commutativity criterion are correct; the lower bound in ordered abelian groups was already Nathanson's (arXiv:2411.02365, Thm 3) and is now credited, with a statement section added.
---

## 1. Statement reviewed

G biordered, A = {a₁<…<aₙ}, 1 ≤ k ≤ n. (i) |P_k(A)| ≥ |P_k^<(A)| ≥ k(n−k)+1 (all-orders and
increasing products of k distinct elements). (ii) n ≥ 6, 2 ≤ k ≤ n−2: equality in the
increasing version ⇔ A is a commuting geometric progression {a, ag, …, ag^{n−1}}, g > 1, ag = ga.
(iii) k ∈ {1, n−1, n}: always equality (increasing); n ≤ 5: exact equality systems for (4,2),
(5,2), (5,3), with non-commuting examples in H₃(Z). (iv) k ≥ 2: all-orders equality ⇔ increasing
equality and pairwise commutativity. Source MO 483515 (fetched via API; no answers, no comments)
asks "What can we say if we consider G as an ordered group? Is there any literature that has dealt
with restricted sumsets in ordered groups?" — a lower-bound/literature question in abelian
notation. The entry is a self-posed inverse follow-up; header category "Self-Posed Follow-Up" is
accurate. I added a Statement paragraph with these quantifiers.

## 2. Correctness

Read in full. Rank saturation: L(k, n−k) graded, every tuple on a maximal chain of length k(n−k);
a unit index increase multiplies a fixed prefix and suffix around a larger element, strictly
increasing by bi-invariance; equality ⇒ value depends only on rank (and conversely). All-orders:
for each fixed position permutation the same chain argument applies, so in equality all
reorderings of a subset agree; an adjacent swap with common prefix/suffix gives xy = yx. Rigidity:
(1) g_i = M h_j M⁻¹ re-derived from a_{i+1}Ma_j = a_iMa_{j+1}; filler count n−(j−i+2) ≥ k−2 ⇔ j−i ≤
n−k. Case k ≤ n−3: spacing 2 gives g_i = h_{i+2} (i ≤ n−3), spacing 3 gives g_i = h_{i+3}
(i ≤ n−4), so g₁…g_{n−3} = h₃…h_{n−1} = g; overlap at index 3 (needs n ≥ 6) gives a₃g = ga₃ and
propagation. Case k = n−2: spacing-3 equation with M = a_{i+2} and h_{i+3} = g_{i+1} gives
g_i = h_{i+1} (checked: a_{i+2}a_{i+1}⁻¹a_{i+2}a_{i+2}⁻¹ = h_{i+1}); g₁…g_{n−4} = h₂…h_{n−2} = g, overlap
at 2 (n ≥ 6); last step i = n−5, j = n−1, M = a_{n−3}a_{n−2} commutes with g, so h_{n−1} = g.
Converse via a₁^k g^{rank}. Small cases: recomputed the rank sizes of L(2,2), L(2,3), L(3,2)
(1,1,2,1,1 and 1,1,2,2,2,1,1) and re-derived each table row from the two-element ranks ((5,3):
ranks 2, 3, 4 give g₂ = h₄, g₁ = a₃h₄a₃⁻¹ = h₂, g₁ = h₃). The five-point examples satisfy the
systems (checked by hand for k = 2; script checks both). No issues.

## 3. Edge cases and hypotheses

Threshold n ≥ 6 is sharp (non-commuting five-point examples). Abelian specialisation of the table
reproduces Nathanson's k ≥ 5 threshold and the four-point exception a₁+a₄ = a₂+a₃. The
lexicographic order on H₃(Z) used for examples is a biorder (positive cone conjugation-invariant
since conjugation changes only z). Only biorders are claimed.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 483515 | source | opened (SE API) |
| Nathanson, Trans. AMS 347 (1995) 1409–1418 | integer inverse | linked PDF unreachable (503 / proxy closed); bibliographic data via Crossref; theorem statement via the quotation in arXiv:2505.07415 Thm 1.2 (opened) of GTM 165 Thms 1.9–1.10 |
| Nathanson, arXiv:2411.02365 (added) | lower bound in ordered abelian groups (Thm 3) | opened, §3 read |
| Freiman–Herzog–Longobardi–Maj, J. Aust. Math. Soc. 96 (2014) | unrestricted analogue | Crossref metadata; content via arXiv:1501.01838 (opened, intro and Thm 4 read) |
| White, JCTA 24 (1978) 118–121 | contrast only | Crossref metadata (pii matches link) |

## 5. Prior work

Queries: web "restricted h-fold sumset ordered groups direct and inverse theorem k(n-k)+1
nonabelian"; web "'ordered group' restricted product set 'distinct elements' inverse theorem
Freiman Herzog Longobardi Maj geometric progression"; web "'restricted h-fold sumset' 'ordered
group' inverse geometric progression noncommutative"; web "Bhanja restricted sumset torsion-free
OR ordered group"; arXiv API abs:"ordered group(s)" AND restricted AND sumset, abs:"restricted
product" AND ordered, abs:"ordered groups" AND inverse AND sumset; MO 483515 answers (none).
Found: Nathanson 2411.02365 (Nov 2024, before the MO question) proves the restricted bound in
ordered abelian groups with essentially the same chain — previously uncredited; Bhanja's note
(2106.04091) and Mohan–Pandey/Manna–Mohan–Pandey on integer inverse problems; FHLM on S² in
nonabelian ordered groups. No nonabelian restricted inverse theorem found. Classification
`NEW-EXTENSION`: extends Nathanson's integer inverse theorem and his ordered-abelian bound to
nonabelian biordered groups (inverse for increasing products with threshold 6, the n ≤ 5 table,
and the all-orders commutativity criterion).

## 6. Reproducibility

SANITY-ONLY. `python3 checks/check-biordered-restricted-products.py`: exit 0, 0.23 s, prints
"4210 exact ordered Heisenberg product tests" (baseline: exit 0, 1.1 s). Code read: exact integer
arithmetic in H₃(Z), lexicographic tuple order, equality predicate matches (ii)–(iv). Added a
Reproducibility section.

## 7. Changes made

- 456ce32 [Wave 45.6] Credit Nathanson's ordered-abelian lower bound, add statement and replay section
- (this commit) [Wave 45.6] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column replacement: "Exact inverse theorem for restricted
increasing ordered products and small exceptions; ordered-abelian lower bound (Nathanson,
arXiv:2411.02365, Thm 3) and integer inverse (Nathanson 1995) credited." RANKING blurb: replace
"The abelian integer inverse and elementary lower bound are credited." by "The integer inverse
(Nathanson 1995) and the ordered-abelian lower bound (Nathanson 2024) are credited." Rank 91 looks
reasonable (the novelty is the inverse statement, a short argument).
