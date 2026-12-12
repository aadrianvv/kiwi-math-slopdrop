---
id: Wave 33.2
rank: 81
path: results/graphs-and-algorithms/wave-33-2-dobson-regular-cis-counterexample/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — Dobson–Hujdurović–Milanič–Verret (EJC 2015) Q6.3; Q6.1/Q6.2 answered by Alcón–Gutierrez–Milanič (arXiv:1812.05314) and Hujdurović (arXiv:1808.09534), not Q6.3
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The 324-vertex graph R[Q_4 ⊔ Q_5] is a Lean-checked counterexample to Question 6.3 exactly as posed (open-neighbourhood irreducibility), and the hand argument for the infinite family R[Q_s ⊔ Q_t] (s ≠ t ≥ 4) is correct; edits quote the question and add credit and the module caveat.
---

## 1. Statement reviewed

Question 6.3 (arXiv:1405.7874 = EJC 44 (2015) 87–98, §6; PDF read): "Let G be a regular CIS graph
such that both it and its complement are connected, well-covered and irreducible. Is G
necessarily vertex-transitive?" (Irreducible = Definition 2.2, distinct open neighbourhoods.)
Entry: for distinct s,t ≥ 4, G = R[Q_s ⊔ Q_t] (R = 3×3 rook graph, Q_s of Definition 3.4) is
(4h+7)-regular, CIS, connected with connected complement, well-covered and co-well-covered
(sizes 3(s+t) and 12), has no open and no closed twins, and is not vertex-transitive; s = 4, t = 5
gives 324 vertices. Lean (`KiwiLean.Wave33_2.cis_counterexample`, statement read): for the
concrete `witness = lex rook (layerGraph 4 ⊕g layerGraph 5)`: card 324 ∧ 151-regular ∧ connected
∧ complement connected ∧ `neighborSet` injective for G and Gᶜ ∧ all maximal independent sets of
size 27 ∧ all maximal independent sets of Gᶜ of size 12 ∧ every maximal clique meets every
maximal independent set ∧ ¬ vertex-transitive. I checked `rook` (same row or column of a 3×3
grid) and `layerGraph s` (code 4i+2x+y; same layer, or (i,x,y)–(i+1,y,z)) against the source's
definitions. This Lean statement is a complete negative answer to Q6.3; the 🟡 badge ("infinite
family not formalized") is accurate. The ranking blurb's "infinite … counterexamples" is the
non-Lean part.

## 2. Correctness

Read in full for general s,t (the non-Lean part): regularity 4h+7; CIS and uniform sizes via the
structure of maximal cliques/stable sets of a lexicographic product (also Prop. 2.1(3)); R and
its complement connected (R is the self-complementary Paley graph of order 9); twins: within a
fibre reduces to H; Q_s has no open/closed twins for s ≥ 4 (same layer: x and y coordinates
read off from the neighbours in layers i−1 and i+1; different layers: support {i−1,i,i+1}
identifies i for s ≥ 4); across fibres the internal-neighbourhood and h-vs-8 arguments are
correct. Non-transitivity: same fibre ≥ 4h common neighbours; different fibres ≤ 2h+14 (rook
graph is srg(9,4,1,2), so ≤ 2 base common neighbours, plus ≤ 7 from each of the two fibres);
2h+14 < 4h since h ≥ 36; fibres are blocks, automorphisms induce isomorphisms between fibres
and preserve component sizes 4s ≠ 4t. Correct.

## 3. Edge cases and hypotheses

s = t is excluded for a reason: R[2Q_s] is a lexicographic product of vertex-transitive graphs, hence vertex-transitive; s = 3 would create twins (excluded by
s ≥ 4, which the source also needs for Q_s to be CIS). The answer relies on the literal Definition
2.2; G has nontrivial modules (the fibres), so a module-free (prime) version of the question is
not addressed — the entry itself says so; I made this explicit in the prior-work section.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Dobson–Hujdurović–Milanič–Verret, arXiv:1405.7874, EJC 44 (2015) 87–98, DOI 10.1016/j.ejc.2014.09.007 | Q6.3, Def. 2.2, Def. 3.4, Props 2.1, 3.3, 3.5 | opened, §§2, 3.1, 5, 6 read; DOI via Crossref |
| Alcón–Gutierrez–Milanič, arXiv:1812.05314 | answer to Q6.1 (adjacent question) | opened; §5.1 Thm 5.1 |
| Hujdurović, arXiv:1808.09534 | answer to Q6.2 (adjacent question) | opened; §4 |

## 5. Prior work

Queries: Semantic Scholar citations of arXiv:1405.7874 (17 works); full texts of 1812.05314,
1808.09534, 1609.06961, 1808.08817, 2006.13822, 2608.11289, 2608.08799 grepped for "Question 6.3"
/ the regular-vertex-transitive question — only 6.1 and 6.2 are addressed; web search "regular
CIS graph well-covered irreducible complement not vertex-transitive counterexample Dobson
Hujdurović Milanič Verret question". No answer to Q6.3 found. `NO-EARLIER-MATCH`.

## 6. Reproducibility

No computation in the proof and no bundled script. The Lean module was not built (brief); its
final statement was read. Added a Reproducibility section stating exactly what Lean checks.

## 7. Changes made

- 25147e7 [Wave 33.2] Quote Question 6.3 and add prior-work and Lean-coverage notes
- (this commit) [Wave 33.2] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. Lean statement matches the single-instance claim; no mismatch. Optional `RANKING.md` blurb
precision: "Dobson–Hujdurović–Milanič–Verret Q6.3 answered negatively: R[Q_4 ⊔ Q_5] (324
vertices, Lean-checked) and the infinite family R[Q_s ⊔ Q_t], s ≠ t ≥ 4, are regular irreducible
CIS graphs, not vertex-transitive." Rank 81 reasonable.
