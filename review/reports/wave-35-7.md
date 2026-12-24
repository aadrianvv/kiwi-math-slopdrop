---
id: Wave 35.7
rank: 239
path: results/graphs-and-algorithms/wave-35-7-adjacency-determinant-every-vertex/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 294458 (Lampe's one-vertex seed; Heinig's open problem and conjecture that no every-vertex graph exists); Weichsel 1962 for product connectivity
replay: ADDED-PASS
computation_role: MIXED
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: C_26(1,3,5,6,8) has det A = det A(G−v) = −12500 for every v (exact inverse certificate checked), 26 is the least circulant order with this property (search was not bundled; an exact replay is now added and reproduces 12 masks in two multiplier orbits), and the one-vertex property holds at every order ≥ 6.
---

## 1. Statement reviewed

(a) There is a connected graph (the circulant C_26(1,3,5,6,8)) with det A(G) ≠ 0 and
det A(G − v) = det A(G) for every vertex v; direct powers give such graphs on 26^k vertices.
(b) Among circulants C_n(S), 26 is the least order with this property, attained by exactly two
multiplier orbits (representatives {1,3,5,6,8}, {3,4,7,8,9}). (c) For every n ≥ 6 there is a
connected graph of order n and a vertex v with det A(G − v) = det A(G) ≠ 0. (d) The common
determinant in (a) is always even. Source: MO 294458 (read via the Stack Exchange API: question,
both answers, all comments). The original question (exists a pair (G, v)) was answered by Lampe;
the every-vertex version was raised by Elkies in a comment and stated as "Open problem" by Heinig,
who also asked (c). The entry answers both and does not claim the original. Catalog/ranking text
("minimal circulant order 26 … minimum among circulants, not all graphs") matches. No Lean entry.

## 2. Correctness

Read in full. (a) A C = 10 I with C circulant gives (A^{-1})_{ii} = 1, and the adjugate identity
gives the claim ✓; connectivity (difference 1), triangle 0,3,6 ✓; the inverse of a Kronecker
product is the Kronecker product of inverses, so its diagonal is 1 ✓, and Weichsel's theorem gives
connectivity (and the product of nonbipartite graphs is nonbipartite, so induction works) ✓.
(c) Schur complement with D = [[0,1],[1,0]], D^{-1} = D has zero (a,a) entry, so the correction
B D^{-1} B^T vanishes and both determinants are multiplied by det D = −1 ✓; seeds at 6 and 7 cover
both parities ✓. (d) If det A were odd, A^{-1} is 2-integral and its reduction mod 2 is the inverse
of an alternating matrix over F_2, hence alternating, contradicting diagonal 1 ✓. (b) The search
described ("three primes q ≡ 1 mod n", "inconclusive" cases, exact re-check) was not bundled. I
wrote a replay (`checks/check_every_vertex_determinant.py`): for every n ≤ 26 and every
S ⊆ {1..⌊n/2⌋}, it tests n·det A(G−0) = Σ_j Π_{k≠j} λ_k against n·det A = n Π λ_k with eigenvalues
computed in F_q for three primes q ≡ 1 mod n near 10^9. Because both sides are bounded by the
Hadamard bound (2n(n−1)^{n/2} < 8·10^19 < q_1 q_2 q_3), these congruences decide the property
exactly (there is no inconclusive case); survivors are re-checked by exact Bareiss determinants.
Result: no circulant of order < 26 has the property; at order 26 exactly 12 masks, all with
determinant −12500, forming two orbits of size 6 under the multipliers, with different
characteristic polynomials (sympy) ✓ — the entry's figures are reproduced.

## 3. Edge cases and hypotheses

Vertex-transitivity reduces (b) to v = 0 ✓; the s = n/2 generator contributes one term ✓;
disconnected circulants are included in the search (a disconnected example would force a smaller
connected one anyway). The parity claim is checked on all examples found.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 294458 (Singh question; Lampe answer 294472; Heinig answer 294855; Elkies comment) | question, seed, open problem | fetched in full via the Stack Exchange API |
| Weichsel, Proc. AMS 13 (1962) 47–52 (added) | connectivity of direct products | AMS bibliographic record (search result); statement is the standard one |

## 5. Prior work

Zenodo: `"294458"` (1, unrelated), `"adjacency determinant"` (3, unrelated, incl. an extension of
OEIS A109717 on nonsingular graphs, Sept 2026), `"vertex-deleted" AND determinant AND adjacency`
(0), `"determinant of the adjacency matrix" AND "deleting"` (0), `circulant AND "-12500"` (0),
`"nonsingular graph" AND determinant` (0), `determinant AND adjacency AND "every vertex"` (3,
unrelated He Zixuan notes of 5–10 Dec 2026), `Heinig AND determinant` (0), MO-ID description
query (0). Web: searches for "determinant unchanged deleting any vertex / inverse unit diagonal"
returned the NSSD literature (Sciriha et al.: vertex-deleted subgraphs all singular, the opposite
condition) and nonsingular circulants (arXiv:1106.0809), nothing with the every-vertex identity.
The MO thread itself has no later answer. Classification NO-EARLIER-MATCH; note that Heinig's 2018
experiments led him to expect that no circulant example exists, so the example runs against the
only published expectation.

## 6. Reproducibility

Nothing was bundled (⬜). Added `checks/check_every_vertex_determinant.py`; `python3
checks/check_every_vertex_determinant.py` → four lines ending `ALL CHECKS PASSED`, exit 0, 1.0 s
(the first version without the Hadamard-bound shortcut spent > 10 min on exact determinants of
singular survivors and was stopped; the final version is the one committed). Existence parts
are pure proofs (SANITY-ONLY); the minimality among circulants is THEOREM-CRITICAL.

## 7. Changes made

- 95f71ce [Wave 35.7] Bundle the circulant search; add prior work and replay
- [Wave 35.7] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- Status ⬜→⚙️ in `catalog.tsv` and `RANKING.md` (check now bundled).
- `review/replay-baseline.tsv`: add `results/graphs-and-algorithms/wave-35-7-adjacency-determinant-every-vertex/checks/check_every_vertex_determinant.py` (exit 0, ~1 s, last line `ALL CHECKS PASSED`).
- `catalog.tsv` credit column (optional): "Question MathOverflow 294458 (Singh 2018); one-vertex seed Lampe; every-vertex version posed by Elkies and Heinig (open problem, conjectured impossible). Product connectivity: Weichsel (1962)."
- Rank 239 fine.
