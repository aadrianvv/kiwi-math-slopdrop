# Ranking changes made by the verification campaign

This page records the original campaign. For the combined ranking, see the [current order](../RANKING.md) and [subsequent decisions](../integration/COMPARISON.md).

`RANKING.md` ranks by contribution beyond known work. The campaign moved an entry only where a first-read report changed what is known about that contribution. Each move below rests on one reviewer's reading of the prior work; none has had a second read yet, and a second read may revise it.

Ranks use competition ranking, so moving one entry shifts the numbers of the entries between its old and new position by one. No other entry changed its relative order. Report front matter records the rank at the time of review; `LEDGER.md` shows current ranks.

| ID | Old rank | New rank | Band | Reason | Evidence |
|---|---:|---:|---|---|---|
| Wave 10.3 | 1 | 2 (tied) | 1 → 1 | Classified NEW-EXTENSION: Hunter–Kwan–Sauermann (arXiv:2603.15856, Thm 1.4) already give bounds 1/p ± C/p³ for i.i.d. entries, and Sun–Yang–Zeng (arXiv:2608.06391) the uniform-entry case. The entry upgrades the bounds to the exact limit and still answers the Barbados question, but the step beyond prior work is narrower than the top position implied. | [report](reports/wave-10-3.md) |
| Wave 51.2 | 10 | 21 (tied) | 1 → 2 | The leaf concentration is Janson (2012), Thm 10.4, so the answer to Problem 3.4 is a short corollary of known work; the new content is the exact singleton law. | [report](reports/wave-51-2.md) |
| Wave 3.1 | 22 | 100 | 2 → 4 | Classified ALTERNATIVE-PROOF: fixed-field NP-completeness is stated without proof in Maleki–Cadambe–Jafar (arXiv:1205.1483, 2012; remark after Thm 4). The entry supplies a complete proof. | [report](reports/wave-3-1.md) |

Considered and left unchanged: Wave 55.6 and Wave 14.4 (extensions of a credited construction or method; a move of a few places was not judged worth the churn), Wave 2.6, Audit 2.3, P1a, Wave 7.1 (the new part is still the bulk of the claim), P3a (disproves a published conjecture).

Band sizes after the changes: Band 1 has 9 entries, Band 2 has 30, Band 4 has 20; the others are unchanged.

## Editorial adjustment after the Lean integration

The ranking remains an assessment of mathematical contribution, not a reward for
formalization. The Lean integration did not change relative positions. This
separate adjustment follows the agreed editorial judgment:

| ID | Before | After | Reason |
|---|---:|---:|---|
| Wave 44.5 | 16=, Band 2 | 8, Band 1 | The result goes beyond a single transcendental constant: it treats every alphabet size and each nonzero algebraic regular point in the disk. Its use of the published specialization theorem remains explicit. |
| Wave 36.5 | 14=, Band 2 | 9=, Band 1 | Exact distortion together with rigidity among all Hilbert embeddings is comparable in weight to the large-width Ehrhart theorem. |
| Wave 1.1 | 9, Band 1 | 9=, Band 1 | Remains a flagship; tied with the distinct permutohedron result rather than forcing a fine ordering. |
| Wave 9.6 | 7, Band 1 | 11, first in Band 2 | The prescribed-length argument is substantial, but the new contribution is the leading odd-case upper bound rather than a broader Ramsey classification. |

P3a's display title now identifies the representation-count question and its
positive-weight scope. All other relative orders and ties are retained. The
first two bands contain 10 and 29 entries; Bands 3–11 retain their ranks.

## Removals and rescoping of 12 December 2026 (work public before 2 December)

Decided by the repository owner: an entry whose result was already public before 2 December 2026
is removed when it adds nothing to that work, and is kept with a narrower scope and a lower rank
when part of it is not in that work. Overlaps with work made public from 2 December up to the
public release carry a notice instead (see [`ZENODO-OVERLAPS.md`](ZENODO-OVERLAPS.md)).

| ID | Before | After | Reason | Evidence |
|---|---:|---|---|---|
| Wave 2.3 | 101 | removed | The same homomesy theorem, with every real height, a birational version and the full distribution, is Theorem 1 of Z. He, Zenodo 10.5281/zenodo.24668302 (created 30 Nov 2026). The entry was a different proof of the weaker statement. | [report](pruned/wave-2-3.md), [comparison](notes/zenodo-compare-reviewed.md) |
| Wave 11.C | 113 | removed | The formula and its proof are Gao–Kitaev, Electron. J. Combin. 26(3) P3.26 (2019), Thm 2.5; only a bijective rereading of that proof was specific to the entry. | [report](pruned/wave-11-c.md) |
| Wave 13.4 | 36 | 85 (tied), Band 2 → 4 | A sortability criterion and exact per-length counts for every depth, and a series for unlimited depth, are in Z. He, Zenodo 10.5281/zenodo.24668448 (created 30 Nov 2026). The algebraic generating function and the automaton at every fixed depth are not in that record and are what the entry retains. | [report](reports/wave-13-4.md), [comparison](notes/zenodo-compare-reviewed.md) |
| Wave 20.4 | 42 | 219 (tied), Band 3 → 9 | Both clauses of the source's Question 8.17 are Theorem 1 of Z. He, Zenodo 10.5281/zenodo.24700524 (created 1 Dec 2026), by the same method. The entry is retitled and keeps only its Section 4: non-D-finiteness of F(x, y0) for every fixed real y0 > 0. | [report](reports/wave-20-4.md), [comparison](notes/zenodo-compare-reviewed.md) |
| Wave 54.7 | 183 | removed | The product formula for equal run lengths is in Z. He, Zenodo 10.5281/zenodo.24700487 (created 1 Dec 2026); only a recursion for odd profiles, which the entry itself did not claim as a result, was extra. | [comparison](notes/zenodo-compare-pre-dec2.md) |
| Wave 56.2 | 242 | removed | Z. He, Zenodo 10.5281/zenodo.24668530 (created 30 Nov 2026) has a stronger recognition result for the same problem. | [comparison](notes/zenodo-compare-pre-dec2.md) |
| Wave 10.5 | 250 | removed | The same exact enumeration, by the same method, is in Z. He, Zenodo 10.5281/zenodo.24668602 (created 30 Nov 2026). | [comparison](notes/zenodo-compare-pre-dec2.md) |
| Wave 19.3 | 226 | removed | The same asymptotic theorem, together with an exact sign pattern, is in B. Zuo, Zenodo 10.5281/zenodo.24554683 (created 26 Nov 2026). | [comparison](notes/zenodo-compare-pre-dec2.md) |
| Wave 52.4 | 182 | 246 (tied), Band 7 → 10 | The source problem (intersecting-cycle bicyclic graphs with attached trees) is answered in Z. He, Zenodo 10.5281/zenodo.24669976 (created 30 Nov 2026). The entry is retitled and keeps the closed-form classification of bare theta graphs by branch lengths. | [report](reports/wave-52-4.md), [comparison](notes/zenodo-compare-pre-dec2.md) |
| Wave 32.5 | 194 | 223 (tied), Band 8 → 9 | The growth constant 27/4 is Theorem 3 of Z. He, Zenodo 10.5281/zenodo.24700781 (created 1 Dec 2026). The entry is retitled and keeps the asymptotic constant 1/8. | [report](reports/wave-32-5.md), [comparison](notes/zenodo-compare-pre-dec2.md) |
| Wave 8.6 | 183 | removed | The entry's bound N^(4k+max(0,⌊(r−1)/2⌋)), d = 9k+r, follows in every dimension from Ghosal–Goenka–Keevash, arXiv:2509.06935 (8 Sep 2025), Thm 1.1 (N^(d/2) for d ≥ 5, N²/(log N)^(1/4) for d = 4). The index line's "sharp order N² in dimension four" had no proof in the entry. Only the explicitness of the construction was not in that paper, and a stronger explicit construction by the same method is in Y. Yu, Zenodo 10.5281/zenodo.24803268 (3 Dec 2026). | [report](pruned/wave-8-6.md) |
| Wave 24.6 | 188 | 243 (tied), Band 8 → 10 | **Refuted in part.** The entry's formula for cones over paths and cycles, and with it the wheel and fan values and their criticality, is false: the fan F4 has a packing total colouring with 9 colours (claimed 10) and the wheel W5 one with 12 (claimed 13). The complete multipartite value and criticality classification are verified, and the entry is retitled to that part; the bipartite case is in arXiv:2609.10107. | [report](reports/wave-24-6.md) |
| Wave 58.2 | 179 | 245 (tied), Band 7 → 10 | Self-posed two-sided version of D. Tague, Zenodo 10.5281/zenodo.23018085 (28 Sep 2026), Thm 1.1 and Cor 4.4, which the entry already credited for the one-sided case. The review found that the two-sided statement follows from Tague's theorem by a pendant-vertex reduction, and that the proof is the same uncrossing applied on both sides. Kept, with that credit. | [report](reports/wave-58-2.md) |
| Wave 53.3 | 243 | removed | The whole theorem (both parities, Sym² of an n-cycle, same conjugating basis) is B. Zhang, Zenodo 10.5281/zenodo.23655610 (created 26 Oct 2026), Thm 1.1. Nothing in the entry goes beyond it. | [report](pruned/wave-53-3.md) |
| Wave 12.7 | 225 | 242 (tied), Band 9 → 10 | The congruence half is weaker than Bala's congruence, proved in O. Roland’s manuscript (dated 29 Nov 2026; Lean proof merged 2 Dec 2026). Retitled and rescoped to the asymptotic with its 1/n correction, which has no earlier match. | [report](reports/wave-12-7.md) |
| Wave 51.1 | 224 | 241 (tied, with Wave 12.7), Band 9 → 10 | The headline recurrence for both occurrence series is in Z. He, Zenodo 10.5281/zenodo.24668598 (created 30 Nov 2026, 05:40 UTC), by the same decomposition. Retitled and rescoped to the first-moment asymptotics, which are not in that record. | [report](reports/wave-51-1.md) |

Wave 54.2 was compared at the same time and is unchanged: the record first matched to it
(Zenodo 10.5281/zenodo.24700832) treats other questions of the same paper.

The ranking now has 266 contributions. Removing eight rows shifts later ranks by up to eight;
no other relative order changed. Report front matter records the rank at the time of review.


## Final scope edits in this batch

| ID | Before | After | Reason |
|---|---:|---:|---|
| Wave 53.3 | 243 | removed | The same theorem is Zhang’s October report, Theorem 1.1. [Review](pruned/wave-53-3.md) |
| Wave 12.7 | 224 | 235 (tied) | Bala’s stronger congruences are prior work. Only the asymptotic and the explicit first correction remain; grouped with another narrow asymptotic result. [Review](reports/wave-12-7.md) |
| Wave 54.1 | 183 | 183 | The title now identifies the linear error, not the previously known quadratic error. The overlap notice distinguishes the preprint’s scope. [Review](reports/wave-54-1.md) |

This leaves 266 ranked contributions.
