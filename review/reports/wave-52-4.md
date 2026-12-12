---
id: Wave 52.4
rank: 182
path: results/graphs-and-algorithms/wave-52-4-bicyclic-local-multiset/PROOF.md
date: 2026-12-12
verdict: SCOPE-CHANGED
correctness_basis: targeted read
scope_change: retained theorem is the closed-form local multiset dimension of bare nonbipartite theta graphs (3 iff a=b with c-a odd, or b=c=a+1); the answer to the source problem is credited to He, Zenodo 24669976
prior_work: NEW-EXTENSION — Alfarisi et al. Problem 3.1 / Farhan et al. Problem 17 answered in Z. He, Zenodo 10.5281/zenodo.24669976 (created 30 Nov 2026), Thm 1; entry adds the closed-form bare-theta classification
replay: PASS-AFTER-FIX
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The whole answer to the source problem (figure eights, attached trees, the pair test for theta cores) is Theorem 1 of a Zenodo record of 30 Nov 2026; the entry is narrowed to its closed-form classification of bare thetas, which is correct (Z3 obligations replayed after a libz3 loader fix; brute force through branch length 18 agrees).
---

## 1. Statement reviewed

Retained theorem: for $1\le a\le b\le c$, $b\ge2$, the nonbipartite theta $\Theta(a,b,c)$ has local multiset dimension 3 iff ($a=b$ and $c-a$ odd) or $b=c=a+1$, else 2. Source: Alfarisi–Susilowati–Dafik–Fadekemi (WSEAS Trans. Math. 22 (2023) 64–69) Open Problem 3.1, repeated as Farhan–Klavžar–Kuziak–Yero arXiv:2607.10311v1 Problem 17 ("Determine the local multiset dimension of bicyclic graphs in which the two cycles have at least one vertex in common", opened). The original entry claimed the full answer (bipartite 1; figure eight 2; theta: bare closed form, "trees never increase", exact height criterion with attachments). The full answer is Theorem 1 of He, Zenodo 24669976 (created 2026-11-30 05:59 UTC); see `review/notes/zenodo-compare-pre-dec2.md` §1. The proof file now has a Statement section with the retained theorem, a scope note, a corrected *Scope & Prior-Work Credit* line and a new H1 title; the original text is kept.

## 2. Correctness

Read for the retained theorem: the distance formula on a theta (checked: all four terminal routings plus the same-branch segment; uses $a=d(u,v)$), the case split for nonbipartite thetas (exhaustive: exactly one of $b,c$ shares $a$'s parity, or both differ; the $M=a$ subcase is exactly family I), the witness sets and their validity (position $2(\lfloor(M-a)/4\rfloor+1)\le M$ since $M+a\ge4$; distinct landmarks), and the SMT encodings in `verify_bicyclic_theta.py` (edge $(z,z+1)$ on each branch, multiset equality as a disjunction over permutations; lower bound: for each of the six branch pairs, landmarks at all positions $0..L_i$, distinct, and the negation of "some edge collides" — UNSAT means every pair fails). Read for coherence only: the figure-eight argument and the height criterion (both in the record; the record's parity condition is equivalent to the entry's, as explained in the proof file). No error found.

## 3. Edge cases and hypotheses

$a=1$ (shortest branch an edge) and $b=2$ are inside the SMT domain ($a\ge1$, $b\ge2$); the small exceptional cores $(2,2,3)$, $(1,2,2)$, $(2,3,3)$ are covered by dedicated witness rows. Brute force over all $1122$ thetas with $c\le18$ (BFS distances, exhaustive sets of size 1–3) matches the closed form, including bipartite cases (value 1).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Alfarisi et al. 2023, Problem 3.1 | the question | could not access (doi.org → 403); wording taken from FKKY Problem 17 and the record's citation (p. 69) |
| Farhan–Klavžar–Kuziak–Yero, arXiv:2607.10311v1, Problem 17, Rem. 5.20, Thm 5.21 | question; middle-edge collision | opened (PDF) |
| Simanjuntak–Hasan–Anggarawan, arXiv:2507.15071, Thms 5, 6, 8, 13 | bipartite criterion, tree transfer, $\Theta(1,2,2)$ value | opened (PDF); no general theta classification there |
| He, Zenodo 10.5281/zenodo.24669976 (added) | — (prior statement) | opened record JSON and PDF; Theorem 1, §§2–3, App. A read |

## 5. Prior work

Queries. Local file of He's 7,297 Zenodo titles/abstracts: `multiset (metric )?dimension|unordered distance|Alfarisi` → 24669976, 24669990 (outer multiset dimension, unrelated); `bicyclic` → 24669976 only relevant. Zenodo API (newest, 25): `"local multiset dimension"` → 0; `"multiset dimension" AND bicyclic` → 0; `"multiset dimension" AND theta` → 0; `2607.10311` → 24832097, 24817230 (Problem 22, different), 24024946 (outer dimension of grids); `multiset AND bicyclic`, `multiset AND "intersecting cycles"` → 24669976 only; `"theta graph" AND multiset` → 0. arXiv API `all:"multiset dimension"` (newest 25): surveys arXiv:2607.10311, 2607.08128, Simanjuntak et al. 2507.15071, grids/hypercubes papers; none on thetas or intersecting cycles. GitHub not reachable from this environment.

Classification NEW-EXTENSION: the record (before 2 December 2026) answers the source problem with a decision test; the closed form in $(a,b,c)$ for bare thetas is not stated there and needs the unbounded-length analysis of the entry. Rank should drop (section 8).

## 6. Reproducibility

Theorem-critical: the 27 + 12 Z3 obligations. As shipped all three modes died with `OSError: libz3.so.4` (also listed in ARCHIVE-REQUESTS for Wave 52.5); the loader now falls back to the `libz3.so` of the pip `z3` module, encodings unchanged. Runs (clean worktree): `verify_bicyclic_theta.py upper` → 27 × `-1` (UNSAT), 0.2–1.0 s; `I` → 6 × `-1`, 7.9 s; `II` → 6 × `-1`, 4.3 s; exit 0. `verify_finite_clumsy_l.py` is an unrelated L-polyomino script used only as a helper module (answering the ARCHIVE-REQUESTS question for this entry). The BFS check and `Checks/bicyclic-extensions.txt` described in the proof were not bundled; added `checks/brute_bare_theta.py` (sanity only): `python3 …/brute_bare_theta.py 18` → `thetas 1122 values {3: 89, 2: 712, 1: 321} mismatches 0`, < 1 s. Replay section added to the proof file.

## 7. Changes made

- 1837cad [Wave 52.4] Rescope to the bare-theta classification; credit Zenodo 24669976
- da51f6b [campaign] Compare Wave 52.4 with Zenodo 24669976

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` title: `Closed-form local multiset dimension of bare theta graphs`.
- `catalog.tsv` scope_summary: `Closed-form local multiset dimension of bare theta graphs: for a nonbipartite theta with branch lengths a <= b <= c the value is 3 exactly when a=b and c-a is odd, or b=c=a+1, and 2 otherwise. The full answer to the bicyclic question (figure eights, attached trees, the height test) is in He, Zenodo 10.5281/zenodo.24669976 (30 Nov 2026).`
- `catalog.tsv` credit_and_scope_notes: `Alfarisi et al. 2023 Problem 3.1 / Farhan et al. 2026 Problem 17 (intersecting-cycle bicyclic graphs with attached trees) is answered in He, Zenodo 10.5281/zenodo.24669976 (created 30 Nov 2026), Theorem 1: values 1 and 2 for bipartite graphs and figure eights, and an exact pair test on core distances and tree heights for theta cores. Specific here: the closed-form classification of bare nonbipartite theta cores by their branch lengths.`
- `RANKING.md` blurb: `Closed form for bare theta graphs: local multiset dimension 3 iff a=b with c-a odd, or b=c=a+1 (the source problem is answered in He, Zenodo 24669976, 30 Nov 2026).`
- Rank 182 is too high: the source problem is answered in an earlier record; move to near the bottom of the externally-posed results (e.g. below 240).
- ARCHIVE-REQUESTS: the Wave 52.4 row can be marked resolved (commands documented; second file is a helper). The libz3 fallback used here would also fix Wave 52.5's `verify_king_no_three.py` if it uses the same wrapper.
