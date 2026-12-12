---
id: Wave 45.7
rank: 144
path: results/discrete-geometry-and-tilings/wave-45-7-cube-diagonal-concurrence/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — both displayed MO 512112 questions answered (same tilt construction) in Z. He, Zenodo 10.5281/zenodo.25026090 (9 Dec 2026), Thms 2–3; entry adds the exact label-rank criterion for arbitrary prescriptions
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The criterion "prescribed concurrent long diagonals of a convex combinatorial n-cube force all iff their sign labels span R^n" is correct, but the answer to the MO question itself (n spanning suffice, fewer than n never) is Theorems 2–3 of He's Zenodo note of 9 Dec 2026 with the same tilt counterexample; credit and a convex-only scope line added.
---

## 1. Statement reviewed

$n\ge3$, nondegenerate convex combinatorial $n$-cube, long diagonals labelled by $\pm s$, $s\in\{\pm1\}^n$. A set of ≥2 labels forces concurrence of all long diagonals (whenever its diagonals concur) iff the labels span $\mathbb R^n$; for every non-spanning set there is a convex cube in which exactly the diagonals with labels in the span closure pass through a point. Source: MO 512112 (user 424, 8 Jun 2026), opened via SE API: projective realizations in $\mathbf P^n$ (facet sets in hyperplanes; no convexity), asks (a) whether $n$ concurrent diagonals with independent directions force all, (b) whether fewer than $n$ never force, and for references. No answers or comments. The entry proves (a) and (b) for convex realizations (plus the finer criterion); it does not treat the purely projective model — now stated in a scope line. The header lacked a *Scope & Prior-Work Credit* line; one was added.

## 2. Correctness

Read in full; recomputed: (i) diagonal through $O$ ⇔ endpoint in $\mathbf P(W)$ — necessity ($S_i(u)=\alpha-\beta$ for all $i$) and sufficiency ($L_i^\pm(Rx)=L_i^\mp(x)$, $R(W)\subseteq W$, $R^2=\mathrm{id}$, local uniqueness gives $V_{-s}$); (ii) $D_i(v-o)=-s_i$ for normalized $\phi(v)=1$ (both sign cases), $D$ injective on $W_0$; hence rank(directions) = rank(labels), and full rank gives $W=\mathbb R^{n+1}$; (iii) interior position of $O$ when two distinct diagonals meet (convex quadrilateral of the four endpoints); (iv) tilt counterexample: vertex first coordinates $(1\mp\tau\ell_0)/(\pm s+\tau c)$ and the sum numerator $2\tau s\,\ell(s,x')$ recomputed; face lattice preserved for small $\tau$; a nonzero form cannot kill all sign vectors; two retained distinct diagonals pin the only candidate point. No error found.

## 3. Edge cases and hypotheses

Prescriptions of size <2 are padded to 2 (needs $n\ge3$ to keep the span proper). For $n=3$ any three distinct labels are independent (all four triples of $(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)$ have determinant $\pm4$), so the theorem contains McConnell's 1993 three-of-four problem. Local uniqueness and $O\notin$ facet hyperplanes come from convexity — the reason the general projective model is excluded (He, Thm 6 / Prop. 7 shows it genuinely fails there).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 512112 | question | opened (API) |
| McConnell 1993, Eppstein junkyard | $n=3$ question | opened |
| Melikhov, *Topology of Metric Spaces* draft §12.17/§12.H (ResearchGate) | classical full-concurrence characterization (background only) | could not access (ResearchGate); He's note gives §12.H, Thm 12.17 and attributes it to Grünbaum, Convex Polytopes, Ex. 4.28 — recorded as such |
| Z. He, Zenodo 25026090 (added) | — (prior statement) | opened record and PDF; Theorems 2, 3, 5, 6 and Lemma 4 read |

Original credit wording (kept in the file under "Earlier prior-work note (original wording)"): "Neither is the prescribed-subset rank criterion or the lower construction for every deficient subset. Searches … did not locate a matching solution."

## 5. Prior work

Queries. Zenodo API (newest, 25): `cube AND diagonals AND concurrent` → **He, "Three concurrence thresholds for projective cube diagonals", 10.5281/zenodo.25026090, published 2026-12-09 (record created 2026-12-10 00:45 UTC)**, plus one unrelated; `"long diagonals" AND cube AND projective` → He; `"projective cube"` → He + unrelated; `"512112"` → He; `hexahedron AND diagonals AND concurrent`, `"body diagonals" AND hexahedron`, `McConnell AND hexahedron` → 0. arXiv API: `abs:hexahedron AND abs:diagonals`, `abs:"projective realization" AND abs:cube`, `abs:"long diagonals" AND abs:cube AND abs:concurrent`, `abs:cube AND abs:diagonals AND abs:concurrent` → nothing relevant. Web: "hexahedron three of the four body diagonals concurrent then all four" → only the Eppstein page; Melikhov search → draft not reachable.

He's note answers the MO question's two displayed parts: Thm 2 (projective, $n$ spanning lines through $O$ off the endpoints + local uniqueness at one endpoint ⇒ all concur, configuration projectively a cube), Thm 3 (every set of $k<n$ labels: convex counterexample via $-1\le x_1\le1+\delta L(x_2..x_n)$, $L$ affine vanishing on the prescribed top endpoints — the same tilt as the entry, which uses a linear form in all coordinates), Thm 5 (sharp convex count $2^{n-2}+1$ without independence), Thm 6/Prop 7 (literal incidence model: only all $2^{n-1}$ force). He explicitly does not treat arbitrary label sets ("This does not require arbitrary prescribed label sets to have independent directions"). The entry's label-rank criterion is strictly finer for convex cubes and implies He's Thms 3 and 5 there; He is broader in the projective model. Classification NEW-EXTENSION (of He); the answer to the source question is not new.

## 6. Reproducibility

`python3 results/discrete-geometry-and-tilings/wave-45-7-cube-diagonal-concurrence/checks/check-cube-diagonal-concurrence.py` → exit 0, 6.7 s (baseline 10.5 s), output as baseline (`3 11`, `4 105`, `5 3877`, `6..9 60`). Code read: exact-rational tilt for every rank-deficient prescription ($n\le5$ exhaustive over all subsets of the $2^{n-1}$ labels, then random samples of size $<n$ for $n=6..9$), asserting the set of diagonals through 0 equals the span closure. Tests the counterexample half only; SANITY-ONLY. Replay section added.

## 7. Changes made

- 244be3c [Wave 45.7] Credit He's December 2026 Zenodo note; state the convex-only scope

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` scope/credit column: "Convex realizations only. The MO 512112 answer (n spanning diagonals force; fewer than n never, same tilt construction) is Theorems 2–3 of Z. He, Zenodo 10.5281/zenodo.25026090 (9 Dec 2026), which also treats the projective incidence model. New here: forcing iff the sign labels span R^n, for prescriptions of any size."
- `RANKING.md` blurb: "Concurrent long diagonals of a convex combinatorial n-cube force all iff their sign labels span R^n (refines He, Zenodo Dec 2026, who answered MO 512112)."
- Rank 144 should move down: the source question was answered in a preprint; what remains is a refinement.
