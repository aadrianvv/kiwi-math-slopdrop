---
id: Wave 22.7
rank: 119
path: results/graphs-and-algorithms/wave-22-7-convex-subgraphs-of-kmedian-graphs/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NEW-EXTENSION — same theorem in a later record, He, Zenodo 10.5281/zenodo.25067709 (created 10 Dec 2026, after this collection's public release), Thm 2; extends source Prop. 5.19 (modular case), whose proof already has the gate step
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean's convex_medico_projection is exactly the entry's theorem and answers Problem 3 of Hellmuth–Thekkumpadan Puthiyaveedu affirmatively; the answer is a one-line completion of the source's own proof of Prop. 5.19 (gate step there, modularity only used for existence), now credited.
---

## 1. Statement reviewed

If r is a medico vertex of a connected graph G (every pair x, y has exactly one vertex in
I(r,x) ∩ I(r,y) ∩ I(x,y)) and C is a nonempty geodesically convex vertex set, then the vertex
g ∈ C closest to r is unique, lies in I(r,x) for every x ∈ C, is a medico vertex of G[C], and the
median of (g,x,y) in G[C] equals the median of (r,x,y) in G. Source: Hellmuth–Thekkumpadan
Puthiyaveedu, arXiv:2304.06453 = Ars Math. Contemp. 25 (2025) #P3.06, §5.1, "Problem 3. Is every
convex subgraph of a k-median graph G a 1-median graph?" (both versions opened; still open in the
published version and its concluding remarks). Source convex subgraphs contain all shortest paths
between their vertices, hence are induced; k-median graphs are finite, connected and have ≥ 1
medico vertex, so the theorem answers Problem 3 fully (nonempty subgraphs).

Lean (`formalization/KiwiLean/Wave22_7.lean`, `convex_medico_projection`): for `G.Connected`,
`Medico G r`, `C.Nonempty`, `Convex G C` (closed under `Between`), there is g : C minimizing
`G.dist r`, unique minimizer, `Between G r g x` for all x ∈ C, `Medico (G.induce C) g`, and
`Median (G.induce C) g x y z ↔ Median G r x y z`; `induce_dist` shows intrinsic = ambient distance.
Definitions read; this is exactly the entry's theorem (V need not be finite). Connectedness is a
hypothesis in Lean and holds in the source's setting (Obs. 3.2). Badge ✅ and SCOPES text accurate.

## 2. Correctness

Basis Lean; I read the writeup for coherence with the Lean proof (gate via the median of (r,g,x)
lying in I(g,x) ⊆ C; then I(r,x) ∩ C = I(g,x) ∩ C; medians transfer) — matches. No issue.

## 3. Edge cases and hypotheses

C containing r (g = r, Prop. 5.3 case); singleton C; empty C excluded (stated). Convex ⇒ induced
and isometric (Lean `induce_dist`).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Hellmuth–Thekkumpadan Puthiyaveedu, arXiv:2304.06453 / AMC 25 (2025) #P3.06 | Problem 3, Props 5.3, 5.19 | opened both PDFs; Problem 3, Prop. 5.19 proof and §6 read |
| Yan–Xie–Huang–Xu, arXiv:2612.06800 (4 Dec 2026) | (added) later work; Problem 3 not addressed | opened, abstract and §5 read |

## 5. Prior work

Queries: arXiv `all:"k-median graphs"`, `abs:"k-median graph"`, `abs:"medico"`, `abs:"convex
subgraph" AND abs:median AND abs:gated` (by date to Dec 2026); Crossref for the published
version; I relied on the Wave 27.8 report's citation search (Semantic Scholar/OpenAlex: four
citing works, none on Problem 3) and found no newer citing work. Key finding: the source's own
proof of Prop. 5.19 already proves the gate property v ∈ I(µ,x) for every k-median graph (via
Thm 5.10/(C0)) and I(v,x,y) ⊆ I(µ,x,y); modularity is used only for I(v,x,y) ≠ ∅. The entry
supplies the converse inclusion (z = med(µ,x,y) ∈ C by convexity, then z ∈ I(v,x) from the gate
identity), which removes modularity. Credit added. The parallel FlareZ123/sniper work could not be
compared (GitHub is not reachable from this environment). Classification NEW-EXTENSION.

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave22_7Closure.lean` exposes the complete nearest-point, gating, induced-medico, and rooted-median statement. `formalization/replays/check-wave22-7.sh` rebuilds both modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 3 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE22-7-SCOPE.md`.

Proof needs no computation. `python3 checks/check_convex_kmedian_projection.py`: exit 0, 0.3 s,
"PASS 89342 medico/convex-set projection checks, 50453 with the medico outside the set, 1900
graphs screened" (matches baseline). SANITY-ONLY; added a reproducibility note.

## 7. Changes made

- 67ebe15 [Wave 22.7] State the source question precisely and credit the gate step to the source
- ad3de0f [Wave 22.7] Add reproducibility note
- (this commit) [Wave 22.7] Add review report

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column (append): "The gate step is already in the source's proof of Prop. 5.19 (modularity used only for existence); this entry adds the reverse median inclusion. Source published as Ars Math. Contemp. 25 (2025) #P3.06; Problem 3 not addressed in arXiv:2612.06800." — consistent with the Wave 27.8 credit line.
- Rank 119 is reasonable; arguably slightly high for a one-line completion of the source's own argument, but it does close a posed problem with a Lean proof.

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.25067709 (record created 10 December 2026, 19:08 UTC, after this
collection's public release at 07:26 UTC), Theorem 2, states the same theorem (the vertex nearest a medico vertex is
medico in every nonempty convex subgraph, with the same median identity) for finite graphs, with the
same proof. The catalog row's parallel note is quoted in the notes file. The verdict is unchanged;
the prior-work class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.
