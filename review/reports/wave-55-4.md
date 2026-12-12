---
id: Wave 55.4
rank: 165
path: bijections-and-methods/wave-55-4-dodecahedral-tiling-spherical-remetricization/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: ALTERNATIVE-PROOF — asserted without proof in Deza–Shtogrin 1999 (§3 remark (iii)); 120-cell covering sketch in Krause's MO 475104 comment (2024)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The spherical remetrization proof that R^3 has no face-to-face tiling by convex combinatorial dodecahedra with 2/3/4 cells per face/edge/vertex is correct; the statement is asserted ("non-simple, of course") by Deza–Shtogrin 1999 and a covering proof is sketched in an MO comment, so the contribution is a written-out alternative proof; header target corrected.
---

## 1. Statement reviewed

There is no face-to-face tiling of $\mathbb R^3$ by convex polyhedra each combinatorially equivalent to the dodecahedron (cells not necessarily congruent) in which every point is interior to one cell, or in the relative interior of a face of exactly two, of an edge of exactly three, or is a vertex of exactly four cells. Source: MO 475104 (RavenclawPrefect, 15 Jul 2024; cross-post of Math.SE 4772622, 20 Sep 2023), opened via the StackExchange API with all comments; neither has an answer. The question has exactly these hypotheses (strictly convex dihedral angles, the four point types) and asks for a proof of "no" by a tool more systematic than building the 120-cell. The entry proves exactly this and adds a general metric criterion. The header's *Target / Source* line named Deza–Shtogrin (1999) as the source; corrected to the MO question. The catalog scope text "by congruent irregular dodecahedra" is narrower than both the question and the proof (congruence is not assumed) — correction requested below.

## 2. Correctness

Read in full: the spherical dodecahedron (normals $n_i=(\sqrt{1-\lambda}u_i,-\sqrt\lambda)$; recomputed $a=\phi/(1+\phi^2)=1/\sqrt5$, $\lambda=(1/2-a)/(1-a)\in(0,1)$, $n_i\cdot n_j=1/2$ for adjacent facets so the interior dihedral angle is $\pi-\pi/3=2\pi/3$; the opposite-normal argument for $x_4>0$; gnomonic projection preserves the face lattice; pentagon symmetries lift); the gluing by vertex-preserving isometries of regular pentagons; the local-finiteness argument (paired sides make the boundary of the union of tangent cones a finite set; $S^2$ minus a finite set is connected, so the cones fill $S^2$; other tiles cannot meet a small ball since tiles have disjoint interiors); edge charts (three sectors of $2\pi/3$); vertex links (four equilateral triangles with angles $2\pi/3$, three around each link vertex, total area $4\cdot\pi=4\pi$ — the regular spherical tetrahedral tiling; a smooth spherical $S^2$ is round); completeness via Bridson–Haefliger Theorem I.7.19 (statement checked in the book: a connected $M_\kappa$-simplicial complex with finitely many shapes is a complete geodesic space — the entry subdivides into geodesic simplices first, as required); Bonnet–Myers. Coherent and complete; no error found. The final step uses that the remetrized metric induces the original topology of $\mathbb R^3$, which holds for a locally finite complex with finitely many shapes; the text states it without a reference, acceptable for a specialist.

## 3. Edge cases and hypotheses

Convexity (strict dihedral angles) is used for the tangent-cone description and local finiteness; "three per edge" is used for the smooth edge charts (the text says so); the cells' simplicity (three faces per vertex) gives triangular links. Non-congruent cells are allowed throughout.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 475104 / MSE 4772622 | question, Krause's comment | opened (StackExchange API: body, answers (none), comments) |
| Novello–da Silva–Velho–Belolipetsky, Ensaios Mat. 37 (2021), doi 10.21711/217504322021/em372 | background only (Poincaré dodecahedron) | Crossref metadata (title "How to see the eight Thurston geometries", authors, vol. 37); text not read |
| Bridson–Haefliger, Thm I.7.19 | completeness of the remetrized complex | opened (linked PDF), statement read |
| Bonnet–Myers | compactness | classical; linked lecture notes not opened |
| Deza–Shtogrin 1999, arXiv:math/9906035 | prior assertion (credit) | opened and read §§2–3 and references |

## 5. Prior work

Queries. arXiv API (by date): `abs:"space fullerenes"`, `abs:"120-cell" AND abs:tiling`, `abs:dodecahedra AND abs:"Euclidean space" AND abs:tiling`, `abs:dodecahedra AND abs:"fill space"`, `abs:"simple tiling" AND abs:dodecahedr`, `abs:"equifacetted"`, `au:Deza AND abs:fullerene`, `abs:"120-cell" AND abs:dodecahedra AND abs:simple`, `all:"Mosseri-Sadoc"` — only Deza–Shtogrin math/9906035 is relevant (2612.04278, 2 Dec 2026, Mosseri–Sadoc tiles, is unrelated). Web search for "fullerene manifolds" Deza Dutour Shtogrin found only the same paper and their 2013 survey on disk-fullerenes (not opened). Zenodo API (newest, all authors): `dodecahedra AND "fill space"` (15 hits, space-filler notes by one group, none on simple dodecahedral tilings), `"120-cell" AND tiling` (12, none relevant; Margenstern 2022 is about hyperbolic 4-space), `475104`, `"irregular dodecahedra"`, `dodecahedra AND tiling AND spherical`, `dodecahedral AND tiling AND "Euclidean space"` → 0. Local He records (grep `dodecahed|120-cell|475104|4772622|remetri`): 7 hits; 24810124 ("A pentagonal sphere with no dodecahedral set filling", Kenyon's problem on immersed pentagonal spheres) and Mosseri–Sadoc notes are unrelated.

Deza–Shtogrin §3 remark (iii) states that the tiling of Euclidean 3-space by polyhedra isomorphic to the dodecahedron is "(non-simple, of course)", i.e. asserts the theorem; remark (i) recalls (via Bokowski 1995) that the 120-cell boundary is the unique simple equifacetted 3-sphere with dodecahedral facets; §2 uses a regular-face remetrization with Alexandrov's theorem for the planar analogue. Krause's MO comment sketches the 120-cell covering proof. The entry gives a complete written proof by spherical remetrization. Classification ALTERNATIVE-PROOF (statement asserted in the literature; proof here different from the covering sketch and written out in full). The existing catalog credit already names Deza–Shtogrin; it is made precise.

## 6. Reproducibility

Pure proof; no computation. Nothing bundled or needed.

## 7. Changes made

- 848408b [Wave 55.4] Point the header at the MO source; credit Deza–Shtogrin's assertion and Krause's sketch

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` source columns: target "RavenclawPrefect, MathOverflow 475104 (2024; MSE 4772622, 2023)", URL `https://mathoverflow.net/questions/475104/`.
- `catalog.tsv` scope column (remove "congruent"): "Explicit spherical-remetrization proof that no face-to-face tiling of R^3 by convex combinatorial dodecahedra (not necessarily congruent) has two cells per face, three per edge and four per vertex."
- `catalog.tsv` credit column: "Statement asserted without proof by Deza–Shtogrin (1999, §3 remark (iii), non-simple of course); 120-cell covering sketch in A. Krause's MO 475104 comment (2024). Retained: a written-out spherical-remetrization proof, the 3-D analogue of Deza–Shtogrin's planar curvature argument."
- Rank 165 is fine for an alternative proof of an asserted folklore statement; it should not move up.
