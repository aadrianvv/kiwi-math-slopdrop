> **ID:** `Wave 15.6` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2025
> **Target / Source:** [Rafiey, CCCG 2025 open-problems session Q6](https://cccg-wads-2025.eecs.yorku.ca/CCCG_2025_Open_Problems.pdf#page=5)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-15-6.md)

---

# Representative map spanning trees are NP-hard, even with triangular marked regions

**Exact target.** CCCG 2025 open-problem session, Question 6 (Arash Rafiey), https://cccg-wads-2025.eecs.yorku.ca/CCCG_2025_Open_Problems.pdf#page=5 . Here adjacency is explicitly by sharing a boundary **point**, not necessarily an interval. A representative tree uses Euclidean straight-line edge weights between one selected point per nonempty region; the source does not require the drawn tree edges to be crossing-free or contained in their endpoint regions.

**Theorem.** The optimization and threshold decision versions are NP-hard even for a line-segment subdivision of a rectangle into convex polygons, where all marked regions are triangles, every marked region has exactly two candidate points strictly in its interior, and the closures of any two marked regions meet only at one common vertex. Hardness holds on instances having an inverse-polynomial promise gap at the threshold. In particular there is no FPTAS unless P=NP. This does not claim NP membership for unrestricted exact comparison of Euclidean sums.

## 1. Imported hardness instance and perturbation
Use the vertical-pair Euclidean 2-GMST Max-2-SAT reduction of Robert Fraser (2012), *Algorithms for Geometric Covering and Piercing Problems*, PhD thesis, University of Waterloo, Theorem 10.1/§10.4 (thesis p. 140), https://uwspace.uwaterloo.ca/handle/10012/7190 (mirror https://core.ac.uk/download/144146176.pdf#page=162). Given finite pairs, it chooses one member of each pair and minimizes ordinary Euclidean MST length on the selected points. Each pair is vertical. Its constructed optimum changes by a known gap g = 1/n' per clause, where n' is at most twice the number of clauses, and all coordinates and the baseline optimum are polynomially bounded. Put a threshold halfway between consecutive optimum values relevant to the Max-2-SAT threshold. Only this known promise-gap reduction is imported.

Let N be the number of pairs. For robustness, coordinates specified by elementary radical gadgets may first be approximated to rational error < g/(64N) per point, keeping the horizontal coordinate identical within each original pair. Perturb each pair's horizontal coordinate by < g/(64N), identically for both points, to make the N pair abscissae all distinct. A polynomial-bit construction chooses among N+1 evenly spaced rational offsets in that interval for each pair, excluding at most N-1 already used abscissae. The total displacement is < g/(32N) per point. If needed, use enough precision that within-pair point distinctness is preserved; the source reduction has polynomially described, well-separated pairs. Every selection and tree changes weight by < (N-1)2g/(32N) < g/16, using the reverse triangle inequality edge by edge. Thus the original halfway threshold still works and still has an inverse-polynomial gap. Write the perturbed vertical pairs as (x_i,y_i^-) and (x_i,y_i^+).

## 2. A convex fan realizes complete region adjacency
Choose an integer M >= 2 with |x_i|, |y_i^-|, |y_i^+| < M for all i. Take a positive rational rho <= 1 no larger than one quarter the minimum nonzero abscissa difference (rho=1 for one pair). Set B=M, pick an integer H>M+4M^2/rho, and set O=(0,-H). Above each pair place a horizontal interval I_i=[x_i-rho,x_i+rho] at height B; all such intervals are disjoint, separated by positive gaps. The marked face R_i is the triangle with apex O and base I_i. For a point (x_i,y) in the pair, its O-ray intersects the base line at abscissa

```math
x_i\frac{H+B}{H+y}.
```

The deviation from x_i is at most 2M^2/(H-M)<rho/2, so both representatives lie strictly in the proper triangle. Since each positive-height section above O is a common positive homothety of the base intervals, any two triangles intersect exactly at O.

Use the rectangle [-M-2,M+2] × [-H,B]. Its boundary and the segments from O to every base endpoint subdivide it into the marked triangles, intervening blank triangles, and two blank convex side regions. Base endpoints occur in strict left-to-right order, so this is a planar subdivision with O(N) segments and polynomial coordinate bit lengths, even if a large H is needed. The source allows empty regions. Adjacency of every pair of marked triangles follows from their shared vertex; adjacency to blank regions contributes no tree vertices. For each choice of representatives, the feasible abstract graph is therefore complete and *every* tree has precisely its 2-GMST weight on the perturbed coordinates.

The two reductions prove NP-hardness and preserve a polynomial upper bound U on answer weights (indeed, the special point coordinates change by very little; large map dimensions do not affect those weights). An FPTAS with epsilon < g/(16 max(1,U)) would distinguish the promise-gap instances in polynomial time. This does not imply hardness for side-sharing-only adjacency, bounded contact multiplicity, or the unit-square case by this argument.

## 3. Prior work and what is new
Fraser's reduction already gives hardness and no FPTAS for **unrestricted adjacency** vertical-pair 2-GMST. The new ingredient here is the explicit realization as a convex rectangular map, preserving the pair choices and making the contact convention essential. Feremans–Grigoriev–Sitters (2006), https://doi.org/10.1007/s10288-006-0012-6, use a grid to define clusters but explicitly start with a complete geometric graph; their hardness theorem should not be quoted as a proof for unit-grid adjacent-only trees. Mirzanezhad–Rafiey (2025), https://cccg-wads-2025.eecs.yorku.ca/cccg-papers/5A2.pdf, treat adjacent cells and give approximation/exact algorithms. Targeted searches by the CCCG question title, author, representative map spanning trees, and point-contact fan reduction did not locate an exact published match to the map realization. This is a draft answer by a short transfer, not a priority claim.

Credit in detail. The hardness and the no-FPTAS gap are entirely Fraser's (Theorem 10.1: 2-GMST, i.e. one point from each vertically aligned pair, minimizing the Euclidean MST, is NP-hard with no FPTAS, by a reduction from Max-2-SAT in which each satisfied clause lowers the optimum by $`1/n'`$, $`n'\le 2m`$). Mirzanezhad–Rafiey (§1) also attribute NP-hardness and no FPTAS for two points per cluster with equal $`y`$-coordinates to Kachooei, Davoodi and Tayebi (Proc. 1st Iranian Conf. Comput. Geom., 2018, 19–23; not seen). The general geometric GMST is NP-hard on a complete graph (Feremans–Grigoriev–Sitters; their 2004 Maastricht working paper states "the graph is complete"), which does not respect map adjacency. What this writeup adds is only the observation that, under the point-contact rule, a fan of triangles with a common apex makes all marked regions pairwise adjacent, so the map problem contains vertical-pair Euclidean 2-GMST (after a perturbation separating the pair abscissae); this settles Question 6 as posed (NP-hard, no FPTAS) but leaves open every restriction that excludes such high-multiplicity point contacts (side adjacency, bounded contact multiplicity, unit-square grids).

No computation is used; the proof is pen-and-paper.
