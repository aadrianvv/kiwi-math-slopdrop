# Territory t-ineq: sharp inequalities between classical functionals of convex sets

*AI-generated research draft, not peer reviewed.*

**Result found:** the (perimeter, diameter, inradius) diagram is completely determined, see [../perim-diam-inradius/PROOF.md](../perim-diam-inradius/PROOF.md).

## Survey (planar triples of A, p, D, w, R, r)

Status after González Merino, arXiv 2309.07772 (2023), and a search for later work (arXiv, OpenAlex, web, December 2026): six triples open.

| triple | what is missing | idea |
|---|---|---|
| (p,D,r) | upper boundary | DONE. Width function of K lies in the support-function class of K-K inside the unit disk; each contact normal gives a "window" of lost perimeter; finite-dimensional problem over the tangent triangle |
| (p,R,w) | lower boundary (min p for given R, w) | not started; p is linear in the support function, but the constraint w(theta) >= w for all directions is a covering condition, so no reduction to three directions is visible |
| (A,R,w) | lower boundary | not started; same difficulty, and area is not linear |
| (p,r,w), (A,r,w) | lower boundary for w/r between 2 and 3 | not started; natural candidates near the Reuleaux and the equilateral triangle |
| (A,p,D) | lower boundary for 3 < p/D < pi | no idea; Ftouhi (arXiv 2501.01228) has numerics; an earlier note of the repository treats the endpoint asymptotics at the Reuleaux triangle |

Scott-Awyong's survey PDF could not be fetched (server errors), so its table was not compared entry by entry.

## Dead ends inside (p,D,r)

- Using only w_i <= h_i for the three contact directions fails for obtuse tangent triangles; the pair constraint w1/s2 + w2/s1 <= l3 + D is needed.
- For r >= sqrt3/6 pairwise constraints are not sharp; the weighted sum over the three normals (Fermat length of the tangent triangle) is.
- Windows restricted to adjacent arcs are too weak for nearly degenerate triangles; there the window of the shortest altitude must be used in full.
