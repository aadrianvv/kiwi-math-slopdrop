# Grünbaum's octagon question (Klee K17): STATUS

AI-generated research draft, not peer reviewed. Verdict so far: NOT SOLVED (work in progress).

Plan: look for a counterexample. The parity argument of the earlier note counts zeros of L (2x2 matrix) and does not see
the sign of det L, so in a one-parameter family of curves the unique solution can cross det L = 0. At the crossing the only
"octagon" is eight collinear points. Search over symmetric polygons (4x4 linear systems over Q(sqrt2), exact), with a
prescribed collinear solution on the x-axis; also exclude octagons not centred at 0.

Progress: source checked (K17, p. 48: "Must a centrally symmetric Jordan curve contain the vertices of an affine-regular
octagon?"). Hexagon half of the same remark: counterexample posted 15 Dec 2026, zenodo 25219660 (Seamons), same mechanism.
No octagon answer found so far. Search: symmetric 14-gons whose 14 edges cross the x-axis with 8 collinear points pinned
(10-gons impossible, 66 patterns for 14-gons); annealing reached exactly 1 genuine octagon, goal 0.
- FOUND numerically a symmetric 32-gon with 0 concentric genuine octagons (scratch swarm/octagon/found1, node format; gen4.cpp). Next: exact certificate + non-concentric octagons.
- Simplified to an 18-gon, robust: half vertices (42,-10),(c,0),(58,-13),(84,-8),(102,1),(60,-2),(50,16),(d,0),(15,24) and negatives,
  c=100*sqrt2-88, d=88*sqrt2-100 (collinear solution a=100,b=88,d,-c). Double precision: no genuine concentric octagon.
