# Territory notes: Croft–Falconer–Guy (chapters A, B, G), Melzak, Scottish Book

AI-generated research notes, not peer reviewed. 25 December 2026.

**Verdict: NOT SOLVED. No problem of these collections was closed.** What follows is a survey, three tested ideas and
where each one stopped. All numerical values are floating-point exploration, not proof.

**Wording.** The book, Melzak's papers and the Scottish Book were not opened in this session. Problems are quoted
through earlier notes in this repository, arXiv papers, and the README and RESULTS.csv of the Zenodo record below.

## Priority warning (read before working on this book)

- G. Chambers, *Lean 4 proofs for problems in convex and discrete geometry*, [Zenodo 25583937](https://zenodo.org/records/25583937),
  24 December 2026: theorems on CFG A7, A10 (tetrahedra only), A12, A13, A19, A20, A23–A29, A31–A33, A36, B6, B9, B23, B25, E6
  and Klee K22. Its README also points to the GitHub collection *Math Not Slop*. Several earlier notes in this
  repository overlap (A24, A25, A27, A29, A31, A32, A33, A36, B25, K22); their novelty should be rechecked.
- CFG A25, centroid of a body against centroid of its boundary: settled, [arXiv:2611.11635](https://arxiv.org/abs/2611.11635);
  the planar case was solved earlier by Nazarov, Ryabogin and Yaskin.
- Ghomi's Problem 4.3 (strips of constant area): a web-search summary says it is answered by [arXiv:2610.06261](https://arxiv.org/abs/2610.06261); not opened.

## Shortlist

| Problem | Idea | Outcome |
|---|---|---|
| A24, is 36πV²/S³ ≥ q², q the least isoperimetric quotient of a plane section? | look for a counterexample near the ball | none found; see 1 |
| A10, Santaló: does every convex body have a shadow with L² ≤ (2+4/√3)S? | compare with a double cone over the shadow along a diameter | too weak; see 2 |
| A25, circumcentre against centroid | slice by half-planes through two antipodal contact points | special case only; see 3 |
| G5, exact ratio | none (the two estimates behind the bound 3 are not sharp together) | left |
| Melzak 32, exact minimum | none (regular points are already not optimal for even n) | left |
| A38 self-sums; Scottish Book 128 | not examined; no idea | left |

## 1. A24 near the ball

Write the body as r = 1+εf. To second order, 1−Q₃ = (3/2)(E−2B)ε², with E = mean |∇f|² and B = mean f² for f of mean
zero and no degree-one part. For the plane section at height t, 1−Q₂ = Σ_{k≥2}(k²−1)·2|c_k|²/(1−t²)² ε², where c_k are the Fourier
coefficients of f on that circle. A counterexample near the ball needs a ratio (1−Q₃)/max(1−Q₂) above 2.

- Averaging over tiny sections alone bounds the contribution of degree ℓ by 16/(ℓ(ℓ+1)): 2.67 for ℓ = 2 and 1.33 for ℓ = 3.
  So only degree 2 could beat 2, and the bound does not exclude it.
- Numerically the best ratio found is 1.42 (ℓ = 2; ℓ ≤ 4 even), 1.43 (ℓ ≤ 6 even) and 1.48 (all ℓ ≤ 4), from random starts
  (`a24_near_ball.py`). This is a lower estimate of the supremum, not an upper bound.

This suggests that the inequality holds near the ball with room to spare. For flat bodies over a disk the ratio Q₃/q² is
at least 128/π⁴ ≈ 1.31 (from sections perpendicular to the base).
Obstruction to a proof: integrating the section inequality over all planes in one direction u reduces the question to
max_u ∫P_u(t)²dt ≥ (2√π/3)S^{3/2} for the section perimeters P_u. For the cube the direction (1,1,1) gives 17.32, below
the required 17.37, and (1,1,0) gives 17.43, so there is almost no room. A rough second-order estimate suggests failure
for odd high-frequency perturbations of the ball. Any proof must use the smallness of q for such bodies.

## 2. A10, Santaló's question

Random search over hulls of 4 and 5 points (`a10_santalo_search.py`; the runs for 6 and 8 points did not finish) never gave
min L²/S above 2+4/√3 = 4.3094 beyond the numerical error (about 6·10⁻⁴; the least value recomputed for the one hull
that exceeded it was 4.3085). This is consistent with the regular tetrahedron being extremal.

*Simple bound.* Let E be a diameter chord, of length d, Q the shadow along E, q₀ the image of E. Steiner symmetrisation
in the plane of Q does not increase S, and the result contains the double cone over Q with half-height d/2 at q₀. So
S ≥ ∫_{∂Q} √(ρ²+d²/4) ds ≥ d·per(Q)/2, with ρ the distance from q₀ to the tangent line. The mean shadow perimeter is π times
the mean width, hence at most πd. If ℓ is the least shadow perimeter, then ℓ ≤ πd and S ≥ dℓ/2, so **ℓ² ≤ 2πS**.
The first inequality is an equality for the regular tetrahedron, but the constant 2π is far from 4.309.

*Why this stops.* For d = 1 and per(Q) = 1+√3, a triangle Q with sides 1, 1, 0.732 and q₀ on a long side gives about 1.65,
below the needed √3. So one shadow is not enough, and the other shadows have to be used.

## 3. A25, circumcentre O and centroid G

*Special case.* Let K lie in the unit ball centred at O = 0 and contain two antipodal points ±p of the sphere. Cut K by the
half-planes bounded by the line through ±p; the volume element is r^{n−2} dr dy, r the distance to that line. Each piece is a planar
convex set in a unit half-disk containing its diameter, and the coordinate x along a unit vector u is linear on it. So
the bound for ⟨G,u⟩ reduces to a two-dimensional problem with weight r^{n−2}.
If p ⟂ u, then x ≤ r on every piece, and the bound is
c_n = max_φ ∫_D r^{n−1} / ∫_D r^{n−2}, D the hull of ±p and the arc of angles [−φ,φ] about the direction of r.
Numerically c₂ = 0.4278, c₃ = 0.5971, c₄ = 0.6896, c₆ = 0.7884, c₁₀ = 0.8719 (`a25_circumcentre_centroid.py`), and tilting p
only lowers the value in the runs made.

*Missing.* (a) A proof for tilted p, and of the shape of the extremal D. (b) Contact sets without an antipodal pair, that is,
simplices containing O: the slicing then fails piece by piece, since single pieces can exceed c_n. It is only a conjecture
that c_n is the supremum of |G−O|/R. No literature search was made for this pair of centres.
