# Tanner's Conjecture 1: status

*AI-generated research draft, not peer reviewed.*

Source: R. M. Tanner, Pacific J. Math. 52 (1974), p. 615, Conjecture 1,
<https://msp.org/pjm/1974/52-2/pjm-v52-n2-p31-p.pdf#page=6> (exact wording quoted in PROOF.md, Section 0).

**Verdict: PARTIAL. n = 3 is proved for every scale (PROOF.md + verify_d3.py, computer-assisted). For n >= 4 the range
1/n < b/r0 < sqrt((n-1)/(2n)) of the inradius b of the regular simplex is still open.**
The case n = 2, and n >= 4 with b/r0 >= sqrt((n-1)/(2n)), are in the earlier note
`research/major-open-problems-2026-12-16/geometry/tanner-equal-intersection-shell-caps.md`. Its statement matches the printed
conjecture. Its Section 3 was rechecked and re-proved for n = 3 in PROOF.md, Section 7. The planar section was read but not refereed.

## Literature (searched 2026-12-22)
- arXiv:2612.06442v2 (Jin, Li, Tan, Wang; spherical cap conjecture): Cor. 4.5 proves Conjecture 2 in all dimensions and says that
  Conjecture 1 "instead matches the volumes cut out by a ball, allowing the regular simplex to have a different inradius".
- arXiv:2607.14087v4 (Mulgund; weak simplex conjecture): cites Tanner, does not treat Conjecture 1.
- Web searches for Tanner's Conjecture 1 with 2026 / Zenodo / hexagonmath / tetrahedron: nothing found. The hexagonmath.org front page and
  two Zenodo record searches (2026-12-22) showed nothing on this question. No systematic citation index was available.

## Method for n = 3
Lagrangian J = s - kappa v; J splits over the cones on the facets; each cell integral is bounded by the regular one ("Cell Theorem"),
with the plane distance b and the spherical triangle completely free. See PROOF.md.

## What was tried for n >= 4 (for a successor)
1. **Numerics, n = 4.** Smoothed minimisation of J on 32768 quasi-random directions, b0 = 0.304, 0.395, 0.486, 0.576: every good minimum
   is regular up to noise (about 3e-4). No counterexample. The analogue of the Cell Theorem (a spherical 3-simplex and a free plane) was tested at
   b0 = 0.3, 0.4, 0.5, 0.58 (4 starts each) and also appears true up to noise. It is nearly tight against near-hemispherical cells when
   b0 is near 1/4.
2. **Route that looks feasible for n = 4.** Decompose once more: Delta in S^3 is a union of cones from u over its 4 facets, so its cell integral is
   a sum over 4 spherical triangles in the link S^2 of the radial functions Gamma_b(phi), tan(phi) = tan(h)/cos(psi). With one multiplier for
   each angle sum this becomes an inequality for a function of (b,h,h',alpha). The sign-change argument of Lemma 3 still applies when
   Gamma_b(h) exceeds the multiplier. Missing: the case of three sign regions (-,+,-), and uniqueness of the critical point in (b,h,h').
   For large b0 the multiplier lambda is clearly negative (about -0.09 at b0 = 0.58), so hypothesis (4.1) fails for small b.
3. **Reflection / Borell-Brascamp-Lieb proof of arXiv:2612.06442 with unequal offsets.** What works: for two facets with a common ridge,
   the reflection in the bisector through the ridge moves every wall and also the ball by amounts proportional to the distance s to the ridge,
   and in the chart x/s the ball condition is a Lorentzian quadratic form, so the interpolation stays convex. The first-order conditions
   for J give a matrix W_ij = int_{ridge ij} phi / sin(angle), phi = 1 - (kappa/2)(1-|x|^2), with U W = 0, hence of rank <= 1 for n+1 facets.
   Obstruction: the critical BBL inequality needs a density phi with phi^{-1/(n-1)} convex and decreasing as a function of
   sqrt(1-|x|^2) (powers (1-|x|^2)^p, p >= 0, are fine). Here phi decreases in 1-|x|^2 and at the packing threshold is <= 0 at the facet
   centres for n >= 3. The volume term enters with the wrong sign: J asks for a lower bound on s and an upper bound on v at once.
4. Equal offsets alone do not follow from Conjecture 2: s_P(r) >= s_{T_a}(r) for all r compares with a regular simplex of smaller volume.

## Files
- PROOF.md: complete proof for n = 3.
- verify_d3.py: ball-arithmetic check of (V1)-(V5), about 2 s:
  `/path/to/python-with-python-flint verify_d3.py`; expected: five lines ending in True, worst ratio in (V4) 0.9775.
