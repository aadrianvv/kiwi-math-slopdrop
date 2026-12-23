# STATUS – Ryabogin–Yaskin–Zvavitch, Question 9 (slabs)

*AI-generated research draft, 23 December 2026. Not peer reviewed.*

**Verdict.** The question as worded (all n, "for some i") has answer NO: counterexample for n = 2, i = 1, every t > 0
([PROOF.md](PROOF.md), Theorem 1; needs an independent referee). The volume case i = n is OPEN here in every dimension.

Source, verbatim ([survey, p. 6](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=6), Section "6 Slabs"):

> Let t > 0 and ξ ∈ S^{n−1}. The slab of width 2t in the direction of ξ is defined by S_t(ξ) = {x ∈ Rⁿ : |⟨x, ξ⟩| ≤ t}.
> Slabs can be thought of as "thick" sections. In [29] the following problem was suggested.
> Question 9. Let K and L be origin-symmetric convex bodies in Rⁿ that contain the Euclidean ball of radius t in their
> interiors. Suppose that for some i (1 ≤ i ≤ n) V_i(K ∩ S_t(ξ)) = V_i(L ∩ S_t(ξ)), ∀ξ ∈ S^{n−1}. Is it true that K = L?
> Note that without the symmetry assumption this question has a negative answer; see [29].

## What is proved (PROOF.md)
1. n = 2, i = 1: different bodies (a rotated copy; also non-congruent pairs) with equal strip perimeters.
2. n = 2, i = 2: uniqueness if the chord map of one body has irrational rotation number, or one body is a centred disc.
3. n = i = 3: the multiplier 4π∫₀ᵗP_k; at t = √(3/7) it vanishes for k = 4 and for no other even k (exact 3-adic proof).

The brief asked for i = n first. The planar volume case was checked first (item 2: no bifurcation from the disc is possible);
the case i = 1 then turned out to have an elementary answer.

## Obstructions and open routes for i = n
* **Hyperbolic mechanism (used for i = 1).** Perturbations continued along a hyperbolic periodic orbit of the chord map behave
  like (distance)^κ. For n = 2, i = 1, κ > 2 once the angles exceed 60°. For i = n the leading-order heuristic gives κ = −1 in
  every dimension, so the perturbation blows up. It does not work for volumes.
* **Fredholm/degree argument as in gardnerperim.** For i = n the two end-point amplitudes are balanced along orbits, so the
  linearisation has small divisors for every t. For bodies of revolution the reflection of the meridian forces this balance.
* **KAM route for n = i = 3.** Item 3 gives the isolated resonance (cos 2θ = −1/7, so θ/π is irrational). The leading
  size of the multiplier is k^{−3/2}|sin((k+½)θ − π/4)|. hexagonmath 2610.00629 has a scheme (finite-order diagonal reduction plus
  Newton iteration on parameter sets) for a neighbouring functional, the floating-body energy at height 1/√7. Our functional
  is the cap volume at fixed distance t, so only one scalar equation plus tangency is needed. Missing: the finite-order
  reduction, the first bifurcation coefficients and the Newton iteration, all to be written and checked. Not attempted.
* **n = i = 2, rational rotation number.** Two bodies are two invariant curves of one twist map (x,y) ↦ (x+2arctan√y, y+G). A
  counterexample needs unsplit separatrices. For a linear twist, time reversal gives such pairs at once; the twist
  2arctan√y is not odd about any level, and the linearised problem is a coboundary equation with an infinite-dimensional obstruction.

## Literature search (23 December 2026)
Opened: the survey; arXiv 1201.0544 (Question 2.6 is the same question), 2603.00002, 2612.32525, 2605.00299 (first pages);
hexagonmath 2610.00629. arXiv 2610.10229 and 2609.10257: abstract and a keyword search (slab, perimeter) only. Web searches: two general, two restricted to
hexagonmath.org/zenodo.org. OpenAlex title search. No answer to Question 9 was found. 2603.00002 (July 2026) says that the perimeter
version for polygons "eludes us". Not reached: the text of Yaskin–Yaskina, Adv. Appl. Math. 71 (2015); eight of its citing works
were listed in OpenAlex and only their titles (and two abstracts) were checked; zbMATH and MathSciNet were not searched. An arXiv listing search (slabs, convex, math.MG)
showed nothing on this question.

## Files
* PROOF.md – statements and proofs.
* check_pair.py [steps] – builds the pair in floating point and recomputes the strip perimeters (`check_pair.out`: discrepancy 5.3e-10,
  2.4e-11, 1.7e-12 for 30, 60, 120 steps; control without propagation 1.3e-8; sup|ρ_K−ρ_L| = 5.1e-8). About 1–2 minutes each.
* check_resonance.py – exact check of the 3-adic statement for m < 400, multiplier by quadrature, constants of Section 3
  (`check_resonance.out`).
Run with the swarm venv python (numpy, scipy).

Nearby but different (abstracts only): arXiv:2610.06261 (converse of Archimedes' theorem: surface area cut off by slabs of one fixed width
at all positions) and Amer. Math. Monthly 2019, doi 10.1080/00029890.2019.1537759 (balls characterised by planes and slabs).
