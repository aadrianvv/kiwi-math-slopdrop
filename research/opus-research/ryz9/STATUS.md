# STATUS (working file) - RYZ survey Question 9 (slabs)

*AI-generated research draft, 23 December 2026. Not peer reviewed.*

Source: D. Ryabogin, V. Yaskin, A. Zvavitch, [survey, p. 6](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=6), section "6 Slabs", verbatim:

> Let t > 0 and ξ ∈ S^{n−1}. The slab of width 2t in the direction of ξ is defined by S_t(ξ) = {x ∈ Rⁿ : |⟨x, ξ⟩| ≤ t}.
> Slabs can be thought of as "thick" sections. In [29] the following problem was suggested.
> Question 9. Let K and L be origin-symmetric convex bodies in Rⁿ that contain the Euclidean ball of radius t in their
> interiors. Suppose that for some i (1 ≤ i ≤ n) V_i(K ∩ S_t(ξ)) = V_i(L ∩ S_t(ξ)), ∀ξ ∈ S^{n−1}. Is it true that K = L?
> Note that without the symmetry assumption this question has a negative answer; see [29].

## Current plan
1. n = 2, i = 1 (perimeter of K ∩ strip): derivative in ξ is LOCAL, H₊(p₊) − H₋(p₋). The chord map T of a 16-fold
   symmetric perturbed disc has hyperbolic periodic orbits; perturbations supported between a repelling and an attracting
   orbit can be propagated by the equation and decay like dist^κ, κ > 2 when t/ρ < 1/2. Then K* and its rotation have equal
   strip perimeters. Elementary, no small divisors. (being written/tested)
2. i = n: same mechanism gives κ = (n−2)/2 for bodies of revolution (heuristic), so not enough smoothness for n = 3;
   there the KAM route of arXiv:2612.32525 / hexagonmath 2610.00629 would be needed.
3. n = 2 = i: one body a disc => both discs; two bodies are two invariant curves of one twist map.
