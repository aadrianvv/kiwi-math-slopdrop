# Territory t-ryz: Ryabogin–Yaskin–Zvavitch questions — survey, leads, dead ends
*AI-generated research notes, 25 December 2026. Not peer reviewed. Nothing in this file is a proved theorem unless it says so.*
Source: https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf

## Finished
- **Q19/20, n ≥ 3, n ≠ 4:** negative, see [../ryz19-dims/PROOF.md](../ryz19-dims/PROOF.md) (new arithmetic; analytic part is Theorem 1 of ryz19).

## Shortlist
| question | idea |
|---|---|
| Q19/20, n = 2 | concrete, see below: next candidate |
| Q19/20, n = 4 | bodies of revolution: section volume is an arc integral, so its derivative involves only the two end-points of a chord; same type of functional equation as n = 2. After n = 2 |
| Q13 | reduction and evidence for YES near the ball, see below; no general proof |
| Q9, i = n | n = i = 3 needs a copy of the ryz19 scheme (resonance k = 4 at t² = 3/7, ryz9 Prop. 3), with an even kernel mode; plausible, long. n = i = 2: two invariant curves of ONE twist map at a rational angle, same mechanism as below |
| Q11, 14, 15, 16 | not examined this time; no idea |

## Q19, n = 2: heuristic plan (no claim)
t = 1, ℓ± = tangent lengths as in ryz9/PROOF.md. Condition: ℓ₊(φ)+ℓ₋(φ) = ℓ₊(φ+π)+ℓ₋(φ+π). Irrational rotation number of the chord map
 forces symmetry (same area argument as ryz9 Theorem 2). So start from the disc with a₀ = π/6 (tangent chord spans 60°), where all odd modes
 k ≡ 3 mod 6 are in the kernel. Look for K invariant under rotation by 120°: half-angle function a₀+e, with e = e_A on the 60° arcs of even
 index and e_B on the odd ones. The condition becomes G_{e_A} = G_{e_B}, where G_e(x) = ℓ₊(x) − ℓ₋(x). Equivalently, the graphs of e_A and e_B are
 invariant under one area-preserving map F(x,y) = (x+2arctan y − 2a₀, y+G(x′)), x′ the new abscissa, G of period 60°: the upper and the lower separatrix of a chain of
 saddles must both be unsplit. If T(e) = tan(a₀+e) were odd in e (up to a constant), e_B = −e_A would do. In general formal solutions should exist
 to all orders for G = ε²G₀, the splitting should be O(ε^N) for all N, and it should be removable by a tiny change of G in the middle of the arc
 (two periodic mean-zero functions to kill; the phase difference of the two flows is a non-constant function of x, which should make the linear problem
 solvable for each Fourier mode with uniform bounds). Smooth crossing at the saddles is automatic (one-sided branches of W^u, W^s). To be written: estimates.

## Q13 (constant chords through o and constant brightness in R³)
- Bodies of revolution, exact form: ρ(v)+ρ(π−v) = 2 and r(θ)²+r(π−θ)² = 2C sin²θ (r = distance from the axis of the point with normal angle θ).
 Two involutions with arbitrary data on one fundamental arc. Forward propagation from 75 simple starting arcs always lost convexity, or was still running after
 60 steps, before a pole was reached cleanly (floating point, crude).
- Small amplitude ρ = 1+εf, f odd. Second-order condition: ∫_{ξ⊥}(f²+f_ξ²) = const for all ξ, or ½(Δ+2)|∇f|²+det(∇²f+f) = c.
 For f = F(s), s the latitude, and W = F′²/c: ((W−1)/sin s)′ = (F−F′tan s)²cos s/(c sin²s) ≥ 0, W(0) = 1, and oddness gives the limit 0 at s = 0. So W ≥ 1 up to the
 pole, where W = 0 is needed: only f = 0. Without rotational symmetry: if f²+|∇f|² attains its maximum at a critical point of f, then f = 0
 (c ≥ (2/3)max f² there, against c = mean(f²+½|∇f|²)); the other case is open. Least squares over odd harmonics (degree ≤ 17 axial,
 ≤ 7 general, 5 random starts each) never got the relative deviation of the left side from its mean below 0.84, always near f linear.
- So the answer looks like YES near the ball; no proof for general bodies, and the exact problem for bodies of revolution is also not settled. Left.

## Session 2 (25 December)
- **Q19, n = 2: left.** The reduction to one twist map with both separatrices unsplit stands, but removing the splitting leads to an equation w − w∘ϖ = h on a circle
 with ϖ a near-identity circle map that changes with the unknown: small divisors with a moving rotation number and loss of derivatives. No norm-gap argument helps
 (the averaging operator has norm close to 1 at high frequency). Dead ends: algebraic (biquadratic/QRT) invariant curves (the evenness condition fails);
 families of closed circumscribed polygons (parity obstruction for k = 2 mod π; otherwise needs three degeneracies along a curve). n = 4 has the same structure.
- **Q9, i = n (slab volumes), n ≥ 3, n ≠ 4: new lead, works on paper.** (i) First moment of a section of a body of revolution is an integral with the kernel of dimension
 n+2: V′(θ)/sin θ ∝ T^{(n+2)}[(|γ|²)′/(2 sin u)]. (ii) Compare K with an explicit body L_y (three even modes y): the y's freeze rotation number and κ and solve the
 kernel equation. (iii) Resonance degree L = p+1 with p from ryz19-dims for dimension n+2. Being written up in ../ryz9-volume/.

## Final state (25 December 2026, campaign wound down)

| lead | state | most promising next step |
|---|---|---|
| Q19/20, n >= 3, n != 4 | done, [ryz19-dims](../ryz19-dims/PROOF.md), refereed by an AI referee | - |
| Q9, i = n, n >= 3, n != 4 | complete text proof, **not refereed**: [ryz9-volume](../ryz9-volume/PROOF.md) (negative) | referee (3.2), (4.1), the Claim in Proposition 2 |
| Q9, i = n, n = 4 | open; resonances exist, but D kappa = 0 (formula (4.1), lambda = 1) | freeze another quantity instead of kappa, or show that kappa is constant for n = 4 |
| Q9, i = n, n = 2 | open; no isolated resonance | same obstruction as Q19, n = 2 |
| Q9, i < n, n >= 3 | not attempted | - |
| Q19, n = 2 and 4 | left; obstruction in "Session 2" above | - |
| Q13 | left; numerical evidence for "yes" near the ball, no proof | - |
| Q11, 14, 15, 16 | surveyed only, no new idea | - |
