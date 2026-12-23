# S0006: volume distance in the near-critical crossover

This covers the two **distance assertions** in the [exact sampled-span crossover companion](../results/discrete-geometry-and-tilings/s0006-rademacher-vempala-sections/rademacher-vempala-sampled-span-exact-crossover.md). It does not by itself establish the convergence of random-section probabilities.

## Uniform finite-dimensional statement

Let `n ≥ 100`, `0 < κ ≤ 1` and `α = 1/2 + κ/√n`. For any unit `e ∈ ℝⁿ`, put `K = {x : ‖x‖ − α ⟨e,x⟩²/‖x‖ ≤ 1}`, including zero. Define

`δ(K) = inf{vol(K △ D) : D convex} / vol(K)`.

The infimum is taken in the extended nonnegative reals **before** conversion to a real and division. In particular an unbounded competitor of infinite difference cannot be counted as a zero-cost competitor. All volumes are the actual Euclidean Lebesgue volume. Then

`κ^(5/2)/(240 exp(100) √π) ≤ δ(K) ≤ (256 exp(8)/3) κ^(5/2)`.

The lower bound holds for every convex competitor without a compactness or measurability hypothesis; the upper bound uses the actual convex hull and certifies its difference volume is finite. It does not assert that the hull is an exact minimizer. The theorem includes a coordinate-by-coordinate version with `xᵢ` literally in the defining formula of `K`.

## Codimension rates

For each fixed `λ>0` and eventually unit axis choices:

- If the integer codimension `dₙ` is eventually positive and `dₙ/n → 0`, `κₙ = λ dₙ/n` gives `δ(Kₙ) = Θ_λ((dₙ/n)^(5/2))`. This includes the manuscript's `dₙ→∞` regime; the extra divergence condition is not needed for this deterministic conclusion.
- `κₙ = λ/n` gives `δ(Kₙ) = Θ_λ(n^(−5/2))`, in particular for every fixed codimension covered by the companion.

These are mathlib `IsTheta` statements, not numerical fits. Main endpoints in `KiwiLean/S0006/CrossoverDistanceExact.lean`:

- `KiwiLean.S0006.crossover_relative_distance_exact` (all competitors and the hull witness),
- `KiwiLean.S0006.crossover_nearest_distance_euclidean` and `crossover_nearest_distance_coordinate`,
- `KiwiLean.S0006.crossover_distance_vanishing_codimension` and `crossover_distance_fixed_codimension`.

## Proof path

`CrossoverClip`, `CrossoverClipVolume`, `CrossoverClipLower`, `CrossoverHull`: the axial profile yields a clipped convex hull for the upper bound, and two reflected outer slabs with a translated central slab force volume error for every convex competitor. `CrossoverMassElementary`: a contained rectangle gives the lower normalization constant `3/4`; a Gaussian majorant integrates to the upper constant `exp(100)√π`, both in units of `vol(B₂^(n−1))/n^(1/4)`. Neither estimate assumes convergence of quartic moments. `CrossoverDistanceScale` and `CrossoverDistancePhysical` combine and transport these estimates. `CrossoverNearestBasic` handles the infimum and its invariance under Euclidean isometries; the endpoint file then recovers the literal Euclidean body for every axis and both rates.

## Verification

The combined endpoint module passed `lean -j1 -DwarningAsError=true --error=hasSorry`. All six printed endpoints (including `crossover_nearest_distance_theta`) depend only on `[propext, Classical.choice, Quot.sound]`. Both normalization inequalities have the same axiom report.
