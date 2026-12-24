import KiwiLean.R400.BEActualSmallCover
import KiwiLean.R400.GoldbergSharp

/-!
# The unrestricted holomorphic Goldberg constant

At the Bergweiler–Eremenko quadrilateral parameter μ, the infimum
over the full holomorphic class is attained. Its only extremizers
are rotations of the normalized comparison cover h and their
complements. The fixed-count pseudohyperbolic problem has the same
minimum, also in the real class. This file does not use or prove
Goldberg's separate identity relating the polynomial constant to A₂.
-/

namespace KiwiLean.R400.BEGoldberg

open Complex Set UpperExtremal FixedOppositeCover FixedCountSharp FixedExactOrders
open FixedPseudohyperbolicCenter GoldbergClass BEActualSmallCover
open scoped ComplexConjugate

/-- The BE parameter, covering normalization and symmetry, exact
infimum, attainment, and both directions of the extremizer statement.
No covering, estimate, or restriction on the multiplicity totals
other than membership in the original class is a hypothesis. -/
theorem goldberg :
    ∃ a : ℝ, 1 < a ∧
      let μ := coveringParameter a
      μ < 1/39 ∧ ∃ (h : ℂ → ℂ) (q : Pair μ h),
        IsCoveringMap q.restrict ∧ (∀ z ∈ unitDisk, h (conj z) = conj (h z)) ∧
        A₂ = μ ∧ IsLeast radii μ ∧
        ∀ f : ℂ → ℂ, (Eligible f ∧ markedRadius f = μ) ↔ Orbit f h := by
  obtain ⟨a, ha, small, h, q, cover, real, _⟩ := exists_small_real_cover
  exact ⟨a, ha, small, h, q, cover, real, GoldbergSharp.infimum q small cover,
    GoldbergSharp.minimum q small cover, GoldbergSharp.extremizers q small cover⟩

/-- The companion result uses the same constant. In particular every
optimal configuration of one zero and two one-points is coincident in
the latter pair, and all equality cases are identified. -/
theorem fixed_counts :
    IsLeast {r : ℝ | ∃ (f : ℂ → ℂ) (a b c : ℂ), Exact f a b c ∧ pseudoMarkRadius a b c = r} A₂ ∧
    IsLeast {r : ℝ | ∃ (f : ℂ → ℂ) (a b c : ℂ),
      RealOnDisk f ∧ Exact f a b c ∧ pseudoMarkRadius a b c = r} A₂ ∧
    ∃ (h : ℂ → ℂ) (q : Pair A₂ h), IsCoveringMap q.restrict ∧ RealOnDisk h ∧
      ∀ (f : ℂ → ℂ) (a b c : ℂ), Exact f a b c →
        (pseudoMarkRadius a b c = A₂ → b = c) ∧
        (pseudoMarkRadius a b c = A₂ ↔
          ∃ k ∈ FixedOppositeRemovableLift.unitDisk, ∃ u : ℂ, ‖u‖ = 1 ∧
            EqOn f (fun z => 1-h (u*diskMove k z)) FixedOppositeRemovableLift.unitDisk) := by
  obtain ⟨a, _, small, h, q, cover, real, eq, _, _⟩ := goldberg
  have symmetry : RealOnDisk h := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact real z hz
  rw [eq]
  exact ⟨fixed_minimum q small cover, real_fixed_minimum q small cover symmetry,
    h, q, cover, symmetry, fun _ _ _ _ d =>
      ⟨extremizers_coalesce q small cover d, (sharp_radius q small cover d).2⟩⟩

end KiwiLean.R400.BEGoldberg
