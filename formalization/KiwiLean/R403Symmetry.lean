import KiwiLean.R403Barycenter
import KiwiLean.R403Variation

/-! # R403 §6: central symmetry from opposite facet areas

This is exactly the reflection case of Minkowski uniqueness used in §6,
not a uniqueness theorem for two arbitrary surface-area measures.
A finite supporting sweep gives the first variation; Brunn–Minkowski
at all directional cuts then identifies the common center.
-/
set_option autoImplicit false

open MeasureTheory Set

namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- A full-dimensional convex polytope whose opposite supporting sections
have equal area is centrally symmetric. -/
theorem centrallySymmetric_of_balancedSections (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hb : BalancedSections K) : CentrallySymmetric K :=
  centrallySymmetric_of_variation Measure.addHaar hK hc hi
    (first_variation Measure.addHaar hK hc hi hV hb)

end KiwiLean.R403
