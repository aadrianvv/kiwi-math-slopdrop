import KiwiLean.S0002.GirthContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace KiwiLean.S0002.GirthContinuity
open Set Real

/-- Strictly opposite endpoint inequalities yield a genuine interior
interpolation parameter, not simply a limit with potentially Euclidean shape. -/
theorem exact_girth_intermediate (g : ℝ → ℝ) (hg : Continuous g)
    (lo : g 0 < 2*π) (hi : 2*π < g 1) : ∃ s ∈ Ioo (0:ℝ) 1, g s = 2*π := by
  have T := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hg.continuousOn
  obtain ⟨s,hs,eq⟩ := T ⟨lo.le,hi.le⟩
  refine ⟨s,⟨?_,?_⟩,eq⟩
  · apply lt_of_le_of_ne hs.1
    intro H; rw [←H] at eq; exact lo.ne eq
  · apply lt_of_le_of_ne hs.2
    intro H; rw [H] at eq; exact hi.ne eq.symm

#print axioms exact_girth_intermediate
end KiwiLean.S0002.GirthContinuity
