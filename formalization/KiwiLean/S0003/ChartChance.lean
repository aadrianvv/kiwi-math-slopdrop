import KiwiLean.S0003.LexIntensity
import KiwiLean.S0003.SymmetricLaw

/-! The representative probability in an arbitrary chart. This
gives both assertions of (8), as well as an explicit finite formula
in terms of one-sided support functions for even angular laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

def chartChance (β c : ℝ) (A : Chart d) := lexChance ν (chartForms F A) β c

def chartTest (β : ℝ) (A : Chart d) (Z : Finset (Coord d)) :=
  pattern ν (chartForms F A) β ∅ Z

variable (C : Continuous F)

include C in
omit [SecondCountableTopology Θ] in
lemma symmetric_test (s : Symmetric ν F) (β : ℝ) (A : Chart d) (Z : Finset (Coord d)) :
    chartTest ν F β A Z =
      ∑ Y ∈ Z.powerset, (-1:ℝ)^Y.card * exp (-β * ∫ θ, large Y ((F θ).comp A) ∂ν) := by
  unfold chartTest pattern
  apply Finset.sum_congr rfl
  intro Y _
  rw [Finset.empty_union,Symmetric.joint_law ν (chartForms F A)
    (Symmetric.chart ν F s A) (C.clm_comp continuous_const)]
  rfl

variable {β : ℝ} (bp : 0 ≤ β)
include C bp

theorem chart_bound {c : ℝ} (cp : 0 < c) (A : Chart d) (a : 0 < jacobian A) :
    0 ≤ chartChance ν F β c A / (c^d * jacobian A) ∧
    chartChance ν F β c A / (c^d * jacobian A) ≤ cellDensity ν F β := by
  have H := lex_bound ν (chartForms F A) (C.clm_comp continuous_const) bp cp
  rw [chart_density] at H
  rw [←div_div]
  exact ⟨div_nonneg H.1 a.le,(div_le_iff₀ a).mpr H.2⟩

theorem chart_limit (dp : 0 < d) (A : Chart d) (a : 0 < jacobian A) :
    Tendsto (fun c => chartChance ν F β c A / (c^d * jacobian A))
      (𝓝[>] 0) (𝓝 (cellDensity ν F β)) := by
  have H := (lex_limit ν (chartForms F A) (C.clm_comp continuous_const) bp dp).div_const
    (jacobian A)
  rw [chart_density,mul_div_cancel_right₀ _ a.ne'] at H
  simpa only [div_div,chartChance] using H

end Arrangement
end KiwiLean.S0003
