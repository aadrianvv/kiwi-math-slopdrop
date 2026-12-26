import KiwiLean.S0003.SampleJoint
import KiwiLean.S0003.ChartDensity

/-! Symmetric directions identify the signed-width law with the
one-sided support function in the vacancy asymptotics. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ}

lemma large_neg (Y : Finset (Coord d)) (f : Form d) :
    large Y (-f) = -small Y f := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    exact neg_le_neg (Finset.inf'_le (fun y => f y) hi)
  rw [neg_le]
  apply Finset.le_inf'
  intro i hi
  rw [neg_le]
  exact Finset.le_sup' (fun y => (-f) y) hi

variable {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (F : Θ → Form d)

def Symmetric := ∃ R : Θ ≃ᵐ Θ, MeasurePreserving R ν ν ∧ ∀ θ, F (R θ) = -F θ

lemma Symmetric.chart (s : Symmetric ν F) (A : Chart d) : Symmetric ν (chartForms F A) := by
  obtain ⟨R,h,k⟩ := s
  refine ⟨R,h,fun θ => ?_⟩
  unfold chartForms
  rw [k]
  rfl

variable [TopologicalSpace Θ] [BorelSpace Θ] [CompactSpace Θ] [IsProbabilityMeasure ν]

lemma Symmetric.width_eq (s : Symmetric ν F) (C : Continuous F)
    (Y : Finset (Coord d)) : width ν F Y = 2 * ∫ θ, large Y (F θ) ∂ν := by
  obtain ⟨R,h,k⟩ := s
  have H : Continuous (fun θ => large Y (F θ)) :=
    Continuous.finset_sup'_apply _ (fun _ _ => C.clm_apply continuous_const)
  have G := h.integral_comp' (fun θ => large Y (F θ))
  have J : Integrable (fun θ => large Y (F θ)) ν :=
    integrableOn_univ.mp (H.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have E (θ : Θ) : breadth Y (F θ) = large Y (F θ) + large Y (F (R θ)) := by
    rw [k,large_neg,breadth,sub_eq_add_neg]
  unfold width
  simp_rw [E]
  have I : Integrable (fun θ => large Y (F (R θ))) ν := h.integrable_comp_of_integrable J
  rw [integral_add J I,G,two_mul]

theorem Symmetric.joint_law (s : Symmetric ν F) (C : Continuous F)
    (β : ℝ) (Y : Finset (Coord d)) :
    sameProbability ν F β Y = exp (-β * ∫ θ, large Y (F θ) ∂ν) := by
  rw [sameProbability,Symmetric.width_eq ν F s C]
  congr 1
  ring

end Arrangement
end KiwiLean.S0003
