import KiwiLean.R403OrbitSignal

/-!
# R403: Koopman operators of the hull action

These are the actual isometries on L² induced by a measure-preserving
action, including their inverse, adjoint and the normalized invariant
vector on a probability space.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer.Action

variable {E X : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace X] {μ : Measure X} (a : Action E μ)

def koopman (y : E) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (a.τ y) (a.preserving y)).toContinuousLinearMap

lemma coe_koopman (y : E) (f : Lp ℂ 2 μ) :
    ∀ᵐ ω ∂μ, a.koopman y f ω = f (a.τ y ω) :=
  Lp.coeFn_compMeasurePreserving f (a.preserving y)

lemma norm_koopman (y : E) (f : Lp ℂ 2 μ) : ‖a.koopman y f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (a.τ y) (a.preserving y)).norm_map f

lemma τ_zero (ω : X) : a.τ 0 ω = ω :=
  (a.τ 0).injective (by rw [← a.add, zero_add])

lemma koopman_zero (f : Lp ℂ 2 μ) : a.koopman 0 f = f := by
  apply Lp.ext
  filter_upwards [a.coe_koopman 0 f] with ω h
  rw [h, a.τ_zero]

lemma koopman_add (y z : E) (f : Lp ℂ 2 μ) :
    a.koopman (y + z) f = a.koopman y (a.koopman z f) := by
  apply Lp.ext
  filter_upwards [a.coe_koopman (y+z) f, a.coe_koopman y (a.koopman z f),
    (a.preserving y).quasiMeasurePreserving.ae (a.coe_koopman z f)] with ω h₁ h₂ h₃
  rw [h₁, h₂, h₃, add_comm, a.add]

lemma koopman_zero_eq : a.koopman 0 = 1 :=
  ContinuousLinearMap.ext a.koopman_zero

lemma koopman_add_eq (y z : E) : a.koopman (y + z) = a.koopman y * a.koopman z :=
  ContinuousLinearMap.ext (a.koopman_add y z)

lemma adjoint_koopman (y : E) :
    ContinuousLinearMap.adjoint (a.koopman y) = a.koopman (-y) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hi : ⟪a.koopman y (a.koopman (-y) f), a.koopman y g⟫ =
      ⟪a.koopman (-y) f, g⟫ :=
    (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ (a.τ y) (a.preserving y)).inner_map_map
      (a.koopman (-y) f) g
  rwa [← a.koopman_add, add_neg_cancel, a.koopman_zero] at hi

lemma koopman_fixed [IsProbabilityMeasure μ] :
    ∃ v, ‖v‖ = 1 ∧ ∀ y, a.koopman y v = v := by
  let v := Lp.const 2 μ (1 : ℂ)
  refine ⟨v, ?_, fun y ↦ ?_⟩
  · simp [v, Lp.norm_const _ _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  · apply Lp.ext
    have hc : ∀ᵐ ω ∂μ, v ω = 1 := Lp.coeFn_const 2 μ _
    filter_upwards [a.coe_koopman y v, hc, (a.preserving y).quasiMeasurePreserving.ae hc]
      with ω h₁ h₂ h₃
    rw [h₁, h₂, h₃]

#print axioms adjoint_koopman
#print axioms koopman_fixed

end KiwiLean.R403.Transfer.Action
