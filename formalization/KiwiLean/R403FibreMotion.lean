import KiwiLean.R403AllColumns
import KiwiLean.R403SectionMotion

/-!
# R403 Part II §3: simultaneous motion on full and invariant fibres
-/
open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace Set Topology
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403.Transfer.Action
open Trace Cotlar
local notation "adj" => ContinuousLinearMap.adjoint

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {t : L →L[ℝ] E}
    {F : Submodule ℂ (Lp ℂ 2 μ)} {v : F}
local notation "H" => Lp ℂ 2 μ

structure FibreMotion (a : Action E μ) (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] (F : Submodule ℂ H) where
  R : E → F →L[ℂ] F
  restrict : ∀ y f, (R y f : H) = a.koopman y (f : H)
  W : E → EndSec L H
  V : E → EndSec L F
  full : Motion W
  base : Motion V
  outer : ∀ y, Acts (W y) (fun _ ↦ a.koopman y)
  inner : ∀ y, Acts (V y) (fun _ ↦ R y)

omit [InnerProductSpace ℝ E] in
lemma koopman_motion (a : Action E μ) (hT : ∀ f, Continuous (fun y ↦ a.koopman y f)) :
    Motion a.koopman := ⟨a.koopman_zero_eq,a.koopman_add_eq,a.norm_koopman,hT⟩

set_option maxHeartbeats 1300000 in
omit [InnerProductSpace ℝ E] in
theorem fibre_motion (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {I : Type*} {normal : I → E}
    (levels : ∀ g : H, g ∈ F ↔ ∀ i, ∀ᵐ ω ∂μ, g (a.τ (normal i) ω) = g ω)
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f)) :
    Nonempty (FibreMotion a L F) := by
  let R (y : E) : F →L[ℂ] F :=
    ((a.koopman y) ∘L F.subtypeL).codRestrict F fun f ↦ (Invariant.moved levels y f).2
  have hr : Motion R := by
    refine ⟨?_,?_,Invariant.norm_moved levels,Invariant.continuous_move levels hT⟩
    · exact ContinuousLinearMap.ext (Invariant.moved_zero levels)
    · intro y z
      exact ContinuousLinearMap.ext fun f ↦ Subtype.ext (a.koopman_add y z f)
  choose W hw using fun y ↦ Acts.const L (a.koopman y)
  choose V hv using fun y ↦ Acts.const L (R y)
  exact ⟨⟨R,fun _ _ ↦ rfl,W,V,section_motion (fun _ ↦ a.koopman_motion hT) hw,
    section_motion (fun _ ↦ hr) hv, hw,hv⟩⟩

namespace FibreMotion
variable (M : FibreMotion a L F)
include M

omit [InnerProductSpace ℝ E] in
theorem inclusion {J : Sections L F →L[ℂ] Sections L H}
    (hj : Acts J (fun _ ↦ F.subtypeL)) (y : E) (f : Sections L F) :
    J (M.V y f) = M.W y (J f) := by
  apply Lp.ext
  filter_upwards [hj (M.V y f), M.outer y (J f), M.inner y f, hj f] with s h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  exact M.restrict y (f s)

omit [InnerProductSpace ℝ E] in
theorem vacuum (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1) (y : E) : M.R y v = v := by
  apply Subtype.ext
  rw [M.restrict]
  apply Lp.ext
  filter_upwards [a.coe_koopman y v,hv,(a.preserving y).quasiMeasurePreserving.ae hv]
    with ω h₁ h₂ h₃
  rw [h₁,h₂,h₃]

set_option maxHeartbeats 1500000 in
theorem conjugate_twist {Z : EndSec L H} {b : F} (hz : TwistsBy a t (b : H) Z) (y : E) :
    TwistsBy a t (M.R y b : H) (M.W y * Z * M.W (-y)) := by
  intro f
  rw [mul_apply_eq_comp,mul_apply_eq_comp,M.restrict]
  filter_upwards [M.outer y (Z (M.W (-y) f)),hz (M.W (-y) f),M.outer (-y) f]
    with x h₁ h₂ h₃
  rw [h₁, ← a.koopman_add, add_comm, a.koopman_add]
  have he : a.koopman y (M.W (-y) f x) = f x := by
    rw [h₃,← a.koopman_add,add_neg_cancel,a.koopman_zero]
  filter_upwards [a.coe_koopman y (Z (M.W (-y) f) x),
    (a.preserving y).quasiMeasurePreserving.ae h₂, a.coe_koopman y (a.koopman (t x) b),
    a.coe_koopman y (M.W (-y) f x)] with ω h₄ h₅ h₆ h₇
  rw [h₄,h₅,h₆,← h₇,he]

omit [InnerProductSpace ℝ E] in
theorem conjugate_inclusion {J : Sections L F →L[ℂ] Sections L H}
    (hj : Acts J (fun _ ↦ F.subtypeL)) {Z : EndSec L H} {R : EndSec L F}
    (hr : ∀ f, J (R f) = Z (J f)) (y : E) (f : Sections L F) :
    J ((M.V y * R * M.V (-y)) f) = (M.W y * Z * M.W (-y)) (J f) := by
  simp only [mul_apply_eq_comp, M.inclusion hj, hr]

#print axioms conjugate_twist
#print axioms fibre_motion
end FibreMotion
end KiwiLean.R403.Transfer.Action
