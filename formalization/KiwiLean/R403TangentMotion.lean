import KiwiLean.R403FibreMotion
import KiwiLean.R403RealHalfspace

/-!
# R403 Part II §3: splitting translation into tangent and residual motion
-/
open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace Set Topology
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace Real
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403
open Trace Cotlar
local notation "adj" => ContinuousLinearMap.adjoint

namespace Trace.PacketSystem
variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : PacketSystem L F H}

lemma scalar_multiple {T : EndSec L H} (ht : T ∈ W.alg) (z : ℂ) : z • T ∈ W.alg := by
  intro X hx
  rw [mul_smul_comm, smul_mul_assoc, show X * T = T * X from ht X hx]

end Trace.PacketSystem

namespace Transfer.Action
variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {l : L →L[ℝ] E}
    {F : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace F] {v : F}
local notation "H" => Lp ℂ 2 μ

theorem twisted_family (a : Action E μ) (l : L →L[ℝ] E)
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f)) :
    ∃ Y : E → EndSec L H, Motion Y ∧ ∀ y, Acts (Y y) (twistedTranslation l a.koopman y) := by
  have hm := a.koopman_motion hT
  have h (y : E) : ∃ T : EndSec L H, Acts T (twistedTranslation l a.koopman y) := by
    apply Acts.lift (c := 1)
    · intro f
      have hc : Continuous (fun x : L ↦ Complex.exp (↑(inner ℝ (l x) y) * Complex.I)) := by fun_prop
      exact hc.aestronglyMeasurable.smul
        ((a.koopman y).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    · exact Eventually.of_forall fun x u ↦ ((hm.twisted l x).norm y u).le.trans (by rw [one_mul])
  choose Y hy using h
  exact ⟨Y,section_motion (hm.twisted l) hy,hy⟩

variable [CompleteSpace E]

set_option maxHeartbeats 1300000 in
theorem PacketData.tangent_mem (D : PacketData a F v ((2 * π) • l))
    (hi : ∀ x y, inner ℝ (l x) (l y) = inner ℝ x y)
    {Y : E → EndSec L H} (hm : Motion Y) (hy : ∀ y, Acts (Y y) (twistedTranslation l a.koopman y))
    (s : L) : Y (l s) ∈ D.toTracePackets.alg := by
  have hc (z : L) (i : ℕ) : Commute (D.twist i) (Y (l z)) := by
    have hz : l.adjoint (l z) = z := by
      apply ext_inner_right ℝ
      intro x
      rw [ContinuousLinearMap.adjoint_inner_left,hi]
    exact D.twist_translation_forward_family (fun _ : Unit ↦ (0:E))
      (fun f _ ↦ Eventually.of_forall fun ω ↦ by rw [a.τ_zero]) _
      ⟨(),by rw [hz,sub_self]⟩ (hy _) i
  apply PacketSystem.mem_iff.mpr
  rw [ContinuousLinearMap.star_eq_adjoint, hm.adj, ← map_neg]
  exact ⟨⟨fun _ _ h ↦ (hy _).commute_scalar h, hc s⟩,
    fun _ _ h ↦ (hy _).commute_scalar h, hc (-s)⟩

def residual (l : L →L[ℝ] E) : E →L[ℝ] E := 1 - l ∘L adj l

set_option maxHeartbeats 1300000 in
omit [CompleteSpace F] in
theorem FibreMotion.factor (M : FibreMotion a L F)
    (hi : ∀ x y, Inner.inner ℝ (l x) (l y) = Inner.inner ℝ x y)
    {Y : E → EndSec L H} (hy : ∀ y, Acts (Y y) (twistedTranslation l a.koopman y))
    (y : E) : Y (l (adj l y)) * M.W (residual l y) = Y y := by
  apply ContinuousLinearMap.ext
  intro f
  rw [mul_apply_eq_comp]
  apply Lp.ext
  filter_upwards [hy (l (adj l y)) (M.W (residual l y) f),
    M.outer (residual l y) f,hy y f] with s h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [twistedTranslation, smul_apply, ← a.koopman_add, residual, sub_apply,
    one_apply_eq_self, ContinuousLinearMap.comp_apply, add_sub_cancel]
  rw [hi,ContinuousLinearMap.adjoint_inner_right]

#print axioms FibreMotion.factor
#print axioms PacketData.tangent_mem
end Transfer.Action
end KiwiLean.R403
