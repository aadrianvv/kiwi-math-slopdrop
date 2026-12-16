import KiwiLean.R403AllTwists

/-!
# R403 Part II: the module laws for every invariant coefficient

Extend a physical-side map on the subspace by zero, commute the resulting
full-space operator through all translated multipliers, and restrict back.
-/

open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace Set Topology
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403.Transfer.Action
open Trace
local notation "adj" => ContinuousLinearMap.adjoint

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {t : L →L[ℝ] E}
    {F : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace F] {v : F}
local notation "H" => Lp ℂ 2 μ

theorem section_inclusion_left {J : Sections L F →L[ℂ] Sections L H}
    (hj : Acts J (fun _ ↦ F.subtypeL)) (f : Sections L F) :
    adj J (J f) = f := by
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hj g,hj f] with s hg hf
  rw [hg,hf]
  rfl

namespace PacketData
variable (D : PacketData a F v t)
include D

set_option maxHeartbeats 2400000 in
theorem intertwines_all [SeparableSpace H]
    {A : Sections L F →L[ℂ] Sections L H} (ha : D.toTracePackets.Intertwines A)
    {J : Sections L F →L[ℂ] Sections L H} (hj : Acts J (fun _ ↦ F.subtypeL))
    {Z : EndSec L H} {R : EndSec L F} {b : F}
    (hz : TwistsBy a t (b : H) Z) (hr : ∀ f, J (R f) = Z (J f)) :
    (∀ f, A (𝓕⁻ (R f)) = 𝓕⁻ (Z (𝓕 (A (𝓕⁻ f))))) ∧
    (∀ g, 𝓕 (adj A (𝓕⁻ (Z g))) = R (𝓕 (adj A (𝓕⁻ g)))) := by
  let V := (Lp.fourierTransformₗᵢ L H).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    A ∘L (Lp.fourierTransformₗᵢ L F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let W := (Lp.fourierTransformₗᵢ L F).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    adj A ∘L (Lp.fourierTransformₗᵢ L H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hv (i : ℕ) (f : Sections L F) : V (D.R i f) = D.Z i (V f) := by
    change 𝓕 (A (𝓕⁻ (D.R i f))) = D.Z i (𝓕 (A (𝓕⁻ f)))
    have hh : A (𝓕⁻ (D.R i f)) = D.twist i (A (𝓕⁻ f)) := ha.twist i f
    rw [hh, D.twist_apply, fourier_fourierInv_eq]
  have hw (i : ℕ) (g : Sections L H) : W (D.Z i g) = D.R i (W g) := by
    have hh : 𝓕 (adj A (D.twist i (𝓕⁻ g))) = D.R i (𝓕 (adj A (𝓕⁻ g))) :=
      ha.twistAdj i (𝓕⁻ g)
    rw [D.twist_apply, fourier_fourierInv_eq] at hh
    exact hh
  have hj' (i : ℕ) (g : Sections L H) : adj J (D.Z i g) = D.R i (adj J g) :=
    D.phase_adjoint (fun _ ↦ 1) F.subtypeL
      (fun _ ↦ Eventually.of_forall fun _ ↦ (one_mul _).symm) J hj i g
  have hc : Commute (V ∘L adj J) Z := by
    apply D.commutes_all _ hz
    intro i
    apply ContinuousLinearMap.ext
    intro g
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, hj', hv]
  have hc' : Commute (J ∘L W) Z := by
    apply D.commutes_all _ hz
    intro i
    apply ContinuousLinearMap.ext
    intro g
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, hw, D.inclusion J hj]
  constructor
  · intro f
    have he := congrArg (fun T : EndSec L H ↦ T (J f)) hc.eq
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, ← hr, section_inclusion_left hj] at he
    change V (R f) = Z (V f) at he
    change 𝓕 (A (𝓕⁻ (R f))) = Z (𝓕 (A (𝓕⁻ f))) at he
    rw [← he, fourierInv_fourier_eq]
  · intro g
    have he := congrArg (fun T : EndSec L H ↦ adj J (T g)) hc'.eq
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, ← hr, section_inclusion_left hj] at he
    exact he

#print axioms intertwines_all
end PacketData
end KiwiLean.R403.Transfer.Action
