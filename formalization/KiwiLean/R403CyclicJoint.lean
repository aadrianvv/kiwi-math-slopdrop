import KiwiLean.R403CharacterSpan
import KiwiLean.R403GramExtension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Cyclic isometries from scalar characteristic functions

For each x, an isometry Uₓ maps the characters in L²(σₓ) to T(y)x.
The indicator of a Borel set can be transported through this map.
When several vectors are compared, pull their models back to a
common finite measure dominating the individual scalar measures.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Joint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Set E}

def mask (μ : Measure E) [IsFiniteMeasure μ] (hA : MeasurableSet A) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hA (measure_ne_top μ A) (1:ℂ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem coe_mask (μ : Measure E) [IsFiniteMeasure μ] (hA : MeasurableSet A) :
    ⇑(mask μ hA) =ᵐ[μ] A.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem mask_self (μ : Measure E) [IsFiniteMeasure μ] (hA : MeasurableSet A) :
    ⟪mask μ hA, mask μ hA⟫ = (↑(μ.real A) : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, A.indicator (fun _ => (1:ℂ)) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [coe_mask μ hA] with x hx
      rw [RCLike.inner_apply, hx]
      by_cases h : x ∈ A <;> simp [h]
    _ = _ := by rw [integral_indicator hA, setIntegral_const]; simp

theorem mask_zero (μ : Measure E) [IsFiniteMeasure μ] (hA : MeasurableSet A) :
    ⟪mask μ hA, chiLp μ 0⟫ = ⟪mask μ hA, mask μ hA⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_mask μ hA, coe_chiLp (0:E)] with x hx he
  rw [RCLike.inner_apply, RCLike.inner_apply, hx, he]
  by_cases h : x ∈ A <;> simp [h, chi]

theorem chi_inner (μ : Measure E) [IsFiniteMeasure μ] (y z : E) :
    ⟪chiLp μ y, chiLp μ z⟫ = charFun μ (z-y) := by
  rw [L2.inner_def, charFun_apply]
  apply integral_congr_ae
  filter_upwards [coe_chiLp y, coe_chiLp z] with x hy hz
  rw [RCLike.inner_apply, hy, hz]
  exact (chi_sub z y x).symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem dominated_L2 (h : μ ≤ ν) :
    ∃ U : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, ∀ f, ⇑(U f) =ᵐ[μ] f := by
  let R : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 μ :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by rwa [one_smul])
  have he (f : Lp ℂ 2 ν) : ⇑(R f) =ᵐ[μ] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by rwa [one_smul]) f
  let T : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := R
    map_add' := R.map_add
    map_smul' := by
      intro r f
      apply Lp.ext
      filter_upwards [he (r • f), he f, ae_mono h (Lp.coeFn_smul r f),
        Lp.coeFn_smul r (R f)] with x h₁ h₂ h₃ h₄
      rw [RingHom.id_apply, h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂] }
  exact ⟨T.mkContinuous ‖R‖ (fun f => R.le_opNorm f), he⟩

theorem common_model (h : μ ≤ ν) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] H) :
    ∃ V : Lp ℂ 2 ν →L[ℂ] H,
      (∀ y, V (chiLp ν y) = U (chiLp μ y)) ∧
      (∀ {B}, ∀ hB : MeasurableSet B, V (mask ν hB) = U (mask μ hB)) := by
  obtain ⟨R, hr⟩ := dominated_L2 h
  refine ⟨U.toContinuousLinearMap.comp R, fun y => ?_, fun {_} hB => ?_⟩
  · have hh' : ⇑(chiLp ν y) =ᵐ[μ] chi y := ae_mono h (coe_chiLp y)
    have hh := (hr (chiLp ν y)).trans (hh'.trans (coe_chiLp y).symm)
    exact congrArg U (Lp.ext hh)
  · have hh' : ⇑(mask ν hB) =ᵐ[μ] _ := ae_mono h (coe_mask ν hB)
    have hh := (hr (mask ν hB)).trans (hh'.trans (coe_mask μ hB).symm)
    exact congrArg U (Lp.ext hh)

variable [FiniteDimensional ℝ E] [CompleteSpace H]

/-- Cyclic model for one vector in the representation. -/
theorem cyclic_model {T : E → H →L[ℂ] H}
    (hT : ∀ y z, T (y+z) = T y * T z) (hi : ∀ y x, ‖T y x‖ = ‖x‖)
    {x : H} (hm : ∀ y, charFun μ y = ⟪x, T y x⟫) :
    ∃ U : Lp ℂ 2 μ →ₗᵢ[ℂ] H, ∀ y, U (chiLp μ y) = T y x := by
  apply gram_extension (chi_dense μ)
  intro y z
  let R : H →ₗᵢ[ℂ] H := ⟨(T y).toLinearMap, hi y⟩
  have he : T y (T (z-y) x) = T z x := by
    rw [← mul_apply_eq_comp, ← hT, add_sub_cancel]
  rw [chi_inner, hm, ← R.inner_map_map x (T (z-y) x)]
  change ⟪T y x, T y (T (z-y) x)⟫ = _
  rw [he]

end KiwiLean.R403.Joint

