import KiwiLean.R403TwistedTrace

/-!
# R403 §5: passage from a decomposable operator to the integral trace

Only the original, not the adjoint, action of the operator on sections is
required. Both individual integrals are assumed finite, not equal.
-/

open Filter MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal NNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

variable {L H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Sec" => Lp H 2 (volume : Measure L)

omit [InnerProductSpace ℂ H] in
lemma memLp_energy {a : L → H} (ha : AEStronglyMeasurable a)
    (h : ∫⁻ s, ENNReal.ofReal (‖a s‖ ^ 2) < ∞) : MemLp a 2 := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top ha).mpr
  simpa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two] using h

omit [InnerProductSpace ℂ H] in
lemma energy_eq {a : L → H} (ha : MemLp a 2) :
    ∫⁻ s, ENNReal.ofReal (‖a s‖ ^ 2) = ENNReal.ofReal (‖ha.toLp a‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero ha.aestronglyMeasurable
  simpa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two,
    ENNReal.ofReal_toReal ha.ne] using h.symm

/-- A fibre formula for the given bounded operator on sections. -/
def Decomposes (T : Sec →L[ℂ] Sec) (W : L → H →L[ℂ] H) : Prop :=
  ∀ f : Sec, ∀ᵐ s, T f s = W s (f s)

variable [CompleteSpace H]
    {T : Lp H 2 (volume : Measure L) →L[ℂ] Lp H 2 (volume : Measure L)}
    {W : L → H →L[ℂ] H} {v : H}

namespace Decomposes

lemma column (hT : Decomposes T W) (ha : MemLp (fun s ↦ W s v) 2) :
    Column T v (ha.toLp _) := by
  intro φ
  filter_upwards [hT (𝓕⁻ (packet φ v)), packet_inv_ae φ v, ha.coeFn_toLp] with s h₁ h₂ h₃
  simp only [h₁, h₂, map_smul, h₃]

/-- Recover the adjoint column by duality rather than assuming an adjoint
direct-integral theorem. -/
lemma adjoint_column (hT : Decomposes T W) (hg : MemLp (fun s ↦ star (W s) v) 2) :
    Column (star T) v (hg.toLp _) := by
  intro ψ
  let g (s : L) := 𝓕⁻ ψ s • star (W s) v
  have hm : MemLp g 2 := ((𝓕⁻ ψ).memLp ∞).smul hg
  have he : star T (𝓕⁻ (packet ψ v)) = hm.toLp g := by
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hT f, packet_inv_ae ψ v, hm.coeFn_toLp] with s h₁ h₂ h₃
    simp only [h₁, h₂, h₃]
    simp only [g, ContinuousLinearMap.star_eq_adjoint,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  rw [he]
  filter_upwards [hm.coeFn_toLp, hg.coeFn_toLp] with s h₁ h₂
  simp only [h₁, h₂, g]

/-- Equality (5) with finite column energies, for arbitrary Hilbert fibres. -/
theorem field_trace (hT : Decomposes T W) (C : Covariance T v)
    (ha : AEStronglyMeasurable (fun s ↦ W s v))
    (hg : AEStronglyMeasurable (fun s ↦ star (W s) v))
    (h₁ : ∫⁻ s, ENNReal.ofReal (‖W s v‖ ^ 2) < ∞)
    (h₂ : ∫⁻ s, ENNReal.ofReal (‖star (W s) v‖ ^ 2) < ∞) :
    ∫⁻ s, ENNReal.ofReal (‖W s v‖ ^ 2) = ∫⁻ s, ENNReal.ofReal (‖star (W s) v‖ ^ 2) := by
  have h := memLp_energy ha h₁
  have h' := memLp_energy hg h₂
  rw [energy_eq h, energy_eq h', C.trace_eq (hT.column h) (hT.adjoint_column h')]

#print axioms field_trace
end Decomposes
end KiwiLean.R403.Trace
