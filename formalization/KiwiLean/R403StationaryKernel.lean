import KiwiLean.R403ProjectionTransfer

/-!
# R403: the zero atom and norm continuity of the stationary multiplier

A unit constant vector provides the zero atom by uniqueness of the scalar
Fourier transform. Norm continuity follows from the strong multiplier
formula, even though the translation group need not be norm continuous.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace KiwiLean.R403

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {P : Set E → H →L[ℂ] H} {M B T : E → H →L[ℂ] H}

lemma atom_of_invariant (ht : HasMoments P T) (hp : IsStarProjection (P {0}))
    (v : H) (hv : ‖v‖ = 1) (hi : ∀ y, T y v = v) : P {0} v = v := by
  obtain ⟨σ, hf, he, hc⟩ := ht v
  have heq : σ = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext y
    rw [hc, hi, charFun_dirac, inner_self_eq_norm_sq_to_K, hv]
    simp
  have h := he {0} (measurableSet_singleton _)
  rw [heq, Measure.dirac_apply_of_mem (mem_singleton _), ENNReal.toReal_one] at h
  symm
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq (𝕜 := ℂ),
    Transfer.projection_diagonal hp, hv, ← h]
  norm_num

namespace StationaryFormula

variable (h : StationaryFormula ρ M B T)

include h in
omit [FiniteDimensional ℝ E] [CompleteSpace H] in
lemma norm_error (s t : E) :
    ‖M s - M t‖ ≤ ∫ y, ‖wave s y - wave t y‖ * ‖B y‖ ∂ρ := by
  have he : Integrable (fun y ↦ ‖wave s y - wave t y‖ * ‖B y‖) ρ := by
    have hc : Continuous (fun y ↦ ‖wave s y - wave t y‖ * ‖B y‖) :=
      (show Continuous (fun y ↦ wave s y - wave t y) by unfold wave; fun_prop).norm.mul
        h.multiplier.norm
    apply hc.integrable_of_hasCompactSupport
    apply h.compact.mono
    intro y hy hb
    exact hy (by simp [hb])
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (by intro; positivity))
  intro x
  rw [sub_apply, h.formula, h.formula, ← integral_sub (h.integrable_action s x)
    (h.integrable_action t x), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((h.integrable_action s x).sub (h.integrable_action t x)).norm
    (he.mul_const _)
  intro y
  dsimp only [Pi.sub_apply]
  rw [← sub_smul, norm_smul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [h.isometry] using (B y).le_opNorm (T y x)

include h in
omit [FiniteDimensional ℝ E] [CompleteSpace H] in
theorem continuous : Continuous M := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun s ↦ norm_nonneg _)
    (Eventually.of_forall fun s ↦ h.norm_error s t)
  have hi : Integrable (fun y ↦ ‖B y‖) ρ := (h.multiplier.integrable_of_hasCompactSupport h.compact).norm
  have hl : Tendsto (fun s ↦ ∫ y, ‖wave s y - wave t y‖ * ‖B y‖ ∂ρ) (𝓝 t)
      (𝓝 (∫ _ : E, (0 : ℝ) ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ (hi.const_mul 2)
    · refine Eventually.of_forall fun y ↦ ?_
      have hc : Continuous (fun s ↦ ‖wave s y - wave t y‖ * ‖B y‖) := by unfold wave; fun_prop
      simpa only [sub_self, norm_zero, zero_mul] using hc.continuousAt (x := t) |>.tendsto
    · refine Eventually.of_forall fun s ↦ ?_
      exact (show Continuous (fun y ↦ wave s y - wave t y) by unfold wave; fun_prop).norm
        |>.mul h.multiplier.norm |>.aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by rw [norm_wave, norm_wave]; norm_num)
  simpa only [integral_zero] using hl

#print axioms atom_of_invariant
#print axioms continuous

end StationaryFormula
end KiwiLean.R403
