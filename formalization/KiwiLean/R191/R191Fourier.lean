import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set Filter FourierTransform Module Complex Asymptotics
open scoped Topology RealInnerProductSpace Real ContDiff SchwartzMap Filter ComplexConjugate

namespace Kiwi.R191
/-- Bounded version of the half-plane maximum principle; no strict positivity
of the boundary constant is needed. -/
theorem halfPlane_bound {G : ℂ → ℂ} {B C : ℝ} (hd : DiffContOnCl ℂ G {z | 0 < z.re})
    (hb : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ B) (hi : ∀ u : ℝ, ‖G (u * I)‖ ≤ C) :
    ‖G 1‖ ≤ C := by
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real hd ?_ ?_ hi (by simp)
  · refine ⟨0, by norm_num, 0, isBigO_iff.mpr ⟨B, ?_⟩⟩
    filter_upwards [mem_inf_of_right (mem_principal_self {z : ℂ | 0 < z.re})] with z hz
    simpa using hb z (le_of_lt (show 0 < z.re from hz))
  · refine ⟨B, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact hb x hx

private theorem damping_norm {ε : ℝ} (he : 0 < ε) {z : ℂ} (hz : 0 ≤ z.re) :
    1 ≤ ‖1 + ε * z‖ ∧ ‖z / (1 + ε * z)‖ ≤ 1 / ε := by
  have hre : 0 ≤ ((ε : ℂ) * z).re := by
    simpa using mul_nonneg he.le hz
  have h1 : 1 ≤ ‖1 + ε * z‖ :=
    le_trans (by simpa using hre) (Complex.re_le_norm _)
  have h2 : ‖(ε : ℂ) * z‖ ≤ ‖1 + ε * z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, one_re, one_im]
    nlinarith
  refine ⟨h1, ?_⟩
  rw [norm_div, div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one h1) he, one_mul, mul_comm]
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he] using h2

/-- R191, §1: square first, so that the damping factor is an integer power
even when the dimension is odd. The Phragmén–Lindelöf theorem replaces the
explicit semicircle limit. -/
theorem halfPlane_weighted {F : ℂ → ℂ} (d : ℕ) {M C : ℝ}
    (hd : Differentiable ℂ F) (hb : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ M)
    (hi : ∀ u : ℝ, |u| ^ d * ‖F (u * I)‖ ^ 2 ≤ C) :
    ‖F 1‖ ^ 2 ≤ C := by
  let G (ε : ℝ) (z : ℂ) := (z / (1 + ε * z)) ^ d * F z ^ 2
  suffices ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖G ε 1‖ ≤ C by
    refine le_of_tendsto (Tendsto.mono_left ?_ nhdsWithin_le_nhds) this
    have hc : ContinuousAt (fun ε : ℝ => ‖G ε 1‖) 0 := by
      unfold G
      fun_prop (disch := norm_num)
    simpa [G, norm_pow] using hc.tendsto
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  apply halfPlane_bound (B := (1 / ε) ^ d * M ^ 2)
  · apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOfPred_lt_re]
    intro z hz
    have hne : 1 + (ε : ℂ) * z ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (damping_norm he hz).1)
    apply DifferentiableAt.differentiableWithinAt
    unfold G
    fun_prop (disch := assumption)
  · intro z hz
    simp only [G, norm_mul, norm_pow]
    have := (damping_norm he hz).2
    have := hb z hz
    gcongr
  · intro u
    simp only [G, norm_mul, norm_pow]
    apply le_trans _ (hi u)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_div]
    refine le_trans (div_le_self (norm_nonneg _) (damping_norm he (by simp)).1) ?_
    simp

section Plancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Compatibility between the integral and Hilbert-space versions of Fourier
on L¹ ∩ L². Test against compactly supported smooth functions, passing through
the tempered-distribution interpretation. -/
theorem fourier_L2_ae {f : E → ℂ} (hf : Integrable f) (h2 : MemLp f 2) :
    (⇑(𝓕 h2.toLp : Lp ℂ 2 (volume : Measure E))) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 h2.toLp : Lp ℂ 2 (volume : Measure E))).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g g_smooth g_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := ofRealCLM.contDiff.comp g_smooth
  let ψ := hg₁.toSchwartzMap hg₂
  calc
    _ = Lp.toTemperedDistribution (𝓕 h2.toLp : Lp ℂ 2 (volume : Measure E)) ψ := by simp [ψ]
    _ = Lp.toTemperedDistribution h2.toLp (𝓕 ψ) := by
      rw [← Lp.fourier_toTemperedDistribution_eq]
      rfl
    _ = ∫ x, (𝓕 ψ) x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, ψ x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ E) Real.continuous_fourierChar continuous_inner ψ.integrable hf
    _ = _ := by simp [ψ]

theorem fourier_sq_integral {f : E → ℂ} (hf : Integrable f) (h2 : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) ∧
      (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have h := fourier_L2_ae hf h2
  have hF := (Lp.memLp (𝓕 h2.toLp : Lp ℂ 2 (volume : Measure E))).ae_eq h
  refine ⟨(memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF, ?_⟩
  have hsq (g : Lp ℂ 2 (volume : Measure E)) :
      ((∫ ξ, ‖g ξ‖ ^ 2 : ℝ) : ℂ) = inner ℂ g g := by
    rw [← integral_complex_ofReal, L2.inner_def]
    simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [← Complex.ofReal_inj]
  have ha : (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ ξ, ‖(𝓕 h2.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [h] with ξ hξ
    rw [hξ]
  have hb : (∫ x, ‖f x‖ ^ 2) = ∫ x, ‖(h2.toLp : Lp ℂ 2 (volume : Measure E)) x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  rw [ha, hb, hsq, hsq, Lp.inner_fourier_eq]

#print axioms halfPlane_weighted
#print axioms fourier_sq_integral
end Plancherel
end Kiwi.R191
