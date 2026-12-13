module

public import KiwiLean.P5a.TinyEnergy
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace KiwiLean.P5a.Tiny
open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology ComplexConjugate

set_option maxHeartbeats 1000000
noncomputable section


variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Riemann-Lebesgue for an absolutely continuous law, with the
probability normalization of the Fourier variable. -/
theorem char_zero (hac : μ ≪ volume) :
    Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) := by
  let f (x : ℝ) : ℂ := (μ.rnDeriv volume x).toReal
  have hc : -(2*π)⁻¹ ≠ 0 := neg_ne_zero.mpr (by positivity)
  have he := (Real.tendsto_integral_exp_smul_cocompact f).comp
    (Filter.tendsto_cocompact_mul_left₀ hc)
  refine he.congr (fun t => ?_)
  rw [char_wave,← Measure.withDensity_rnDeriv_eq _ _ hac,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _)]
  simp only [Function.comp_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hp : π ≠ 0 := pi_ne_zero
  dsimp only
  rw [Circle.smul_def,Real.fourierChar_apply,Complex.real_smul]
  rw [show 2*π * -(x * (-(2*π)⁻¹*t)) = t*x by field_simp]
  exact mul_comm _ _

private theorem wave_const {t : ℝ} (ht : charFun μ t = 1) :
    ∀ᵐ x ∂μ, wave t x = 1 := by
  have hi : Integrable (wave t) μ :=
    (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop)
      (ae_of_all _ fun x => (norm_wave t x).le)
  have hs : ∀ᵐ x ∂μ, (wave t x).re = 1 := by
    refine (integral_eq_iff_of_ae_le hi.re (integrable_const (1:ℝ))
      (ae_of_all _ fun x => (Complex.re_le_norm _).trans_eq (norm_wave t x))).mp ?_
    rw [integral_re hi,← char_wave,ht]
    simp
  filter_upwards [hs] with x hx
  exact Complex.ext hx (Complex.abs_re_eq_norm.mp (by rw [hx,abs_one,norm_wave]))

private theorem wave_nat (n : ℕ) (t x : ℝ) : wave (t*n) x = wave t x ^ n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem char_ne_one (hac : μ ≪ volume) {t : ℝ} (ht : t ≠ 0) :
    charFun μ t ≠ 1 := by
  intro he
  have hv : Tendsto (fun n : ℕ => t*n) atTop (cocompact ℝ) :=
    (Filter.tendsto_cocompact_mul_left₀ ht).comp
      (tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact)
  have hlim := ((char_zero hac).comp hv).norm
  rw [norm_zero] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have he' : charFun μ (t*n) = 1 := by
    rw [char_wave]
    calc
      _ = ∫ _ : ℝ, (1:ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [wave_const he] with x hx
        rw [wave_nat,hx,one_pow]
      _ = _ := by simp
  change ‖charFun μ (t*n)‖ < 1 at hn
  rw [he',norm_one] at hn
  exact lt_irrefl _ hn

theorem char_lt_one (hac : μ ≪ volume) {t : ℝ} (ht : t ≠ 0) :
    ‖charFun μ t‖ < 1 := by
  refine lt_of_le_of_ne (norm_charFun_le_one t) fun h => ?_
  have hd : diffLaw μ ≪ volume := Measure.conv_absolutelyContinuous hac
  exact char_ne_one hd ht (by rw [char_diff,h,one_pow,Complex.ofReal_one])

/-- There is a spectral gap on the whole complement of any fixed
neighborhood of zero, including at arbitrarily high frequencies. -/
theorem gap (hac : μ ≪ volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℝ, δ ≤ |t| → ‖charFun μ t‖ ≤ ρ := by
  have hl := (char_zero hac).norm
  rw [norm_zero] at hl
  obtain ⟨K,hK,hout⟩ := Filter.mem_cocompact.mp
    (hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  let S := (insert δ K) ∩ {t : ℝ | δ ≤ |t|}
  have hs : IsCompact S := (hK.insert δ).inter_right
    (isClosed_le continuous_const continuous_abs)
  obtain ⟨y,hy,hy'⟩ := hs.exists_isMaxOn
    ⟨δ,Set.mem_insert _ _,(abs_of_pos hδ).ge⟩ (continuous_charFun (μ := μ)).norm.continuousOn
  have hy0 : y ≠ 0 := abs_pos.mp (hδ.trans_le hy.2)
  refine ⟨max (1/2) ‖charFun μ y‖,lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (char_lt_one hac hy0),fun t ht => ?_⟩
  by_cases h : t ∈ K
  · exact (hy' (show t ∈ S from ⟨Set.mem_insert_of_mem _ h,ht⟩)).trans (le_max_right _ _)
  · have hsmall : ‖charFun μ t‖ < 1/2 := hout h
    exact hsmall.le.trans (le_max_left _ _)

end
end KiwiLean.P5a.Tiny
