import KiwiLean.R403InvariantCompression
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Spectral characters are preserved by truncation by modulus. Thus
bounded vectors are dense in each actual Koopman character space. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace Topology
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E)

local notation "H" => Lp ℂ 2 μ

def truncFn (f : H) (n : ℕ) (ω : X) : ℂ := if ‖f ω‖ ≤ n then f ω else 0

theorem truncFn_measurable (f : H) (n : ℕ) : Measurable (truncFn f n) := by
  apply Measurable.ite
  · exact measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const
  · exact (Lp.stronglyMeasurable f).measurable
  · exact measurable_const

theorem truncFn_memLp (f : H) (n : ℕ) : MemLp (truncFn f n) 2 μ := by
  apply (Lp.memLp f).norm.mono' (truncFn_measurable f n).aestronglyMeasurable
  exact Eventually.of_forall fun ω ↦ by
    by_cases h : ‖f ω‖ ≤ (n : ℝ) <;> simp [truncFn,h]

def trunc (f : H) (n : ℕ) : H := (truncFn_memLp f n).toLp (truncFn f n)

theorem trunc_bounded (f : H) (n : ℕ) : ∀ᵐ ω ∂μ, ‖trunc f n ω‖ ≤ (n : ℝ) := by
  filter_upwards [(truncFn_memLp f n).coeFn_toLp] with ω h
  change trunc f n ω = truncFn f n ω at h
  rw [h]
  by_cases hn : ‖f ω‖ ≤ (n : ℝ) <;> simp [truncFn,hn]

theorem trunc_mem_character {f : H} {z : E} (hf : f ∈ normalSpace a t z) (n : ℕ) :
    trunc f n ∈ normalSpace a t z := by
  apply (normalSpace_iff a t z _).mpr
  intro i
  have eq : ∀ᵐ ω ∂μ, trunc f n ω = truncFn f n ω := (truncFn_memLp f n).coeFn_toLp
  filter_upwards [eq, (a.preserving (t i)).quasiMeasurePreserving.ae_eq_comp eq,
    (normalSpace_iff a t z f).mp hf i] with ω h₁ h₂ h₃
  change trunc f n (a.τ (t i) ω) = truncFn f n (a.τ (t i) ω) at h₂
  rw [h₁,h₂]
  simp [truncFn,h₃,normalWeight_norm,mul_ite]

theorem tendsto_trunc (f : H) : Tendsto (trunc f) atTop (𝓝 f) := by
  have eq : (Lp.memLp f).toLp f = f := Lp.toLp_coeFn f (Lp.memLp f)
  suffices hh : Tendsto (trunc f) atTop (𝓝 ((Lp.memLp f).toLp f)) by
    simpa only [eq] using hh
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (truncFn f) (truncFn_memLp f) f (Lp.memLp f)).mpr
  let G (n : ℕ) (ω : X) := truncFn f n ω - f ω
  have meas (n : ℕ) : Measurable (G n) :=
    (truncFn_measurable f n).sub (Lp.stronglyMeasurable f).measurable
  have h : Tendsto (fun n ↦ ∫⁻ ω, ‖G n ω‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    suffices h : Tendsto (fun n ↦ ∫⁻ ω, ‖G n ω‖ₑ ^ (2 : ℝ) ∂μ) atTop
        (𝓝 (∫⁻ _ : X, (0 : ℝ≥0∞) ∂μ)) by simpa using h
    apply tendsto_lintegral_of_dominated_convergence (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ))
    · intro n
      exact (meas n).enorm.pow_const _
    · intro n
      refine Eventually.of_forall fun ω ↦ ?_
      by_cases hw : ‖f ω‖ ≤ (n : ℝ)
      · simp [G,truncFn,hw]
      · simp [G,truncFn,hw]
    · simpa using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (p := (2 : ℝ≥0∞)) (by norm_num) (by simp) (Lp.memLp f).eLpNorm_lt_top).ne
    · refine Eventually.of_forall fun ω ↦ ?_
      obtain ⟨N,hN⟩ := exists_nat_ge ‖f ω‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hw : ‖f ω‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
      simp [G,truncFn,hw]
  have h' := ((ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt (x := (0 : ℝ≥0∞))).tendsto.comp h
  have ee (n : ℕ) : eLpNorm (truncFn f n - (f : X → ℂ)) 2 μ =
      (∫⁻ ω, ‖G n ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1/2 : ℝ) := by
    change eLpNorm (G n) 2 μ = _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by simp) (meas n).aestronglyMeasurable]
    norm_num
  simpa only [ee, Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
    using h'

#print axioms tendsto_trunc
#print axioms trunc_mem_character

end KiwiLean.R403.Transfer.Action
