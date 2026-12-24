module

public import KiwiLean.P5a.TinyHeat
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


/-- The free walk, including the empty sum. -/
def sumLaw (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => μ ∗ sumLaw μ n

instance sumLaw_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (sumLaw μ n) := by
  induction n with
  | zero => rw [sumLaw]; infer_instance
  | succ n ih =>
    rw [sumLaw]
    have : IsProbabilityMeasure (sumLaw μ n) := ih
    infer_instance

theorem char_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    charFun (sumLaw μ n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [sumLaw,charFun_dirac]
  | succ n ih => rw [sumLaw,charFun_conv,ih,pow_succ']

theorem bell_total : (∫ x, bell x) = Z := by
  have h := bell_fourier 0
  simp only [wave,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
    integral_complex_ofReal] at h
  have he : bell 0 = 1 := by simp [bell]
  rw [he,Complex.ofReal_one,mul_one] at h
  exact Complex.ofReal_injective h

theorem heat_volume {h : ℝ} (hh : 0 < h) (z : ℝ) :
    heat volume h z = h*Z := by
  unfold heat
  simp_rw [sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun x => bell (x/h)) (-z),Measure.integral_comp_div,
    abs_of_pos hh,smul_eq_mul,bell_total]

theorem test_int (μ : Measure ℝ) [IsFiniteMeasure μ] (h z : ℝ) :
    Integrable (fun x => bell ((x-z)/h)) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (bell_pos _)]
  exact bell_le _

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ≥0∞}

omit [IsProbabilityMeasure μ] in
theorem heat_bound (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    {h : ℝ} (hh : 0 < h) (z : ℝ) : heat μ h z ≤ D.toReal * (h*Z) := by
  have hi : Integrable (fun x => bell ((x-z)/h)) volume :=
    .of_integral_ne_zero ((heat_volume hh z).trans_ne (mul_pos hh Z_pos).ne')
  calc
    _ ≤ heat (D • volume) h z :=
      integral_mono_measure hμ (ae_of_all _ fun _ => (bell_pos _).le) (hi.smul_measure hD)
    _ = D.toReal * heat volume h z := by
      unfold heat
      rw [integral_smul_measure,smul_eq_mul]
    _ = _ := by rw [heat_volume hh]

theorem heat_conv_bound (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 < h) (z : ℝ) :
    heat (ν ∗ μ) h z ≤ D.toReal * (h*Z) := by
  unfold heat
  rw [integral_conv (test_int _ _ _)]
  calc
    _ ≤ ∫ _ : ℝ, D.toReal * (h*Z) ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg
        fun _ => (bell_pos _).le) (integrable_const _) (ae_of_all _ fun x => ?_)
      have he (y : ℝ) : x+y-z = y-(z-x) := by ring
      simp_rw [he]
      exact heat_bound hμ hD hh _
    _ = _ := by simp

theorem heat_sum_bound (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) (z : ℝ) :
    heat (sumLaw μ n) h z ≤ D.toReal * (h*Z) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sumLaw,Measure.conv_comm]
  exact heat_conv_bound hμ hD _ hh z

def diffLaw (μ : Measure ℝ) := μ.map ((-1:ℝ) * ·) ∗ μ

instance diffLaw_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (diffLaw μ) := by
  have : IsProbabilityMeasure (μ.map ((-1:ℝ) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  unfold diffLaw
  infer_instance

theorem char_diff (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (diffLaw μ) t = ((‖charFun μ t‖^2:ℝ):ℂ) := by
  have : IsProbabilityMeasure (μ.map ((-1:ℝ) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [diffLaw,charFun_conv,charFun_map_mul,neg_one_mul,charFun_neg,
    Complex.conj_mul',Complex.ofReal_pow]

/-- A uniform Gaussian-regularized Plancherel bound, using only
the one-step domination and positivity of the difference law. -/
theorem energy (hμ : μ ≤ D • volume) (hD : D ≠ ∞) {h : ℝ} (hh : 0 < h) :
    (∫ t, bell (h*t) * ‖charFun μ t‖^2) ≤ D.toReal * Z^2 := by
  have : IsProbabilityMeasure (μ.map ((-1:ℝ) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have he := heat_fourier (diffLaw μ) hh 0
  simp only [neg_zero,wave,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    one_mul,char_diff,← Complex.ofReal_mul,integral_complex_ofReal] at he
  rw [Complex.ofReal_injective he]
  calc
    _ ≤ Z/h * (D.toReal * (h*Z)) :=
      mul_le_mul_of_nonneg_left (heat_conv_bound hμ hD _ hh 0) (div_pos Z_pos hh).le
    _ = _ := by field_simp

end
end KiwiLean.P5a.Tiny
