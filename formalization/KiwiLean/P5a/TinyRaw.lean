module

public import KiwiLean.P5a.TinyLimit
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


/-- Upper bound at every positive integer time, and eventual lower
bound on each fixed diffusive region. No lower cutoff on h. -/
theorem raw_heat_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ≥0∞}
    (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (hm : (∫ x, x ∂μ) = 0) (hv : 0 < ∫ x, x^2 ∂μ) {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → ∀ z : ℝ,
        heat (sumLaw μ n) h z ≤ C * (h/√n)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → h ≤ √n → ∀ z : ℝ, |z| ≤ A * √n →
        c * (h/√n) ≤ heat (sumLaw μ n) h z := by
  obtain ⟨c,C,hc,hC,H⟩ := heat_bounds hμ hD (Real.sqrt_pos.mpr hv) hm
    (Real.sq_sqrt hv.le).symm hA
  obtain ⟨N,hN⟩ := eventually_atTop.1 H
  refine ⟨c,max C (D.toReal * Z * √N),hc,lt_max_of_lt_left hC,?_,?_⟩
  · intro n hn h hh z
    have hs : 0 < (√n:ℝ) := by positivity
    by_cases hge : N ≤ n
    · rw [← scale_heat μ hn h z]
      exact (hN n hge _ (div_pos hh hs) _).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos hh hs).le)
    · apply (heat_sum_bound hμ hD hn hh z).trans
      have hns : (√n:ℝ) ≤ √N := Real.sqrt_le_sqrt (by exact_mod_cast le_of_not_ge hge)
      calc
        _ = (D.toReal * Z * √n) * (h/√n) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hns (mul_nonneg ENNReal.toReal_nonneg Z_pos.le)).trans
            (le_max_right _ _)) (div_pos hh hs).le
  · filter_upwards [H,eventually_gt_atTop 0] with n hn hp
    intro h hh hh' z hz
    have hs : 0 < (√n:ℝ) := by positivity
    rw [← scale_heat μ hp h z]
    refine (hn _ (div_pos hh hs) _).2 ?_ ((div_le_one hs).mpr hh')
    rw [abs_div,abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr hz

/-- Select a fixed smoothing scale by a purely algebraic exponential
bound. The same choice works for every width and every time. -/
theorem select_scale {c C : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ R : ℝ, 0 < R ∧ A ≤ R ∧ exp (-(R^2/4)) * (2*C) ≤ c/2 := by
  let R := max (max A 4) (4*C/c)
  have hr : 4 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hr' : 0 < R := by linarith
  refine ⟨R,hr',(le_max_left _ _).trans (le_max_left _ _),?_⟩
  have h₁ : 4*C/c ≤ R := le_max_right _ _
  have h₂ : R ≤ exp (R^2/4) := by nlinarith [Real.add_one_le_exp (R^2/4)]
  have he := (div_le_iff₀ hc).mp (h₁.trans h₂)
  rw [Real.exp_neg,inv_mul_eq_div]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)

/-- A bounded test containing an open interval may have arbitrary
endpoint conventions. The Gaussian tail outside it is charged to a
second Gaussian at twice the smoothing scale. -/
theorem sandwich_lower {f : ℝ → ℝ} {w h R z : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hi : ∀ x, |x-z| < w → f x = 1)
    (hh : 0 < h) (hr : 0 < R) (he : R * h = w) (x : ℝ) :
    bell ((x-z)/h) ≤ f x + exp (-(R^2/4)) * bell ((x-z)/(2*h)) := by
  by_cases hx : |x-z| < w
  · rw [hi x hx]
    exact (bell_le _).trans (le_add_of_nonneg_right
      (mul_nonneg (exp_pos _).le (bell_pos _).le))
  apply le_add_of_nonneg_of_le (hf x)
  have ht : R ≤ |(x-z)/h| := by
    rw [abs_div,abs_of_pos hh,le_div_iff₀ hh,he]
    exact le_of_not_gt hx
  have hs : R^2 ≤ ((x-z)/h)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hr.le ht 2
  unfold bell
  rw [← Real.exp_add,show (x-z)/(2*h) = (x-z)/h/2 by ring]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((x-z)/h)])

theorem sandwich_upper {f : ℝ → ℝ} {w z : ℝ}
    (hf : ∀ x, f x ≤ 1) (ho : ∀ x, w < |x-z| → f x = 0)
    (hw : 0 < w) (x : ℝ) : f x ≤ exp 1 * bell ((x-z)/w) := by
  by_cases hx : w < |x-z|
  · rw [ho x hx]
    exact mul_nonneg (exp_pos _).le (bell_pos _).le
  apply (hf x).trans
  have ht : |(x-z)/w| ≤ 1 := by
    rw [abs_div,abs_of_pos hw,div_le_one hw]
    exact le_of_not_gt hx
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,one_pow] at hs
  unfold bell
  rw [← Real.exp_add]
  exact Real.one_le_exp_iff.mpr (by linarith)

end
end KiwiLean.P5a.Tiny
