module

public import KiwiLean.P5a.TinyRaw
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


/-- Arbitrarily small windows, or more generally bounded tests squeezed
between open and closed windows. The upper estimate holds at every
positive time. Constants are uniform over all centers and widths. -/
theorem tiny_windows {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ≥0∞}
    (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (hm : (∫ x, x ∂μ) = 0) (hv : 0 < ∫ x, x^2 ∂μ) {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, 0 < n → ∀ w : ℝ, 0 < w → ∀ z : ℝ, ∀ f : ℝ → ℝ,
        Integrable f (sumLaw μ n) → (∀ x, f x ≤ 1) → (∀ x, w < |x-z| → f x = 0) →
        (∫ x, f x ∂sumLaw μ n) ≤ C * (w/√n)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, 0 < w → w ≤ A * √n → ∀ z : ℝ, |z| ≤ A * √n →
        ∀ f : ℝ → ℝ, Integrable f (sumLaw μ n) → (∀ x, 0 ≤ f x) →
        (∀ x, |x-z| < w → f x = 1) → c * (w/√n) ≤ ∫ x, f x ∂sumLaw μ n := by
  obtain ⟨c,C,hc,hC,hu,hl⟩ := raw_heat_bounds hμ hD hm hv hA
  obtain ⟨R,hR,hRA,herr⟩ := select_scale (C := C) hc A
  refine ⟨c/(2*R),exp 1 * C,by positivity,by positivity,?_,?_⟩
  · intro n hn w hw z f hi hf ho
    have H := integral_mono hi ((test_int _ w z).const_mul (exp 1))
      (sandwich_upper hf ho hw)
    rw [integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (hu n hn w hw z)
      (exp_pos _).le).trans_eq (mul_assoc _ _ _).symm)
  · filter_upwards [hl,eventually_gt_atTop 0] with n hn hp
    intro w hw hw' z hz f hi hf hi'
    let h := w/R
    have hh : 0 < h := div_pos hw hR
    have hh' : h ≤ √n := by
      apply (div_le_iff₀ hR).mpr
      rw [mul_comm]
      exact hw'.trans (mul_le_mul_of_nonneg_right hRA (Real.sqrt_nonneg _))
    let q := exp (-(R^2/4))
    have hj := (test_int (sumLaw μ n) (2*h) z).const_mul q
    have H := integral_mono (test_int _ h z) (hi.add hj)
      (sandwich_lower hf hi' hh hR (mul_div_cancel₀ _ hR.ne'))
    change _ ≤ (∫ x, f x + q * bell ((x-z)/(2*h)) ∂sumLaw μ n) at H
    rw [integral_add hi hj,integral_const_mul] at H
    have he : q * heat (sumLaw μ n) (2*h) z ≤ c/2 * (h/√n) := by
      calc
        _ ≤ q * (C * ((2*h)/√n)) :=
          mul_le_mul_of_nonneg_left (hu _ hp _ (by positivity) z) (exp_pos _).le
        _ = q * (2*C) * (h/√n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right herr (by positivity)
    have h₀ : c * (h/√n) ≤ (∫ x, f x ∂sumLaw μ n) + q * heat (sumLaw μ n) (2*h) z :=
      (hn _ hh hh' _ hz).trans H
    rw [show c/(2*R)*(w/√n) = c/2 * (h/√n) by unfold h; ring]
    linarith

theorem two_sqrt {n : ℕ} (hn : 0 < n) :
    (√n:ℝ) ≤ √(n+n:ℕ) ∧ (√(n+n:ℕ):ℝ) ≤ 2*√n := by
  constructor
  · apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.le_add_right n n
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),Nat.cast_add]
    linarith [show (0:ℝ) < n by exact_mod_cast hn]

end
end KiwiLean.P5a.Tiny
