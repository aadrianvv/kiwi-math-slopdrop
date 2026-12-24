module

public import KiwiLean.P5a.TinyTail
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


/-- Analytic value of the reference Fourier integral. -/
theorem reference {h : ℝ} (hh : 0 < h) (σ z : ℝ) :
    (∫ t, (bell (h*t):ℂ) * (wave t (-z) * (bell (σ*t):ℂ))) =
      ((Z/√(h^2+σ^2):ℝ):ℂ) * bell (z/√(h^2+σ^2)) := by
  let s := √(h^2+σ^2)
  have hs : 0 < s := by unfold s; positivity
  have he (t : ℝ) : bell (h*t) * bell (σ*t) = bell (s*t) := by
    unfold bell s
    rw [← Real.exp_add,mul_pow (√(h^2+σ^2)),Real.sq_sqrt (by positivity)]
    congr 1
    ring
  have he' (t : ℝ) : (bell (h*t):ℂ) * (wave t (-z) * (bell (σ*t):ℂ)) =
      (bell (s*t):ℂ)*wave t (-z) := by
    rw [← he,Complex.ofReal_mul]
    ring
  simp_rw [he']
  rw [scaled_fourier hs,neg_div]
  simp only [s,bell,neg_sq]

theorem heat_error (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) (n : ℕ)
    {h : ℝ} (hh : 0 < h) (z : ℝ) :
    ‖(∫ t, (bell (h*t):ℂ) * (wave t (-z) * freq μ n t)) -
      (∫ t, (bell (h*t):ℂ) * (wave t (-z) * (bell (σ*t):ℂ)))‖ =
    Z * |heat (normLaw μ n) h z / h - bell (z/√(h^2+σ^2)) / √(h^2+σ^2)| := by
  simp_rw [← char_norm]
  rw [heat_fourier _ hh,reference hh,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [show ∀ x : ℝ, Z * |x| = |Z * x| from fun x => by rw [abs_mul,abs_of_pos Z_pos]]
  congr 1
  ring

theorem bell_mono {x y : ℝ} (h : |x| ≤ y) : bell y ≤ bell x := by
  unfold bell
  have hs := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at hs
  exact exp_le_exp.mpr (by linarith)

theorem ref_bounds {A σ h : ℝ} (hA : 0 < A) (hσ : 0 < σ) (z : ℝ) :
    bell (z/√(h^2+σ^2)) / √(h^2+σ^2) ≤ 1/σ ∧
    (|z| ≤ A → 0 < h → h ≤ 1 →
      bell (A/σ) / √(1+σ^2) ≤ bell (z/√(h^2+σ^2)) / √(h^2+σ^2)) := by
  have hs : σ ≤ √(h^2+σ^2) := (Real.le_sqrt' hσ).mpr (le_add_of_nonneg_left (sq_nonneg h))
  have hs' := hσ.trans_le hs
  refine ⟨div_le_div₀ zero_le_one (bell_le _) hσ hs,fun hz hh hh' => ?_⟩
  have hd : |z/√(h^2+σ^2)| ≤ A/σ := by
    rw [abs_div,abs_of_pos hs']
    exact div_le_div₀ hA.le hz hσ hs
  exact div_le_div₀ (bell_pos _).le (bell_mono hd) hs'
    (Real.sqrt_le_sqrt (by nlinarith))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ≥0∞}
variable {σ A : ℝ}

theorem heat_bounds (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (hσ : 0 < σ) (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = σ^2) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ h : ℝ, 0 < h → ∀ z : ℝ,
      heat (normLaw μ n) h z ≤ C * h ∧
      (|z| ≤ A → h ≤ 1 → c * h ≤ heat (normLaw μ n) h z) := by
  obtain ⟨e,he,her⟩ := approx hμ hD hσ hm hv
  let b := bell (A/σ) / √(1+σ^2)
  have hb : 0 < b := div_pos (bell_pos _) (by positivity)
  refine ⟨b/2,1/σ + b/2,by positivity,by positivity,?_⟩
  filter_upwards [her,he.eventually (gt_mem_nhds (mul_pos Z_pos (half_pos hb)))]
    with n hn hen
  intro h hh z
  have H := (hn h hh z).trans hen.le
  rw [heat_error μ σ n hh] at H
  have ht := abs_le.mp (le_of_mul_le_mul_left H Z_pos)
  obtain ⟨hu,hl⟩ := ref_bounds (h := h) hA hσ z
  constructor
  · exact (div_le_iff₀ hh).mp (by linarith [ht.2])
  · intro hz hh'
    have hlow : b ≤ bell (z/√(h^2+σ^2)) / √(h^2+σ^2) := hl hz hh hh'
    exact (le_div_iff₀ hh).mp (by linarith [ht.1])

theorem scale_heat (μ : Measure ℝ) {n : ℕ} (hn : 0 < n)
    (h z : ℝ) :
    heat (normLaw μ n) (h/√n) (z/√n) = heat (sumLaw μ n) h z := by
  have hs : 0 < (√n:ℝ) := by positivity
  rw [heat,normLaw,integral_map (by fun_prop) (by fun_prop),heat]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [inv_mul_eq_div,← sub_div,div_div_div_cancel_right₀ hs.ne']

end
end KiwiLean.P5a.Tiny
