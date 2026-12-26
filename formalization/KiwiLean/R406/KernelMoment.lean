import KiwiLean.R406.PeakLinear

/-! The two extremal logarithmic slopes solve the same scalar moment equation.
Fatou supplies integrability of both exponentials before dominated convergence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

def slope (F : ℝ → ℝ) (a : ℝ) := a * log (peak F a)

def UnitMoment (k : ℝ → ℝ) (b : ℝ) : Prop := (∫ t, k t * exp (b*t)) = 1

namespace Profile
variable {k F : ℝ → ℝ} (p : Profile k F)
include p

theorem normalized_integrable (s : ℝ) :
    Integrable (fun t => k t * ratio F t s) := by
  simpa only [ratio,mul_div_assoc] using (p.law.int s).div_const (F s)

theorem normalized_integral (s : ℝ) : (∫ t, k t * ratio F t s) = 1 := by
  simp only [ratio,← mul_div_assoc]
  rw [integral_div,←average,p.law.eq,div_self (p.pos _).ne']

theorem normalized_limit {a : ℝ} (d : a = 1 ∨ a = -1) :
    ∃ s : ℕ → ℝ, ∀ t : ℝ,
      Tendsto (fun n => k t * ratio F t (s n)) atTop (𝓝 (k t * exp (slope F a * t))) := by
  obtain ⟨s,hs⟩ := p.ratio_seq a
  refine ⟨s,fun t => ?_⟩
  have H := (p.translated_limit d hs (t*a)).const_mul (k t)
  rw [show t*a*a = t by rcases d with rfl|rfl <;> ring,
      show log (peak F a) * (t*a) = slope F a * t by unfold slope; ring] at H
  exact H

theorem tilted_integrable {a : ℝ} (d : a = 1 ∨ a = -1) :
    Integrable (fun t => k t * exp (slope F a * t)) := by
  obtain ⟨s,hs⟩ := p.normalized_limit d
  refine integrable_of_tendsto (G := fun n t => k t * ratio F t (s n))
    (ae_of_all _ hs) (fun n => (p.normalized_integrable (s n)).aestronglyMeasurable) ?_
  have J (u : ℝ) : (∫⁻ t, ‖k t * ratio F t u‖ₑ) = 1 := by
    have H (t : ℝ) := (mul_pos (p.kernel.pos t) (p.ratio_pos t u)).le
    simp only [Real.enorm_of_nonneg (H _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (p.normalized_integrable u)
        (ae_of_all _ H), p.normalized_integral, ENNReal.ofReal_one]
  simp only [J]
  simp

theorem ratio_dom (t s : ℝ) : ratio F t s ≤ exp (slope F 1 * t) + exp (slope F (-1) * t) := by
  apply (p.ratio_le _ _).trans
  rcases le_total 0 t with ht | ht
  · have E := p.peak_exponential (.inl rfl) ht
    rw [mul_one] at E
    rw [E,slope,one_mul]
    exact le_add_of_nonneg_right (exp_pos _).le
  · have E := p.peak_exponential (.inr rfl) (neg_nonneg.mpr ht)
    rw [neg_mul_neg,mul_one] at E
    rw [E,show log (peak F (-1)) * -t = slope F (-1) * t by unfold slope;ring]
    exact le_add_of_nonneg_left (exp_pos _).le

theorem slope_unit {a : ℝ} (d : a = 1 ∨ a = -1) : UnitMoment k (slope F a) := by
  obtain ⟨s,hs⟩ := p.normalized_limit d
  have int := (p.tilted_integrable (.inl rfl)).add (p.tilted_integrable (.inr rfl))
  have b (n : ℕ) (t : ℝ) : ‖k t * ratio F t (s n)‖ ≤
      k t * exp (slope F 1 * t) + k t * exp (slope F (-1) * t) := by
    rw [norm_eq_abs,abs_of_pos (mul_pos (p.kernel.pos t) (p.ratio_pos _ _)),←mul_add]
    exact mul_le_mul_of_nonneg_left (p.ratio_dom _ _) (p.kernel.pos t).le
  have H := tendsto_integral_of_dominated_convergence _
    (F := fun n t => k t * ratio F t (s n))
    (fun n => (p.normalized_integrable (s n)).aestronglyMeasurable) int
    (fun n => ae_of_all _ (b n)) (ae_of_all _ hs)
  simp only [p.normalized_integral] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

end Profile
end KiwiLean.R406
