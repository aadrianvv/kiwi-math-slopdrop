import KiwiLean.R404.VariableArmBK
import KiwiLean.R404.Dec23PeriodicOrdinaryArmPrices

/-! A four-arm continuation from an inhomogeneous inner event.
If the inner box is homogeneous its smaller-scale price can be
taken directly from the ordinary near-critical estimates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSMarks
open Set MeasureTheory Pivotal PeriodicPlateau
open scoped Classical

variable {p : Bias} {R A : ℝ} {f : Site → Bias}

theorem variable_four_le (A1 : 1 ≤ A) (prices : TagPrices p R A)
    (bound : ∀ x, unitInterval.symm p ≤ f x ∧ f x ≤ p)
    (z : Site) {s t : ℕ} (sp : 1 ≤ s) (st : s ≤ t) (tr : (t:ℝ) ≤ R) :
    (variableLaw f).real {ω | FourBox ω z t} ≤ (variableLaw f).real {ω | FourBox ω z s} *
      ((2*A)^4 * ((s:ℝ)/t)^(5/12:ℝ)) := by
  have ap : 0 < A := zero_lt_one.trans_le A1
  rcases st.eq_or_lt with rfl|lt
  · have pos : 0 < (s:ℝ) := Nat.cast_pos.mpr sp
    rw [div_self pos.ne',Real.one_rpow,mul_one]
    exact le_mul_of_one_le_right measureReal_nonneg (one_le_pow₀ (by linarith))
  apply (variable_four_outer bound z sp lt).trans
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have extra : (((s+1:ℕ):ℝ)/t)^armExponent ≤ 2*((s:ℝ)/t)^armExponent := by
    have le : (((s+1:ℕ):ℝ)/t) ≤ 2*((s:ℝ)/t) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show s+1 ≤ 2*s by omega)) (by positivity)
    apply (Real.rpow_le_rpow (by positivity) le (by norm_num [armExponent])).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num [armExponent])) (by positivity)
  have pay := (prices.ann z (s+1) t (by omega) lt tr).trans (mul_le_mul_of_nonneg_left extra ap.le)
  rw [←mul_assoc,mul_comm A] at pay
  apply (pow_le_pow_left₀ measureReal_nonneg pay 4).trans_eq
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity)]
  norm_num [armExponent]

theorem variable_four_price (A1 : 1 ≤ A) (prices : TagPrices p R A)
    (bound : ∀ x, unitInterval.symm p ≤ f x ∧ f x ≤ p)
    (z : Site) {s t : ℕ} (sp : 1 ≤ s) (st : s ≤ t) (tr : (t:ℝ) ≤ R)
    {q : Bias} (inner : TagPrices q R A) (same : ∀ x ∈ boxAround z s, f x = q) :
    (variableLaw f).real {ω | FourBox ω z t} ≤
      A*(s:ℝ)^(-(5/4:ℝ)) * ((2*A)^4 * ((s:ℝ)/t)^(5/12:ℝ)) := by
  apply (variable_four_le A1 prices bound z sp st tr).trans
  have eq : (variableLaw f).real {ω | FourBox ω z s} = (siteLaw q).real {ω | FourBox ω z s} :=
    variable_eq (g:=fun _ => q) (finite_boxAround ..) (reads_fourBox _ _) (fun {_} hx => same _ hx)
  rw [eq]
  exact mul_le_mul_of_nonneg_right (inner.four z s sp ((Nat.cast_le.mpr st).trans tr)) (by positivity)

#print axioms variable_four_le
#print axioms variable_four_price
end KiwiLean.R404.Triangular.GPSMarks
