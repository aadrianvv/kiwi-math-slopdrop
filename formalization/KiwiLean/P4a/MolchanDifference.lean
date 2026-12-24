import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Scale bounds for the expected increment of the continuum maximum. -/
namespace KiwiLean.P4a.Molchan
open Filter Real Set
noncomputable section

variable {h c T δ D : ℝ}

theorem difference (hh : 0 < h) (hh' : h < 1) (ht : 2 ≤ T) :
    h * T^(h-1) ≤ T^h - (T-1)^h ∧ T^h - (T-1)^h ≤ 2*h*T^(h-1) := by
  have ht₀ : 0 < T := by linarith
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x^h)
    (fun x : ℝ ↦ h*x^(h-1)) (show T-1 < T by linarith)
    (by fun_prop) (fun u hu ↦ Real.hasDerivAt_rpow_const (.inl (by linarith [hu.1])))
  have hx₀ : 0 < x := by linarith [hx.1]
  rw [sub_sub_cancel,div_one] at he
  rw [← he]
  refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx₀ hx.2.le
    (by linarith)) hh.le,?_⟩
  have hu : x^(h-1) ≤ 2 * T^(h-1) := by
    rw [Real.rpow_sub_one hx₀.ne',Real.rpow_sub_one ht₀.ne',← mul_div_assoc,
      div_le_div_iff₀ hx₀ ht₀]
    have hi := Real.rpow_le_rpow hx₀.le hx.2.le hh.le
    linarith only [mul_le_mul_of_nonneg_right hi ht₀.le,
      mul_le_mul_of_nonneg_left (show T ≤ 2*x by linarith [hx.1])
        (Real.rpow_nonneg ht₀.le h)]
  linarith only [mul_le_mul_of_nonneg_left hu hh.le]

theorem discard_tail (hh : 0 < h) (hc : 0 < c)
    {q : ℕ} (hq : 1 ≤ h*δ*q) (hD : 0 ≤ D) :
    ∀ᶠ T : ℝ in atTop, D/(T^(h*δ))^q ≤ c*h/2*T^(h-1) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hh).eventually (eventually_ge_atTop (D/(c*h/2)))] with T ht hu
  have ht₀ : 0 < T := by linarith
  have he : T ≤ (T^(h*δ))^q := by
    rw [← Real.rpow_mul_natCast ht₀.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht.le hq
  refine (div_le_div_of_nonneg_left hD ht₀ he).trans ?_
  rw [Real.rpow_sub_one ht₀.ne',← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((div_le_iff₀' (by positivity)).mp hu) ht₀.le

theorem powered_clock (hh : 0 < h) (ht : 0 < T) (δ : ℝ) :
    T/(T^(h*δ))^(1/h) = T^(1-δ) := by
  rw [← Real.rpow_mul ht.le,show h*δ*(1/h) = δ by field_simp,
    Real.rpow_sub ht, Real.rpow_one]

#print axioms difference
#print axioms discard_tail
#print axioms powered_clock
end
end KiwiLean.P4a.Molchan
