import KiwiLean.S0009.Levels
import Mathlib.Analysis.PSeries

/-! Dyadic condensation at variable levels, and a summable envelope
at logarithmic levels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real
open scoped Topology

lemma summable_condensed_mass {a : ℕ → ℝ} (h : Monotone a) (p : ∀ i, 0 < a i)
    (s : Summable (term a)) : Summable (fun k : ℕ => mass (a (2^k))) := by
  have B : ∀ ⦃m n⦄, 0 < m → m ≤ n → term a n ≤ term a m := by
    intro m n mp mn
    rw [term_mass,term_mass]
    exact (div_le_div_of_nonneg_right (mass_anti (p _) (h mn)) (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (mass_pos (p _)).le (by exact_mod_cast mp)
        (by exact_mod_cast mn))
  apply ((summable_condensed_iff_of_nonneg (fun i => term_nonneg _ (p i).le) B).mpr s).congr
  intro k
  rw [term_mass,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]

lemma log_eventually (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

lemma exp_log_le {n : ℕ} (p : 0 < n) (l : 4 ≤ log n) :
    exp (-(log n)^2/2) ≤ 1/(n:ℝ)^2 := by
  have H := exp_le_exp.mpr (show -(log n)^2/2 ≤ -(log n+log n) by nlinarith)
  simpa only [exp_neg,exp_add,exp_log (by positivity : 0 < (n:ℝ)),one_div,sq] using H

lemma summable_log_mass : Summable (fun n : ℕ => mass (log n)) := by
  apply (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).of_norm_bounded_eventually_nat
  filter_upwards [log_eventually 4,eventually_gt_atTop 0] with n l p
  have q : 1 ≤ log n := by linarith
  rw [norm_eq_abs,abs_of_pos (mass_pos (zero_lt_one.trans_le q))]
  exact (div_le_self (exp_pos _).le q).trans (exp_log_le p l)

lemma summable_log_price : Summable (fun n : ℕ => price (log n)) := by
  apply summable_log_mass.of_norm_bounded_eventually_nat
  filter_upwards [log_eventually 1] with n l
  have h := zero_lt_one.trans_le l
  rw [price,norm_eq_abs,abs_of_pos (by positivity),mass]
  exact div_le_div_of_nonneg_left (exp_pos _).le h
    (le_self_pow₀ l (by decide : 3 ≠ (0:ℕ)))

lemma summable_dyadic {a : ℕ → ℝ} (h : Monotone a) (p : ∀ i, 0 < a i)
    (s : Summable (term a)) :
    Summable (fun k : ℕ => mass (min (log (↑(2^k:ℕ))) (a (2^k)))) := by
  have S := summable_log_mass.comp_injective
    (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  apply (S.add (summable_condensed_mass h p s)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 0] with k kp
  have q : 0 < log (↑(2^k:ℕ)) := log_pos (by
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (2:ℕ)) kp.ne')
  rw [norm_eq_abs,abs_of_pos (mass_pos (lt_min q (p _)))]
  simp only [Function.comp_def]
  rcases le_total (log (↑(2^k:ℕ))) (a (2^k)) with e|e
  · rw [min_eq_left e];exact le_add_of_nonneg_right (mass_pos (p _)).le
  rw [min_eq_right e];exact le_add_of_nonneg_left (mass_pos q).le

end KiwiLean.S0009
