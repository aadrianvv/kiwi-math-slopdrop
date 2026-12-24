module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Simultaneous size bounds for binary boxes and two-dimensional
boxes in the dense quantile range. -/
@[expose] public section

namespace KiwiLean.P16a
open Filter Real

private lemma square_le_two_pow {d : ℕ} (hd : 4 ≤ d) : d^2 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 2 d]
    nlinarith

/-- Both box sizes exceed the target number R, but the costs of
additional primes stay within R. The threshold is uniform in r. -/
theorem quantile_sizes {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      let J := Real.log (Real.log n)
      let d := Nat.clog 2 (4*r)
      let R := r+1+d
      let s := Nat.sqrt R + 1
      J/2 ≤ (r:ℝ) → (r:ℝ) ≤ C*J →
        2 ≤ d ∧ R < 2^d ∧ R < s^2 ∧ (R:ℝ) ≤ (C+1)*J ∧
        (d:ℝ) ≤ J ∧ (s:ℝ) ≤ J ∧ ((2^d:ℕ):ℝ) ≤ J^2 ∧ ((s^2:ℕ):ℝ) ≤ J^2 ∧
        ∀ m : ℕ, (m:ℝ) ≤ J/100+d → m + 2*(s-1) ≤ R := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually_ge_atTop (1000*(C+1))] with n hj r J d R s hr hr'
  change 1000*(C+1) ≤ J at hj
  have hj' : 1000 ≤ J := by linarith
  have hJ : 0 < J := by linarith
  have hr₀ : 500 ≤ r := by exact_mod_cast (show 500 ≤ (r:ℝ) by linarith)
  have hd : 4 ≤ d :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2^3 < 4*r)
  have hl : 4*r ≤ 2^d := Nat.le_pow_clog (by decide) _
  have hu : 2^d ≤ 8*r := by
    have hh : 2^d.pred < 4*r := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    rw [show 2^d = 2^d.pred * 2 by rw [← pow_succ, show d.pred + 1 = d from Nat.succ_pred_eq_of_pos (by omega)]]
    omega
  have hm := mul_le_mul_of_nonneg_right hj hJ.le
  have hpow : ((2^d:ℕ):ℝ) ≤ (J/10)^2 := by
    have hu' : ((2^d:ℕ):ℝ) ≤ 8*r := by exact_mod_cast hu
    linarith only [hu',hr',hm,hJ]
  have hd' : (d:ℝ) ≤ J/10 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
      ((show (d:ℝ)^2 ≤ ((2^d:ℕ):ℝ) by exact_mod_cast square_le_two_pow hd).trans hpow)
  have hR : (R:ℝ) ≤ (C+1)*J := by
    unfold R
    push_cast
    linarith
  have hsmall : R < 4*r := by
    have ht : (R:ℝ) < 4*r := by
      unfold R
      push_cast
      linarith only [hr,hd',hj']
    exact_mod_cast ht
  have hroot : (R.sqrt:ℝ) ≤ J/10 := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
    have hh : (R.sqrt:ℝ)^2 ≤ R := by rw [sq]; exact_mod_cast Nat.sqrt_le R
    linarith only [hh,hR,hm,sq_nonneg J]
  have hs : (s:ℝ) ≤ J := by
    unfold s
    push_cast
    linarith only [hroot,hj']
  refine ⟨by omega,hsmall.trans_le hl,?_,hR,by linarith,hs,?_,?_,?_⟩
  · rw [sq]
    exact Nat.lt_succ_sqrt _
  · linarith only [hpow,sq_nonneg J]
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  · intro m hm
    have hR' : (R:ℝ) = r+1+d := by simp [R]
    rw [show s-1 = R.sqrt from Nat.add_sub_cancel _ _]
    exact_mod_cast (show (m:ℝ) + 2*R.sqrt ≤ R by linarith only [hm,hr,hroot,hR',hJ])

end KiwiLean.P16a
