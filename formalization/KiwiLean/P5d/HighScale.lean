import Mathlib

/-! The integral dyadic block scale and its logarithmic cost. -/
namespace KiwiLean.P5d.High
open Filter Real
open scoped Topology
noncomputable section

def scale (d : ℕ) := Nat.sqrt (d * Nat.clog 2 d) + 1

variable {d : ℕ}

theorem scale_pos (d : ℕ) : 0 < scale d := Nat.succ_pos _

theorem clog_bounds (hd : 2 ≤ d) :
    1 ≤ Nat.clog 2 d ∧ Nat.clog 2 d ≤ scale d ∧
    logb 2 d ≤ (Nat.clog 2 d : ℝ) ∧ (Nat.clog 2 d : ℝ) ≤ 2*logb 2 d := by
  have hb := Nat.le_pow_clog (by decide : 1 < 2) d
  have h₁ : 1 ≤ Nat.clog 2 d := by
    by_contra! h
    rw [show Nat.clog 2 d = 0 by omega,pow_zero] at hb
    omega
  have h₂ : Nat.clog 2 d ≤ d :=
    Nat.clog_le_of_le_pow (show d < 2^d from Nat.lt_two_pow_self).le
  have h₃ : Nat.clog 2 d ≤ scale d :=
    (Nat.le_sqrt.mpr (Nat.mul_le_mul_right (Nat.clog 2 d) h₂)).trans (Nat.le_succ _)
  have he : Nat.clog 2 d = ⌈logb 2 d⌉₊ := by
    simpa using (Real.natCeil_logb_natCast 2 d).symm
  have hl : 1 ≤ logb 2 d := by
    have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ d by exact_mod_cast hd)
    rwa [logb_self_eq_one (by norm_num)] at hh
  refine ⟨h₁,h₃,?_,?_⟩
  · rw [he]
    exact Nat.le_ceil _
  · rw [he]
    linarith only [hl,Nat.ceil_lt_add_one (zero_le_one.trans hl)]

theorem scale_product (d : ℕ) : d * Nat.clog 2 d ≤ scale d ^ 2 :=
  (Nat.lt_succ_sqrt' _).le

theorem scale_ratio (hd : 2 ≤ d) :
    (scale d : ℝ) / d ≤ 3 * √(logb 2 d / d) := by
  obtain ⟨hk,_,_,hl⟩ := clog_bounds hd
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hu : 1 ≤ Nat.sqrt (d * Nat.clog 2 d) := Nat.sqrt_pos.mpr
    (Nat.mul_pos (by omega) hk)
  have hs : scale d ^ 2 ≤ 4 * (d * Nat.clog 2 d) := by
    have hh := Nat.sqrt_le' (d * Nat.clog 2 d)
    unfold scale
    nlinarith
  have ht : (scale d:ℝ)^2 ≤ 4 * ((d:ℝ) * Nat.clog 2 d) := by exact_mod_cast hs
  have hz : 0 ≤ logb 2 d :=
    logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast (show 1 ≤ d by omega))
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (div_nonneg hz hp.le)]
  field_simp
  nlinarith only [ht,mul_le_mul_of_nonneg_left hl hp.le,mul_nonneg hp.le hz]

theorem root_ratio_zero :
    Tendsto (fun d : ℕ ↦ √(logb 2 d / d)) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ ↦ logb 2 (d:ℝ) / d) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  simpa only [Real.sqrt_zero] using h.sqrt

theorem scale_eventual : ∀ᶠ d : ℕ in atTop, 256 * scale d ≤ d := by
  filter_upwards [eventually_ge_atTop 2,
    root_ratio_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1 / 768)] with d hd hh
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hu := (div_le_iff₀ hp).mp ((scale_ratio hd).trans
    (by linarith only [hh] : 3 * √(logb 2 d / d) ≤ 1 / 256))
  exact_mod_cast (show 256 * (scale d:ℝ) ≤ d by linarith only [hu])

#print axioms scale_ratio
#print axioms scale_eventual
end
end KiwiLean.P5d.High
