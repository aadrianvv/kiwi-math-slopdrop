import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KiwiLean.P5a.Crossing.Dual.Launch
open Real Filter Asymptotics
noncomputable section
set_option maxHeartbeats 1000000

def grain (n : ℕ) := (log n)^(3/4:ℝ)
def goal (n : ℕ) := √n * grain n
def lossFactor := (4:ℝ)^(3/2:ℝ)

theorem lossFactor_pos : 0 < lossFactor := by unfold lossFactor; positivity

theorem grain_grows : Tendsto grain atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem grain_sq {n : ℕ} (hn : 1 ≤ (n:ℝ)) :
    grain n ^ 2 = (log n)^(3/2:ℝ) := by
  unfold grain
  rw [← rpow_mul_natCast (log_nonneg hn)]
  norm_num

/-- A dyadic forest of width W comparable to √n / grain(n).
The loose n^(1/4) lower bound is only for comparing logarithms. -/
theorem launch_bracket (h₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ h : ℕ, h₀ ≤ h ∧
      (2:ℝ)^h * grain n ≤ √n ∧ √n ≤ 2*(2:ℝ)^h * grain n ∧
      1 ≤ log ((2:ℝ)^h) ∧ log ((2:ℝ)^h) ≤ log n ∧ log n ≤ 4 * log ((2:ℝ)^h) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have he := (isLittleO_log_rpow_rpow_atTop (3/4:ℝ)
    (by norm_num : (0:ℝ) < 1/4)).bound (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,ht.eventually_ge_atTop 4,
    hq.eventually_ge_atTop ((2:ℝ)^h₀),grain_grows.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n hn hlog hlarge hg hn'
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn₀ := zero_lt_one.trans_le hn₁
  have hg' := zero_lt_one.trans_le hg
  let q := (n:ℝ)^(1/4:ℝ)
  have hq₀ : 0 < q := by unfold q; positivity
  have hqq : q*q = √n := by
    unfold q
    rw [← rpow_add hn₀,sqrt_eq_rpow,show (1:ℝ)/4+1/4 = 1/2 by norm_num]
  have hsmall : grain n ≤ 1/2 * q := by
    simpa only [grain,q,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn₀.le (1/4:ℝ)),
      abs_of_nonneg (Real.rpow_nonneg (log_nonneg hn₁) (3/4:ℝ))] using hn
  have hbig : 2*q ≤ √n / grain n := by
    rw [le_div_iff₀ hg',← hqq]
    nlinarith [mul_le_mul_of_nonneg_left hsmall hq₀.le]
  have hlarge' : (2:ℝ)^h₀ ≤ q := hlarge
  have hq₁ : 1 ≤ q := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hlarge'
  obtain ⟨h,hl,hu⟩ := exists_nat_pow_near
    (show 1 ≤ √n / grain n by linarith) (by norm_num : (1:ℝ) < 2)
  rw [pow_succ] at hu
  have h₁ : q ≤ (2:ℝ)^h := by linarith
  have h₂ := (le_div_iff₀ hg').mp hl
  have h₃ : (2:ℝ)^h ≤ n := by
    have hu' := mul_le_mul_of_nonneg_left hg
      (show 0 ≤ (2:ℝ)^h by positivity)
    have hs : √n ≤ (n:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hn₀.le,by nlinarith⟩
    linarith
  have h₄ := log_le_log hq₀ h₁
  unfold q at h₄
  rw [log_rpow hn₀] at h₄
  refine ⟨h,(pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hlarge'.trans h₁),
    h₂,?_,by linarith,log_le_log (by positivity) h₃,by linarith⟩
  have := (div_lt_iff₀ hg').mp hu
  linarith

theorem launch_size {n h : ℕ} (hn : 1 ≤ (n:ℝ)) (hg : 1 ≤ grain n)
    (hl : (2:ℝ)^h * grain n ≤ √n) (hu : √n ≤ 2*(2:ℝ)^h * grain n)
    (ha : 1 ≤ log ((2:ℝ)^h)) (hb : log ((2:ℝ)^h) ≤ log n)
    (hc : log n ≤ 4 * log ((2:ℝ)^h)) :
    ∃ B : ℕ, 2 ≤ B ∧ 2 * (log ((2:ℝ)^h)) ^ (3/2:ℝ) ≤ B ∧
      (B:ℝ) ≤ 4 * (log ((2:ℝ)^h)) ^ (3/2:ℝ) ∧
      (B:ℝ) ≤ 4 * grain n ^ 2 ∧ goal n ≤ lossFactor * ((2:ℝ)^h*B) ∧
      (2:ℝ)^h*B ≤ 4 * goal n := by
  let z := (log ((2:ℝ)^h)) ^ (3/2:ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow ha (by norm_num)
  let B := ⌈2*z⌉₊
  have hB : 2*z ≤ B := Nat.le_ceil _
  have hB' : (B:ℝ) ≤ 4*z := by
    have hh : (B:ℝ) < 2*z+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h₀ : 0 ≤ log ((2:ℝ)^h) := by linarith
  have hz' : z ≤ grain n ^ 2 := by
    rw [grain_sq hn]
    exact rpow_le_rpow h₀ hb (by norm_num)
  have hG : grain n ^ 2 ≤ lossFactor*z := by
    have hh := rpow_le_rpow (log_nonneg hn) hc (by norm_num : (0:ℝ) ≤ 3/2)
    rw [mul_rpow (by norm_num) h₀] at hh
    rw [grain_sq hn]
    exact hh
  have hB₂ : 2 ≤ B := by exact_mod_cast (show (2:ℝ) ≤ B by linarith)
  have hB₃ : (B:ℝ) ≤ 4 * grain n ^ 2 := by linarith
  have hg' : 0 ≤ grain n := by linarith
  refine ⟨B,hB₂,hB,hB',hB₃,?_,?_⟩
  · calc
      goal n ≤ 2*(2:ℝ)^h * grain n * grain n := mul_le_mul_of_nonneg_right hu hg'
      _ = 2*(2:ℝ)^h * grain n ^ 2 := by ring
      _ ≤ 2*(2:ℝ)^h * (lossFactor*z) := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = lossFactor * ((2:ℝ)^h*(2*z)) := by ring
      _ ≤ lossFactor * ((2:ℝ)^h*B) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hB (by positivity)) lossFactor_pos.le
  · calc
      _ ≤ (2:ℝ)^h * (4 * grain n ^ 2) := mul_le_mul_of_nonneg_left hB₃ (by positivity)
      _ = 4*((2:ℝ)^h * grain n * grain n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hg') (by norm_num)

end
end KiwiLean.P5a.Crossing.Dual.Launch