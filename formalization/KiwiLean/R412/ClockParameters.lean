import KiwiLean.R412.ClockLevel

/-!
# R412: the exact §5 parameters

The scale separation for the carrier hierarchy follows from the
manuscript radix B. The local inequalities and the total path slack
use only 1 ≤ b ≤ M and the number of levels at most M.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Bump.Parameters
open Threshold

def alpha (M : ℕ) : ℝ := 1/(100*M)
def lam (M : ℕ) (b : ℝ) := alpha M/(100000*b)
def theta (M : ℕ) (b : ℝ) := lam M b/(1000*b^2*M)
def width (M : ℕ) (b s : ℝ) := clockV s (lam M b) b
def small (M : ℕ) (b s : ℝ) := width M b s/(100*M)
def pad (M : ℕ) (b s : ℝ) := small M b s/(8*M)
def radix (M : ℕ) : ℝ := (100000000*M)^12

variable {M : ℕ} {b s : ℝ}

theorem theta_eq (hm : 0 < M) (hb : 1 ≤ b) :
    theta M b = 1/(10000000000*(M:ℝ)^2*b^3) := by
  have hp := zero_lt_one.trans_le hb
  unfold theta lam alpha
  field_simp; ring

theorem small_eq (hm : 0 < M) (hb : 1 ≤ b) (s : ℝ) :
    small M b s = s/(1000000000000*(M:ℝ)^2*b^3) := by
  have hp := zero_lt_one.trans_le hb
  unfold small width clockV lam alpha
  field_simp; ring

theorem local_scales (hm : 0 < M) (hb : 1 ≤ b) (hs : 0 < s) :
    Scales M s (alpha M) (theta M b) (width M b s) (small M b s) := by
  have hp := zero_lt_one.trans_le hb
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  have ha : 0 < alpha M := by unfold alpha; positivity
  have hl : 0 < lam M b := by unfold lam; positivity
  have hv : 0 < width M b s := by unfold width clockV; positivity
  have ht : 0 < theta M b := by unfold theta; positivity
  have hu : 0 < small M b s := by unfold small; positivity
  have h₃ : 1 ≤ b^3 := one_le_pow₀ hb
  have h₁ : 1 ≤ (M:ℝ)^2*b^3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) h₃
  have hw : theta M b ≤ (alpha M / 2)/(8*M) := by
    rw [theta_eq hm hb]
    unfold alpha
    field_simp
    linarith
  refine ⟨hs,ha,ht,hv,hu,hw,?_,?_,?_,?_,?_⟩
  · apply hw.trans
    field_simp
    nlinarith
  · unfold small
    apply div_le_self hv.le
    linarith
  · unfold small
    exact div_le_div_of_nonneg_left hv.le (by positivity) (by linarith)
  · rw [small_eq hm hb,theta_eq hm hb]
    field_simp
    linarith
  · rw [small_eq hm hb]
    exact div_le_self hs.le (by linarith)

theorem pad_ten (hm : 0 < M) (hb : 1 ≤ b) (hb' : b ≤ M) (hs : 0 ≤ s) :
    10*s ≤ pad M b (radix M * s) := by
  have hp := zero_lt_one.trans_le hb
  have hM : (1:ℝ) ≤ M := hb.trans hb'
  have he : 80000000000000 * (M:ℝ)^3 * b^3 ≤ radix M := by
    unfold radix
    rw [mul_pow,mul_assoc]
    have hc : (M:ℝ)^3 * b^3 ≤ (M:ℝ)^12 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hb' 3) (by positivity : 0 ≤ (M:ℝ)^3)).trans
        (by rw [← pow_add]; exact pow_le_pow_right₀ hM (by decide))
    exact mul_le_mul (by norm_num) hc (by positivity) (by positivity)
  unfold pad
  rw [small_eq hm hb,div_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact le_trans (le_of_eq (show 10*s*(1000000000000*(M:ℝ)^2*b^3*(8*M)) =
    80000000000000*(M:ℝ)^3*b^3*s by ring)) (mul_le_mul_of_nonneg_right he hs)

theorem slack (hm : 0 < M) {j : ℕ} (hj : j+1 ≤ M) :
    1/8 + (j+1:ℝ)*alpha M < 1/4 := by
  have he : (j:ℝ)+1 ≤ M := by exact_mod_cast hj
  unfold alpha
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) j]

end KiwiLean.R412.Bump.Parameters
