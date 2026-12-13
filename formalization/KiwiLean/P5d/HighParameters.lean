import Mathlib

/-! Explicit integer parameters for the high-dimensional block
estimate. No limiting or probabilistic input is needed here. -/
namespace KiwiLean.P5d.High
open Real
noncomputable section

structure Admissible (d A B L D p : ℕ) (a β : ℝ) : Prop where
  dim : 2 ≤ d
  moment : 0 < p
  base : 1 < D
  factor : B = A*D
  room : d*(2*L+1) ≤ A
  length : (24*d^4)^2 ≤ L
  nonneg : 0 ≤ a
  beta : 3 ≤ (2:ℝ)^d * β
  bad : B*(4*(d:ℝ)*exp (1/2-(d:ℝ)^3)) + ((B:ℝ)^2*β)^d ≤ a^2
  small : 7*a*(24*(p:ℝ)*B)^p ≤ B
  good : (2:ℝ)^p*(B:ℝ)^4*β ≤ 1/2

variable {d b k m : ℕ}

private theorem exp_bad (hd : 2 ≤ d) :
    exp (1/2-(d:ℝ)^3) ≤ 1/(2:ℝ)^(d^2) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have he : (2:ℝ)^(d^2) = exp (((d^2:ℕ):ℝ)*log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  rw [he,← exp_add,exp_le_one_iff]
  have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : (2:ℝ) ≤ d := by exact_mod_cast hd
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_right hp (sq_nonneg (d:ℝ))]

private theorem budget (hd : 8*b+64 ≤ d) :
    1 + (2*b+2)*d + d*(2*b+8)*2 ≤ d^2 := by
  nlinarith [Nat.mul_le_mul_right d hd]

private theorem bad_budget (hd : 8*b+64 ≤ d) (hb : d ≤ (2:ℕ)^b) :
    (2:ℝ)^b * (4*(d:ℝ)*exp (1/2-(d:ℝ)^3)) +
      (((2:ℝ)^b)^2*(3/(2:ℝ)^d))^d ≤ (1/(2:ℝ)^(d*(2*b+8)))^2 := by
  have hp : 2 ≤ d := by omega
  have h₁ : (2:ℝ)^b * (4*(d:ℝ)*exp (1/2-(d:ℝ)^3)) ≤
      (2:ℝ)^((2*b+2)*d)/(2:ℝ)^(d^2) := by
    calc
      _ ≤ (2:ℝ)^b * (4*(2:ℝ)^b*(1/(2:ℝ)^(d^2))) := by
        have hcast : (d:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hb
        gcongr
        exact exp_bad hp
      _ = (2:ℝ)^(2*b+2)/(2:ℝ)^(d^2) := by
        rw [pow_add,mul_comm 2 b,pow_mul]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (Nat.le_mul_of_pos_right _ (by omega : 0 < d))) (by positivity)
  have h₂ : (((2:ℝ)^b)^2*(3/(2:ℝ)^d))^d ≤ (2:ℝ)^((2*b+2)*d)/(2:ℝ)^(d^2) := by
    calc
      _ ≤ (((2:ℝ)^b)^2*(4/(2:ℝ)^d))^d := by gcongr; norm_num
      _ = _ := by
        rw [show d^2 = d*d by ring,pow_mul (2:ℝ) (2*b+2) d,pow_mul (2:ℝ) d d,← div_pow]
        congr 1
        rw [pow_add,mul_comm 2 b,pow_mul]
        ring
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul,← mul_div_assoc,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_mul]
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (budget hd)
  rw [pow_add,pow_add,pow_one] at hh
  exact hh

private theorem small_budget {p : ℕ} (hp : p ≤ d) (hd : 2 ≤ d) (hb : d ≤ (2:ℕ)^b) :
    7*(1/(2:ℝ)^(d*(2*b+8))) * (24*(p:ℝ)*(2:ℝ)^b)^p ≤ (2:ℝ)^b := by
  have hl : (p:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hp.trans hb
  have ht : 24*(p:ℝ)*(2:ℝ)^b ≤ (2:ℝ)^(2*b+5) := by
    calc
      _ ≤ 32*(2:ℝ)^b*(2:ℝ)^b := by gcongr; norm_num
      _ = _ := by rw [pow_add,mul_comm 2 b,pow_mul]; ring
  have he : (24*(p:ℝ)*(2:ℝ)^b)^p ≤ (2:ℝ)^((2*b+5)*d) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ht p).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hp)
  refine le_trans ?_ (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^b)
  rw [mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  refine (mul_le_mul (by norm_num : (7:ℝ) ≤ 2^3) he (by positivity) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

private theorem good_budget (hd : 8*b+64 ≤ d) :
    (2:ℝ)^(d-(4*b+3)) * ((2:ℝ)^b)^4 * (3/(2:ℝ)^d) ≤ 1/2 := by
  rw [← pow_mul,← pow_add,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (by norm_num : (3:ℝ)*2 ≤ 2^3) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem room_budget (hd : 2 ≤ d) (hk : d ≤ (2:ℕ)^k) :
    d*(2*(24*d^4)^2+1) ≤ 2^(11+9*k) := by
  have h₁ : 1 ≤ d^8 := one_le_pow₀ (by omega : 1 ≤ d)
  calc
    _ ≤ d*(2*(24*d^4)^2+d^8) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h₁ _)
    _ = 1153*d^9 := by ring
    _ ≤ 2^11 * (2^k)^9 := by gcongr; decide
    _ = _ := by rw [pow_add,mul_comm 9 k,pow_mul]

def padding (d : ℕ) := 11+9*Nat.clog 2 d

theorem admissible_parameters (hd : 2 ≤ d) (hm : 0 < m)
    (hb : b = padding d + m) (hs : 8*b+64 ≤ d) :
    Admissible d (2^(padding d)) (2^b) ((24*d^4)^2) (2^m) (d-(4*b+3))
      (1/(2:ℝ)^(d*(2*b+8))) (3/(2:ℝ)^d) := by
  have hk := Nat.le_pow_clog (by decide : 1 < 2) d
  have hf : d ≤ (2:ℕ)^b :=
    hk.trans (Nat.pow_le_pow_right (by decide) (by unfold padding at hb; omega))
  refine ⟨hd,by omega,one_lt_pow₀ (by decide) hm.ne',by rw [hb,pow_add],
    room_budget hd hk,le_rfl,by positivity,?_,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by positivity)]
  · push_cast
    exact bad_budget hs hf
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact small_budget (Nat.sub_le _ _) hd hf
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact good_budget hs

#print axioms admissible_parameters
end
end KiwiLean.P5d.High
