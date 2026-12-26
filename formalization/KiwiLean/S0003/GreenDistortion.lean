import KiwiLean.S0003.GreenMixture

/-! Transport inequality (1) through a near-isometry of one group,
and bound interactions of different groups at distance at least D/2. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real

variable {β : ℕ} {a t δ x κ G D H : ℝ}

def loss (β : ℕ) : ℝ := 2^β + (β:ℝ) * 2^(β-1)

lemma distortion (small : δ ≤ 1) (p : 0 < t) (angle : |t-1| ≤ δ)
    (value : |x-1| ≤ δ) (β : ℕ) :
    |x*t^β - 1| ≤ loss β * δ := by
  have B : |t| ≤ 2 := by rw [abs_of_pos p]; linarith [(abs_le.mp angle).2]
  have N := (abs_nonneg _).trans angle
  have J : |t^β - 1| ≤ δ * β * 2^(β-1) := by
    have e : |t^β - (1:ℝ)^β| ≤ |t-1| * β * max |t| |(1:ℝ)| ^ (β-1) :=
      abs_pow_sub_pow_le t 1 β
    rw [one_pow,abs_one] at e
    apply e.trans
    have q := max_le B (show (1:ℝ) ≤ 2 by norm_num)
    gcongr
  rw [show x*t^β - 1 = (x-1)*t^β + (t^β-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow]
  apply (add_le_add (mul_le_mul value (pow_le_pow_left₀ (abs_nonneg _) B β)
    (by positivity) N) J).trans
  unfold loss
  exact le_of_eq (by ring)

theorem local_kernel (ap : 0 < a) (tp : 0 < t) (kp : 0 < κ)
    (small : δ ≤ 1) (chart : |t/a - 1| ≤ δ)
    (localBound : |G * (κ*a^β) - 1| ≤ δ) :
    |G - 1 / (κ*t^β)| ≤ loss β * δ * (1 / (κ*t^β)) := by
  have B := distortion small (div_pos tp ap) chart localBound β
  rw [div_pow,show G*(κ*a^β)*(t^β/a^β) = G*(κ*t^β) by field_simp] at B
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < κ*t^β),
    ← abs_of_pos (by positivity : 0 < κ*t^β),← abs_mul,abs_of_pos (by positivity : 0 < κ*t^β),
    sub_mul,div_mul_cancel₀ _ (by positivity : κ*t^β ≠ 0)]
  exact B

theorem cross_kernel (dp : 0 < D) (small : D ≤ 1) (hp : 0 ≤ H)
    (apart : D/2 ≤ a) (global : |G| ≤ H*(1+1/a^β)) :
    |G| ≤ H*(1+2^β)/D^β := by
  apply global.trans
  rw [mul_div_assoc,add_div]
  apply mul_le_mul_of_nonneg_left _ hp
  apply add_le_add
  · rw [le_div_iff₀ (by positivity : 0 < D^β),one_mul]
    exact pow_le_one₀ dp.le small
  rw [← one_div_div (D^β) ((2:ℝ)^β),← div_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) apart β)

end KiwiLean.S0003.Green
