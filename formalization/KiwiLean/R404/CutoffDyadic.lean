import KiwiLean.R404.ShellStep
import KiwiLean.R404.ShellIteration
import KiwiLean.R404.Dec23GPSContinuousScales

/-! # The unmarked estimate for the signed cutoff

Leave a free hole of radius s. Beyond it, the two open and two
closed arms are paid for on the shell from s+1 to t. The full
5/4 bound on that shell works uniformly for every dyadic row. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal
open Set MeasureTheory Filter KiwiLean.R398.Arm ArmMenger Switch Shore GPSScale

def neutral (s t : ℕ) := phaseEvent 2 0 (s+1) t

theorem neutral_price {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∃ A : ℝ, 1 ≤ A ∧ 25*alpha^8 ≤ A ∧ alpha^5 ≤ 2*A ∧ ∀ i j : ℕ, i+5 < j →
      (siteLaw critical).real (neutral (4*2^i) (2^(j-3))) ≤ A*(alpha^i/alpha^j) := by
  obtain ⟨K,k1,bound⟩ := shell_power (fun _ ep => shell_step dp order ep)
  let A := max 1 (max (25*alpha^8) (K*(64:ℝ)^(5/4:ℝ)))
  have coef : 25*alpha^8 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have pay : K*(64:ℝ)^(5/4:ℝ) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have ap := zero_lt_one.trans_le choices.1
  have cmp : alpha^5 ≤ alpha^8 := pow_le_pow_right₀ choices.1 (by decide)
  refine ⟨A,le_max_left _ _,coef,by linarith only [cmp,coef,pow_nonneg ap.le 8],?_⟩
  intro i j width
  have lt := Nat.pow_lt_pow_right (by decide : 1<2) (show i+2 < j-3 by omega)
  have sep : 4*2^i+1 ≤ 2^(j-3) := by
    rw [pow_add,mul_comm (2^i)] at lt
    exact lt
  have scale : (↑(4*2^i+1:ℕ):ℝ)/(↑(2^(j-3):ℕ):ℝ) ≤ 64*(((2:ℕ)^i:ℝ)/((2:ℕ)^j:ℝ)) := by
    have eq : ((2:ℕ)^j:ℝ) = ((2:ℕ)^(j-3):ℝ)*8 := by
      conv_lhs => rw [show j=(j-3)+3 by omega,pow_add]
      push_cast;ring
    rw [eq]
    push_cast
    field_simp
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)]
  apply (bound 0 _ _ (by omega) sep).trans
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) scale (by norm_num))
    (zero_le_one.trans k1)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.div_rpow (by positivity) (by positivity),
    ← dyadic_rpow,← dyadic_rpow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right pay (by positivity)

#print axioms neutral_price
end KiwiLean.R404.Triangular.GPSLocal
