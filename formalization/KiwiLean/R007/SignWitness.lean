import KiwiLean.R007.ForwardCuts

/-! # A one-sided test from the second and fourth Rademacher moments -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset
open scoped Classical

def bitSum {d : ℕ} (a : Fin d → ℝ) (b : Fin d → Bool) : ℝ :=
  ∑ i, if b i then a i else -a i

theorem bit_moments {d : ℕ} (a : Fin d → ℝ) :
    (∑ b, bitSum a b ^ 2) = 2^d * ∑ i, a i^2 ∧
    (∑ b, bitSum a b ^ 4) ≤ 2^d * (3*(∑ i, a i^2)^2) := by
  induction d with
  | zero => simp [bitSum]
  | succ d ih =>
    let t (i : Fin d) := a i.succ
    obtain ⟨h2,h4⟩ := ih t
    have H (p : ℕ) :
        (∑ b, bitSum a b ^ p) =
          ∑ b, ((a 0 + bitSum t b)^p + (-a 0 + bitSum t b)^p) := by
      rw [← (splitBits d).symm.sum_comp (fun b => bitSum a b ^ p),
        Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
      simp [splitBits,bitSum,Fin.sum_univ_succ,t]
      rfl
    have hcard : (Fintype.card (Fin d → Bool) : ℝ) = 2^d := by simp
    rw [H,H,Fin.sum_univ_succ]
    constructor
    · simp_rw [show ∀ x : ℝ, (a 0+x)^2+(-a 0+x)^2 = 2*(a 0)^2 + 2*x^2 by intro x; ring]
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hcard,← mul_sum,h2]
      unfold t
      ring
    · simp_rw [show ∀ x : ℝ, (a 0+x)^4+(-a 0+x)^4 =
          2*(a 0)^4 + 12*(a 0)^2*x^2 + 2*x^4 by intro x; ring]
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hcard,
        ← mul_sum,← mul_sum,h2]
      dsimp [t] at *
      have hpos : 0 ≤ 4 * (2:ℝ)^d * a 0 ^ 4 := by positivity
      linear_combination 2 * h4 + hpos

def yes (P : Prop) : ℝ := if P then 1 else 0
theorem yes_true {P : Prop} (h : P) : yes P = 1 := ite_eq_left h
theorem yes_false {P : Prop} (h : ¬P) : yes P = 0 := ite_eq_right h
theorem yes_nonneg (P : Prop) : 0 ≤ yes P := by unfold yes; split <;> norm_num
theorem yes_le_one (P : Prop) : yes P ≤ 1 := by unfold yes; split <;> norm_num
theorem yes_mono {P Q : Prop} (h : P → Q) : yes P ≤ yes Q := by
  by_cases hp : P
  · rw [yes_true hp,yes_true (h hp)]
  rw [yes_false hp]
  exact yes_nonneg _

theorem bit_pass {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hl : 0 < L)
    (he : 2*L^2 ≤ ∑ i, a i ^ 2) :
    (∑ b, yes (-L ≤ bitSum a b)) ≤ 23 / 24 * 2^d := by
  let V := ∑ i, a i ^ 2
  have hp : 0 < V := lt_of_lt_of_le (by positivity : 0 < 2*L^2) he
  let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
    ⟨fun b i => !(b i), fun b i => !(b i), by simp [Function.LeftInverse],
      by simp [Function.RightInverse,Function.LeftInverse]⟩
  have hf (b : Fin d → Bool) : bitSum a (flip b) = -bitSum a b := by
    rw [bitSum,bitSum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    cases h : b i <;> simp [flip,h]
  let f (b : Fin d → Bool) := yes (-L ≤ bitSum a b)
  have aux (b) : 36*V^2*(f b + f (flip b)) ≤
      78*V^2 - 12*V*(bitSum a b)^2 + (bitSum a b)^4 := by
    unfold f
    rw [hf]
    change 2*L^2 ≤ V at he
    by_cases h : -L ≤ bitSum a b ∧ -L ≤ -bitSum a b
    · rw [yes_true h.1,yes_true h.2]
      have h' : (bitSum a b)^2 ≤ L^2 := by nlinarith [h.1,h.2]
      nlinarith only [mul_nonneg hp.le (show 0 ≤ V-2*(bitSum a b)^2 by linarith),
        pow_nonneg (sq_nonneg (bitSum a b)) 2]
    have hj : yes (-L ≤ bitSum a b) + yes (-L ≤ -bitSum a b) ≤ 1 := by
      by_cases h' : -L ≤ bitSum a b
      · rw [yes_true h',yes_false (fun g => h ⟨h',g⟩),add_zero]
      rw [yes_false h',zero_add]
      exact yes_le_one _
    nlinarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg V),
      sq_nonneg ((bitSum a b)^2 - 6*V),sq_nonneg V]
  have hs := sum_le_sum (s:=univ) (fun b _ => aux b)
  obtain ⟨h2,h4⟩ := bit_moments a
  rw [← mul_sum,sum_add_distrib,Equiv.sum_comp flip f,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,h2,
    show (Fintype.card (Fin d → Bool) : ℝ) = 2^d by simp] at hs
  change (∑ b, f b) ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  unfold V at *
  linear_combination hs / 72 + h4 / 72

#print axioms bit_pass
end KiwiLean.R007.Switch
