import KiwiLean.S0009.Tilt
import KiwiLean.S0009.Pass
import KiwiLean.S0009.Duration

/-! Exact one-point hitting probabilities under geometric killing
and under upward drift. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

namespace Coin

lemma up_quad (P : Coin) :
    P.law.real (pass 1) = P.up + P.down * (P.law.real (pass 1))^2 := by
  nth_rw 1 [P.split_real (pass_stop _) (fun q => one_ne_zero q.1.symm)]
  rw [pass_cons (by decide : (1:ℤ) ≠ 0),
    pass_cons (by decide : (1:ℤ) ≠ 0),show (1:ℤ)-step true=0 by decide,
    show (1:ℤ)-step false = 1+1 by decide,pass_zero,pass_add (Or.inl ⟨le_of_lt zero_lt_one,
      le_of_lt zero_lt_one⟩),P.join_real (pass_stop _),sq]
  simp [measureReal_def]

lemma down_quad (P : Coin) :
    P.law.real (pass (-1)) = P.up * (P.law.real (pass (-1)))^2 + P.down := by
  nth_rw 1 [P.split_real (pass_stop _) (fun q => (by decide : (-1:ℤ) ≠ 0) q.1.symm)]
  rw [pass_cons (by decide : (-1:ℤ) ≠ 0),pass_cons (by decide : (-1:ℤ) ≠ 0),
    show (-1:ℤ)-step true = -1 + -1 by decide,
    show (-1:ℤ)-step false = 0 by decide,pass_zero,pass_add
      (Or.inr ⟨(by decide : (-1:ℤ) ≤ 0),(by decide : (-1:ℤ) ≤ 0)⟩),
    P.join_real (pass_stop _),sq]
  simp [measureReal_def]

end Coin

namespace Tilt
variable (V : Tilt)

lemma root {x : ℝ} (h : x ≤ 1) (e : x = V.r/(1+V.r^2) + V.r/(1+V.r^2) * x^2) :
    x = V.r := by
  have E : (x-V.r)*(1-V.r*x)=0 := by field_simp at e; linarith
  have N : V.r*x ≤ V.r := mul_le_of_le_one_right V.rp.le h
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (sub_pos.mpr (N.trans_lt V.ru)).ne')

lemma up : V.killed.law.real (pass 1) = V.r :=
  V.root (V.killed.stop_real (pass_stop _)) (Coin.up_quad _)

lemma down : V.killed.law.real (pass (-1)) = V.r := by
  apply V.root (V.killed.stop_real (pass_stop _))
  rw [add_comm]
  exact Coin.down_quad _

lemma killed_pass_nat (n : ℕ) :
    V.killed.law.real (pass n) = V.r^n := by
  induction n with
  | zero => simp [measureReal_def]
  | succ n ih =>
    rw [Nat.cast_succ,pass_add (Or.inl ⟨Int.natCast_nonneg _,zero_le_one⟩),
      Coin.join_real _ (pass_stop _),ih,V.up,pow_succ]

lemma killed_pass_neg (n : ℕ) :
    V.killed.law.real (pass (-↑n)) = V.r^n := by
  induction n with
  | zero => simp [measureReal_def]
  | succ n ih =>
    rw [Nat.cast_succ,neg_add,pass_add (Or.inr ⟨neg_nonpos.mpr (Int.natCast_nonneg _),
      neg_nonpos.mpr zero_le_one⟩),Coin.join_real _ (pass_stop _),ih,V.down,pow_succ]

lemma killed_pass (z : ℤ) :
    V.killed.law.real (pass z) = V.r^z.natAbs := by
  rcases le_total 0 z with p|p
  · rw [←V.killed_pass_nat,Int.natCast_natAbs,abs_of_nonneg p]
  rw [←V.killed_pass_neg,Int.natCast_natAbs,abs_of_nonpos p,neg_neg]

lemma drift_pass (n : ℕ) : V.drift.law.real (pass n) = 1 := by
  have H := V.killed_pass_nat n
  rw [V.law_real (z := n) (fun _ hw => hw.1),zpow_natCast] at H
  exact (mul_left_cancel₀ (pow_pos V.rp n).ne') (H.trans (mul_one _).symm)

lemma drift_pass_neg (n : ℕ) : V.drift.law.real (pass (-↑n)) = V.r^(2*n) := by
  have H := V.killed_pass_neg n
  rw [V.law_real (z := -↑n) (fun _ hw => hw.1),zpow_neg,zpow_natCast,
    inv_mul_eq_div,div_eq_iff (pow_pos V.rp n).ne'] at H
  rw [H,←pow_add,two_mul]

end Tilt
end KiwiLean.S0009
