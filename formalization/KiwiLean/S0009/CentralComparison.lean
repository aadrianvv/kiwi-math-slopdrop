import KiwiLean.S0009.Adjacent

/-! Endpoint comparisons accumulated across a central window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Coin.Regular
variable {P : Coin} {θ : ℝ} (R : P.Regular θ) {n : ℕ} (p : 128 ≤ √n)
include R p

lemma backward_n (z : ℤ) (i : ℕ) (h : n*θ-10*√n ≤ (z:ℝ)-2*i) :
    P.endpoint n z ≤ exp (i*(768/√n)) * P.endpoint n (z-2*i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast at h ⊢
    have H := R.backward p (z := z-2*i) (by push_cast;linarith)
    apply (ih (by linarith)).trans
    apply (mul_le_mul_of_nonneg_left H (exp_pos _).le).trans
    rw [←mul_assoc,←exp_add,show z-2*i-2=z-2*(↑i+1) by ring,add_mul,one_mul]

lemma forward_n (z : ℤ) (i : ℕ) (h : (z:ℝ)+2*i ≤ n*θ+10*√n) :
    P.endpoint n z ≤ exp (i*(768/√n)) * P.endpoint n (z+2*i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast at h ⊢
    have H := R.forward p (z := z+2*i) (by push_cast;linarith)
    apply (ih (by linarith)).trans
    apply (mul_le_mul_of_nonneg_left H (exp_pos _).le).trans
    rw [←mul_assoc,←exp_add,show z+2*i+2=z+2*(↑i+1) by ring,add_mul,one_mul]

lemma compare {z w : ℤ} (q : z%2 = w%2)
    (a : |(z:ℝ)-n*θ| ≤ 8*√n) (b : |(w:ℝ)-n*θ| ≤ 8*√n) :
    P.endpoint n z ≤ exp 6144 * P.endpoint n w := by
  obtain ⟨l,u⟩ := abs_le.mp a
  obtain ⟨L,U⟩ := abs_le.mp b
  have K : 0 < √n := by linarith
  have G (i : ℕ) (h : (i:ℝ) ≤ 8*√n) :
      exp (i*(768/√n))*P.endpoint n w ≤ exp 6144 * P.endpoint n w := by
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (P.endpoint_nn _ _)
    rw [←mul_div_assoc,div_le_iff₀ K]
    linarith
  rcases le_total z w with f|f
  · let i := ((w-z)/2).toNat
    have E : z+2*i = w := by unfold i;omega
    have F : (z:ℝ)+2*i = w := by exact_mod_cast E
    have H := R.forward_n p z i (by linarith)
    rw [E] at H
    exact H.trans (G _ (by linarith))
  let i := ((z-w)/2).toNat
  have E : z-2*i = w := by unfold i;omega
  have F : (z:ℝ)-2*i = w := by exact_mod_cast E
  have H := R.backward_n p z i (by linarith)
  rw [E] at H
  exact H.trans (G _ (by linarith))

end Coin.Regular
end KiwiLean.S0009
