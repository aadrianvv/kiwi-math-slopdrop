import KiwiLean.R007.WindowIteration
import KiwiLean.R007.RobustCount

/-! # A quantitative upper bound using sparse conjugate cuts -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT
open scoped Classical

theorem survives_count (n : ℕ) :
    testCount (@survives n) = (conjugateProbability n).toReal * totalCount n := by
  let P (u : atArea n) := gapTests (fun _ => 0) u.val
  have he (b : Bits n.sqrt) :
      (∑ u : atArea n, yes (survives u b)) = (Nat.card {u : atArea n // P u}:ℝ) := by
    change (∑ u, yes (P (shuffle b u))) = _
    rw [Equiv.sum_comp (shuffle b) (fun u => yes (P u)),Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    simp [yes]
  rw [conjugate_conditional_probability (originalTilt n),conditional_cuts,testCount,sum_comm]
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul,totalCount,← mul_assoc,div_mul_cancel₀ _ (partCount_pos n).ne',
    show (Fintype.card (Bits n.sqrt):ℝ) = 2^n.sqrt by simp [Bits],mul_comm]

def sparseCost (C : ℝ) := 3*C*exp 2 + 16*layerSum*C
theorem sparseCost_nonneg {C : ℝ} (hc : 0 < C) : 0 ≤ sparseCost C := by
  have h := layerSum_nonneg
  unfold sparseCost
  positivity

theorem sparse_cuts {C : ℝ} {n J : ℕ} (hc : 0 < C) (h : PriceAt n C) (hj : 0 < J)
    (m : ℕ) (hd : reach J m ≤ n.sqrt)
    (ht : ((2*reach J m+1+(reach J m+1)*J:ℕ):ℝ) ≤ temperature n) :
    (J:ℝ) * (conjugateProbability n).toReal ≤ J*(23/24:ℝ)^m + m*sparseCost C := by
  obtain ⟨E,_,hp,hm⟩ := window_tests hc h hj m hd ht
  have hu : testCount (@survives n) ≤ testCount E +
      testCount (n:=n) (fun u b => survives u b ∧ ¬E u b) := by
    unfold testCount
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro u _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro b _
    by_cases h' : E u b
    · rw [yes_true h']
      exact (yes_le_one _).trans (le_add_of_nonneg_right (yes_nonneg _))
    rw [yes_false h',zero_add]
    exact yes_mono (fun g => ⟨g,h'⟩)
  rw [survives_count] at hu
  apply le_of_mul_le_mul_right _ (totalCount_pos n)
  unfold sparseCost
  linear_combination (J:ℝ)*hu + hp + hm

theorem sparse_geometric {C : ℝ} {n : ℕ} (hc : 0 < C) (h : PriceAt n C)
    (m : ℕ) (hd : reach (4^m) m ≤ n.sqrt)
    (ht : ((2*reach (4^m) m+1+(reach (4^m) m+1)*4^m:ℕ):ℝ) ≤ temperature n) :
    (conjugateProbability n).toReal ≤ (1+sparseCost C) * (23/24:ℝ)^m := by
  have hu := sparse_cuts hc h (show 0 < (4:ℕ)^m by positivity) m hd ht
  push_cast at hu
  have hm : (m:ℝ) ≤ (4:ℝ)^m * (23/24:ℝ)^m := by
    rw [← mul_pow]
    have he := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) m
    exact (show (m:ℝ) ≤ 1 + m*1 by linarith).trans (he.trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^m by positivity)
  linear_combination hu + mul_le_mul_of_nonneg_right hm (sparseCost_nonneg hc)

theorem sparse_budget {m : ℕ} (hm : 0 < m) :
    2*reach (4^m) m+1+(reach (4^m) m+1)*4^m ≤ 2^(20*m^2) := by
  have h4 : 4^m = (2:ℕ)^(2*m) := by rw [pow_mul]; norm_num
  have h5 : (4^m)^3+1 ≤ (2:ℕ)^(7*m) := by
    calc
      _ ≤ (4^m)^3 * 2 := by have : 0 < (4^m)^3 := (by positivity); omega
      _ = 2^(2*m*3+1) := by rw [pow_succ 2 (2*m*3),pow_mul 2 (2*m) 3,h4]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have he : reach (4^m) m + 1 ≤ 2^(14*m^2) := by
    unfold reach
    rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by omega)),
      show 14*m^2 = (7*m)*(2*m) by ring,pow_mul 2 (7*m) (2*m)]
    exact Nat.pow_le_pow_left h5 _
  have hf : 2+4^m ≤ (2:ℕ)^(4*m) := by
    have hh : 2 ≤ 4^m := by rw [h4]; exact Nat.le_self_pow (by omega) _
    calc
      _ ≤ 4^m * 2 := by omega
      _ = 2^(2*m+1) := by rw [h4,pow_succ]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  apply le_trans _ ((Nat.mul_le_mul he hf).trans ?_)
  · nlinarith
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by nlinarith)

#print axioms sparse_geometric
#print axioms sparse_budget
end KiwiLean.R007.Switch
