import KiwiLean.R007.TwinSteps
import KiwiLean.R007.GraphicalUpper

/-! # Exact-area sparse cuts for two independent partitions -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Twin
open Finset Filter Real SideCLT
open scoped Classical

def volume (n : ℕ) := Probe.totalCount (partCount n ^ 2) (n.sqrt+n.sqrt)
theorem volume_pos (n : ℕ) : 0 < volume n :=
  mul_pos (sq_pos_of_pos (partCount_pos n)) (by positivity)

theorem ordered_count (n : ℕ) :
    Probe.testCount (fun u : Pair n => fun b => codeDominates (turn b u)) =
      (orderedProbability n).toReal * volume n := by
  have he (b : bits n) :
      (∑ u, yes (codeDominates (turn b u))) = (Nat.card (Ordered n):ℝ) := by
    change _ = (Nat.card {z : Pair n // codeDominates z}:ℝ)
    rw [Equiv.sum_comp (turn b) (fun u => yes (codeDominates u)),
      Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [yes]
  rw [ordered_fraction,Probe.testCount,sum_comm]
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul,volume,Probe.totalCount,← mul_assoc,
    div_mul_cancel₀ _ (sq_pos_of_pos (partCount_pos n)).ne',
    show (Fintype.card (bits n):ℝ) = 2^(n.sqrt+n.sqrt) by simp [bits,Bits],mul_comm]

theorem ordered_split {n J R : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (ht : ((2*R+1+(R+1)*J:ℕ):ℝ) ≤ temperature n) :
    (J:ℝ) * ((orderedProbability n).toReal * volume n) ≤
      (J:ℝ) * Probe.testCount (@valid n R) + 2*C*exp 2*volume n := by
  have hp := partCount_pos n
  let f (z : atArea n) := yes (z.val.d < R)
  have he (u : Pair n) (b : bits n) :
      yes (codeDominates (turn b u)) ≤ yes (valid R u b) + (f u.1 + f u.2) := by
    unfold f
    by_cases h' : long R u
    · exact (yes_mono (fun g => ⟨h',g⟩)).trans
        (le_add_of_nonneg_right (add_nonneg (yes_nonneg _) (yes_nonneg _)))
    apply (yes_le_one _).trans
    apply le_add_of_nonneg_of_le (yes_nonneg _)
    by_cases ha : u.1.val.d < R
    · rw [yes_true ha]
      exact le_add_of_nonneg_right (yes_nonneg _)
    rw [yes_true (show u.2.val.d < R from lt_of_not_ge (fun g => h' ⟨le_of_not_gt ha,g⟩))]
    exact le_add_of_nonneg_left (yes_nonneg _)
  have hs := sum_le_sum (s:=univ) (fun u _ => sum_le_sum (s:=univ) (fun b _ => he u b))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    show (Fintype.card (bits n):ℝ) = 2^(n.sqrt+n.sqrt) by simp [bits,Bits]] at hs
  rw [← ordered_count]
  apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg J)).trans
  rw [mul_add]
  apply add_le_add le_rfl
  have hu := short_side_count (k:=R) (J:=J) hc h (ht.trans (by linarith [temperature_pos n]))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,area_count_eq,volume,Probe.totalCount,f]
  linear_combination 2 * partCount n * (2:ℝ)^(n.sqrt+n.sqrt) * hu

theorem sparse_cuts {C : ℝ} {n J : ℕ} (hc : 0 < C) (h : PriceAt n C) (hj : 0 < J)
    (m : ℕ) (hd : reach J m ≤ n.sqrt)
    (ht : ((2*reach J m+1+(reach J m+1)*J:ℕ):ℝ) ≤ temperature n) :
    (J:ℝ) * (orderedProbability n).toReal ≤
      J*(23/24:ℝ)^m + m*sparseCost (2*C) + 2*C*exp 2 := by
  let R := reach J m
  obtain ⟨E,_,hp,hm⟩ := Probe.window_tests (by positivity) (controlled hc h) hj m hd ht
    (valid R) sign_condition
  have hu : Probe.testCount (@valid n R) ≤ Probe.testCount E +
      Probe.testCount (fun u b => valid R u b ∧ ¬E u b) := by
    unfold Probe.testCount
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
  have hs := ordered_split hc h ht
  apply le_of_mul_le_mul_right _ (volume_pos n)
  unfold sparseCost
  unfold volume at *
  linear_combination hs + (J:ℝ)*hu + hp + hm

def cost (C : ℝ) := 1+sparseCost (2*C)+2*C*exp 2
theorem cost_pos {C : ℝ} (hc : 0 < C) : 0 < cost C := by
  have hp := sparseCost_nonneg (show 0 < 2*C by positivity)
  unfold cost
  positivity

theorem sparse_geometric {C : ℝ} {n : ℕ} (hc : 0 < C) (h : PriceAt n C)
    (m : ℕ) (hd : reach (4^m) m ≤ n.sqrt)
    (ht : ((2*reach (4^m) m+1+(reach (4^m) m+1)*4^m:ℕ):ℝ) ≤ temperature n) :
    (orderedProbability n).toReal ≤ cost C * (23/24:ℝ)^m := by
  have hu := sparse_cuts hc h (show 0 < (4:ℕ)^m by positivity) m hd ht
  push_cast at hu
  have hm : 1 + (m:ℝ) ≤ (4:ℝ)^m * (23/24:ℝ)^m := by
    rw [← mul_pow]
    have he := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) m
    rw [mul_one] at he
    exact he.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^m by positivity)
  have ha := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans hm)
    (sparseCost_nonneg (show 0 < 2*C by positivity))
  have hb := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hm)
    (show 0 ≤ 2*C*exp 2 by positivity)
  unfold cost
  linear_combination hu + ha + hb

#print axioms ordered_split
#print axioms sparse_geometric
end KiwiLean.R007.Switch.Twin
