import KiwiLean.S0047.FiniteThirdMixed
import KiwiLean.S0047.FiniteThirdPath
import KiwiLean.S0047.FiniteThirdFloor

/-! Each independent asymmetric triple contributes at least six
to the mixed test. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

variable {n : ℕ} (p : Nat.Partition (n+3)) (s : Bool)

lemma mixed_nonneg (b : Nat.Partition n) : 0 ≤ (mixedTerm p s b).re := by
  have E := std_nonneg p s b
  rw [mixedTerm]
  split
  · rename_i h
    have H : 1 ≤ ((thirdPaths p b).card:ℝ) := by exact_mod_cast third_path_exists p b h
    rw [thirdMult,ite_eq_left h]
    simp
    linarith
  simp
  linarith

lemma mixed_good {b : Nat.Partition n} (h : ThirdGood p b) : 6 ≤ (mixedTerm p s b).re := by
  have E := std_good p s h
  have H : 3 ≤ ((thirdPaths p b).card:ℝ) := by exact_mod_cast h.2
  rw [mixedTerm,ite_eq_left h.1.1,thirdMult,ite_eq_left h.1.1]
  simp
  linarith

theorem mixed_floor (ha : (partitionDiagram p).transpose = partitionDiagram p)
    (S : Finset (Nat.Partition n)) (good : ∀ b ∈ S, ThirdGood p b) :
    6 * (S.card:ℝ) ≤ (mixedTest (splitClass (partitionTableau p) s)).re := by
  rw [mixed_formula p ha,Complex.re_sum]
  calc
    _ = ∑ _b ∈ S, (6:ℝ) := by simp [mul_comm]
    _ ≤ ∑ b ∈ S, (mixedTerm p s b).re := sum_le_sum (fun b hb => mixed_good p s (good b hb))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun b _ _ => mixed_nonneg p s b)

#print axioms mixed_floor
end
end KiwiLean.S0047.CriticalHook
