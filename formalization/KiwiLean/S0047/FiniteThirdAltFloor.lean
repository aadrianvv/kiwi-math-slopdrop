import KiwiLean.S0047.FiniteThirdDiagonal
import KiwiLean.S0047.FiniteThirdFloor

/-! Independent asymmetric corner triples contribute at least
three to the two-sided sign test as well. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

lemma norm_expansion (F : classFunctions n) :
    chiAvg (fun g => F.val g ^ 2) = ∑ b : Nat.Partition n, (twistedCoeff F b)^2 := by
  let K := twistedCoeff F
  have X (g : PermN n) : F.val g = ∑ b : Nat.Partition n, K b * (spechtCharacter b).val g :=
    expand_class F g
  let Y (b : Nat.Partition n) (g : PermN n) := F.val g * (spechtCharacter b).val g⁻¹
  calc
    _ = chiAvg (fun g => ∑ b : Nat.Partition n, K b * Y b g) := by
      apply congrArg chiAvg
      funext g
      rw [pow_two]
      nth_rw 2 [X g]
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      have V : (spechtCharacter b).val g = (spechtCharacter b).val g⁻¹ := specht_inv _ _
      unfold Y
      rw [V]
      ring
    _ = _ := by
      rw [avg_sum (fun b g => K b * Y b g)]
      apply sum_congr rfl
      intro b _
      rw [avg_scale,pow_two]
      rfl

variable (p : Nat.Partition (n+3)) (ha : (partitionDiagram p).transpose = partitionDiagram p)

include ha in
theorem diagonal_formula (s : Bool) :
    diagonalTest (splitClass (partitionTableau p) s).val =
      ∑ b : Nat.Partition n, (pairTerm (partitionDiagram p) true s b + stdTerm p (!s) b / 2) := by
  let H := thirdMean (spechtCharacter p)
  let E := stdThird (spechtCharacter p)
  have A : diagonalTest (splitClass (partitionTableau p) s).val =
      chiAvg (fun g => H.val g ^ 2) + twistedTest E (!s) / 2 := by
    rw [diagonal_avg]
    simp_rw [diagonal_square p ha]
    unfold twistedTest chiAvg H E
    rw [mul_div_assoc,←mul_add,sum_div,←sum_add_distrib]
  rw [A,norm_expansion,twisted_expansion,sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [std_coeff_turn p ha,std_coeff]
  unfold H twistedCoeff
  rw [third_coeff]
  by_cases le : (partitionDiagram p).InterlacedBy (partitionDiagram b) <;>
    simp [pairTerm,stdTerm]

include ha in
theorem diagonal_floor (s : Bool)
    (S : Finset (Nat.Partition n)) (good : ∀ b ∈ S, ThirdGood p b) :
    3 * (S.card:ℝ) ≤ (diagonalTest (splitClass (partitionTableau p) s).val).re := by
  rw [diagonal_formula p ha,Complex.re_sum]
  let f (b : Nat.Partition n) := (pairTerm (partitionDiagram p) true s b + stdTerm p (!s) b / 2).re
  calc
    _ = ∑ _b ∈ S, (3:ℝ) := by simp [mul_comm]
    _ ≤ ∑ b ∈ S, f b := by
      apply sum_le_sum
      intro b hb
      unfold f
      rw [pair_good true s (good b hb).1]
      simp
      linarith [std_good p (!s) (good b hb)]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
      intro b _ _
      unfold f
      simp
      linarith [pair_nonneg (partitionDiagram p) true s b,std_nonneg p (!s) b]

#print axioms diagonal_floor
end
end KiwiLean.S0047.CriticalHook
