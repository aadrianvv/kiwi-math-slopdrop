import KiwiLean.S0047.FinitePairSector
import KiwiLean.S0047.FiniteCornerFloor

/-! A common lower bound for both signed tests on the two-letter
stabilizer. We count asymmetric horizontal deletions whose transposes
are horizontal deletions of the same source. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def pairTerm {n : ℕ} (α : YoungDiagram) (s p : Bool) (b : Nat.Partition n) : ℂ :=
  if α.InterlacedBy (partitionDiagram b) then
    if s then 1 else
      (if α.InterlacedBy (partitionDiagram b).transpose then 1 else 0) +
      flipSign ℂ p * indicator (partitionTableau b) true
  else 0

def GoodPair {n : ℕ} (α : YoungDiagram) (b : Nat.Partition n) : Prop :=
  α.InterlacedBy (partitionDiagram b) ∧ α.InterlacedBy (partitionDiagram b).transpose ∧
  (partitionDiagram b).transpose ≠ partitionDiagram b

lemma pair_good {n : ℕ} {α : YoungDiagram} (s p : Bool) {b : Nat.Partition n}
    (h : GoodPair α b) : pairTerm α s p b = 1 := by
  obtain ⟨le,le',asym⟩ := h
  rw [pairTerm,ite_eq_left le,ite_eq_left le',indicator_vanish (partitionTableau b) asym,mul_zero,add_zero]
  simp

lemma pair_nonneg {n : ℕ} (α : YoungDiagram) (s p : Bool) (b : Nat.Partition n) :
    0 ≤ (pairTerm α s p b).re := by
  unfold pairTerm
  by_cases le : α.InterlacedBy (partitionDiagram b)
  · rw [ite_eq_left le]
    cases s
    · simp only [Bool.false_eq_true,ite_false]
      by_cases good : α.InterlacedBy (partitionDiagram b).transpose
      · rw [ite_eq_left good]
        exact contribution_nonneg p b
      have ne : (partitionDiagram b).transpose ≠ partitionDiagram b := by
        intro e
        exact good (e.symm ▸ le)
      rw [ite_eq_right good,indicator_vanish (partitionTableau b) ne]
      simp
    simp
  rw [ite_eq_right le]
  simp

lemma turned_character {n : ℕ} (b : Nat.Partition n) (g : PermN n) :
    (spechtCharacter b).val g * signC g = (spechtCharacter b.conjugate).val g⁻¹ := by
  have E := testing_character (partitionTableau b) true g
  simp only [lineWeight,ite_true] at E
  exact E.trans (congrFun (specht_char_shape (partition_transpose b).symm
    (transposeTableau (partitionTableau b)) (partitionTableau b.conjugate)) _)

lemma pair_formula {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (ha : α.transpose = α) (s p : Bool) :
    pairTest s (splitClass a p).val = ∑ b : Nat.Partition n, pairTerm α s p b := by
  let H := (meanClass a).val
  let K (b : Nat.Partition n) := charFunctional (spechtCharacter b).val H
  have X (g : PermN n) : H g = ∑ b : Nat.Partition n, K b * (spechtCharacter b).val g :=
    expand_class (meanClass a) g
  have M (b : Nat.Partition n) : K b =
      if α.InterlacedBy (partitionDiagram b) then (1:ℂ) else 0 := mean_coeff a b
  cases s
  · rw [pair_unweighted a ha p]
    let Y (b : Nat.Partition n) (g : PermN n) :=
      H g * (spechtCharacter b.conjugate).val g⁻¹ +
        flipSign ℂ p * ((spechtCharacter b).val (g^2)*lineWeight true g)
    have J (b : Nat.Partition n) :
        chiAvg (Y b) = K b.conjugate + flipSign ℂ p * indicator (partitionTableau b) true := by
      change chiAvg (Y b) = chiAvg (fun g => H g * (spechtCharacter b.conjugate).val g⁻¹) +
        flipSign ℂ p * chiAvg (fun g => (spechtCharacter b).val (g^2)*lineWeight true g)
      unfold Y chiAvg
      rw [sum_add_distrib,←mul_sum]
      ring
    calc
      _ = chiAvg (fun g => ∑ b : Nat.Partition n, K b * Y b g) := by
        apply congrArg chiAvg
        funext g
        change (H g ^ 2 + flipSign ℂ p * H (g^2))*signC g = _
        rw [pow_two]
        nth_rw 2 [X g]
        rw [X (g^2),mul_sum,mul_sum,←sum_add_distrib,sum_mul]
        apply sum_congr rfl
        intro b _
        unfold Y
        rw [←turned_character]
        simp only [lineWeight,ite_true]
        ring
      _ = _ := by
        rw [avg_sum (fun b g => K b * Y b g)]
        apply sum_congr rfl
        intro b _
        rw [avg_scale,J,M,M,partition_transpose]
        by_cases le : α.InterlacedBy (partitionDiagram b) <;> simp [pairTerm]
  rw [pair_weighted a ha p]
  calc
    _ = chiAvg (fun g => ∑ b : Nat.Partition n, K b * (H g * (spechtCharacter b).val g⁻¹)) := by
      apply congrArg chiAvg
      funext g
      change H g ^ 2 = _
      rw [pow_two]
      nth_rw 2 [X g]
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      have V : (spechtCharacter b).val g = (spechtCharacter b).val g⁻¹ := specht_inv _ _
      rw [V]
      ring
    _ = _ := by
      rw [avg_sum (fun b g => K b * (H g * (spechtCharacter b).val g⁻¹))]
      apply sum_congr rfl
      intro b _
      rw [avg_scale]
      change K b * K b = _
      rw [M]
      by_cases le : α.InterlacedBy (partitionDiagram b) <;> simp [pairTerm]

theorem pair_floor {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (ha : α.transpose = α) (s p : Bool) (S : Finset (Nat.Partition n))
    (good : ∀ b ∈ S, GoodPair α b) :
    (S.card:ℝ) ≤ (pairTest s (splitClass a p).val).re := by
  rw [pair_formula a ha,Complex.re_sum]
  have E : (S.card:ℝ) = ∑ b ∈ S, (pairTerm α s p b).re := by
    rw [sum_congr rfl (fun b hb => congrArg Complex.re (pair_good s p (good b hb)))]
    simp
  exact E.le.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun b _ _ => pair_nonneg α s p b))

#print axioms pair_floor
end
end KiwiLean.S0047.CriticalHook
