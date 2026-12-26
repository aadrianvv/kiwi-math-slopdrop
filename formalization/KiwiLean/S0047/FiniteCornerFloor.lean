import KiwiLean.S0047.FiniteCornerSector
import KiwiLean.S0047.SignMultiplicityLocation
import KiwiLean.S0047.SignedShapeSemigroup

/-! Three distinct non-self-conjugate predecessors guarantee both
exchange signs at the conjugate standard hook. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset Shape
noncomputable section
open scoped Classical

lemma contribution_nonneg {n : ℕ} (p : Bool) (b : Nat.Partition n) :
    0 ≤ (contribution p b).re := by
  let z := indicator (partitionTableau b) true
  have H : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (indicator_norm_le _ _)
  have := abs_le.mp H
  change 0 ≤ ((1:ℂ)+flipSign ℂ p*z).re
  cases p <;> simp [flipSign] <;> linarith

theorem hook_of_three_predecessors {n : ℕ} {α : YoungDiagram}
    (a : Tableau (n+1) α) (ha : α.transpose=α) (hn : 1 < n+1)
    (S : Finset (Nat.Partition n)) (count : 3 ≤ S.card)
    (good : ∀ b ∈ S, partitionDiagram b ≤ α ∧ (partitionDiagram b).transpose ≠ partitionDiagram b)
    (p : Bool) :
    0 < signedMultiplicity a (partitionTableau (conjugateHook _ 1 hn)) p := by
  have point := point_sum a ha p
  rw [point_pieri a p hn] at point
  let f (b : Nat.Partition n) := if partitionDiagram b ≤ α then contribution p b else 0
  have J : (3:ℝ) ≤ (∑ b, f b).re := by
    rw [Complex.re_sum]
    calc
      _ ≤ (S.card:ℝ) := by exact_mod_cast count
      _ = ∑ b ∈ S, (f b).re := by
        have K (b : Nat.Partition n) (hb : b ∈ S) : (f b).re = 1 := by
          obtain ⟨le,asym⟩ := good b hb
          rw [show f b = contribution p b from ite_eq_left le,contribution,
            indicator_vanish (partitionTableau b) asym,mul_zero,add_zero,Complex.one_re]
        rw [sum_congr rfl K]
        simp
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
        intro b _ _
        unfold f
        split
        · exact contribution_nonneg ..
        simp
  let t := partitionTableau (conjugateHook (n+1) 0 (by omega))
  have L : signedMultiplicity a t p ≤ 1 := by
    have H := self_conjugate_sign_location ha a t (by
      change (YoungDiagram.ofPartition _).rowLen 0=1
      rw [hook_row]
      simp)
    cases e : signFlip α <;> simp [e] at H <;> cases p <;> omega
  by_contra! h
  have E : signedMultiplicity a (partitionTableau (conjugateHook _ 1 hn)) p = 0 := by omega
  change (3:ℝ) ≤ (∑ b : Nat.Partition n,
    if partitionDiagram b ≤ α then contribution p b else 0).re at J
  rw [←point,E,Nat.cast_zero,zero_add] at J
  change (3:ℝ) ≤ ((2:ℂ)*(signedMultiplicity a t p:ℂ)).re at J
  norm_num [Complex.mul_re] at J
  have : (signedMultiplicity a t p:ℝ) ≤ 1 := by exact_mod_cast L
  linarith

#print axioms hook_of_three_predecessors
end
end KiwiLean.S0047.CriticalHook
