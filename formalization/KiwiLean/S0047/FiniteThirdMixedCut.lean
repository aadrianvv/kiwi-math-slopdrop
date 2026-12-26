import KiwiLean.S0047.FiniteThirdMixedStep

/-! If the mixed target is absent, the full standard test is bounded
above by the sum of the two previous tests. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram
noncomputable section
open scoped Classical

variable {n : ℕ}

lemma mixed_path_bound (hn : 0 < n) {μ : YoungDiagram} (size : μ.card = n+3)
    (w : μ.rowLen 0 = 3) (h : μ.colLen 0 = n) (q : Nat.Partition (n+3)) (ne : μ ≠ partitionDiagram q) :
    (thirdPaths q (signPartition hn)).card ≤
    (if (partitionDiagram q).InterlacedBy (partitionDiagram (signPartition (show 0 < n+1 by omega))) then 1 else 0) +
    (if (partitionDiagram q).InterlacedBy (partitionDiagram (signPartition hn)) then 1 else 0) +
    (if (partitionDiagram q).transpose.InterlacedBy (partitionDiagram (flatPartition (show 0 < n+1 by omega))) then 1 else 0) := by
  let c := signPartition (show 0 < n+1 by omega)
  let d := conjugateHook (n+1) 1 (by omega)
  let U := (partitionDiagram q).InterlacedBy (partitionDiagram c)
  let V := (partitionDiagram q).InterlacedBy (partitionDiagram (signPartition hn))
  let W := (partitionDiagram q).transpose.InterlacedBy (partitionDiagram (flatPartition (show 0 < n+1 by omega)))
  let A : Finset (Nat.Partition (n+1)) := if U then {c} else ∅
  let B : Finset (Nat.Partition (n+1)) := if V then {d} else ∅
  let C : Finset (Nat.Partition (n+1)) := if W then {d} else ∅
  have sub : thirdPaths q (signPartition hn) ⊆ A ∪ B ∪ C := by
    intro b hb
    obtain ⟨P,L⟩ := (mem_filter.mp hb).2
    rw [mem_union,mem_union]
    rcases extend_column hn b L with rfl|rfl
    · left;left
      rw [show A = {c} from ite_eq_left P]
      exact mem_singleton_self _
    rcases mixed_step hn size w h (card_ofPartition q) ne P with v|x
    · left;right
      rw [show B = {d} from ite_eq_left v]
      exact mem_singleton_self _
    right
    rw [show C = {d} from ite_eq_left x]
    exact mem_singleton_self _
  have K : (thirdPaths q (signPartition hn)).card ≤ A.card + B.card + C.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have J (P : Prop) [Decidable P] (x : Nat.Partition (n+1)) :
      (if P then ({x} : Finset _) else ∅).card = if P then 1 else 0 := by split <;> simp
  unfold A B C at K
  rw [J,J,J] at K
  exact K

private lemma scale_bound (m k : ℕ) (A B C : Prop) [Decidable A] [Decidable B] [Decidable C]
    (h : k ≤ (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0)) :
    ((m:ℂ)*((k:ℂ) - if B then 1 else 0)).re ≤
      (if A then (m:ℂ) else 0).re + (if C then (m:ℂ) else 0).re := by
  have K : (k:ℝ) ≤ (if A then (1:ℝ) else 0) + (if B then 1 else 0) +
      (if C then 1 else 0) := by exact_mod_cast h
  have J := mul_le_mul_of_nonneg_left K (Nat.cast_nonneg (α:=ℝ) m)
  split_ifs at J ⊢ <;> simp <;> nlinarith

lemma mixed_cut {α : YoungDiagram} (a : Tableau (n+3) α) (s : Bool)
    (hn : 0 < n) (r : Nat.Partition (n+3))
    (w : (partitionDiagram r).rowLen 0 = 3) (h : (partitionDiagram r).colLen 0 = n)
    (miss : signedMultiplicity a (partitionTableau r) s = 0) :
    (mixedTest (splitClass a s)).re ≤
      (pairTest (n:=n+1) false (splitClass a s).val).re +
      (pairTest (n:=n+1) true (splitClass a s).val).re := by
  rw [mixed_coefficients hn,plain_coefficients (show 0 < n+1 by omega),
    pair_all_coefficients (show 0 < n+1 by omega),Complex.re_sum,Complex.re_sum,
    Complex.re_sum,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  by_cases eq : r = q
  · subst q
    simp [miss]
  apply scale_bound
  exact mixed_path_bound hn (card_ofPartition r) w h q (fun e => eq (partitionDiagram_injective e))

#print axioms mixed_cut
end
end KiwiLean.S0047.CriticalHook
