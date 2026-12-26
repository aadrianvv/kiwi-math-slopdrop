import KiwiLean.S0047.FiniteEvenCoreGeometry

/-! To verify a transposition it suffices to inspect the displayed
rows, once every old row fits within the new height. -/
namespace KiwiLean.S0047.FiniteCore
open OAI.Saxl YoungDiagram Shape

def ShortTurn (u v : List ℕ) : Prop :=
  v.SortedGE ∧ (∀ x ∈ v, 0 < x) ∧ (∀ x ∈ u, x ≤ v.length) ∧
  ∀ i ∈ List.range v.length, u.countP (fun n => decide (i < n)) = readRow v i

instance (u v : List ℕ) : Decidable (ShortTurn u v) := by
  unfold ShortTurn
  infer_instance

theorem short_turn {u v : List ℕ} (H : ShortTurn u v) : ConjugateTable u v := by
  obtain ⟨sort,pos,max,tab⟩ := H
  refine ⟨sort,pos,?_⟩
  intro i
  by_cases h : i.val < v.length
  · exact tab _ (List.mem_range.mpr h)
  rw [readRow,List.getElem?_eq_none (le_of_not_gt h)]
  change u.countP (fun n => decide (i.val < n)) = 0
  apply List.countP_eq_zero.mpr
  intro x hx
  exact fun H => (not_lt.mpr ((max x hx).trans (le_of_not_gt h))) (of_decide_eq_true H)

#print axioms short_turn
end KiwiLean.S0047.FiniteCore
