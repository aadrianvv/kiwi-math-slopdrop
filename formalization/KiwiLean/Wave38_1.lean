import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

/-! Wave 38.1, MathOverflow 513835. Hybrid verification of the finite counterexample.
Replay the finite premises with `python3 checks/medial_magma_matching.py 3` from
the result directory. Its symmetric table on 1210 labels takes values below 121,
is zero on pairs below 121, and has maximum unrestricted histogram overlap 484.
No asymptotic family or optimality claim is required for the counterexample. -/

namespace KiwiLean.Wave38_1

variable {V : Type*} [Fintype V] [DecidableEq V]

def overlap (op : V → V → V) (a b : V) : ℕ :=
  ∑ c : V, min ((Finset.univ.filter fun x => op a x = c).card)
    ((Finset.univ.filter fun y => op b y = c).card)

/-- A matching is indexed by its edges, with no repeated arguments on either side. -/
theorem matching_le_overlap {I : Type*} [Fintype I] (op : V → V → V)
    (a b : V) (left right : I ↪ V) (h : ∀ i, op a (left i) = op b (right i)) :
    Fintype.card I ≤ overlap op a b := by
  classical
  unfold overlap
  change Finset.univ.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => op a (left i))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro c _
  apply le_min
  · apply Finset.card_le_card_of_injOn left _ left.injective.injOn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · apply Finset.card_le_card_of_injOn right _ right.injective.injOn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h i).symm.trans (Finset.mem_filter.mp hi).2⟩

/-- External finite premises are exactly the symmetry, range, constant subtable and
histogram bound of the explicit table. Even unrestricted matchings miss 604. -/
theorem counterexample_of_table (op : Fin 1210 → Fin 1210 → Fin 1210)
    (symm : ∀ a b, op a b = op b a)
    (small : ∀ a b, (op a b).val < 121)
    (zero : ∀ a b : Fin 1210, a.val < 121 → b.val < 121 → op a b = 0)
    (bound : ∀ a b, a ≠ b → overlap op a b ≤ 484) :
    (∀ a b, op a b = op b a) ∧
    (∀ a b x y, op (op a b) (op x y) = op (op a x) (op b y)) ∧
    ∀ a b, a ≠ b → ∀ (left right : Fin ((1210 - 1) / 2) ↪ Fin 1210),
      ¬ ∀ i, op a (left i) = op b (right i) := by
  refine ⟨symm, fun a b x y => (zero _ _ (small ..) (small ..)).trans
    (zero _ _ (small ..) (small ..)).symm, ?_⟩
  intro a b hab left right h
  have hh := (matching_le_overlap op a b left right h).trans (bound a b hab)
  simp at hh

#print axioms counterexample_of_table

end KiwiLean.Wave38_1
