import Mathlib.Data.Sym.NatCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace KiwiLean.Wave1_1

/-- The nonnegative integer coefficients in a height slice are counted by
stars and bars. -/
noncomputable def weak_composition_equiv (I : Type*) [Fintype I] (n : ℕ) :
    {a : I → ℕ // ∑ i, a i = n} ≃ Sym I n := by
  classical
  let M (a : I → ℕ) : Multiset I := ∑ i, Multiset.replicate (a i) i
  have hCard (a : I → ℕ) : (M a).card = ∑ i, a i := by
    simp [M]
  have hCount (a : I → ℕ) (i : I) : (M a).count i = a i := by
    simp [M, Multiset.count_sum', Multiset.count_replicate]
  let e : {a : I → ℕ // ∑ i, a i = n} ≃ Sym I n :=
    { toFun := fun a => ⟨M a, (hCard a).trans a.property⟩
      invFun := fun m => ⟨(fun i => m.val.count i), by
        rw [Multiset.sum_count_eq_card (s := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        exact m.property⟩
      left_inv := fun a => Subtype.ext (funext (hCount a))
      right_inv := fun m => Subtype.ext (Multiset.ext.mpr (hCount _)) }
  exact e

theorem weak_composition_count (I : Type*) [Fintype I] (n : ℕ) :
    Nat.card {a : I → ℕ // ∑ i, a i = n} = Nat.multichoose (Fintype.card I) n := by
  exact (Nat.card_congr (weak_composition_equiv I n)).trans (by rw [Sym.natCard_sym_eq_multichoose, Nat.card_eq_fintype_card])

#print axioms weak_composition_count
end KiwiLean.Wave1_1

