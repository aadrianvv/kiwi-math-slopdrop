module

public import KiwiLean.P3aRepresentations
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold

/-! Ordered representation counts from a unique canonical part and finitely many extra digits. -/
@[expose] public section
namespace KiwiLean.P3a

open Finset

/-- Unrestricted tuples from one common representing set. -/
abbrev Inputs (A : Set ℕ) (ι : Type*) := {a : ι → ℕ // ∀ i, a i ∈ A}

variable {ι E : Type*} [Fintype ι] {w : ι → ℕ} {A : Set ℕ}

/-- In a factorization with additive canonical part, the weighted fiber is precisely the
type of extra assignments whose cost does not exceed the target. -/
def repFiberEquiv (split : Inputs A ι ≃ ℕ × E) (cost : E → ℕ)
    (hSum : ∀ a : Inputs A ι, ∑ i, w i * a.val i = (split a).1 + cost (split a).2)
    (n : ℕ) : Rep w A n ≃ {e : E // cost e ≤ n} := by
  let input (a : Rep w A n) : Inputs A ι := ⟨a.val, a.property.1⟩
  let data (e : {e : E // cost e ≤ n}) : ℕ × E := (n - cost e.val, e.val)
  have sumInput (a : Rep w A n) : (split (input a)).1 + cost (split (input a)).2 = n :=
    (hSum (input a)).symm.trans a.property.2
  refine
    { toFun := fun a => ⟨(split (input a)).2, ?_⟩
      invFun := fun e => ⟨(split.symm (data e)).val, (split.symm (data e)).property, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  next a =>
    have h := sumInput a
    omega
  next e =>
    rw [hSum, split.apply_symm_apply]
    exact Nat.sub_add_cancel e.property
  · intro a
    apply Subtype.ext
    change (split.symm (n - cost (split (input a)).2, (split (input a)).2)).val = a.val
    have h := sumInput a
    have he : n - cost (split (input a)).2 = (split (input a)).1 := by omega
    rw [he]
    exact congrArg Subtype.val (split.symm_apply_apply (input a))
  · intro e
    apply Subtype.ext
    change (split (split.symm (data e))).2 = e.val
    rw [split.apply_symm_apply]

/-- The first target at which every extra assignment is affordable. -/
def extraOnset [Fintype E] (cost : E → ℕ) : ℕ := Finset.univ.sup cost

/-- The full count at any target is the number of affordable extra assignments. -/
theorem repCount_eq_card_extras [Fintype E] (split : Inputs A ι ≃ ℕ × E) (cost : E → ℕ)
    (hSum : ∀ a : Inputs A ι, ∑ i, w i * a.val i = (split a).1 + cost (split a).2)
    (n : ℕ) : repCount w A n = (Finset.univ.filter fun e => cost e ≤ n).card := by
  rw [repCount, Nat.card_congr (repFiberEquiv split cost hSum n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- The maximum extra cost is the exact onset of the full eventual count for the factorization. -/
theorem repCount_eq_full_iff [Fintype E] (split : Inputs A ι ≃ ℕ × E) (cost : E → ℕ)
    (hSum : ∀ a : Inputs A ι, ∑ i, w i * a.val i = (split a).1 + cost (split a).2)
    (n : ℕ) : repCount w A n = Fintype.card E ↔ extraOnset cost ≤ n := by
  rw [repCount_eq_card_extras split cost hSum, ← Finset.card_univ, extraOnset, Finset.sup_le_iff]
  constructor
  · intro h e he
    have heq : (Finset.univ.filter fun a => cost a ≤ n) = Finset.univ :=
      eq_of_subset_of_card_le (filter_subset _ _) h.ge
    have hf : e ∈ Finset.univ.filter (fun a => cost a ≤ n) := heq.symm ▸ he
    exact (mem_filter.mp hf).2
  · intro h
    rw [filter_eq_self.mpr h]

/-- All extra assignments contribute once from the maximum extra cost onward. -/
theorem repCount_factorized_eventually [Fintype E] (split : Inputs A ι ≃ ℕ × E) (cost : E → ℕ)
    (hSum : ∀ a : Inputs A ι, ∑ i, w i * a.val i = (split a).1 + cost (split a).2)
    {n : ℕ} (hn : extraOnset cost ≤ n) : repCount w A n = Fintype.card E :=
  (repCount_eq_full_iff split cost hSum n).mpr hn

/-- For independent extra digits, the eventual count multiplies their radix sizes. -/
theorem repCount_dependentExtras_eventual [Fintype E] [DecidableEq E] (radix : E → ℕ)
    (split : Inputs A ι ≃ ℕ × (∀ e, Fin (radix e)))
    (cost : (∀ e, Fin (radix e)) → ℕ)
    (hSum : ∀ a : Inputs A ι, ∑ i, w i * a.val i = (split a).1 + cost (split a).2)
    {n : ℕ} (hn : extraOnset cost ≤ n) : repCount w A n = ∏ e, radix e := by
  simpa using repCount_factorized_eventually split cost hSum hn

#print axioms repFiberEquiv
#print axioms repCount_eq_full_iff
#print axioms repCount_dependentExtras_eventual

end KiwiLean.P3a
