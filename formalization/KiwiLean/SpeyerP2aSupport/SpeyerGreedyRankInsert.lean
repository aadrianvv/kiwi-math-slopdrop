module

public import KiwiLean.SpeyerP2aSupport.SpeyerMatroidPivot
public import Mathlib.Data.List.InsertIdx

@[expose] public section

open Set Matroid
namespace KiwiLean.Speyer

variable {E : Type*} (M : Matroid E) {e : E}

/-- The actual ordered prefixes after inserting the marked element. -/
def insertedPrefix (L : List E) (e : E) (k i : ℕ) : Set E :=
  {x | x ∈ ((L.insertIdx k e).take i)}

theorem insertedPrefix_before (L : List E) (k i : ℕ) (h : i ≤ k) :
    insertedPrefix L e k i = {x | x ∈ L.take i} := by
  simp [insertedPrefix, List.take_insertIdx_eq_take_of_le, h]


theorem insertedPrefix_after (L : List E) (k i : ℕ) (hk : k ≤ L.length) (h : k ≤ i) :
    insertedPrefix L e k (i+1) = insert e {x | x ∈ L.take i} := by
  induction k generalizing L i with
  | zero => ext x; simp [insertedPrefix, List.insertIdx]
  | succ k ih =>
    cases L with
    | nil => simp at hk
    | cons a L =>
      cases i with
      | zero => simp at h
      | succ i =>
        have H := ih L i (Nat.le_of_succ_le_succ hk) (Nat.le_of_succ_le_succ h)
        have H' (x : E) : x ∈ (L.insertIdx k e).take (i+1) ↔ x = e ∨ x ∈ L.take i := by
          simpa [insertedPrefix] using Set.ext_iff.mp H x
        ext x
        simp only [insertedPrefix, List.insertIdx_succ_cons, List.take_succ_cons,
          Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff, H']
        tauto

/-- The deletion and contraction lists obtained from actual prefixes.
The Boolean records whether the element at the given position raises rank. -/
noncomputable def rankJump (M : Matroid E) (L : List E) (i : ℕ) : Bool :=
  decide (M.eRk {x | x ∈ L.take i} < M.eRk {x | x ∈ L.take (i+1)})

/-- Old element positions before insertion see deletion ranks. -/
theorem rankJump_before (L : List E) (heL : e ∉ L) (i k : ℕ) (hi : i < k) :
    rankJump M (L.insertIdx k e) i = rankJump (M ＼ {e}) L i := by
  unfold rankJump
  change decide (M.eRk (insertedPrefix L e k i) <
    M.eRk (insertedPrefix L e k (i+1))) = _
  rw [insertedPrefix_before _ _ _ (by omega), insertedPrefix_before _ _ _ (by omega)]
  have hn (j : ℕ) : e ∉ {x | x ∈ L.take j} := fun a => heL (List.mem_of_mem_take a)
  rw [delete_singleton_rank_eq M _ (hn i),delete_singleton_rank_eq M _ (hn (i+1))]

/-- Old element positions after insertion see contraction ranks. -/
theorem rankJump_after (L : List E) (heL : e ∉ L) (he : M.IsNonloop e)
    (i k : ℕ) (hk : k ≤ L.length) (hi : k ≤ i) :
    rankJump M (L.insertIdx k e) (i+1) = rankJump (M ／ {e}) L i := by
  unfold rankJump
  change decide (M.eRk (insertedPrefix L e k (i+1)) <
    M.eRk (insertedPrefix L e k ((i+1)+1))) = _
  rw [insertedPrefix_after _ _ _ hk hi, insertedPrefix_after _ _ _ hk (by omega)]
  have hn (j : ℕ) : e ∉ {x | x ∈ L.take j} := fun a => heL (List.mem_of_mem_take a)
  rw [← contract_singleton_rank_add_one M he _ (hn i),
      ← contract_singleton_rank_add_one M he _ (hn (i+1))]
  simp only [ENat.add_lt_add_iff_right (show (1:ℕ∞) ≠ ⊤ by simp)]

theorem rankJump_mark_iff (L : List E) (he : M.IsNonloop e) (k : ℕ) (hk : k ≤ L.length) :
    rankJump M (L.insertIdx k e) k = true ↔ e ∉ M.closure {x | x ∈ L.take k} := by
  unfold rankJump
  change decide (M.eRk (insertedPrefix L e k k) <
    M.eRk (insertedPrefix L e k (k+1))) = true ↔ _
  rw [insertedPrefix_before _ _ _ le_rfl,insertedPrefix_after _ _ _ hk le_rfl]
  simp only [decide_eq_true_eq]
  let X : Set E := {x | x ∈ L.take k}
  change M.eRk X < M.eRk (insert e X) ↔ e ∉ M.closure X
  constructor
  · intro H hx
    have H0 : M.eRk (insert e X) = M.eRk X := by
      rw [← M.eRk_closure_eq (insert e X), M.closure_insert_eq_of_mem_closure hx, M.eRk_closure_eq]
    exact H.ne H0.symm
  · intro hx
    rw [M.eRk_insert_eq_add_one ⟨he.mem_ground,hx⟩]
    have hfin : X.Finite := List.finite_toSet _
    have hr := (M.isRkFinite_of_finite hfin).eRk_lt_top.ne
    simpa only [add_zero] using
      (ENat.add_lt_add_iff_left hr).mpr (show (0:ℕ∞) < 1 by decide)

#print axioms rankJump_before
#print axioms rankJump_after
#print axioms rankJump_mark_iff
end KiwiLean.Speyer
