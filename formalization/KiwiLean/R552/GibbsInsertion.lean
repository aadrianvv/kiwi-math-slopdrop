import KiwiLean.R552.OccupancySlack

/-! # Exact insertion identities for tilted matching expectations

Deleting a fixed selected edge is inverse to inserting it when both
endpoints are free. The mark is not weighted twice: exactly one
activity factor is removed, with any test on the remaining matching.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)

def insertOneEquiv {e : Sym2 V} (t : ℕ) :
    {M : SizedMatching G (t+1) // e ∈ M.1} ≃
      {M : SizedMatching G t // Insertable G M.1 e} where
  toFun p := ⟨⟨p.1.1.erase e,p.1.2.1.mono (Finset.erase_subset _ _),by
      rw [Finset.card_erase_of_mem p.2,p.1.2.2,Nat.add_sub_cancel]⟩,
      p.1.2.1.insertable_erase p.2⟩
  invFun p := ⟨⟨insert e p.1.1,p.2.isMatching p.1.2.1,by
     rw [Finset.card_insert_of_notMem p.2.notMem,p.1.2.2]⟩,Finset.mem_insert_self _ _⟩
  left_inv p := Subtype.ext (Subtype.ext (Finset.insert_erase p.2))
  right_inv p := Subtype.ext (Subtype.ext (Finset.erase_insert p.2.notMem))

private theorem sum_ite_subtype {α : Type*} {R : Type*} [Fintype α] [AddCommMonoid R]
    (p : α → Prop) [DecidablePred p] [Fintype {a // p a}] (f : α → R) :
    (∑ a, if p a then f a else 0) = ∑ a : {a // p a}, f a := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun a => by simp) f

/-- A fixed-size reindexing with exactly one activity factor difference. -/
theorem sum_insertion_erase {e : Sym2 V} (t : ℕ)
    (f : Finset (Sym2 V) → ℝ) :
    ∑ M : SizedMatching G (t+1), (if e ∈ M.1 then f (M.1.erase e) else 0)
      = ∑ N : SizedMatching G t, (if Insertable G N.1 e then f N.1 else 0) := by
  classical
  rw [sum_ite_subtype,sum_ite_subtype]
  exact Fintype.sum_equiv (insertOneEquiv (e := e) G t) _ _ (fun _ => rfl)

omit [DecidableEq V] [Fintype V] in
private theorem only_empty (M : SizedMatching G 0) : M.1 = ∅ :=
  Finset.card_eq_zero.mp M.2.2

private theorem no_past_limit :
    IsEmpty (SizedMatching G (matchLimit V+1)) := ⟨fun M => by
      have h := free_card_add M.2.1
      rw [M.2.2] at h
      simp only [matchLimit] at h
      omega⟩

omit [DecidableEq V] in
private theorem first_last_zero_shift (x : ℝ) (A : ℕ → ℝ)
    (h0 : A 0 = 0) (hn : A (matchLimit V+1) = 0) :
    (∑ t ∈ range (matchLimit V+1), x^t * A t) =
       x * ∑ t ∈ range (matchLimit V+1), x^t * A (t+1) := by
  conv_lhs => rw [Finset.sum_range_succ',h0,mul_zero,add_zero]
  rw [Finset.sum_range_succ,hn,mul_zero,add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ',mul_assoc]

/-- INSERTION: on the right, the test sees only the smaller matching.
On the left, its argument is literally the selected matching minus e. -/
theorem gibbs_insertion {e : Sym2 V} (x : ℝ)
    (f : Finset (Sym2 V) → ℝ) :
    gibbsMean G x (fun M => if e ∈ M then f (M.erase e) else 0) =
      x * gibbsMean G x (fun M => if Insertable G M e then f M else 0) := by
  classical
  let A (t : ℕ) := ∑ M : SizedMatching G t, if e ∈ M.1 then f (M.1.erase e) else 0
  have h0 : A 0 = 0 := by
    simp only [A,only_empty G,Finset.notMem_empty,ite_false,Finset.sum_const_zero]
  have hn : A (matchLimit V+1) = 0 := by
    let : IsEmpty (SizedMatching G (matchLimit V+1)) := no_past_limit G
    simp [A]
  unfold gibbsMean
  change (∑ t ∈ range (matchLimit V+1), x^t * A t) / matchValue G x = _
  rw [first_last_zero_shift x A h0 hn, mul_div_assoc]
  simp only [A,sum_insertion_erase G]

/-- Activity insertion in the form where the test sees the full
matching after adding the specified edge. -/
theorem gibbsMean_insert {b z : V} (he : G.Adj b z) (x : ℝ)
    (f : Finset (Sym2 V) → ℝ) :
    gibbsMean G x (fun M => if s(b,z) ∈ M then f M else 0) =
      x * gibbsMean G x (fun M => if b ∈ free M ∧ z ∈ free M then f (insert s(b,z) M) else 0) := by
  classical
  have H := gibbs_insertion (e := s(b,z)) G x (fun M => f (insert s(b,z) M))
  have hl : (fun M : Finset (Sym2 V) =>
      if s(b,z) ∈ M then f (insert s(b,z) (M.erase s(b,z))) else 0) =
      fun M => if s(b,z) ∈ M then f M else 0 := by
    funext M
    by_cases h : s(b,z) ∈ M <;> simp [h]
  rw [hl] at H
  exact H.trans (congrArg (fun test => x * gibbsMean G x test) (funext fun M => by
    simp [insertable_mk, he]))

#print axioms gibbsMean_insert
end KiwiLean.R552
