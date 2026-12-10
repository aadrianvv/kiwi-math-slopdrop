module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Tactic

@[expose] public section

open Set Matroid
namespace KiwiLean.Speyer

variable {E : Type*} (M : Matroid E) {e : E}

/-- Singleton contraction drops the rank of the enlarged set by
exactly one; this holds for actual Mathlib matroids. -/
theorem contract_singleton_rank_add_one (he : M.IsNonloop e) (X : Set E)
    (hX : e ∉ X) : (M ／ {e}).eRk X + 1 = M.eRk (insert e X) := by
  have hInd : M.Indep ({e} : Set E) := he.indep
  obtain ⟨I,hI,hEI⟩ := hInd.subset_isBasis'_of_subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _ : e ∈ insert e X))
  have hK := hI.contract_isBasis'_sdiff_sdiff_of_subset hEI
  have hXX : insert e X \ {e} = X := by rw [Set.insert_sdiff_self_of_notMem hX]
  rw [hXX] at hK
  rw [hK.eRk_eq_encard,hI.eRk_eq_encard]
  exact Set.encard_sdiff_singleton_add_one (Set.singleton_subset_iff.mp hEI)

theorem delete_singleton_rank_eq (X : Set E) (hX : e ∉ X) :
    (M ＼ {e}).eRk X = M.eRk X := by
  obtain ⟨I,hI⟩ := M.exists_isBasis' X
  have hi : Disjoint (X ∩ M.E) {e} := Set.disjoint_singleton_right.mpr (fun h => hX h.1)
  have hb : (M ＼ {e}).IsBasis' I X := by
    rw [isBasis'_iff_isBasis_inter_ground,Matroid.delete_ground]
    have heX : X ∩ (M.E \ {e}) = X ∩ M.E := by ext x; simp; aesop
    rw [heX,Matroid.delete_isBasis_iff]
    exact ⟨hI.isBasis_inter_ground,hi⟩
  rw [hb.eRk_eq_encard,hI.eRk_eq_encard]

/-- Before the marked element is spanned, deletion and contraction have
the same prefix rank. At and after the pivot the deletion rank exceeds
the contraction rank by one. -/
theorem pivot_prefix_rank (he : M.IsNonloop e) (X : Set E) (hX : e ∉ X) :
    (e ∈ M.closure X → (M ／ {e}).eRk X + 1 = (M ＼ {e}).eRk X) ∧
    (e ∉ M.closure X → (M ／ {e}).eRk X = (M ＼ {e}).eRk X) := by
  rw [delete_singleton_rank_eq M X hX]
  have hr := contract_singleton_rank_add_one M he X hX
  constructor
  · intro hc
    have HH : M.eRk (insert e X) = M.eRk X := by
      rw [← M.eRk_closure_eq (insert e X),M.closure_insert_eq_of_mem_closure hc,M.eRk_closure_eq]
    exact hr.trans HH
  · intro hc
    rw [M.eRk_insert_eq_add_one ⟨he.mem_ground,hc⟩] at hr
    exact ENat.add_left_injective_of_ne_top (show (1:ℕ∞) ≠ ⊤ by simp) hr

/-- The jump indices of the greedy deletion and contraction bases
agree except for the unique first spanning prefix. -/
theorem pivot_only_deleted_jump (he : M.IsNonloop e) (P : ℕ → Set E) (n : ℕ)
    (hmono : Monotone P) (hfin : ∀ i, (P i).Finite) (hnom : ∀ i, e ∉ P i)
    (h0 : P 0 = ∅) (hspan : e ∈ M.closure (P n))
    (hstep : ∀ i < n, ∃ x ∈ M.E, P (i+1) = insert x (P i)) :
    ∃ j, 0 < j ∧ j ≤ n ∧
      (∀ i, (e ∈ M.closure (P i)) ↔ j ≤ i) ∧
      (∀ i < n,
        ((M ／ {e}).eRk (P i) < (M ／ {e}).eRk (P (i+1))) ↔
          (i+1 ≠ j ∧ (M ＼ {e}).eRk (P i) < (M ＼ {e}).eRk (P (i+1)))) ∧
      ((M ＼ {e}).eRk (P (j-1)) < (M ＼ {e}).eRk (P j)) := by
  classical
  have h : ∃ i, e ∈ M.closure (P i) := ⟨n,hspan⟩
  let j := Nat.find h
  have hj : e ∈ M.closure (P j) := Nat.find_spec h
  have hjn : j ≤ n := Nat.find_min' h hspan
  have hj0 : 0 < j := by
    by_contra! hn
    have hz : j = 0 := by omega
    rw [hz,h0] at hj
    exact (Matroid.isNonloop_iff_notMem_loops he.mem_ground).mp he hj
  have key (i : ℕ) : e ∈ M.closure (P i) ↔ j ≤ i :=
    ⟨Nat.find_min' h,fun hi => M.closure_mono (hmono hi) hj⟩
  let D := M ＼ {e}
  let K := M ／ {e}
  have hb (i : ℕ) (hi : i < j) : K.eRk (P i) = D.eRk (P i) :=
    (pivot_prefix_rank M he _ (hnom i)).2 (not_iff_not.mpr (key i) |>.mpr (not_le.mpr hi))
  have ha (i : ℕ) (hi : j ≤ i) : K.eRk (P i)+1 = D.eRk (P i) :=
    (pivot_prefix_rank M he _ (hnom i)).1 ((key i).mpr hi)
  have hN : j-1 < n := by omega
  obtain ⟨x,hx,hX⟩ := hstep (j-1) hN
  have hX' : P j = insert x (P (j-1)) := by rwa [Nat.sub_add_cancel (by omega)] at hX
  have hx0 : x ∉ M.closure (P (j-1)) := by
    intro hx'
    have he' : e ∉ M.closure (P (j-1)) := by
      intro hh
      have T := (key _).mp hh
      omega
    exact he' (by rwa [hX',M.closure_insert_eq_of_mem_closure hx'] at hj)
  have hD : D.eRk (P j) = D.eRk (P (j-1))+1 := by
    rw [delete_singleton_rank_eq M _ (hnom j),delete_singleton_rank_eq M _ (hnom (j-1)),hX',
      M.eRk_insert_eq_add_one ⟨hx,hx0⟩]
  have hstrict : D.eRk (P (j-1)) < D.eRk (P j) := by
    rw [hD]
    have H := (ENat.add_lt_add_iff_left (D.isRkFinite_of_finite (hfin (j-1))).eRk_lt_top.ne).mpr
      (show (0:ℕ∞) < 1 by decide)
    simpa only [add_zero] using H
  refine ⟨j,hj0,hjn,key,?_,hstrict⟩
  intro i _
  change (K.eRk (P i) < K.eRk (P (i+1))) ↔ (i+1 ≠ j ∧ D.eRk (P i) < D.eRk (P (i+1)))
  by_cases hbefore : i+1 < j
  · rw [hb i (by omega),hb (i+1) hbefore]
    simp [hbefore.ne]
  · by_cases heq : i+1 = j
    · have hi' : i = j-1 := by omega
      rw [heq,hi']
      have hK := ha j le_rfl
      rw [hD,← hb (j-1) (by omega)] at hK
      have hK' := ENat.add_left_injective_of_ne_top (show (1:ℕ∞) ≠ ⊤ by simp) hK
      rw [hK']
      simp
    · have hafter : j ≤ i := by omega
      rw [← ha i hafter,← ha (i+1) (by omega),ENat.add_lt_add_iff_right (by simp)]
      simp [heq]

#print axioms pivot_prefix_rank
#print axioms pivot_only_deleted_jump
end KiwiLean.Speyer
