module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped BigOperators
variable {E : Type*} [DecidableEq E]

def signIdeal (c : Finset E → ℤ) (J S : Finset E) : ℤ :=
  ∑ T ∈ S.powerset, if S ∩ J ⊆ T then c T else 0

theorem signIdeal_empty (c : Finset E → ℤ) (S : Finset E) :
    signIdeal c ∅ S = ∑ T ∈ S.powerset, c T := by simp [signIdeal]

theorem signIdeal_final (c : Finset E → ℤ) {S J : Finset E} (h : S ⊆ J) :
    signIdeal c J S = c S := by
  unfold signIdeal
  rw [Finset.inter_eq_left.mpr h, Finset.sum_eq_single S]
  · simp
  · intro T hT hn
    have H := Finset.mem_powerset.mp hT
    have hns : ¬ S ⊆ T := fun ht => hn (Finset.Subset.antisymm H ht)
    simp [hns]
  · simp

theorem signIdeal_insert (c : Finset E → ℤ) (J S : Finset E) {e : E} (he : e ∉ J) :
    signIdeal c (insert e J) S =
      signIdeal c J S - (if e ∈ S then signIdeal c J (S.erase e) else 0) := by
  classical
  by_cases hs : e ∈ S
  · have K : S ∩ insert e J = insert e (S ∩ J) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      by_cases hx : x=e
      · subst x; simp [hs]
      · simp [hx]
    have K' : S.erase e ∩ J = S ∩ J := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      by_cases hx : x=e
      · subst x; simp [he]
      · simp [hx]
    have A : (S.erase e).powerset = S.powerset.filter (fun T => e ∉ T) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff, Finset.mem_erase]
      constructor
      · intro H
        exact ⟨fun x hx=>(H hx).2,fun hx=>(H hx).1 rfl⟩
      · intro ⟨H,hne⟩ x hx
        exact ⟨fun h=>hne (h ▸ hx),H hx⟩
    simp only [signIdeal,K,K',hs,ite_true,A,Finset.sum_filter,←Finset.sum_sub_distrib,
      Finset.insert_subset_iff]
    apply Finset.sum_congr rfl
    intro T _
    by_cases hT : e ∈ T <;> by_cases hj : S ∩ J ⊆ T <;> simp [hT,hj]
  · have K : S ∩ insert e J = S ∩ J := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      by_cases hx : x=e
      · subst x; simp [hs]
      · simp [hx]
    simp [signIdeal, K, hs]

/-- Nonnegative errors cannot cancel if the observed and reference counts agree
at both endpoints of a sequence of Boolean differences. -/
theorem boolean_stage_kernel_zero (m : ℕ) (D K : ℕ → Finset E → ℤ)
    (e : ℕ → E) (hd0 : ∀ S, D 0 S = 0) (hdm : ∀ S, D m S = 0)
    (hk : ∀ j < m, ∀ S, 0 ≤ K j S)
    (hstep : ∀ j < m, ∀ S, D (j+1) S =
      D j S - (if e j ∈ S then D j (S.erase (e j)) else 0) + K j S) :
    ∀ S, (∀ j ≤ m, D j S = 0) ∧ (∀ j < m, K j S = 0) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    have step (j : ℕ) (hj : j < m) : D (j+1) S = D j S + K j S := by
      rw [hstep j hj S]
      by_cases h : e j ∈ S
      · simp only [h,ite_true]
        rw [(ih _ (Finset.erase_ssubset h)).1 j (Nat.le_of_lt hj), sub_zero]
      · simp [h]
    have cmp (b : ℕ) (hb : b ≤ m) : ∀ a ≤ b, D a S ≤ D b S := by
      induction b with
      | zero => intro a ha; rw [Nat.eq_zero_of_le_zero ha]
      | succ b ih =>
        intro a ha
        rcases lt_or_eq_of_le ha with ha|rfl
        · rw [step b (by omega)]
          have h := ih (by omega) a (by omega)
          have h' := hk b (by omega) S
          linarith
        · exact le_rfl
    have all (j : ℕ) (hj : j ≤ m) : D j S = 0 := by
      have h := cmp m le_rfl j hj
      have h' := cmp j hj 0 (Nat.zero_le _)
      rw [hdm S] at h
      rw [hd0 S] at h'
      exact le_antisymm h h'
    exact ⟨all, fun j hj => by
      have h := step j hj
      rw [all _ hj, all j hj.le, zero_add] at h
      exact h.symm⟩

#print axioms signIdeal_insert
#print axioms boolean_stage_kernel_zero
end KiwiLean.Speyer.Structure.Cells
