import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic

/-! A direct partition enumerator for the exact bounded character checker. It never enumerates
all compositions, unlike using the generic Fintype instance without a dedicated enumeration. -/
namespace KiwiLean.S0047

def validRows (w : List ℕ) (n b : ℕ) : Prop :=
  w.sum = n ∧ w.SortedGE ∧ ∀ x ∈ w, 0 < x ∧ x ≤ b

/-- Two disjoint possibilities: use no copy of the largest allowed part, or remove one copy. -/
def partitionRows : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _+1, 0 => []
  | n+1, k+1 =>
      partitionRows (n+1) k ++
        (if k ≤ n then (partitionRows (n-k) (k+1)).map (fun p => (k+1)::p) else [])
termination_by n k => (n,k)
decreasing_by all_goals decreasing_trivial

private theorem validRows_mono {w : List ℕ} {n a b : ℕ} (h : validRows w n a) (le : a ≤ b) :
    validRows w n b := ⟨h.1,h.2.1,fun _j hj => ⟨(h.2.2 _ hj).1, ((h.2.2 _ hj).2).trans le⟩⟩

private theorem validRows_zero_iff (w : List ℕ) (b : ℕ) : validRows w 0 b ↔ w = [] := by
  cases w with
  | nil => simp [validRows, List.sortedGE_iff_pairwise]
  | cons j v =>
    simp only [List.cons_ne_nil, iff_false]
    rintro ⟨h,_,hj⟩
    have := (hj _ (List.mem_cons_self)).1
    simp only [List.sum_cons] at h
    omega

private theorem validRows_step {n k : ℕ} {w : List ℕ} :
    validRows w (n+1) (k+1) ↔ validRows w (n+1) k ∨
      (k≤n ∧ ∃ t, validRows t (n-k) (k+1) ∧ (k+1)::t=w) := by
  constructor
  · intro h
    by_cases hw : k+1∈w
    · right
      cases w with
      | nil => simp at hw
      | cons j t =>
        have hj := (h.2.2 _ List.mem_cons_self).2
        obtain ⟨hjt,ht⟩ := List.sortedGE_cons.mp h.2.1
        have hje : j=k+1 := by
          rcases List.mem_cons.mp hw with hh|hh
          · exact hh.symm
          · exact le_antisymm hj (hjt _ hh)
        subst j
        have hs := h.1
        rw [List.sum_cons] at hs
        exact ⟨by omega,t,⟨by omega,ht,fun x hx=>h.2.2 _ (List.mem_cons_of_mem _ hx)⟩,rfl⟩
    · exact Or.inl ⟨h.1,h.2.1,fun x hx=>⟨(h.2.2 _ hx).1,
          by have hl := (h.2.2 _ hx).2; have hn : x ≠ k+1 := fun e => hw (e ▸ hx); omega⟩⟩
  · rintro (h|⟨hk,t,h,rfl⟩)
    · exact validRows_mono h (by omega)
    · refine ⟨?_,List.sortedGE_cons.mpr ⟨fun x hx => (h.2.2 x hx).2,h.2.1⟩,?_⟩
      · have := h.1; simp only [List.sum_cons]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with e|ht
        · subst x; exact ⟨by omega, le_rfl⟩
        · exact h.2.2 _ ht

theorem mem_partitionRows (w : List ℕ) : ∀ n k, w∈partitionRows n k ↔ validRows w n k := by
  intro n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    intro k
    cases n with
    | zero => simp [partitionRows,validRows_zero_iff]
    | succ n =>
      induction k with
      | zero =>
        rw [partitionRows]
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨hs,_,hpos⟩
        cases w with
        | nil => simp at hs
        | cons j t => have hj := hpos _ List.mem_cons_self; omega
      | succ k hrec =>
        rw [partitionRows, validRows_step, List.mem_append, hrec]
        by_cases hk:k≤n
        · rw [ite_eq_left hk, List.mem_map]
          simp only [hk, true_and]
          apply or_congr_right
          exact exists_congr fun t => and_congr_left fun _ => ih (n-k) (by omega) t (k+1)
        · simp [hk]

/-- Every Young diagram of the requested degree is literally indexed by this list. -/
theorem rowLens_in_partitionRows (μ : YoungDiagram) :
    μ.rowLens ∈ partitionRows μ.card μ.card := by
  rw [mem_partitionRows]
  refine ⟨μ.sum_rowLens_eq_card,μ.rowLens_sorted,fun x hx => ⟨μ.pos_of_mem_rowLens x hx,?_⟩⟩
  rw [← μ.sum_rowLens_eq_card]
  exact List.le_sum_of_mem hx

#print axioms mem_partitionRows
#print axioms rowLens_in_partitionRows
end KiwiLean.S0047
