module
public import KiwiLean.Wave50_8Runs
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup

/-! Local inverse-word lemmas for the descent-preserving slide argument. -/
@[expose] public section
namespace KiwiLean.Wave50_8

open List

private theorem position_adjacent_symm {a b : ℕ} (h : RunAdjacent a b) :
    RunAdjacent b a :=
  h.elim Or.inr Or.inl

/-- A vertex outside an adjacent, repetition-free run that is not adjacent to
its last position cannot be adjacent to any position besides the first. -/
theorem exterior_nonadjacent_tail (run : List ℕ) (x : ℕ)
    (hchain : run.IsChain RunAdjacent) (hnodup : run.Nodup) (hx : x ∉ run)
    (hend : ∀ z, run.getLast? = some z → ¬RunAdjacent x z) :
    ∀ y ∈ run.tail, ¬RunAdjacent x y := by
  induction run with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      obtain ⟨hab,hrest⟩ := isChain_cons_cons.mp hchain
      have hnrest := (nodup_cons.mp hnodup).2
      have hxrest : x ∉ b::rest := fun h => hx (mem_cons_of_mem a h)
      have he (z) (hz : (b::rest).getLast? = some z) : ¬RunAdjacent x z :=
        hend z (by simpa using hz)
      intro y hy
      rcases mem_cons.mp hy with eq | hy
      · subst y
        cases rest with
        | nil => exact he b rfl
        | cons c tail =>
          have hbc := (isChain_cons_cons.mp hrest).1
          have hac : a ≠ c := by
            intro eq
            apply (nodup_cons.mp hnodup).1
            rw [eq]
            exact mem_cons_of_mem b mem_cons_self
          intro hxb
          have eq : x = a ∨ x = c := by
            simp only [RunAdjacent] at hab hbc hxb
            omega
          exact hx (by rcases eq with rfl | rfl <;> simp)
      · exact ih hrest hnrest hxrest he y hy

/-- Move a letter before a consecutive subword. The only new pairwise tests
are between the moved letter and the letters it crosses. -/
theorem pairwise_slide_left {α : Type*} {R : α → α → Prop}
    (before crossed suffix : List α) (x : α)
    (h : (before ++ (crossed ++ x::suffix)).Pairwise R)
    (hcross : ∀ y ∈ crossed, R x y) :
    (before ++ x::(crossed ++ suffix)).Pairwise R := by
  obtain ⟨hp,hsub,hpSub⟩ := pairwise_append.mp h
  obtain ⟨hc,hxs,hcXs⟩ := pairwise_append.mp hsub
  obtain ⟨hxs',hs⟩ := pairwise_cons.mp hxs
  apply pairwise_append.mpr
  refine ⟨hp,pairwise_cons.mpr ⟨?_,?_⟩,?_⟩
  · intro y hy
    exact (mem_append.mp hy).elim (hcross y) (hxs' y)
  · exact pairwise_append.mpr ⟨hc,hs,fun y hy z hz => hcXs y hy z (mem_cons_of_mem x hz)⟩
  · intro a ha b hb
    apply hpSub a ha b
    simpa [or_assoc,or_left_comm,or_comm] using hb

/-- Move a letter to the slot after the first `k` letters of an adjacent run. -/
def slideLeft {α : Type*} (before run after : List α) (x : α) (k : ℕ) : List α :=
  (before ++ run.take k) ++ x::(run.drop k ++ after)

/-- Moving a letter changes no multiplicities. -/
theorem slideLeft_perm {α : Type*} (before run after : List α) (x : α) (k : ℕ) :
    (slideLeft before run after x k).Perm (before ++ (run ++ x::after)) := by
  unfold slideLeft
  simpa only [append_assoc, ← append_assoc (run.take k) (run.drop k) (x::after),
    take_append_drop] using
    (perm_middle.symm : (x::(run.drop k ++ after)).Perm
      (run.drop k ++ x::after)).append_left (before ++ run.take k)

/-- Moving an exterior letter left through a run preserves the pairwise
extension property when the letter never crosses a positional neighbor. -/
theorem pairwise_slide_through_run {R : ℕ → ℕ → Prop} {before run after : List ℕ} {x : ℕ}
    (h : (before ++ (run ++ x::after)).Pairwise R)
    (hchain : run.IsChain RunAdjacent) (hnodup : run.Nodup) (hx : x ∉ run)
    (hend : ∀ z, run.getLast? = some z → ¬RunAdjacent x z)
    (hrel : ∀ y, ¬RunAdjacent x y → R x y) {k : ℕ} (hk : 0 < k) :
    (slideLeft before run after x k).Pairwise R := by
  have admissible := exterior_nonadjacent_tail run x hchain hnodup hx hend
  have sub : ∀ y ∈ run.drop k, y ∈ run.tail := by
    intro y hy
    cases run with
    | nil => simp at hy
    | cons a l =>
      cases k with
      | zero => omega
      | succ k =>
        exact mem_of_mem_drop (by simpa using hy)
  unfold slideLeft
  apply pairwise_slide_left
  · rwa [append_assoc, ←append_assoc (run.take k) (run.drop k), take_append_drop]
  · exact fun y hy => hrel y (admissible y (sub y hy))

/-- The moved letter's index distinguishes all insertion slots. -/
theorem slide_through_run_injective {α : Type*} [DecidableEq α]
    (before run after : List α) (x : α) (hp : x ∉ before) (hr : x ∉ run) :
    Function.Injective (fun k : Fin run.length => slideLeft before run after x (k.val+1)) := by
  intro a b h
  have ix (k : Fin run.length) :
      (slideLeft before run after x (k.val+1)).idxOf x = before.length+(k.val+1) := by
    have habs : x ∉ before ++ run.take (k.val+1) := by
      simp only [mem_append,not_or]
      exact ⟨hp,fun h => hr (mem_of_mem_take h)⟩
    rw [slideLeft,idxOf_append_of_notMem habs,length_append,length_take,
      min_eq_left (by omega : k.val+1 ≤ run.length)]
    simp
  have he := congrArg (fun l : List α => l.idxOf x) h
  rw [ix,ix] at he
  apply Fin.ext
  omega

#print axioms slideLeft_perm
#print axioms exterior_nonadjacent_tail
#print axioms pairwise_slide_through_run
#print axioms slide_through_run_injective

end KiwiLean.Wave50_8
