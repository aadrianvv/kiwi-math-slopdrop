import KiwiLean.Wave56_7West
import Mathlib.Tactic
import Mathlib.Data.List.Nodup

namespace KiwiLean.Wave56_7

theorem west_max_split_exists {w : List ℕ} (hw : w ≠ []) (hN : w.Nodup) :
    ∃ (l r : List ℕ) (a : ℕ), w = l ++ a :: r ∧ a ∉ l ∧
      (∀ b ∈ w, b ≤ a) ∧ l.Nodup ∧ r.Nodup := by
  cases h : w.max? with
  | none => exact (hw (List.max?_eq_none_iff.mp h)).elim
  | some a =>
    obtain ⟨hl,hr,e⟩ := List.append_of_mem (List.max?_mem h)
    subst w
    have H := List.nodup_append'.mp hN
    exact ⟨hl,hr,a,rfl,fun ha => H.2.2 ha (by simp),
      (List.max?_eq_some_iff.mp h).2,H.1,(List.nodup_cons.mp H.2.1).2⟩

theorem westStackSort_perm (w : List ℕ) (hw : w.Nodup) :
    (westStackSort w).Perm w := by
  by_cases hn : w = []
  · subst w; simp
  · obtain ⟨l,r,a,h,ha,hm,hl,hr⟩ := west_max_split_exists hn hw
    rw [h] at hm ⊢
    rw [westStackSort_split l r a ha hm]
    have p := ((westStackSort_perm l hl).append (westStackSort_perm r hr)).append_right [a]
    have q : ((l++r)++[a]).Perm (a::(l++r)) := by
      simpa only [List.append_nil] using List.perm_middle (l₁:=l++r) (l₂:=[]) (a:=a)
    exact p.trans (q.trans (List.perm_middle (l₁:=l) (l₂:=r) (a:=a)).symm)
termination_by w.length
decreasing_by all_goals rw [h]; simp only [List.length_append,List.length_cons]; omega

theorem westStackSort_mem (w : List ℕ) (hw : w.Nodup) (a : ℕ) :
    a ∈ westStackSort w ↔ a ∈ w := (westStackSort_perm w hw).mem_iff

/-- The stack output strictly before the final flush. At the maximum
the full prefix is emitted; the maximum and the unflushed suffix are
retained on the stack. -/
def westPreFlush (w : List ℕ) : List ℕ :=
  match _h : w.max? with
  | none => []
  | some a =>
    westStackSort (w.take (w.idxOf a)) ++ westPreFlush (w.drop (w.idxOf a+1))
termination_by w.length
decreasing_by
  have H := List.idxOf_lt_length_of_mem (List.max?_mem _h)
  simp [List.length_drop]
  omega

@[simp] theorem westPreFlush_nil : westPreFlush [] = [] := by rw [westPreFlush]; rfl

theorem westPreFlush_split (l r : List ℕ) (a : ℕ) (hna : a ∉ l)
    (hmax : ∀ b ∈ l ++ a :: r, b ≤ a) :
    westPreFlush (l ++ a :: r) = westStackSort l ++ westPreFlush r := by
  have h : (l ++ a :: r).max? = some a := List.max?_eq_some_iff.mpr ⟨by simp,hmax⟩
  have hi : (l ++ a :: r).idxOf a = l.length := by
    rw [List.idxOf_append, List.idxOf_of_notMem hna]
    simp
  nth_rw 1 [westPreFlush]
  split
  · rename_i h0
    rw [h] at h0
    contradiction
  · rename_i b hb
    have e : b = a := Option.some.inj (hb.symm.trans h)
    subst b
    have ht : (l ++ a :: r).take l.length = l := by simp
    have hd : (l ++ a :: r).drop (l.length+1) = r := by simp
    rw [hi,ht,hd]

theorem westPreFlush_subset (w : List ℕ) (hw : w.Nodup) :
    westPreFlush w ⊆ w := by
  by_cases hn : w = []
  · subst w; simp
  · obtain ⟨l,r,a,h,ha,hm,hl,hr⟩ := west_max_split_exists hn hw
    rw [h] at hm ⊢
    rw [westPreFlush_split l r a ha hm]
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ ((westStackSort_mem l hl b).mp hb)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (westPreFlush_subset r hr hb))
termination_by w.length
decreasing_by rw [h]; simp; omega

theorem westPreFlush_nodup (w : List ℕ) (hw : w.Nodup) : (westPreFlush w).Nodup := by
  by_cases hn : w = []
  · subst w; simp
  · obtain ⟨l,r,a,h,ha,hm,hl,hr⟩ := west_max_split_exists hn hw
    rw [h] at hm hw ⊢
    rw [westPreFlush_split l r a ha hm]
    refine List.nodup_append'.mpr ⟨(westStackSort_perm l hl).nodup_iff.mpr hl,
      westPreFlush_nodup r hr,?_⟩
    intro b hb hb'
    exact (List.nodup_append'.mp hw).2.2 ((westStackSort_mem l hl b).mp hb)
      (List.mem_cons_of_mem _ (westPreFlush_subset r hr hb'))
termination_by w.length
decreasing_by rw [h]; simp; omega

theorem westPreFlush_length (w : List ℕ) (hw : w.Nodup) :
    (westPreFlush w).length ≤ w.length := by
  exact List.Nodup.length_le_of_subset (westPreFlush_nodup w hw) (westPreFlush_subset w hw)

theorem westPreFlush_shrinks (w : List ℕ) (hw : w.Nodup) (hn : w ≠ []) :
    (westPreFlush w).length < w.length := by
  obtain ⟨l,r,a,h,ha,hm,hl,hr⟩ := west_max_split_exists hn hw
  rw [h] at hm ⊢
  rw [westPreFlush_split l r a ha hm]
  simp only [List.length_append,List.length_cons,(westStackSort_perm l hl).length_eq]
  have H := westPreFlush_length r hr
  omega

#print axioms westPreFlush_shrinks
end KiwiLean.Wave56_7
