import KiwiLean.WestDiagonal.WestPreFlush

namespace KiwiLean.Wave56_7

def StableEnd (w : List ℕ) : Prop :=
  ∃ (l : List ℕ) (a : ℕ), w = l ++ [a] ∧ a ∉ l ∧ ∀ x ∈ l, x ≤ a

theorem StableEnd.ne_nil {w : List ℕ} (h : StableEnd w) : w ≠ [] := by
  obtain ⟨l,a,rfl,_,_⟩ := h
  simp

theorem westStackSort_stable {w : List ℕ} (hN : w.Nodup) (hn : w ≠ []) :
    StableEnd (westStackSort w) := by
  obtain ⟨l,r,a,h,ha,hm,hl,hr⟩ := west_max_split_exists hn hN
  rw [h] at hm ⊢
  rw [westStackSort_split l r a ha hm]
  refine ⟨westStackSort l ++ westStackSort r,a,rfl,?_,?_⟩
  · intro hX
    rcases List.mem_append.mp hX with hX | hX
    · exact ha ((westStackSort_mem l hl _).mp hX)
    · rw [h] at hN
      exact (List.nodup_cons.mp (List.nodup_append'.mp hN).2.1).1
        ((westStackSort_mem r hr _).mp hX)
  · intro x hx
    apply hm x
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ ((westStackSort_mem l hl _).mp hx)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ ((westStackSort_mem r hr _).mp hx))

theorem StableEnd.preFlush_eq {w : List ℕ} (h : StableEnd w) :
    ∃ l, westPreFlush w = westStackSort l ∧ l.length+1 = w.length ∧ (w.Nodup → l.Nodup) := by
  obtain ⟨l,a,rfl,ha,hm⟩ := h
  have H : ∀ b ∈ l ++ a :: [], b ≤ a := by
    intro b hb
    rcases List.mem_append.mp hb with hh | hh
    · exact hm b hh
    · exact le_of_eq (List.mem_singleton.mp hh)
  refine ⟨l,?_,by simp,fun hn => (List.nodup_append'.mp hn).1⟩
  rw [westPreFlush_split l [] a ha H]
  simp

theorem StableEnd.loss_one {w : List ℕ} (h : StableEnd w) (hN : w.Nodup) :
    (westPreFlush w).length+1 = w.length := by
  obtain ⟨l,hl,e,hL⟩ := h.preFlush_eq
  rw [hl,(westStackSort_perm l (hL hN)).length_eq,e]

theorem StableEnd.next {w : List ℕ} (h : StableEnd w) (hN : w.Nodup)
    (hn : westPreFlush w ≠ []) : StableEnd (westPreFlush w) := by
  obtain ⟨l,hl,_,hL⟩ := h.preFlush_eq
  rw [hl] at hn ⊢
  exact westStackSort_stable (hL hN) (fun he => hn (by simp [he]))

theorem loss_two_of_not_stable {w : List ℕ} (hN : w.Nodup) (h0 : w ≠ [])
    (hn : ¬ StableEnd w) : (westPreFlush w).length+2 ≤ w.length := by
  obtain ⟨l,r,a,h,ha,hm,hl,hr⟩ := west_max_split_exists h0 hN
  have hR : r ≠ [] := by
    intro hR
    subst r
    exact hn ⟨l,a,h,ha,fun x hx => hm x (h ▸ List.mem_append_left _ hx)⟩
  have H := westPreFlush_shrinks r hr hR
  rw [h] at hm ⊢
  rw [westPreFlush_split l r a ha hm]
  simp only [List.length_append,List.length_cons,(westStackSort_perm l hl).length_eq]
  omega

theorem westPreFlush_iterate_nodup (w : List ℕ) (hN : w.Nodup) (k : ℕ) :
    ((westPreFlush^[k]) w).Nodup := by
  induction k with
  | zero => exact hN
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact westPreFlush_nodup _ ih

theorem westPreFlush_iterate_nil (k : ℕ) : (westPreFlush^[k]) [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply',ih]

theorem westPreFlush_iterate_len_le (k : ℕ) (w : List ℕ) (hN : w.Nodup) :
    ((westPreFlush^[k]) w).length ≤ w.length-k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : w = []
    · subst w; simp [westPreFlush_iterate_nil]
    have H := westPreFlush_shrinks w hN h0
    exact (ih _ (westPreFlush_nodup w hN)).trans (by omega)

theorem westPreFlush_iterate_len_stable (k : ℕ) (w : List ℕ) (hN : w.Nodup)
    (h : StableEnd w) : ((westPreFlush^[k]) w).length = w.length-k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have H := h.loss_one hN
    by_cases h0 : westPreFlush w = []
    · rw [h0,westPreFlush_iterate_nil]
      simp only [h0,List.length_nil] at H
      simp only [List.length_nil]
      omega
    · rw [ih _ (westPreFlush_nodup _ hN) (h.next hN h0)]
      omega

#print axioms westPreFlush_iterate_len_stable

def PreFlushSurvives (k : ℕ) (w : List ℕ) : Prop := (westPreFlush^[k]) w ≠ []

theorem PreFlushSurvives.length_gt {k : ℕ} {w : List ℕ} (hN : w.Nodup)
    (h : PreFlushSurvives k w) : k < w.length := by
  have H := westPreFlush_iterate_len_le k w hN
  have hP : 0 < ((westPreFlush^[k]) w).length := List.length_pos_iff.mpr h
  omega

theorem preFlushSurvives_succ (k : ℕ) (w : List ℕ) :
    PreFlushSurvives (k+1) w ↔ PreFlushSurvives k (westPreFlush w) := by
  unfold PreFlushSurvives
  rw [Function.iterate_succ_apply]

theorem StableEnd.survives_iff {k : ℕ} {w : List ℕ} (hN : w.Nodup)
    (h : StableEnd w) : PreFlushSurvives k w ↔ k < w.length := by
  rw [PreFlushSurvives, ← List.length_pos_iff,westPreFlush_iterate_len_stable k w hN h]
  omega

theorem preFlushSurvives_tight {k : ℕ} {w : List ℕ} (hk : 0 < k)
    (hN : w.Nodup) (hL : w.length = k+1) : PreFlushSurvives k w ↔ StableEnd w := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h' := (preFlushSurvives_succ j w).mp h
    have H := h'.length_gt (westPreFlush_nodup _ hN)
    have h0 : w ≠ [] := by intro e; simp [e] at hL
    have H' := loss_two_of_not_stable hN h0 hn
    omega
  · intro h
    exact (h.survives_iff hN).mpr (by omega)

/-- Near the maximum possible pass count only two unstable passes can
precede a stable pass. The statement describes an exact criterion for
every distinct-letter prefix, without any bound on its alphabet. -/
theorem preFlushSurvives_three {k : ℕ} {w : List ℕ}
    (hk : 3 ≤ k) (hN : w.Nodup) (hL : w.length ≤ k+3) :
    PreFlushSurvives k w ↔
      (k < w.length ∧ StableEnd w) ∨
      (k ≤ (westPreFlush w).length ∧ StableEnd (westPreFlush w)) ∨
      ((westPreFlush w).length = k+1 ∧ (westPreFlush (westPreFlush w)).length = k-1 ∧
        StableEnd (westPreFlush (westPreFlush w))) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hNp : (westPreFlush w).Nodup := westPreFlush_nodup w hN
  constructor
  · intro ht
    have hwl := ht.length_gt hN
    by_cases h : StableEnd w
    · exact Or.inl ⟨hwl,h⟩
    refine Or.inr ?_
    have hw0 : w ≠ [] := by intro e; simp [e] at hwl
    have H₁ : (westPreFlush w).length+2 ≤ w.length := loss_two_of_not_stable hN hw0 h
    have hp : PreFlushSurvives j (westPreFlush w) := (preFlushSurvives_succ j w).mp ht
    have hpl := hp.length_gt hNp
    by_cases hs : StableEnd (westPreFlush w)
    · exact Or.inl ⟨by omega,hs⟩
    have hp0 : (westPreFlush w) ≠ [] := by intro e; simp [e] at hpl
    have H₂ := loss_two_of_not_stable hNp hp0 hs
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hpp := (preFlushSurvives_succ r (westPreFlush w)).mp hp
    have hNp' := westPreFlush_nodup _ hNp
    have hPPL := hpp.length_gt hNp'
    have hEq : (westPreFlush (westPreFlush w)).length = r+1 := by omega
    exact Or.inr ⟨by omega,by omega, (preFlushSurvives_tight (by omega) hNp' hEq).mp hpp⟩
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨_,h₂,h₃⟩)
    · exact (h₂.survives_iff hN).mpr h₁
    · exact (preFlushSurvives_succ j w).mpr ((h₂.survives_iff hNp).mpr (by omega))
    · apply (preFlushSurvives_succ j w).mpr
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact (preFlushSurvives_succ r (westPreFlush w)).mpr
        ((h₃.survives_iff (westPreFlush_nodup _ hNp)).mpr (by omega))

#print axioms preFlushSurvives_three
end KiwiLean.Wave56_7
