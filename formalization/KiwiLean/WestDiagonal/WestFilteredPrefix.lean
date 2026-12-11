import KiwiLean.WestDiagonal.WestPreFlush

namespace KiwiLean.Wave56_7

def westKeep (b : ℕ) (w : List ℕ) : List ℕ :=
  w.filter (fun a => decide (b ≤ a))

theorem westKeep_mem {b a : ℕ} {w : List ℕ} :
    a ∈ westKeep b w ↔ a ∈ w ∧ b ≤ a := by
  simp [westKeep]

@[simp] theorem westKeep_nil (b : ℕ) : westKeep b [] = [] := rfl
@[simp] theorem westKeep_append (b : ℕ) (l r : List ℕ) :
    westKeep b (l++r) = westKeep b l ++ westKeep b r := List.filter_append l r
theorem all_not_mem_nil {w : List ℕ} (h : ∀ a, a ∉ w) : w = [] := by
  cases w with
  | nil => rfl
  | cons a r => exact (h a (by simp)).elim

theorem westKeep_nodup (b : ℕ) (w : List ℕ) (h : w.Nodup) : (westKeep b w).Nodup :=
  h.filter _

theorem westKeep_cons_of_le {a b : ℕ} {w : List ℕ} (h : b ≤ a) :
    westKeep b (a::w) = a::westKeep b w := by simp [westKeep,h]

theorem westKeep_cons_of_lt {a b : ℕ} {w : List ℕ} (h : a < b) :
    westKeep b (a::w) = westKeep b w := by simp [westKeep,not_le_of_gt h]

/-- Passing through the stack commutes with restriction to an upper
interval of labels. -/
theorem westStackSort_keep (b : ℕ) (w : List ℕ) (hN : w.Nodup) :
    westStackSort (westKeep b w) = westKeep b (westStackSort w) := by
  by_cases hn : w = []
  · subst w; simp
  · obtain ⟨l,r,a,h,ha,hm,hl,hr⟩ := west_max_split_exists hn hN
    by_cases hab : b ≤ a
    · have hma : ∀ t ∈ westKeep b l ++ a :: westKeep b r, t ≤ a := by
        intro t ht
        apply hm t
        rw [h]
        obtain ht | ht := List.mem_append.mp ht
        · exact List.mem_append_left _ (westKeep_mem.mp ht).1
        · rcases List.mem_cons.mp ht with rfl | ht
          · simp
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (westKeep_mem.mp ht).1)
      have hml : a ∉ westKeep b l := fun H => ha (westKeep_mem.mp H).1
      rw [h] at hm ⊢
      rw [westKeep_append,westKeep_cons_of_le hab,westStackSort_split _ _ _ hml hma,
        westStackSort_split _ _ _ ha hm,westKeep_append,westKeep_append]
      rw [westStackSort_keep b l hl,westStackSort_keep b r hr,westKeep_cons_of_le hab]
      simp
    · have hx : westKeep b w = [] := all_not_mem_nil (by
        intro t ht
        exact hab ((westKeep_mem.mp ht).2.trans (hm _ (westKeep_mem.mp ht).1)))
      have hy : westKeep b (westStackSort w) = [] := all_not_mem_nil (by
        intro t ht
        exact hab ((westKeep_mem.mp ht).2.trans (hm _ ((westStackSort_mem w hN _).mp (westKeep_mem.mp ht).1))))
      simp [hx,hy]
termination_by w.length
decreasing_by all_goals rw [h]; simp only [List.length_append,List.length_cons]; omega

/-- Prefix before a designated minimum evolves by the unflushed pass. -/
theorem westStackSort_prefix_min (b : ℕ) (l r : List ℕ)
    (hN : (l ++ b :: r).Nodup) (hMin : ∀ a ∈ l++r, b < a) :
    ∃ s, westStackSort (l ++ b :: r) = westPreFlush l ++ b :: s := by
  let w := l ++ b :: r
  have hn : w ≠ [] := by simp [w]
  obtain ⟨aL,aR,a,he,ha,hm,hL,hR⟩ := west_max_split_exists hn hN
  have haW : a ∈ w := by rw [he]; simp
  rcases List.mem_append.mp haW with hLeft | hRest
  · obtain ⟨u,v,e⟩ := List.append_of_mem hLeft
    have hNu : (u ++ a :: v).Nodup := e ▸ (List.nodup_append'.mp hN).1
    have hu : a ∉ u := fun h => (List.nodup_append'.mp hNu).2.2 h (by simp)
    have hmU : ∀ d ∈ u ++ a :: v, d ≤ a := by
      intro d hd
      exact hm _ (List.mem_append_left _ (e.symm ▸ hd))
    have hW : w = u ++ a :: (v ++ b :: r) := by simp [w,e,List.append_assoc]
    have hmW : ∀ d ∈ u ++ a :: (v ++ b :: r), d ≤ a := by simpa only [← hW] using hm
    have hV : (v ++ b :: r).Nodup := by
      change w.Nodup at hN
      rw [hW] at hN
      exact (List.nodup_cons.mp (List.nodup_append'.mp hN).2.1).2
    have hMv : ∀ d ∈ v++r, b < d := by
      intro d hd; apply hMin
      rcases List.mem_append.mp hd with hd | hd
      · rw [e]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hd))
      · exact List.mem_append_right _ hd
    obtain ⟨s,hs⟩ := westStackSort_prefix_min b v r hV hMv
    refine ⟨s++[a],?_⟩
    change westStackSort w = _
    rw [hW,westStackSort_split _ _ _ hu hmW,hs,e,westPreFlush_split _ _ _ hu hmU]
    simp [List.append_assoc]
  · rcases List.mem_cons.mp hRest with haB | hRight
    · subst a
      have he : l++r = [] := all_not_mem_nil (by
        intro z hz
        have h₁ := hMin z hz
        have h₂ : z ∈ w := by
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_left _ hz
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)
        exact (not_le_of_gt h₁) (hm z h₂))
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he
      refine ⟨[],?_⟩
      simp only [List.nil_append,westPreFlush_nil]
      calc westStackSort [b] = westStackSort [] ++ westStackSort [] ++ [b] :=
             westStackSort_split [] [] b (by simp) (by simp)
           _ = [b] := by simp
    · obtain ⟨u,v,e⟩ := List.append_of_mem hRight
      have hW : w = (l ++ b :: u) ++ a :: v := by simp [w,e,List.append_assoc]
      have hNW : ((l ++ b :: u) ++ a :: v).Nodup := by rw [← hW]; exact hN
      have hUl : a ∉ l ++ b :: u := fun h => (List.nodup_append'.mp hNW).2.2 h (by simp)
      have hmW : ∀ d ∈ (l ++ b :: u) ++ a :: v, d ≤ a := by simpa only [← hW] using hm
      have hMu : ∀ d ∈ l++u, b < d := by
        intro d hd; apply hMin
        rcases List.mem_append.mp hd with hd | hd
        · exact List.mem_append_left _ hd
        · rw [e]; exact List.mem_append_right _ (List.mem_append_left _ hd)
      obtain ⟨s,hs⟩ := westStackSort_prefix_min b l u (List.nodup_append'.mp hNW).1 hMu
      refine ⟨s ++ westStackSort v ++ [a],?_⟩
      change westStackSort w = _
      rw [hW,westStackSort_split _ _ _ hUl hmW,hs]
      simp [List.append_assoc]
termination_by l.length+r.length
decreasing_by
  all_goals rw [e]; simp only [List.length_append,List.length_cons]; omega

#print axioms westStackSort_prefix_min
end KiwiLean.Wave56_7
