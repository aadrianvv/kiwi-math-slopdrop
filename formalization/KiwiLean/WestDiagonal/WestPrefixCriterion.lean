import KiwiLean.WestDiagonal.WestFilteredPrefix
import KiwiLean.WestDiagonal.WestNearSurvival

namespace KiwiLean.Wave56_7

def highPrefix (b : ℕ) (w : List ℕ) : List ℕ :=
  (westKeep b w).takeWhile (fun a => decide (a ≠ b))

theorem highPrefix_split {b : ℕ} (l r : List ℕ) (h : b ∉ l) :
    highPrefix b (l ++ b :: r) = westKeep b l := by
  unfold highPrefix
  rw [westKeep_append,westKeep_cons_of_le le_rfl]
  have hP : ∀ a ∈ westKeep b l, decide (a ≠ b) = true := by
    intro a ha
    exact decide_eq_true (show a ≠ b from fun he => h (he ▸ (westKeep_mem.mp ha).1))
  rw [List.takeWhile_append_of_pos hP]
  simp

theorem highPrefix_one_pass (b : ℕ) (w : List ℕ) (hN : w.Nodup) (hb : b ∈ w) :
    highPrefix b (westStackSort w) = westPreFlush (highPrefix b w) := by
  obtain ⟨l,r,hW⟩ := List.append_of_mem hb
  have HN : (l ++ b :: r).Nodup := hW ▸ hN
  have hL : b ∉ l := fun h => (List.nodup_append'.mp HN).2.2 h (by simp)
  have hR : b ∉ r := (List.nodup_cons.mp (List.nodup_append'.mp HN).2.1).1
  let L := westKeep b l
  let R := westKeep b r
  have wk : westKeep b w = L ++ b :: R := by
    rw [hW,westKeep_append,westKeep_cons_of_le le_rfl]
  have hQ : (L ++ b :: R).Nodup := wk ▸ westKeep_nodup b w hN
  have hM : ∀ a ∈ L++R, b < a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨ha',hle⟩ := westKeep_mem.mp ha
      exact lt_of_le_of_ne hle (fun he => hL (he ▸ ha'))
    · obtain ⟨ha',hle⟩ := westKeep_mem.mp ha
      exact lt_of_le_of_ne hle (fun he => hR (he ▸ ha'))
  obtain ⟨S,hS⟩ := westStackSort_prefix_min b L R hQ hM
  have hF : b ∉ westPreFlush L := by
    intro h
    exact hL (westKeep_mem.mp (westPreFlush_subset _ (List.nodup_append'.mp hQ).1 h)).1
  rw [highPrefix,hW,highPrefix_split l r hL]
  rw [← hW,← westStackSort_keep b w hN,wk,hS]
  have hP : ∀ a ∈ westPreFlush L, decide (a ≠ b) = true := by
    intro a ha
    exact decide_eq_true (show a ≠ b from fun he => hF (he ▸ ha))
  rw [List.takeWhile_append_of_pos hP]
  simp [L]

theorem westStackSort_iterate_perm (k : ℕ) (w : List ℕ) (hN : w.Nodup) :
    ((westStackSort^[k]) w).Perm w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (westStackSort_perm _ (ih.nodup_iff.mpr hN)).trans ih

theorem highPrefix_passes (k b : ℕ) (w : List ℕ) (hN : w.Nodup) (hb : b ∈ w) :
    highPrefix b ((westStackSort^[k]) w) = (westPreFlush^[k]) (highPrefix b w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have H := westStackSort_iterate_perm k w hN
    rw [Function.iterate_succ_apply',highPrefix_one_pass b _ (H.nodup_iff.mpr hN) (H.mem_iff.mpr hb),
      ih, Function.iterate_succ_apply']

theorem pairwise_iff_prefix_nil (w : List ℕ) (hN : w.Nodup) :
    w.Pairwise (· < ·) ↔ ∀ b ∈ w, highPrefix b w = [] := by
  constructor
  · intro h b hb
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hb
    have H := List.pairwise_append.mp h
    have hn : b ∉ l := fun hh => lt_irrefl b (H.2.2 _ hh _ (by simp))
    rw [highPrefix_split l r hn]
    exact all_not_mem_nil (fun a ha => (not_le_of_gt (H.2.2 _ (westKeep_mem.mp ha).1 _ (by simp)))
      (westKeep_mem.mp ha).2)
  · induction w with
    | nil => simp
    | cons a r ih =>
      intro h
      obtain ⟨hne,hNr⟩ := List.nodup_cons.mp hN
      have hh (b) (hb : b ∈ r) : a < b := by
        have hne' : a ≠ b := fun he => hne (he ▸ hb)
        by_contra! hle
        have Z := h b (List.mem_cons_of_mem _ hb)
        unfold highPrefix at Z
        rw [westKeep_cons_of_le hle] at Z
        simp [hne'] at Z
      apply List.pairwise_cons.mpr
      refine ⟨hh, ih hNr ?_⟩
      intro b hb
      have Z := h b (List.mem_cons_of_mem _ hb)
      unfold highPrefix at Z ⊢
      rwa [westKeep_cons_of_lt (hh b hb)] at Z

theorem sorted_after_passes_iff (k : ℕ) (w : List ℕ) (hN : w.Nodup) :
    ((westStackSort^[k]) w).Pairwise (· < ·) ↔
      ∀ b ∈ w, (westPreFlush^[k]) (highPrefix b w) = [] := by
  have H := westStackSort_iterate_perm k w hN
  rw [pairwise_iff_prefix_nil _ (H.nodup_iff.mpr hN)]
  exact ⟨fun h b hb => (highPrefix_passes k b w hN hb).symm ▸ h b (H.mem_iff.mpr hb),
    fun h b hb => highPrefix_passes k b w hN (H.mem_iff.mp hb) ▸ h b (H.mem_iff.mp hb)⟩

#print axioms sorted_after_passes_iff
end KiwiLean.Wave56_7
