import KiwiLean.WestDiagonal.WestTopPassCriterion

namespace KiwiLean.Wave56_7

theorem westKeep_range_perm {n b : ℕ} {w : List ℕ}
    (h : w.Perm (List.range' 1 n)) (hb : 1 ≤ b) :
    (westKeep (b+1) w).Perm (List.range' (b+1) (n-b)) := by
  have H := h.nodup_iff.mpr List.nodup_range'
  apply (List.perm_ext_iff_of_nodup (westKeep_nodup _ _ H) List.nodup_range').mpr
  intro a
  rw [westKeep_mem,h.mem_iff,List.mem_range'_1,List.mem_range'_1]
  omega

theorem highPrefix_partition_lengths {n b : ℕ} (hb : 1 ≤ b) (l r : List ℕ)
    (h : (l ++ b :: r).Perm (List.range' 1 n)) :
    (highPrefix b (l ++ b :: r)).length + (westKeep (b+1) r).length = n-b := by
  have H := h.nodup_iff.mpr List.nodup_range'
  have hn : b ∉ l := fun hh => (List.nodup_append'.mp H).2.2 hh (by simp)
  have he : westKeep b l = westKeep (b+1) l := by
    unfold westKeep
    apply List.filter_congr
    intro x hx
    by_cases h : b ≤ x
    · have h' : b+1 ≤ x := by have H : x ≠ b := fun he => hn (he ▸ hx); omega
      simp [h,h']
    · have h' : ¬ b+1 ≤ x := by omega
      simp [h,h']
  have hp := (westKeep_range_perm h hb).length_eq
  rw [westKeep_append,westKeep_cons_of_lt (by omega : b < b+1),
    List.length_append,List.length_range'] at hp
  rw [highPrefix_split l r hn,he,hp]

theorem suffix_lower_filter_len {n b : ℕ} (l r : List ℕ)
    (h : (l ++ b :: r).Perm (List.range' 1 n)) :
    (r.filter (fun a => decide (a < b))).length ≤ b-1 := by
  have hN := h.nodup_iff.mpr List.nodup_range'
  have HN : r.Nodup := (List.nodup_cons.mp (List.nodup_append'.mp hN).2.1).2
  have H : r.filter (fun a => decide (a < b)) ⊆ List.range' 1 (b-1) := by
    intro a ha
    obtain ⟨ha,hb⟩ := List.mem_filter.mp ha
    have H := List.mem_range'_1.mp (h.mem_iff.mp
      (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
    exact List.mem_range'_1.mpr ⟨H.1,by
      have hh := of_decide_eq_true hb
      omega⟩
  have HH := List.Nodup.length_le_of_subset (HN.filter _) H
  simpa using HH

/-- All surviving witnesses for a near-maximal cutoff are among the
last three actual positions, not just among the smallest three keys. -/
theorem surviving_witness_last_three {n b : ℕ} (l r : List ℕ)
    (h : (l ++ b :: r).Perm (List.range' 1 n))
    (hS : PreFlushSurvives (n-4) (highPrefix b (l ++ b :: r))) :
    r.length ≤ 2 := by
  have hB := List.mem_range'_1.mp (h.mem_iff.mp (by simp : b ∈ l++b::r))
  have hN := h.nodup_iff.mpr List.nodup_range'
  have hR : b ∉ r := (List.nodup_cons.mp (List.nodup_append'.mp hN).2.1).1
  have hP := highPrefix_partition_lengths hB.1 l r h
  have hL := hS.length_gt (highPrefix_nodup _ hN)
  have hC := suffix_lower_filter_len l r h
  have hPart := (List.filter_append_perm (fun x => decide (x < b)) r).length_eq
  have he : r.filter (fun x => !decide (x < b)) = westKeep (b+1) r := by
    unfold westKeep
    apply List.filter_congr
    intro x hx
    have hne : x ≠ b := fun he => hR (he ▸ hx)
    by_cases hxb : x < b
    · have H : ¬ b+1 ≤ x := by omega
      simp [hxb,H]
    · have H : b+1 ≤ x := by omega
      simp [hxb,H]
  simp only [List.length_append,he] at hPart
  omega

#print axioms surviving_witness_last_three
end KiwiLean.Wave56_7
