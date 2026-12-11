import Mathlib.Data.Finset.Sort
import KiwiLean.AuditD7.Numeric
import Mathlib.Data.List.Nodup

namespace KiwiLean.AuditD7
set_option maxHeartbeats 500000

theorem seed_eq_of_type {x y : Fin 15} (h : rowType x = rowType y) (j : Fin 6) :
    seed x j = seed y j := by simp [seed, seed0, h]

theorem goodRowsB_spec (n : ℕ) (s : List (Fin 15)) (hs : s.length = n) :
    goodRowsB n s = true ↔ detOfRowList n s ≠ 0 := by
  unfold goodRowsB
  split
  · simp
  · rename_i h
    have hz : detOfRowList n s = 0 := by
      rw [List.nodup_iff_eq_of_getElem_eq] at h
      push Not at h
      obtain ⟨i, j, hi, hj, hij, hne⟩ := h
      let i' : Fin n := ⟨i, by simpa [hs] using hi⟩
      let j' : Fin n := ⟨j, by simpa [hs] using hj⟩
      let M : Matrix (Fin n) (Fin n) ℤ :=
        Matrix.of (fun a b => seed (s[a.val]?.getD 0) ⟨b.val % 6, Nat.mod_lt _ (by decide)⟩)
      change detRec n M = 0
      rw [detRec_eq n M]
      apply Matrix.det_zero_of_row_eq (i := i') (j := j')
      · exact fun he => hne (congrArg Fin.val he)
      · funext k
        change seed (s[i]?.getD 0) _ = seed (s[j]?.getD 0) _
        apply seed_eq_of_type
        have hi' : i < s.length := by simpa using hi
        have hj' : j < s.length := by simpa using hj
        rw [getElem?_pos s i hi', getElem?_pos s j hj']
        simpa using hij
    simp [hz]

#print axioms goodRowsB_spec

attribute [local irreducible] goodRowsB detOfRowList
def GoodSeedRows (n : ℕ) : Finset (Finset (Fin 15)) :=
  ((Finset.univ : Finset (Fin 15)).powersetCard n).filter
    (fun s => detOfRowList n s.sort ≠ 0)

def sortedGood (n : ℕ) : List (List (Fin 15)) :=
  ((List.finRange 15).sublistsLen n).filter (goodRowsB n)

theorem sort_mem_sublistsLen (s : Finset (Fin 15)) :
    s.sort ∈ (List.finRange 15).sublistsLen s.card := by
  apply List.mem_sublistsLen.mpr
  refine ⟨?_, by simp⟩
  apply List.sublist_of_subperm_of_sortedLE
  · apply List.subperm_of_subset (s.sort_nodup _)
    intro a _
    exact List.mem_finRange a
  · exact (s.sortedLT_sort).sortedLE
  · exact (List.sortedLT_finRange 15).sortedLE

theorem mem_sortedGood (s : Finset (Fin 15)) (n : ℕ) :
    s.sort ∈ sortedGood n ↔ s ∈ GoodSeedRows n := by
  simp only [sortedGood, List.mem_filter, GoodSeedRows, Finset.mem_filter,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨h, hd⟩
    have hc : s.card = n := (Finset.length_sort (s := s) (· ≤ ·)).symm.trans (List.length_of_sublistsLen h)
    refine ⟨hc, ?_⟩
    exact (goodRowsB_spec n s.sort ((Finset.length_sort (s := s) (· ≤ ·)).trans hc)).1 hd
  · rintro ⟨hc, hd⟩
    exact ⟨hc ▸ sort_mem_sublistsLen s, (goodRowsB_spec n s.sort ((Finset.length_sort (s := s) (· ≤ ·)).trans hc)).2 hd⟩

theorem sort_good (n : ℕ) :
    (GoodSeedRows n).image (fun s => s.sort) = (sortedGood n).toFinset := by
  ext l
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (mem_sortedGood s n).2 hs
  · intro hm
    have hl := (List.mem_sublistsLen.mp (List.mem_filter.mp hm).1).1
    have hsort : l.toFinset.sort = l :=
      (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange _).sublist hl)).2
        ((List.sortedLT_finRange _).sortedLE.pairwise.sublist hl)
    exact ⟨l.toFinset, (mem_sortedGood _ _).1 (hsort.symm ▸ hm), hsort⟩

theorem good_seed_card (n : ℕ) :
    (GoodSeedRows n).card = (sortedGood n).length := by
  have hn := (List.nodup_sublistsLen n (List.nodup_finRange 15)).filter (goodRowsB n)
  change (sortedGood n).Nodup at hn
  rw [← List.toFinset_card_of_nodup hn, ← sort_good]
  symm
  apply Finset.card_image_of_injective
  intro s t h
  simpa using congrArg List.toFinset h

#print axioms good_seed_card

theorem marked_seed_card (n : ℕ) :
    ((GoodSeedRows n).filter (0 ∈ ·)).card =
      (((List.finRange 15).sublistsLen n).filter (fun s => goodRowsB n s && s.contains 0)).length := by
  let l := (sortedGood n).filter (·.contains 0)
  have he : l = ((List.finRange 15).sublistsLen n).filter (fun s => goodRowsB n s && s.contains 0) := by
    simp [l, sortedGood, List.filter_filter, Bool.and_comm]
  rw [← he]
  have hn := ((List.nodup_sublistsLen n (List.nodup_finRange 15)).filter (goodRowsB n)).filter
      (fun s => s.contains 0)
  change l.Nodup at hn
  have him : ((GoodSeedRows n).filter (0 ∈ ·)).image (fun s => s.sort) = l.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, l, List.mem_filter,
      List.contains_iff_mem]
    constructor
    · rintro ⟨s, ⟨hs,hm⟩, rfl⟩
      exact ⟨(mem_sortedGood s n).2 hs, (Finset.mem_sort _).2 hm⟩
    · rintro ⟨hx, hm⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (show x ∈ (GoodSeedRows n).image (fun s => s.sort) by
        rw [sort_good]
        exact List.mem_toFinset.mpr hx)
      exact ⟨s, ⟨hs, (Finset.mem_sort _).1 hm⟩, rfl⟩
  rw [← List.toFinset_card_of_nodup hn, ← him]
  symm
  apply Finset.card_image_of_injective
  intro s t h
  simpa using congrArg List.toFinset h

#print axioms marked_seed_card
end KiwiLean.AuditD7
