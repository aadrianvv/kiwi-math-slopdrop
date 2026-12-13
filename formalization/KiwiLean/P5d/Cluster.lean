import KiwiLean.P5d.GreedyShear

/-! Clusters near an anchor admit many possible deterministic cuts.
Taking a union over all possible first indices removes the anchor. -/
namespace KiwiLean.P5d
open Finset
open scoped Classical
noncomputable section

variable {N d L u i : ℕ} {D : ℝ} {x : ℕ → VectorD d} {s : Finset ℕ}

def Cluster (N : ℕ) (D : ℝ) (L : ℕ) (x : ℕ → VectorD d) :=
  ∃ s ⊆ range N, L ≤ s.card ∧ SmallDiameter (walk x) D s ∧
    ∀ j ∈ s, dist (walk x j) 0 ≤ D

def suffixHits (s : Finset ℕ) (i : ℕ) := s.filter (fun j ↦ i ≤ j)

theorem cluster_suffix (hs : s ⊆ range N) (hd : SmallDiameter (walk x) D s)
    (hi : i ∈ s) (hL : L ≤ (suffixHits s i).card) :
    Cluster (N-i) D L (shiftWord i x) := by
  let S := suffixHits s i
  have hh (j : ℕ) (hj : j ∈ S) : j ∈ s ∧ i ≤ j := mem_filter.mp hj
  have hv (j : ℕ) (hj : j ∈ S) : walk x j = walk x i + walk (shiftWord i x) (j-i) := by
    rw [← walk_cut,Nat.add_sub_of_le (hh j hj).2]
  refine ⟨S.image (fun j ↦ j-i),?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    have := mem_range.mp (hs (hh j hj).1)
    have := (hh j hj).2
    exact mem_range.mpr (by omega)
  · have hin : Set.InjOn (fun j ↦ j-i) S := by
      intro b hb c hc he
      change b-i = c-i at he
      have := (hh b hb).2
      have := (hh c hc).2
      omega
    rwa [card_image_of_injOn hin]
  · intro b hb c hc
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
    have h := hd j (hh j hj).1 k (hh k hk).1
    rw [hv j hj,hv k hk,dist_add_left] at h
    exact h
  · intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have h := hd j (hh j hj).1 i hi
    rw [hv j hj] at h
    exact (dist_add_left (walk x i) (walk (shiftWord i x) (j-i)) (0:VectorD d)).symm.le.trans
      (by rw [add_zero]; exact h)

theorem many_suffixes (h : L+u ≤ s.card) :
    u ≤ (s.filter (fun i ↦ L ≤ (suffixHits s i).card)).card := by
  let A := s.filter (fun i ↦ L ≤ (suffixHits s i).card)
  let B := s \ A
  by_cases hn : B.Nonempty
  · let i := B.min' hn
    have hi : i ∈ B := min'_mem B hn
    have hb : (suffixHits s i).card < L := by
      apply lt_of_not_ge
      exact fun he ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,he⟩)
    have hb' : B ⊆ suffixHits s i := fun j hj ↦
      mem_filter.mpr ⟨(mem_sdiff.mp hj).1,min'_le B j hj⟩
    have hl := (card_le_card hb').trans_lt hb
    have ha : A ⊆ s := filter_subset _ _
    unfold B at hl
    rw [card_sdiff_of_subset ha] at hl
    change u ≤ A.card
    omega
  · have ha : s ⊆ A := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
    exact (Nat.le_add_left _ _).trans (h.trans (card_le_card ha))

theorem Cluster.cuts (h : Cluster N D (L+u) x) :
    u ≤ ((range N).filter (fun i ↦ dist (walk x i) 0 ≤ D ∧
      Cluster (N-i) D L (shiftWord i x))).card := by
  obtain ⟨s,hs,hcard,hd,h₀⟩ := h
  apply (many_suffixes hcard).trans
  apply card_le_card
  intro i hi
  obtain ⟨hi,hL⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hs hi,h₀ i hi,cluster_suffix hs hd hi hL⟩

theorem cluster_of_not_occupation (h : ¬Occupation N (walk x) D L) :
    ∃ i < N, Cluster (N-i) D L (shiftWord i x) := by
  unfold Occupation at h
  push Not at h
  obtain ⟨s,hs,hd,hL⟩ := h
  have hn := card_pos.mp (Nat.zero_le _ |>.trans_lt hL)
  let i := s.min' hn
  have hi : i ∈ s := min'_mem s hn
  have he : suffixHits s i = s := filter_true_of_mem (fun j hj ↦ min'_le s j hj)
  refine ⟨i,mem_range.mp (hs hi),cluster_suffix hs hd hi ?_⟩
  rw [he]
  exact hL.le

#print axioms Cluster.cuts
#print axioms cluster_of_not_occupation
end
end KiwiLean.P5d
