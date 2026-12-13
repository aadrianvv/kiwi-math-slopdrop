module

public import KiwiLean.P16a.Colors
public import KiwiLean.P16a.BicycleMany

/-! Pairing labels at their first endpoints and recovering labels from any
subfamily of the resulting multigraph. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle

variable {ι V W C : Type} [DecidableEq ι] [DecidableEq V] [DecidableEq W] [DecidableEq C]

/-- All labels in the selected ordered pairs. -/
def labels (P : Finset (ι × ι)) := vertices Prod.fst Prod.snd P

/-- All `2 * P.card` labels are distinct, and the two labels in each pair
have a common first endpoint. -/
structure Pairing (x : ι → V) (P : Finset (ι × ι)) : Prop where
  count : (labels P).card = 2 * P.card
  same : ∀ p ∈ P, x p.1 = x p.2

private theorem labels_le (P : Finset (ι × ι)) : (labels P).card ≤ 2 * P.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

variable {x : ι → V} {P Q : Finset (ι × ι)}

omit [DecidableEq V] in
theorem Pairing.subset (h : Pairing x P) (hq : Q ⊆ P) : Pairing x Q := by
  refine ⟨le_antisymm (labels_le Q) ?_,fun p hp => h.same p (hq hp)⟩
  have he : labels P = labels Q ∪ labels (P \ Q) := by
    unfold labels
    rw [← vertices_union, union_sdiff_of_subset hq]
  have hcount := h.count
  rw [he] at hcount
  have := card_union_le (labels Q) (labels (P \ Q))
  have := labels_le (P \ Q)
  have := card_sdiff_add_card_eq_card hq
  omega

theorem Pairing.first_le (h : Pairing x P) : ((labels P).image x).card ≤ P.card := by
  have hs : (labels P).image x ⊆ P.image (fun p => x p.1) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨p,hp,rfl|rfl⟩ := (mem_vertices _ _).mp hi
    · exact mem_image_of_mem _ hp
    · exact mem_image.mpr ⟨p,hp,h.same p hp⟩
  exact (card_le_card hs).trans card_image_le

theorem labels_image (P : Finset (ι × ι)) (y : ι → W) :
    (labels P).image y = vertices (fun p => y p.1) (fun p => y p.2) P := by
  simp [labels, vertices, image_union, image_image, Function.comp_def]

/-- Repeatedly pair two labels with the same first endpoint until all the
unpaired labels have different first endpoints. -/
theorem pair_labels (A : Finset ι) (x : ι → V) :
    ∃ P : Finset (ι × ι), labels P ⊆ A ∧ Pairing x P ∧ A.card ≤ (A.image x).card + 2 * P.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : Set.InjOn x A
    · refine ⟨∅, by simp [labels, vertices], ⟨by simp [labels, vertices], by simp⟩, ?_⟩
      simp [card_image_of_injOn h]
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨i,hi,j,hj,hij,hne⟩ := h
    let B := A \ {i,j}
    have hsub : ({i,j} : Finset ι) ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
    have hlt : B ⊂ A := sdiff_ssubset hsub (by simp)
    obtain ⟨P,hP,hpair,hcard⟩ := ih B hlt
    have hdis : Disjoint ({i,j} : Finset ι) (labels P) := by
      exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hP h')).2 h
    have hnew : (i,j) ∉ P := by
      intro hp
      exact disjoint_left.mp hdis (mem_insert_self _ _)
        ((mem_vertices _ _).mpr ⟨(i,j),hp,Or.inl rfl⟩)
    have he : labels (insert (i,j) P) = {i,j} ∪ labels P := by
      rw [show insert (i,j) P = {(i,j)} ∪ P by simp]
      unfold labels
      rw [vertices_union]
      simp [vertices]
    have h2 : ({i,j} : Finset ι).card = 2 := by simp [hne]
    refine ⟨insert (i,j) P,?_,⟨?_,?_⟩,?_⟩
    · rw [he]
      exact union_subset hsub (hP.trans hlt.1)
    · rw [he,card_union_of_disjoint hdis,h2,hpair.count,card_insert_of_notMem hnew]
      omega
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact hij
      · exact hpair.same p hp
    · have hsize : B.card + 2 = A.card := by
        rw [← h2]
        exact card_sdiff_add_card_eq_card hsub
      have hsmall : (B.image x).card ≤ (A.image x).card :=
        card_le_card (image_subset_image hlt.1)
      rw [card_insert_of_notMem hnew]
      omega

/-- Two colors yield a family of disjoint equal-first-endpoint pairs. -/
theorem paired_colors (E : Finset ι) (x : ι → V) (c : ι → C) {v k : ℕ}
    (hv : 0 < v) (hk : 0 < k) (hx : (E.image x).card ≤ v)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card) :
    ∃ P : Finset (ι × ι), labels P ⊆ E ∧ Pairing x P ∧ ((labels P).image c).card ≤ 2 ∧
      min ((E.card:ℝ)/(4*k)) ((E.card:ℝ)^2/(16*v*k^2)) ≤ 2 * P.card := by
  obtain ⟨A,ha,hcolors,hgain⟩ := two_colors E x c hv hk hx hc hn
  obtain ⟨P,hp,hpair,hcount⟩ := pair_labels A x
  refine ⟨P,hp.trans ha,hpair,(card_le_card (image_subset_image hp)).trans hcolors,
    hgain.trans ?_⟩
  rw [sub_le_iff_le_add, add_comm]
  exact_mod_cast hcount

end KiwiLean.P16a
