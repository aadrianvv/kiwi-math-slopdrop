import KiwiLean.R552.BlockCompletions
import KiwiLean.R552.MarkedCounts
import KiwiLean.R549.Rigidity

/-! # Exact deletion comparison in every surviving block

Removing the endpoints of a matching internal to the blocks deletes
equally many vertices on the two sides of each block. Hence all free
edges have equal endpoint degrees, and the block graph has no triangles.
-/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {q d : ℕ}

private theorem left_partner {M : Finset (Sym2 (BlockVertices q d))}
    (hM : IsMatching (blockGraph q d) M) (i : Fin q) (a : (↑(removedLeft M i) : Type)) :
    ∃ b : (↑(removedRight M i) : Type), s((i,Sum.inl a.1),(i,Sum.inr b.1)) ∈ M := by
  obtain ⟨e,he,ha⟩ := mem_covered.mp (Finset.mem_filter.mp a.2).2
  obtain ⟨⟨j,b | b⟩,rfl⟩ := Sym2.mem_iff_exists.mp ha
  · have h := hM.1 _ he
    change (blockGraph q d).Adj (i,Sum.inl a.1) (j,Sum.inl b) at h
    simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at h
  · have h := hM.1 _ he
    change (blockGraph q d).Adj (i,Sum.inl a.1) (j,Sum.inr b) at h
    have hij : i = j := h.1
    subst j
    exact ⟨⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_covered.mpr ⟨_,he,Sym2.mem_iff.mpr (Or.inr rfl)⟩⟩⟩,he⟩

private theorem right_partner {M : Finset (Sym2 (BlockVertices q d))}
    (hM : IsMatching (blockGraph q d) M) (i : Fin q) (b : (↑(removedRight M i) : Type)) :
    ∃ a : (↑(removedLeft M i) : Type), s((i,Sum.inl a.1),(i,Sum.inr b.1)) ∈ M := by
  obtain ⟨e,he,hb⟩ := mem_covered.mp (Finset.mem_filter.mp b.2).2
  obtain ⟨⟨j,a | a⟩,rfl⟩ := Sym2.mem_iff_exists.mp hb
  · have h := hM.1 _ he
    change (blockGraph q d).Adj (i,Sum.inr b.1) (j,Sum.inl a) at h
    have hij : i = j := h.1
    subst j
    exact ⟨⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_covered.mpr ⟨_,he,Sym2.mem_iff.mpr (Or.inr rfl)⟩⟩⟩,Sym2.eq_swap ▸ he⟩
  · have h := hM.1 _ he
    change (blockGraph q d).Adj (i,Sum.inr b.1) (j,Sum.inr a) at h
    simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at h

private def matchedSides {M : Finset (Sym2 (BlockVertices q d))}
    (hM : IsMatching (blockGraph q d) M) (i : Fin q) :
    (↑(removedLeft M i) : Type) ≃ (↑(removedRight M i) : Type) := by
  let f (a : (↑(removedLeft M i) : Type)) : (↑(removedRight M i) : Type) :=
    (left_partner hM i a).choose
  have hf (a : (↑(removedLeft M i) : Type)) :
      s((i,Sum.inl a.1),(i,Sum.inr (f a).1)) ∈ M :=
    (left_partner hM i a).choose_spec
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a a' h
    have he : s((i,Sum.inl a.1),(i,Sum.inr (f a).1)) =
        s((i,Sum.inl a'.1),(i,Sum.inr (f a).1)) :=
      hM.eq_of_incident (hf a) (h.symm ▸ hf a') (v := (i,Sum.inr (f a).1))
        (Sym2.mem_iff.mpr (Or.inr rfl)) (Sym2.mem_iff.mpr (Or.inr rfl))
    rcases Sym2.eq_iff.mp he with he | he
    · exact Subtype.ext (Sum.inl.inj (congrArg Prod.snd he.1))
    · exact False.elim (Sum.inl_ne_inr (congrArg Prod.snd he.1))
  · intro b
    obtain ⟨a,ha⟩ := right_partner hM i b
    have he := hM.eq_of_incident (hf a) ha (v := (i,Sum.inl a.1))
      (Sym2.mem_iff.mpr (Or.inl rfl)) (Sym2.mem_iff.mpr (Or.inl rfl))
    refine ⟨a,?_⟩
    rcases Sym2.eq_iff.mp he with he | he
    · exact Subtype.ext (Sum.inr.inj (congrArg Prod.snd he.2))
    · exact False.elim (Sum.inl_ne_inr (congrArg Prod.snd he.1))

theorem removed_card_eq {M : Finset (Sym2 (BlockVertices q d))}
    (hM : IsMatching (blockGraph q d) M) (i : Fin q) :
    (removedLeft M i).card = (removedRight M i).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (matchedSides hM i)

theorem freeDegree_block_left (M : Finset (Sym2 (BlockVertices q d))) (i : Fin q) (a : Fin d) :
    freeDegree (blockGraph q d) M (i,Sum.inl a) = d - (removedRight M i).card := by
  let j : Fin d ↪ BlockVertices q d := ⟨fun x => (i,Sum.inr x),fun _ _ h => Sum.inr.inj (congrArg Prod.snd h)⟩
  have h : freeNeighbors (blockGraph q d) M (i,Sum.inl a) = ((removedRight M i)ᶜ).map j := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hq⟩ := (mem_freeNeighbors _).mp hz
      obtain ⟨l,b | b⟩ := z
      · simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at hq
      · have he : l = i := hq.1.symm
        subst l
        exact Finset.mem_map_of_mem j (Finset.mem_compl.mpr fun h =>
          (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mp h).2)
    · intro hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hz
      refine (mem_freeNeighbors _).mpr ⟨?_,?_⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
          Finset.mem_compl.mp hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)⟩
      · change i = i ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj (.inl a) (.inr b)
        exact ⟨rfl,by simp [completeBipartiteGraph_adj]⟩
  rw [freeDegree,h,Finset.card_map,Finset.card_compl,Fintype.card_fin]

theorem freeDegree_block_right (M : Finset (Sym2 (BlockVertices q d))) (i : Fin q) (a : Fin d) :
    freeDegree (blockGraph q d) M (i,Sum.inr a) = d - (removedLeft M i).card := by
  let j : Fin d ↪ BlockVertices q d := ⟨fun x => (i,Sum.inl x),fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)⟩
  have h : freeNeighbors (blockGraph q d) M (i,Sum.inr a) = ((removedLeft M i)ᶜ).map j := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hq⟩ := (mem_freeNeighbors _).mp hz
      obtain ⟨l,b | b⟩ := z
      · have he : l = i := hq.1.symm
        subst l
        exact Finset.mem_map_of_mem j (Finset.mem_compl.mpr fun h =>
          (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mp h).2)
      · simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at hq
    · intro hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hz
      refine (mem_freeNeighbors _).mpr ⟨?_,?_⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he =>
          Finset.mem_compl.mp hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)⟩
      · change i = i ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj (.inr a) (.inl b)
        exact ⟨rfl,by simp [completeBipartiteGraph_adj]⟩
  rw [freeDegree,h,Finset.card_map,Finset.card_compl,Fintype.card_fin]

theorem freeDegree_eq_on_block_edge {M : Finset (Sym2 (BlockVertices q d))}
    (hM : IsMatching (blockGraph q d) M) {u v : BlockVertices q d}
    (huv : (blockGraph q d).Adj u v) :
    freeDegree (blockGraph q d) M u = freeDegree (blockGraph q d) M v := by
  obtain ⟨i,a | a⟩ := u <;> obtain ⟨j,b | b⟩ := v
  · simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at huv
  · have he : i = j := huv.1
    subst j
    rw [freeDegree_block_left,freeDegree_block_right,removed_card_eq hM]
  · have he : i = j := huv.1
    subst j
    rw [freeDegree_block_left,freeDegree_block_right,removed_card_eq hM]
  · simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at huv

theorem blockGraph_noTriangle (q d : ℕ) :
    ¬ KiwiLean.R549.TriangleWitness (blockGraph q d) := by
  rintro ⟨⟨i,a | a⟩,⟨j,b | b⟩,⟨k,c | c⟩,hab,hac,hbc⟩ <;>
    simp [blockGraph,sameIndex,completeBipartiteGraph_adj] at *

end KiwiLean.R552
