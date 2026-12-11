import KiwiLean.ClumsyPacking.AuditA4Incidence

namespace KiwiLean.AuditA4
open scoped BigOperators

variable {ι G : Type*} [DecidableEq ι] [DecidableEq G] [AddCommGroup G]

def translateTile (S : ι → Finset G) (a : ι × G) : Finset G :=
  (S a.1).map (Equiv.addLeft a.2).toEmbedding

def isPacking (S : ι → Finset G) (F : Finset (ι × G)) : Prop :=
  ∀ a∈F, ∀ b∈F, a≠b → Disjoint (translateTile S a) (translateTile S b)

omit [DecidableEq ι] in
theorem hit_iff_not_disjoint (S : ι → Finset G) (a b : ι×G) :
    b.2 ∈ hitAnchors S a b.1 ↔ ¬Disjoint (translateTile S a) (translateTile S b) := by
  rw [mem_hitAnchors,Finset.not_disjoint_iff]
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    exact ⟨a.2+u,Finset.mem_map.mpr ⟨u,hu,rfl⟩,Finset.mem_map.mpr ⟨v,hv,h.symm⟩⟩
  · rintro ⟨x,ha,hb⟩
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp ha
    obtain ⟨v,hv,hf⟩ := Finset.mem_map.mp hb
    exact ⟨u,hu,v,hv,he.trans hf.symm⟩

omit [DecidableEq ι] in
theorem occupied_card (S : ι → Finset G) (F : Finset (ι×G)) (h : isPacking S F) :
    (F.biUnion (translateTile S)).card = ∑ a∈F,(S a.1).card := by
  rw [Finset.card_biUnion]
  · simp [translateTile]
  · exact h

theorem packing_insert_of_unblocked (S : ι → Finset G) (F : Finset (ι×G)) (b : ι×G)
    (hF : isPacking S F) (hb : ¬(blockers S F b.1 b.2).Nonempty) :
    isPacking S (insert b F) := by
  have H (a : ι×G) (ha : a∈F) : Disjoint (translateTile S a) (translateTile S b) := by
    by_contra! h
    exact hb ⟨a,Finset.mem_filter.mpr ⟨ha,(hit_iff_not_disjoint S a b).mpr h⟩⟩
  intro a ha c hc hne
  rcases Finset.mem_insert.mp ha with rfl | haF
  · rcases Finset.mem_insert.mp hc with rfl | hcF
    · exact (hne rfl).elim
    · exact (H c hcF).symm
  · rcases Finset.mem_insert.mp hc with rfl | hcF
    · exact H a haF
    · exact hF a haF c hcF hne

omit [DecidableEq ι] in
theorem not_mem_of_unblocked (S : ι → Finset G) (F : Finset (ι×G)) (b : ι×G)
    (hS : ∀ i,(S i).Nonempty) (hb : ¬(blockers S F b.1 b.2).Nonempty) : b∉F := by
  intro h
  obtain ⟨u,hu⟩ := hS b.1
  exact hb ⟨b,Finset.mem_filter.mpr ⟨h,mem_hitAnchors.mpr ⟨u,hu,u,hu,rfl⟩⟩⟩

variable [Fintype ι] [Fintype G]

theorem maximal_extension (S : ι → Finset G) (hS : ∀ i,(S i).Nonempty)
    {F : Finset (ι×G)} (hF : isPacking S F) :
    ∃ H, F⊆H ∧ isPacking S H ∧ ∀ c, maximalAt S H c := by
  classical
  let choices := (Finset.univ : Finset (ι×G)).powerset.filter (fun H => F⊆H ∧ isPacking S H)
  have hc : choices.Nonempty := ⟨F,by simp [choices,hF]⟩
  obtain ⟨H,hH,hmax⟩ := choices.exists_max_image Finset.card hc
  obtain ⟨hIncl,hPack⟩ := (Finset.mem_filter.mp hH).2
  refine ⟨H,hIncl,hPack,fun c x => ?_⟩
  by_contra h
  let b := (c,x)
  have hb : b∉H := not_mem_of_unblocked S H b hS h
  have hP : isPacking S (insert b H) := packing_insert_of_unblocked S H b hPack h
  have hI : F⊆insert b H := hIncl.trans (Finset.subset_insert _ _)
  have hChoice : insert b H ∈ choices := by simp [choices,hI,hP]
  have hCard := hmax (insert b H) hChoice
  rw [Finset.card_insert_of_notMem hb] at hCard
  omega

#print axioms occupied_card
#print axioms maximal_extension
end KiwiLean.AuditA4
