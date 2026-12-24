module

public import KiwiLean.SpeyerP2bcSupport.P2cRankSixLocalData

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem selected11_mem_of_bit (f : Fin 11↪E) {s : ℕ} (i : Fin 11) (hi : i∈mask11 s) :
    f i∈selected11 f s := ⟨i,hi,rfl⟩

omit [Fintype E] in
theorem selected11_pair (f : Fin 11↪E) {s : ℕ} (i j : Fin 11) (h : mask11 s={i,j}) :
    selected11 f s={f i,f j} := by
  simp only [selected11,h,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]

omit [Fintype E] in
theorem selected11_erase (f : Fin 11↪E) {s t : ℕ} (i : Fin 11) (h : mask11 t=(mask11 s).erase i) :
    selected11 f t=selected11 f s\{f i} := by
  rw [show (mask11 s).erase i=mask11 s\{i} by exact Finset.erase_eq _ _,←show mask11 (2^i.val)={i} by
    fin_cases i <;> decide] at h
  rw [←selected11_sdiff f h.symm]
  congr 1
  unfold selected11
  rw [show mask11 (2^i.val)={i} by fin_cases i <;> decide,Finset.coe_singleton,Set.image_singleton]

theorem zRank_insert_upper (M : Matroid E) (i : E) (S : Set E) :
    zRank M (insert i S)≤ zRank M S+1 := by
  have K : M.eRk S<⊤ := (M.eRk_le_encard S).trans_lt (Set.toFinite S).encard_lt_top
  have B := ENat.toNat_le_toNat (M.eRk_insert_le_add_one i S) (ENat.add_lt_top.mpr ⟨K,by simp⟩).ne
  rw [ENat.toNat_add K.ne (by simp)] at B
  change (M.eRk (insert i S)).toNat≤(M.eRk S).toNat+1 at B
  simp only [zRank]
  omega

omit [Fintype E] in
theorem selected_rank_cross (M : Matroid E) (P : ElevenCircuitPattern M) (F : NormalizedEleven M P)
    {s t : ℕ} (i j : Fin 11) (hA : i∈mask11 224) (hB : j∈mask11 1792)
    (ht : mask11 t={i,j}) (hs : mask11 31 ∪ mask11 t=mask11 s) :
    zRank M (selected11 F.numbering s)=6 := by
  rw [←selected11_union F.numbering hs,F.numberedC,selected11_pair F.numbering i j ht]
  apply P.cross
  · rw [←F.numberedA]; exact selected11_mem_of_bit F.numbering i hA
  · rw [←F.numberedB]; exact selected11_mem_of_bit F.numbering j hB

theorem selected_rank_single_above (M : Matroid E) (P : ElevenCircuitPattern M) (F : NormalizedEleven M P)
    {s : ℕ} (i : Fin 11) (ha : i∈mask11 224 ∨ i∈mask11 1792)
    (hs : mask11 s=insert i (mask11 31)) :
    zRank M (selected11 F.numbering s)=5 := by
  have H : selected11 F.numbering s=insert (F.numbering i) P.C := by
    rw [←F.numberedC]
    simp only [selected11,hs,Finset.coe_insert,Set.image_insert_eq]
  rw [H]
  rcases ha with ha|hb
  · have hi : F.numbering i∈P.A := F.numberedA ▸ selected11_mem_of_bit F.numbering i ha
    have hj : F.numbering 8∈P.B := F.numberedB ▸ selected11_mem_of_bit F.numbering 8 (by decide)
    have H₁ := zRank_mono M (show insert (F.numbering i) P.C⊆P.C∪P.A from
      insert_subset (Or.inr hi) subset_union_left)
    have H₂ := zRank_insert_upper M (F.numbering 8) (insert (F.numbering i) P.C)
    have EQ : insert (F.numbering 8) (insert (F.numbering i) P.C)=P.C∪{F.numbering i,F.numbering 8} := by
      ext k; simp only [mem_insert_iff,mem_union,mem_singleton_iff]; tauto
    rw [P.Arank] at H₁
    rw [EQ,P.cross _ hi _ hj] at H₂
    omega
  · have hi : F.numbering i∈P.B := F.numberedB ▸ selected11_mem_of_bit F.numbering i hb
    have hj : F.numbering 5∈P.A := F.numberedA ▸ selected11_mem_of_bit F.numbering 5 (by decide)
    have H₁ := zRank_mono M (show insert (F.numbering i) P.C⊆P.C∪P.B from
      insert_subset (Or.inr hi) subset_union_left)
    have H₂ := zRank_insert_upper M (F.numbering 5) (insert (F.numbering i) P.C)
    have EQ : insert (F.numbering 5) (insert (F.numbering i) P.C)=P.C∪{F.numbering 5,F.numbering i} := by
      ext k; simp only [mem_insert_iff,mem_union,mem_singleton_iff]; tauto
    rw [P.Brank] at H₁
    rw [EQ,P.cross _ hj _ hi] at H₂
    omega

omit [Fintype E] in
theorem numbered_pair_choice (M : Matroid E) (P : ElevenCircuitPattern M) (F : NormalizedEleven M P)
    {s : ℕ} (h : mask11 s⊆mask11 224 ∨ mask11 s⊆mask11 1792) (hc : (mask11 s).card=2) :
    ∃ t∈shortShoreMasks, M.IsCircuit (selected11 F.numbering s∪selected11 F.numbering t) ∧
      M.IsCircuit (selected11 F.numbering s∪(selected11 F.numbering 31\selected11 F.numbering t)) := by
  obtain ⟨T,ht,ht2,hL,hR⟩ := P.pairSplit (selected11 F.numbering s)
    (by rcases h with h|h
        · exact Or.inl (F.numberedA ▸ selected11_subset F.numbering h)
        · exact Or.inr (F.numberedB ▸ selected11_subset F.numbering h))
    (by rw [selected11_ncard,hc])
  have ht' : T⊆selected11 F.numbering 31 := F.numberedC.symm ▸ ht
  obtain ⟨t,htt,teq⟩ := selected_short_shore_mask F.numbering ht' ht2
  exact ⟨t,htt,teq ▸ hL,F.numberedC.symm ▸ (teq ▸ hR)⟩

#print axioms numbered_pair_choice
end KiwiLean.Speyer.Structure.Cells
