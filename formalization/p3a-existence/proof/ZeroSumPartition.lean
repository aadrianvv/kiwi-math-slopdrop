import MinimalVanishingBlock

namespace KiwiLean.P3a
open scoped BigOperators Classical

def minimalZeroSum {ι K : Type*} [AddCommGroup K] (a : ι→K) (T : Finset ι) : Prop :=
  2≤T.card ∧ (∑ i∈T,a i)=0 ∧
    ∀ V ⊂ T, V.Nonempty → (∑ i∈V,a i)≠0

theorem finite_zero_sum_partition {ι K : Type*} [Field K]
    (S : Finset ι) (a : ι→K) (ha : ∀ i∈S,a i≠0) (hS : ∑ i∈S,a i=0) :
    ∃ B : Finset (Finset ι), B.biUnion id=S ∧
      (B : Set (Finset ι)).PairwiseDisjoint id ∧ ∀ T∈B,minimalZeroSum a T := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨T,hTS,hcard,h0,hmin⟩ := exists_minimal_vanishing_block S h a ha hS
      have hTn : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀,hi₀⟩ := hTn
      have hd : S\T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun h =>
        (Finset.mem_sdiff.mp (h.symm ▸ hTS hi₀)).2 hi₀⟩
      have hR : ∑ i∈S\T,a i=0 := by
        have He := Finset.sum_sdiff (f:=a) hTS
        rw [h0,add_zero,hS] at He
        exact He
      obtain ⟨B,hcover,hdisj,hB⟩ := ih (S\T) hd (fun i hi => ha i (Finset.mem_sdiff.mp hi).1) hR
      have hRsub (V : Finset ι) (hV : V∈B) : V⊆S\T := by
        intro i hi
        rw [←hcover]
        exact Finset.mem_biUnion.mpr ⟨V,hV,(show i∈id V from hi)⟩
      have Hd (V : Finset ι) (hV : V∈B) : Disjoint V T :=
        Finset.disjoint_left.mpr (fun _ hi ht => (Finset.mem_sdiff.mp (hRsub V hV hi)).2 ht)
      refine ⟨insert T B,?_ ,?_ ,?_⟩
      · rw [Finset.biUnion_insert,hcover]
        exact Finset.union_sdiff_of_subset hTS
      · intro V hV W hW hne
        change Disjoint V W
        have hVA : V=T ∨ V∈B := Finset.mem_insert.mp hV
        have hWA : W=T ∨ W∈B := Finset.mem_insert.mp hW
        rcases hVA with eV | hv <;> rcases hWA with eW | hw
        · exact (hne (eV.trans eW.symm)).elim
        · simpa only [eV] using (Hd W hw).symm
        · simpa only [eW] using Hd V hv
        · exact hdisj hv hw hne
      · intro V hV
        rcases Finset.mem_insert.mp hV with rfl | hV
        · exact ⟨hcard,h0,hmin⟩
        · exact hB V hV
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp,by simp,by simp⟩

#print axioms finite_zero_sum_partition
end KiwiLean.P3a
