import KiwiLean.PavingExtremal.Wave49_1Realize
import Mathlib.Logic.Equiv.Fintype

namespace KiwiLean.Wave49_1
variable {E : Type*} [DecidableEq E] [Fintype E] {r : ℕ}

noncomputable def packingFamilies (H : Finset E) (r : ℕ) : Finset (Finset (Finset E)) := by
  classical
  exact (H.powersetCard (r-2)).powerset.filter (IsPacking H r)

omit [Fintype E] in
theorem mem_packingFamilies (H : Finset E) (r : ℕ) (A : Finset (Finset E)) :
    A∈packingFamilies H r ↔ IsPacking H r A := by
  classical
  rw [packingFamilies,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨fun _ hv => Finset.mem_powersetCard.mpr (h.1 _ hv),h⟩⟩

omit [Fintype E] in
theorem packing_empty (H : Finset E) (r : ℕ) : IsPacking H r ∅ := by
  constructor <;> simp

omit [Fintype E] in
theorem exists_max_packing (H : Finset E) (r : ℕ) :
    ∃ A, IsPacking H r A ∧ ∀ B, IsPacking H r B → B.card≤A.card := by
  classical
  have hn : (packingFamilies H r).Nonempty :=
    ⟨∅,(mem_packingFamilies H r _).mpr (packing_empty H r)⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image _ Finset.card hn
  exact ⟨A,(mem_packingFamilies H r _).mp hA,fun B hB => hmax B ((mem_packingFamilies H r _).mpr hB)⟩

omit [Fintype E] in
theorem transport_packing {H K : Finset E} (hh : H.card=K.card) {A : Finset (Finset E)}
    (hA : IsPacking H r A) : ∃ B, IsPacking K r B ∧ B.card=A.card := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq H K hh
  let f := (Finset.mapEmbedding σ.toEmbedding).toEmbedding
  refine ⟨A.map f,⟨?_,?_⟩,Finset.card_map _⟩
  · intro U hU
    obtain ⟨U',hU',hEqU⟩ := Finset.mem_map.mp hU
    subst U
    change U'.map σ.toEmbedding ⊆ K ∧ (U'.map σ.toEmbedding).card=r-2
    rw [←hσ,Finset.card_map]
    exact ⟨Finset.map_subset_map.mpr (hA.1 _ hU').1,(hA.1 _ hU').2⟩
  · intro U hU V hV hn
    obtain ⟨U',hU',hEqU⟩ := Finset.mem_map.mp hU
    subst U
    obtain ⟨V',hV',hEqV⟩ := Finset.mem_map.mp hV
    subst V
    change ((U'.map σ.toEmbedding)∩(V'.map σ.toEmbedding)).card+2≤r-2
    rw [←Finset.map_inter,Finset.card_map]
    exact hA.2 _ hU' _ hV' (fun h => hn (h ▸ rfl))

theorem exists_largest_block (P : Hyperplanes E r) (hN : r≤Fintype.card E) :
    ∃ H∈P.blocks, ∀ G∈P.blocks,G.card≤H.card := by
  have hh : r-1≤(Finset.univ : Finset E).card := by rw [Finset.card_univ]; omega
  obtain ⟨U,_,hc⟩ := Finset.exists_subset_card_eq hh
  obtain ⟨H,hH,_⟩ := P.cover_small U hc
  exact Finset.exists_max_image _ Finset.card ⟨H,hH⟩

theorem minimizing_structure (P : Hyperplanes E r) (hr : 3≤r) (hN : 8*r*r≤Fintype.card E)
    (K : Finset E) (hK : K.card=Fintype.card E-2)
    (A : Finset (Finset E)) (hA : IsPacking K r A)
    (hmax : ∀ B, IsPacking K r B → B.card≤A.card) :
    2*K.card.choose (r-1)+K.card.choose (r-2)-A.card ≤ (bases P).card ∧
    ((bases P).card = 2*K.card.choose (r-1)+K.card.choose (r-2)-A.card ↔
      ∃ H∈P.blocks, H.card=K.card ∧ (extractedPacking P H).card=A.card) := by
  have hrN : r+2≤Fintype.card E := by nlinarith
  have hr' : 2≤r := by omega
  have obs (H : Finset E) (hh : H.card=K.card) : (outside H).card=2 := by
    rw [card_outside,hh,hK]; omega
  have count (H : Finset E) (hH : H∈P.blocks) (hh : H.card=K.card) :
      (bases P).card+(extractedPacking P H).card =
        2*K.card.choose (r-1)+K.card.choose (r-2) := by
    simpa only [hh] using bases_packing_count P hr' hH (obs H hh)
  have ak : A.card ≤ 2*K.card.choose (r-1)+K.card.choose (r-2) := by
    have hc := bases_packing_count (realizePacking K A hA hr' (by omega) (obs K rfl))
      hr' (realize_member K A hA hr' (by omega) (obs K rfl)) (obs K rfl)
    rw [extract_realize] at hc
    omega
  obtain ⟨H,hH,hLargest⟩ := exists_largest_block P (by omega)
  have hhlo := P.coloopless H hH
  constructor
  · by_cases hh : H.card=K.card
    · have hcount := count H hH hh
      obtain ⟨B,hB,hbc⟩ := transport_packing hh (extractedPacking_spec P hr' hH (obs H hh)).1
      have hle := hmax B hB
      omega
    · have hlt := too_many_outsides P hr hN H hH hLargest (by omega)
      rw [←hK] at hlt
      omega
  · constructor
    · intro hb
      have hh : H.card=K.card := by
        by_contra Hne
        have hlt := too_many_outsides P hr hN H hH hLargest (by omega)
        rw [←hK] at hlt
        omega
      have hs := count H hH hh
      exact ⟨H,hH,hh,by omega⟩
    · rintro ⟨J,hJ,hJc,hpack⟩
      have hs := count J hJ hJc
      omega

theorem exact_large_rank {M : Matroid E} (p : PavingInput M r) (hr : 3≤r)
    (hN : 8*r*r≤Fintype.card E) (K : Finset E) (hK : K.card=Fintype.card E-2)
    (A : Finset (Finset E)) (hA : IsPacking K r A)
    (hmax : ∀ B, IsPacking K r B → B.card≤A.card) :
    let P := fromMatroid p (by omega) (by nlinarith)
    2*K.card.choose (r-1)+K.card.choose (r-2)-A.card ≤ (bases P).card ∧
    ((bases P).card = 2*K.card.choose (r-1)+K.card.choose (r-2)-A.card ↔
      ∃ H∈P.blocks,H.card=K.card ∧ (extractedPacking P H).card=A.card) := by
  dsimp only
  exact minimizing_structure _ hr hN K hK A hA hmax


noncomputable def matroidBases (M : Matroid E) : Finset (Finset E) := by
  classical
  exact Finset.univ.filter (fun B : Finset E => M.IsBase B)

omit [DecidableEq E] in
theorem mem_matroidBases (M : Matroid E) (B : Finset E) :
    B∈matroidBases M ↔ M.IsBase B := by
  classical
  simp [matroidBases]

theorem actual_realize (K : Finset E) (hr : 2≤r) (hK : K.card=Fintype.card E-2)
    (hh : r≤K.card) (A : Finset (Finset E)) (hA : IsPacking K r A) :
    ∃ M : Matroid E, PavingInput M r ∧
      (matroidBases M).card+A.card=2*K.card.choose (r-1)+K.card.choose (r-2) := by
  have hO : (outside K).card=2 := by rw [card_outside,hK]; omega
  let P := realizePacking K A hA hr hh hO
  have rn : r≤Fintype.card E := by omega
  let M := toMatroid P hr rn
  have hb : matroidBases M=bases P := by
    ext B
    exact (mem_matroidBases M B).trans (isBase_toMatroid P hr rn B)
  have hc := bases_packing_count P hr (realize_member K A hA hr hh hO) hO
  change (bases P).card+(extractedPacking (realizePacking K A hA hr hh hO) K).card=_ at hc
  rw [extract_realize,←hb] at hc
  exact ⟨M,toMatroid_paving P hr rn,hc⟩

theorem actual_min_and_attained (hr : 3≤r) (hN : 8*r*r≤Fintype.card E)
    (K : Finset E) (hK : K.card=Fintype.card E-2) :
    ∃ A : Finset (Finset E), IsPacking K r A ∧
      (∀ B, IsPacking K r B → B.card≤A.card) ∧
      (∀ M : Matroid E, PavingInput M r →
        2*K.card.choose (r-1)+K.card.choose (r-2)-A.card≤(matroidBases M).card) ∧
      (∃ M : Matroid E, PavingInput M r ∧
        (matroidBases M).card=2*K.card.choose (r-1)+K.card.choose (r-2)-A.card) := by
  obtain ⟨A,hA,hMax⟩ := exists_max_packing K r
  have rn : r+2≤Fintype.card E := by nlinarith
  have hh : r≤K.card := by omega
  obtain ⟨M,hM,hEq⟩ := actual_realize K (by omega) hK hh A hA
  refine ⟨A,hA,hMax,?_,M,hM,by omega⟩
  intro M' pm
  let P := fromMatroid pm (by omega) (by omega)
  have hEq' : matroidBases M'=bases P := by
    ext B
    exact (mem_matroidBases M' B).trans (mem_fromMatroid_bases pm (by omega) (by omega) B).symm
  rw [hEq']
  exact (minimizing_structure P hr hN K hK A hA hMax).1

theorem nonbases_two_outside (P : Hyperplanes E r) (hr : 3≤r) {H S : Finset E}
    (hH : H∈P.blocks) (hO : (outside H).card=2) (hc : S.card=r) :
    S∉bases P ↔ S⊆H ∨ ∃ B∈extractedPacking P H, S=B∪outside H := by
  rw [mem_bases]
  simp only [hc,true_and]
  push Not
  constructor
  · rintro ⟨F,hF,hSF⟩
    by_cases he : F=H
    · exact Or.inl (he ▸ hSF)
    have hL := Finset.card_le_card hSF
    rw [hc] at hL
    have ⟨_,hou,hFcard⟩ := large_block_parts P (by omega) hH hF he hO hL
    have hs : S=F := Finset.eq_of_subset_of_card_le hSF (by omega)
    exact Or.inr ⟨F∩H,Finset.mem_image.mpr ⟨F,Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨he,hF⟩,hL⟩,rfl⟩,(hs.trans (block_eq_join H F hou).symm)⟩
  · rintro (hs|⟨B,hB,he⟩)
    · exact ⟨H,hH,hs⟩
    · obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hF
      obtain ⟨h₃,h₄⟩ := Finset.mem_erase.mp h₁
      have hout := (large_block_parts P (by omega) hH h₄ h₃ hO h₂).2.1
      rw [block_eq_join H F hout] at he
      exact ⟨F,h₄,he ▸ Finset.Subset.rfl⟩

#print axioms exact_large_rank
#print axioms actual_min_and_attained
#print axioms nonbases_two_outside
end KiwiLean.Wave49_1
