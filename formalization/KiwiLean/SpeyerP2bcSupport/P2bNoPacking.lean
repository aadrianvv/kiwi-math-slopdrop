module

public import KiwiLean.SpeyerP2bcSupport.P2bCutCrowdTransport
public import KiwiLean.SpeyerP2bcSupport.P2bCrowdComponents
public import KiwiLean.SpeyerP2bcSupport.P2bCrowdCutArithmetic
public import KiwiLean.SpeyerP2bcSupport.ReceiverBasePacking

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

theorem signed_flat_nonzero_crowding_bound {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hm : CircuitConnected M) (F : Set (Fin (n+2))) (hFn : F.Nonempty) (hFp : F≠univ)
    (hw : flatWeightViaMinors M F ≠ 0) (X : Set (Fin (n+2))) (hX : X⊂M.E) (hXn : X.Nonempty) :
    (X.ncard:ℤ)-2*zRank M X < (M.E.ncard:ℤ)+1-2*zRank M M.E := by
  let s := cutOrderChoice F
  let x := centeredCutPoint F
  have hs : refinesPoint s x := cutOrderChoice_refines F
  let a := levelAt s x 0
  let b := levelAt s x (Fin.last (n+1))
  let N := canonicalBlock M s x hs a
  let T := canonicalBlock M s x hs b
  let f := blockEnumeration s s x hs a
  let g := blockEnumeration s s x hs b
  have hF : F⊆M.E := by rw [hg]; exact subset_univ _
  have hn (i : Fin (n+2)) : M.IsNonloop i :=
    (connected_nonloop_and_noncoloop M hm (by simp [hg]) (by simp [hg] : i∈M.E)).1
  change (-1:ℝ)^(1+circuitComponentCount T) * (actualG (addFreePoint N)).coeff N.eRank.toNat * rankTop T ≠ 0 at hw
  obtain ⟨h0,hT⟩ := mul_ne_zero_iff.mp hw
  obtain ⟨_,hN⟩ := mul_ne_zero_iff.mp h0
  have hN0 := canonicalBlock_ground M s x hs a
  have hNn := centeredCut_first_chart_nonloops M hn F hFn s hs
  have ⟨hf,hg',hfn,hgn⟩ := cut_chart_underlying_minors M hg F hFn hFp s hs
  change range f=(M ↾ F).E at hf
  change range g=(M ／ F).E at hg'
  change N=(M ↾ F).comap f at hfn
  change T=(M ／ F).comap g at hgn
  have ⟨A,B,C,D,_⟩ := chart_crowding_data (M ↾ F) f
    (blockEnumeration_injective s s x hs a) hf (X∩F) (by rw [restrict_ground_eq]; exact inter_subset_right)
  have ⟨U,V,W,Y,Z⟩ := chart_crowding_data (M ／ F) g
    (blockEnumeration_injective s s x hs b) hg' (X\F)
    (by rw [contract_ground]; exact sdiff_subset_sdiff_left hX.subset)
  have hNp : rankTop (addFreePoint N) ≠ 0 := by
    rw [rankTop,addFreePoint_rank_eq N hN0]
    exact hN
  have rn := free_top_crowding N hN0 hNn hNp (f ⁻¹' (X∩F))
  have rt := rankTop_crowd_bound T hT (g ⁻¹' (X\F)) (by simp [T,canonicalBlock_ground])
  rw [hfn] at rn
  rw [hgn] at rt
  rw [A,B,C,D,restrict_ground_eq] at rn
  -- Express the restriction ranks on the ambient matroid.
  have E1 : zRank (M ↾ F) (X∩F)=zRank M (X∩F) := by
    simp [zRank,M.restrict_eRk_eq (inter_subset_right : X∩F⊆F)]
  have E2 : zRank (M ↾ F) F=zRank M F := by
    simp [zRank,M.restrict_eRk_eq (show F⊆F from Subset.rfl)]
  rw [E1,E2] at rn
  rw [U,V,W,Y,Z,contract_ground] at rt
  apply crowding_strict_from_local_split M hm F X hF hX hXn rn.1 _ rt.1 rt.2
  intro H
  apply rn.2
  obtain ⟨i,hi⟩ := H
  have hi' : i∈range f := by rw [hf,restrict_ground_eq]; exact hi.2
  obtain ⟨j,rfl⟩ := hi'
  exact ⟨j,hi⟩

theorem actualG_penultimate_zero_of_no_packing {n : ℕ} (M : Matroid (Fin (n+2)))
    (hg : M.E=univ) (hm : CircuitConnected M) (hr : 2 ≤ M.eRank.toNat)
    (hbal : 2*zRank M M.E ≤ (M.E.ncard:ℤ))
    (hpack : ¬∃ B C, M.IsBase B ∧ M.IsBase C ∧ Disjoint B C) :
    (actualG M).coeff (M.eRank.toNat-1) = 0 := by
  obtain ⟨X,hX,hbad⟩ := KiwiLean.Speyer.Penultimate.exists_crowding_witness_of_no_packing M hpack
  have ne1 : X ≠ ∅ := by
    intro he
    rw [he,sdiff_empty] at hbad
    simp [zRank,zCard] at hbad ⊢
    change (M.E.ncard:ℤ) < 2*(M.eRank.toNat:ℤ) at hbad
    have H : zRank M M.E=(M.eRank.toNat:ℤ) := by simp [zRank,eRk_ground]
    rw [H] at hbal
    omega
  have ne2 : X ≠ M.E := by
    intro h
    rw [h,sdiff_self] at hbad
    simp [zCard] at hbad
  have CX := ncard_sdiff_add_ncard_of_subset hX
  have hbad' : (M.E.ncard:ℤ)+1-2*zRank M M.E ≤ (X.ncard:ℤ)-2*zRank M X := by
    change ((M.E\X).ncard:ℤ)+2*zRank M X < 2*zRank M M.E at hbad
    omega
  obtain ⟨I,hI⟩ := M.exists_isBase
  rw [actualG_penultimate_signed_flats M hg hm hr I hI]
  apply Finset.sum_eq_zero
  intro F _
  split_ifs with h
  · have H : flatWeightViaMinors M F=0 := by
      by_contra H
      exact (not_lt_of_ge hbad') (signed_flat_nonzero_crowding_bound M hg hm F h.1 h.2.1 H
        X (hX.ssubset_of_ne ne2) (nonempty_iff_ne_empty.mpr ne1))
    rw [H,zero_mul]
  · rfl

#print axioms actualG_penultimate_zero_of_no_packing
end KiwiLean.Speyer.Structure.Cells
