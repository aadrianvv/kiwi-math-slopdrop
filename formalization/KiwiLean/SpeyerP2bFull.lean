module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverSums
public import KiwiLean.SpeyerP2bcSupport.P2bSignedGate

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set Polynomial
open scoped Classical Topology BigOperators

theorem packed_signed_flat_nonnegative : PackedSignedFlatNonnegative := by
  intro n M hg hm hr hbal I J hi hj hd
  have hn (i : Fin (n+2)) : M.IsNonloop i := by
    obtain ⟨j,hj⟩ := exists_ne i
    have I : i∈M.E := hg ▸ mem_univ i
    have J : j∈M.E := hg ▸ mem_univ j
    obtain ⟨C,hC,hi,hj'⟩ := hm i I j J hj.symm
    exact hC.isNonloop_of_mem ⟨i,hi,j,hj',hj.symm⟩ hi
  have hN : ∀ i∈M.E,M.IsNonloop i := fun i _=>hn i
  have e :
      (∑ F : Set (Fin (n+2)), if F.Nonempty ∧ F ≠ univ ∧ M.IsFlat F then
        flatWeightViaMinors M F * ((2*zRank M F-zCard (I∩F)-zCard (J∩F):ℤ):ℝ) else 0) =
      ∑ F : Set (Fin (n+2)), if F.Nonempty ∧ F⊂M.E ∧ M.IsFlat F then
        intrinsicRayTerm M I J F else 0 := by
    apply Finset.sum_congr rfl
    intro F _
    have eq : F⊂M.E ↔ F≠univ := by rw [hg,ssubset_iff_subset_ne]; simp
    rw [eq]
    by_cases h : F.Nonempty ∧ F ≠ univ ∧ M.IsFlat F
    · rw [ite_eq_left h,ite_eq_left h,flatWeightViaMinors_intrinsic M hg hn h.1 h.2.1]
      unfold intrinsicRayTerm
      ring
    · rw [ite_eq_right h,ite_eq_right h]
  rw [e]
  have K := packed_signed_flats_equal_grouped M hm hN hi hj hd
  have K' := sender_global_sum M hm hN hi hj hd
  dsimp only at K K'
  have ft : Fintype.ofFinite (Set (Fin (n+2))) =
      (inferInstance : Fintype (Set (Fin (n+2)))) := Subsingleton.elim _ _
  rw [ft] at K K'
  rw [K,K',sender_receiver_global_eq M hm hN I J]
  exact receivers_global_nonnegative M hm hN hi hj hd

theorem speyer_penultimate_nonnegative {E : Type} [Fintype E] (M : Matroid E)
    (h : 2≤nominalDegree M) :
    0≤(actualG M).coeff (nominalDegree M-1) :=
  actualG_penultimate_of_packed_connected M (packed_connected_from_signed_flats packed_signed_flat_nonnegative) h

#print axioms packed_signed_flat_nonnegative
#print axioms speyer_penultimate_nonnegative
end KiwiLean.Speyer.Structure.Penultimate
