module

public import KiwiLean.SpeyerP2bcSupport.P2bPackedReduction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

def PackedSignedFlatNonnegative : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin (n+2))), M.E=univ → CircuitConnected M →
    2≤M.eRank.toNat → M.eRank.toNat≤M✶.eRank.toNat →
    ∀ B C, M.IsBase B → M.IsBase C → Disjoint B C →
      0 ≤ ∑ F : Set (Fin (n+2)), if F.Nonempty ∧ F ≠ univ ∧ M.IsFlat F then
        flatWeightViaMinors M F * ((2*zRank M F-zCard (B∩F)-zCard (C∩F):ℤ):ℝ) else 0

theorem packed_connected_from_signed_flats {E : Type} [Fintype E]
    (H : PackedSignedFlatNonnegative) : PackedConnectedPenultimate E := by
  intro M hm hc hr hbal hpk
  obtain ⟨B,C,hB,hC,hd⟩ := hpk
  have he : M.E.Nonempty := by
    by_contra! h
    simp [eRank_def,h] at hr
  have h2 := cleanGround_size_two hc he
  let n := M.E.ncard-2
  obtain ⟨f,hfi,hf⟩ := ground_chart_exists M n (by dsimp [n]; omega)
  let N := M.comap f
  have hg := chart_ground M f hf
  have hN := chart_circuit_connected M hm f hfi hf
  have hR := chart_rank M f hf
  have hS : N.E.ncard = M.E.ncard := by rw [hg,←hf,←image_univ,ncard_image_of_injective _ hfi]
  have hMn := rank_corank_card_finite M
  have hNn := rank_corank_card_finite N
  have hRD : N.eRank.toNat=M.eRank.toNat := congrArg ENat.toNat hR
  have hbalN : N.eRank.toNat≤N✶.eRank.toNat := by omega
  have hBase (X : Set E) (hX : M.IsBase X) : N.IsBase (f ⁻¹' X) := by
    rw [←isBasis_ground_iff]
    change (M.comap f).IsBasis (f ⁻¹' X) (M.comap f).E
    apply comap_isBasis_iff.mpr
    have H₁ : f '' (f ⁻¹' X) = X := image_preimage_eq_of_subset (hX.subset_ground.trans hf.ge)
    have H₂ : f '' (M.comap f).E = M.E := by rw [chart_ground M f hf,image_univ,hf]
    exact ⟨by rw [H₁,H₂]; exact hX.isBasis_ground,hfi.injOn,by rw [chart_ground M f hf]; exact subset_univ _⟩
  let B₀ := f ⁻¹' B
  let C₀ := f ⁻¹' C
  have hbn := hBase B hB
  have hcn := hBase C hC
  have hd₀ : Disjoint B₀ C₀ := hd.preimage f
  have P := H n N hg hN (by omega) hbalN B₀ C₀ hbn hcn hd₀
  rw [←actualG_penultimate_two_bases_signed_flats N hg hN (by omega) B₀ C₀ hbn hcn] at P
  have G : actualG N = actualG M := by
    have nne : N.E.Nonempty := by rw [hg]; exact univ_nonempty
    have ns : 1<N.E.ncard := hS.symm ▸ h2
    rw [actualG_connected N hN nne ns,actualG_connected M hm he h2,actualH_chart_eq M f hfi hf hc]
  rw [G,hRD] at P
  linarith

end KiwiLean.Speyer.Structure.Cells
