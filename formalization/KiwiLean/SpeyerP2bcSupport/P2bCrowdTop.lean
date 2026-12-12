module

public import KiwiLean.SpeyerP2bcSupport.P2bChartColoopZero
public import KiwiLean.SpeyerP2bcSupport.P2bRankTopComplete

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators
variable {E : Type*} [Finite E]

theorem rank_corank_card_finite (M : Matroid E) :
    M.eRank.toNat+M✶.eRank.toNat=M.E.ncard := by
  have H := zRank_dual_add M (Subset.rfl : M.E⊆M.E)
  have L : zRank M✶ M.E = (M✶.eRank.toNat : ℤ) := by
    unfold zRank
    rw [←dual_ground (M:=M),eRk_ground]
  have R : zRank M M.E = (M.eRank.toNat : ℤ) := by unfold zRank; rw [eRk_ground]
  have Z : zRank M (∅ : Set E)=0 := by simp [zRank]
  rw [Set.sdiff_self,L,R,Z,zero_add] at H
  change M.eRank.toNat+M✶.eRank.toNat=M.E.encard.toNat
  change (M✶.eRank.toNat : ℤ)+(M.eRank.toNat : ℤ)=(M.E.encard.toNat : ℤ) at H
  omega

theorem rank_bound_union_by_card (M : Matroid E) (A B : Set E) :
    zRank M (A∪B) ≤ zRank M A + (B.ncard:ℤ) := by
  have H := zRank_submod M A B
  have hn := zRank_mono M (empty_subset (A∩B))
  have hb : zRank M B ≤ (B.ncard:ℤ) := by
    unfold zRank Set.ncard
    exact_mod_cast ENat.toNat_le_toNat (M.eRk_le_encard B) (finite_encard _)
  simp only [zRank,eRk_empty,ENat.toNat_zero,Int.natCast_zero] at hn
  change 0 ≤ zRank M (A∩B) at hn
  omega

theorem diagonal_coloop_of_crowded_proper (M : Matroid E) (hn : ∀ i∈M.E,M.IsNonloop i)
    (F : Set E) (hf : F⊆M.E) (heF : F.Nonempty) (e : E) (he : e∈M.E\F)
    (hC : (M.E.ncard:ℤ)-2*zRank M M.E ≤ (F.ncard:ℤ)-2*zRank M F)
    (hD : zRank (diagonalDilworth M hn) M.E = 2*zRank M M.E-1) :
    (diagonalDilworth M hn).IsColoop e := by
  let D := diagonalDilworth M hn
  let X := M.E \ ({e} : Set E)
  have he' : e∈M.E := he.1
  have hFX : F⊆X := fun i hi => ⟨hf hi,fun h => he.2 ((mem_singleton_iff.mp h) ▸ hi)⟩
  have U : F ∪ (X\F) = X := by
    ext i
    have H := @hFX i
    simp only [mem_union,mem_sdiff]
    tauto
  have b := rank_bound_union_by_card D F (X\F)
  rw [U] at b
  have Q := diagonal_rank_le_part M hn F hf heF
  have C := ncard_sdiff_add_ncard_of_subset hFX
  have C' := ncard_sdiff_singleton_add_one he'
  change X.ncard+1 = M.E.ncard at C'
  have r : zRank D X < zRank D D.E := by
    change zRank D X < zRank D M.E
    change zRank D M.E = _ at hD
    change zRank D F ≤ _ at Q
    omega
  rw [isColoop_iff_forall_mem_isBase]
  intro B hB
  by_contra hb
  have hBX : B⊆X := fun i hi => ⟨hB.subset_ground hi,fun h => hb ((mem_singleton_iff.mp h) ▸ hi)⟩
  have R := zRank_mono D hBX
  have hb' : zRank D B = zRank D D.E := by
    rw [zRank_eq_zCard_of_basis hB.indep.isBasis_self,zRank_eq_zCard_of_basis hB.isBasis_ground]
  rw [hb'] at R
  omega

theorem connected_exterior_zero_of_stable {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (T : Fin (n+2)→ℝˣ) (ht : Function.Injective T)
    (w₁ w₂ : Fin (n+2)→ℝ) (hgen : LinearIndependent ℚ (w₂-w₁))
    (hs : ∀ A : Finset (Bool×Fin (n+2)), A.card=n+2 →
      chartColorCount false A=M✶.eRank.toNat → stableMixedEuler M w₁ w₂ ∅ A=0) :
    (((diagonalExteriorSum T ht M hg).coeff M✶.eRank.toNat).coeff M.eRank.toNat) = 0 := by
  obtain ⟨R,hFaces,hDemands⟩ := chart_common_box M w₁ w₂
  rw [chartPoly_eq_diagonalExterior M hg w₁ w₂ _ _ hgen hFaces T ht,
    chartPoly_coefficient M w₁ w₂ _ _ hDemands]
  apply Finset.sum_eq_zero
  intro A _
  split_ifs with h
  · have H : A.card=n+2 := by rw [←chartColorCount_total A,h.1,h.2,chart_rank_corank M hg]
    rw [hs A H h.2,Rat.cast_zero,zero_mul]
  · rfl

theorem rankTop_zero_of_crowded_proper_fin {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hm : CircuitConnected M) (hc : cleanGround M)
    (F : Set (Fin (n+2))) (hf : F⊂M.E) (heF : F.Nonempty)
    (hC : (M.E.ncard:ℤ)-2*zRank M M.E ≤ (F.ncard:ℤ)-2*zRank M F) :
    rankTop M = 0 := by
  obtain ⟨e,he,hne⟩ := Set.exists_of_ssubset hf
  let T := standardCharacters (n+2)
  have ht := standardCharacters_injective (n+2)
  obtain ⟨w₁,w₂,hgen,hgen'⟩ := chart_generic_shifts (n+2)
  let hn (j : Fin (n+2)) : M.IsNonloop j := (hc j (hg ▸ mem_univ j)).1
  let D := diagonalDilworth M (fun j _=>hn j)
  have hDle := diagonal_rank_le_part M (fun j _=>hn j) M.E Subset.rfl (hg ▸ univ_nonempty)
  have H := connected_exterior_zero_of_stable M hg T ht w₁ w₂ hgen ?_
  · rw [rankTop_diagonalExterior M hg hm hc T ht] at H
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr
      (fun i _ => (T i).ne_zero)))
  intro A hA hAf
  by_cases hh : ∃ j, (true,j)∈A ∧ (false,j)∈A
  · obtain ⟨j,hj,hj'⟩ := hh
    exact stableMixedEuler_zero_for_unlabelled M w₁ w₂ (hn j) ∅ A hj hj'
  · have H0 : ∀ j, ¬ ((true,j)∈A ∧ (false,j)∈A) := fun j H => hh ⟨j,H⟩
    let S : Finset (Fin (n+2)) := Finset.univ.filter (fun j=>(true,j)∈A)
    have EA : A = Finset.univ.image (transversalLabel S) := by
      refine (chart_full_transversal A hA H0).trans ?_
      congr 1
      funext j
      simp only [S,transversalLabel,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hD : zRank D M.E = 2*zRank M M.E-1
    · have hcol := diagonal_coloop_of_crowded_proper M (fun j _=>hn j) F hf.subset heF e ⟨he,hne⟩ hC hD
      rw [EA]
      exact tropical_transversal_euler_zero_of_coloop M w₁ w₂ hn hgen' hcol S
    · have hd : zRank D M.E < 2*zRank M M.E-1 :=
        lt_of_le_of_ne hDle hD
      have EA' : A=Finset.univ.map (chartTagEmbedding S) := by
        rw [EA,Finset.map_eq_image]
        rfl
      have hat := chartColorCount_total A
      rw [hAf,hA,EA',chartTag_true_count,Finset.univ_inter] at hat
      have H := chart_rank_corank M hg
      rw [EA',stable_transversal_zero_deficient M hg hm hn w₁ w₂ hgen' hd S (by omega)]

theorem rankTop_zero_of_crowded_proper (M : Matroid E) (hm : CircuitConnected M)
    (F : Set E) (hf : F⊂M.E) (heF : F.Nonempty)
    (hC : (M.E.ncard:ℤ)-2*zRank M M.E ≤ (F.ncard:ℤ)-2*zRank M F) :
    rankTop M = 0 := by
  have he : M.E.Nonempty := heF.mono hf.subset
  by_cases hc : cleanGround M
  · have h2 := cleanGround_size_two hc he
    let n := M.E.ncard-2
    obtain ⟨f,hI,hfG⟩ := ground_chart_exists M n (by dsimp [n]; omega)
    rw [←rankTop_chart_connected M f hI hfG hc hm]
    let N := M.comap f
    let X := f ⁻¹' F
    have hg : N.E=univ := chart_ground M f hfG
    have hX : f '' X = F := by
      exact image_preimage_eq_of_subset (hf.subset.trans hfG.ge)
    have hXne : X.Nonempty := by
      obtain ⟨x,hx⟩ := heF
      obtain ⟨y,hy,_⟩ := hX ▸ hx
      exact ⟨y,hy⟩
    have hXp : X⊂N.E := by
      refine (show X⊆N.E by rw [hg]; exact subset_univ X).ssubset_of_ne ?_
      intro h
      exact hf.ne (by rw [←hX,h,hg,image_univ,hfG])
    have hnG : N.E.ncard = M.E.ncard := by
      rw [←hfG,←image_univ,ncard_image_of_injective _ hI,hg]
    have hnX : X.ncard = F.ncard := by rw [←hX,ncard_image_of_injective _ hI]
    have hrG : zRank N N.E = zRank M M.E := by
      simp only [N,zRank,eRk_ground,chart_rank M f hfG]
    have hrX : zRank N X = zRank M F := by simp [zRank,N,eRk_comap,hX]
    exact rankTop_zero_of_crowded_proper_fin N hg (chart_circuit_connected M hm f hI hfG)
      (chart_clean M f hI hfG hc) X hXp hXne (by rwa [hnG,hnX,hrG,hrX])
  · simp [rankTop,actualG,he.ne_empty,hc]

#print axioms rankTop_zero_of_crowded_proper
#print axioms rankTop_zero_of_crowded_proper_fin
#print axioms diagonal_coloop_of_crowded_proper
end KiwiLean.Speyer.Structure.Cells
