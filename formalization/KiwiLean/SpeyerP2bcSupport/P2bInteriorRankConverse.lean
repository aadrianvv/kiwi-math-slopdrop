module

public import KiwiLean.SpeyerP2bcSupport.P2bZeroFaceConnected

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem fullGround_total_on_base_affineSpan (M : Matroid E) (hg : M.E=univ) {x : E→ℝ}
    (hx : x∈affineSpan ℝ (matroidBasePolytope M)) : subsetMass x univ=zRank M univ := by
  let L : (E→ℝ)→ₗ[ℝ]ℝ := subsetMassLinear univ
  obtain ⟨B,hB⟩ := M.exists_isBase
  let A := AffineSubspace.mk' (baseVector B) (LinearMap.ker L)
  have fB : L (baseVector B)=zRank M univ := by
    change subsetMass (baseVector B) univ=_
    rw [subsetMass_baseVector,inter_univ,card_base_to_rank M hB,hg]
  have sub : matroidBasePolytope M⊆A := by
    intro y hy
    change y-baseVector B ∈ LinearMap.ker L
    rw [LinearMap.mem_ker,map_sub,fB,sub_eq_zero]
    have H := basePolytope_mass_ground hy
    rw [hg] at H
    exact H
  have K := (affineSpan_le.mpr sub) hx
  change x-baseVector B ∈ LinearMap.ker L at K
  rw [LinearMap.mem_ker,map_sub,fB,sub_eq_zero] at K
  exact K

theorem mem_intrinsic_basePolytope_of_strict_proper_rank (M : Matroid E) (hg : M.E=univ)
    {x : E→ℝ} (ht : subsetMass x univ=zRank M univ)
    (hs : ∀ F : Set E, F.Nonempty → F≠univ → subsetMass x F<zRank M F) :
    x∈intrinsicInterior ℝ (matroidBasePolytope M) := by
  classical
  have hx : x∈matroidBasePolytope M := by
    apply finite_rank_region_mem_base_polytope M hg x _ ht
    intro F
    by_cases h : F.Nonempty
    · by_cases e : F=univ
      · simp [e,ht]
      · exact (hs F h e).le
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      simp [subsetMass,zRank]
  let A := affineSpan ℝ (matroidBasePolytope M)
  let x' : A := ⟨x,subset_affineSpan ℝ _ hx⟩
  let U : Set A := ⋂ F : Set E, {y : A | F.Nonempty → F≠univ → subsetMass (y:E→ℝ) F<zRank M F}
  have oU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro F
    by_cases h : F.Nonempty ∧ F≠univ
    · have eq : {y : A | F.Nonempty → F≠univ → subsetMass (y:E→ℝ) F<zRank M F} =
          {y : A | subsetMass (y:E→ℝ) F<zRank M F} := by ext y; simp [h.1,h.2]
      rw [eq]
      exact isOpen_lt ((subsetMassLinear F).toContinuousLinearMap.continuous.comp continuous_subtype_val)
        continuous_const
    · have eq : {y : A | F.Nonempty → F≠univ → subsetMass (y:E→ℝ) F<zRank M F}=univ := by
        ext y
        simp only [mem_ofPred_eq,mem_univ,iff_true]
        exact fun h₁ h₂=>False.elim (h ⟨h₁,h₂⟩)
      rw [eq]
      exact isOpen_univ
  have hU : U ⊆ Subtype.val ⁻¹' matroidBasePolytope M := by
    intro y hy
    change (y:E→ℝ)∈matroidBasePolytope M
    apply finite_rank_region_mem_base_polytope M hg _ _ (fullGround_total_on_base_affineSpan M hg y.property)
    intro F
    by_cases h : F.Nonempty
    · by_cases e : F=univ
      · rw [e,fullGround_total_on_base_affineSpan M hg y.property]
      · exact (((mem_iInter.mp hy) F) h e).le
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      simp [subsetMass,zRank]
  have hxu : x'∈U := mem_iInter.mpr hs
  exact mem_intrinsicInterior.mpr ⟨x',mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (oU.mem_nhds hxu) hU),rfl⟩

theorem interior_weak_matroid_rank_criterion (P Q : Matroid E) (hP : P.E=univ) (hQ : Q.E=univ)
    (sub : matroidBasePolytope Q ⊆ matroidBasePolytope P)
    {x : E→ℝ} (hx : x∈intrinsicInterior ℝ (matroidBasePolytope Q))
    (h : ∀ F : Set E, F.Nonempty → F≠univ →
      (∀ B,Q.IsBase B → Q.IsBasis (B∩F) F) → zRank Q F<zRank P F) :
    x∈intrinsicInterior ℝ (matroidBasePolytope P) := by
  classical
  have xQ := intrinsicInterior_subset hx
  have xP := sub xQ
  have ht := basePolytope_mass_ground xP
  rw [hP] at ht
  apply mem_intrinsic_basePolytope_of_strict_proper_rank P hP ht
  intro F hF hf
  have K := basePolytope_rank_bounds xP F
  refine lt_of_le_of_ne K ?_
  intro eq
  have subrank : zRank Q F≤zRank P F := by
    obtain ⟨A,hA⟩ := Q.exists_isBasis F (hQ ▸ subset_univ _)
    obtain ⟨B,hB,hAB⟩ := hA.indep.exists_isBase_superset
    have H := basePolytope_rank_bounds (sub (baseVector_mem_polytope_iff.mpr hB)) F
    rw [subsetMass_baseVector] at H
    have J : zCard A≤zCard (B∩F) := by
      exact Int.ofNat_le.mpr (ENat.toNat_le_toNat (encard_le_encard
        (subset_inter hAB hA.subset)) (finite_encard _))
    rw [zRank_eq_zCard_of_basis hA]
    have HH : zCard (B∩F)≤zRank P F := by exact_mod_cast H
    exact J.trans HH
  have qbound := basePolytope_rank_bounds xQ F
  have e : zRank Q F=zRank P F := by exact le_antisymm subrank (by rw [eq] at qbound; exact_mod_cast qbound)
  have he : subsetMass x F=zRank Q F := by rwa [e]
  have saturated (B : Set E) (hB : Q.IsBase B) : Q.IsBasis (B∩F) F := by
    apply basis_of_indep_card_eq (hB.indep.inter_right F) inter_subset_right (hQ ▸ subset_univ _)
    by_contra hb
    let L := (subsetMassLinear F).toContinuousLinearMap
    have HB : L (baseVector B) ≠ zRank Q F := by
      change subsetMass (baseVector B) F ≠ _
      rw [subsetMass_baseVector]
      exact_mod_cast hb
    obtain ⟨y,hy,hyp⟩ := (intrinsic_chamber_cross_of_contact (matroidBasePolytope Q) L _ hx he
      (subset_affineSpan ℝ _ (baseVector_mem_polytope_iff.mpr hB)) HB).2
    exact (not_lt_of_ge (basePolytope_rank_bounds (intrinsicInterior_subset hy) F)) hyp
  exact (ne_of_lt (h F hF hf saturated)) e

#print axioms interior_weak_matroid_rank_criterion
#print axioms mem_intrinsic_basePolytope_of_strict_proper_rank
end KiwiLean.Speyer.Structure.Penultimate
