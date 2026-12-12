module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteValuation
public import KiwiLean.SpeyerP2bcSupport.P2bTangentGerm
public import KiwiLean.SpeyerP2bcSupport.P2bCapReverse
public import KiwiLean.SpeyerP2aFullSupport.SpeyerBasisHilbert

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators MonoidAlgebra

variable {n : ℕ}

theorem baseVector_mem_polytope_iff {E : Type} [Fintype E] {M : Matroid E} {B : Set E} :
    baseVector B∈matroidBasePolytope M ↔ M.IsBase B := by
  classical
  constructor
  · intro h
    have H := basePolytope_rank_bounds h B
    rw [subsetMass_baseVector,inter_self] at H
    have H' : zCard B≤zRank M B := by exact_mod_cast H
    have hI : M.Indep B :=
      (Cells.zRank_eq_zCard_iff _ _).mp (le_antisymm ((matroid_zRank_finite_axioms M).card_le B) H')
    have A := basePolytope_mass_ground h
    rw [subsetMass_baseVector,inter_univ] at A
    apply hI.isBase_of_eRk_ge (Set.toFinite _)
    rw [hI.eRk_eq_encard]
    obtain ⟨D,hD⟩ := M.exists_isBase
    have c := (Int.cast_inj (α:=ℝ)).mp A
    have he := c.trans (zRank_eq_zCard_of_basis hD.isBasis_ground)
    have ee : B.encard=D.encard := by
      have hh : B.encard.toNat=D.encard.toNat := Int.ofNat_inj.mp he
      rw [←ENat.natCast_toNat_eq_self.mpr (Set.toFinite B).encard_lt_top.ne,
        ←ENat.natCast_toNat_eq_self.mpr (Set.toFinite D).encard_lt_top.ne,hh]
    rw [←hD.encard_eq_eRank,ee]
  · intro hB
    exact subset_convexHull ℝ _ ⟨B,hB,rfl⟩

def p2bSumZeroInclusion (n : ℕ) : RealZeroSum n →ₗ[ℝ] (Fin (n+1)→ℝ) :=
  { toFun := Subtype.val, map_add' := fun _ _=>rfl, map_smul' := fun _ _=>rfl }

noncomputable def basedAffineChart (B : Set (Fin (n+1))) :
    RealZeroSum n →ᵃ[ℝ] (Fin (n+1)→ℝ) :=
  (AffineEquiv.constVAdd ℝ (Fin (n+1)→ℝ) (baseVector B)).toAffineMap.comp (p2bSumZeroInclusion n).toAffineMap

private theorem basedAffineChart_apply (B : Set (Fin (n+1))) (x : RealZeroSum n) :
    basedAffineChart B x = (x : Fin (n+1)→ℝ) + baseVector B := by
  change baseVector B + (x : Fin (n+1)→ℝ) = _
  exact add_comm _ _

private theorem basedAffineChart_inj (B : Set (Fin (n+1))) :
    Function.Injective (basedAffineChart B) := by
  intro u v h
  simp only [basedAffineChart_apply] at h
  exact Subtype.ext (add_right_cancel h)

theorem basedAffineChart_basisHull {M : Matroid (Fin (n+1))} {B : Set (Fin (n+1))}
    (hB : M.IsBase B) :
    basedAffineChart B '' convexHull ℝ (basisRays M hB) = matroidBasePolytope M := by
  rw [AffineMap.image_convexHull]
  congr 1
  ext x
  have H (U : Set (Fin (n+1))) (hU : M.IsBase U) :
      basedAffineChart B (intRealEmbed n (basisDiff M hB hU)) = baseVector U := by
    funext j
    rw [basedAffineChart_apply]
    change ((bitVec U j - bitVec B j : ℤ):ℝ) + baseVector B j = baseVector U j
    push_cast
    by_cases h : j∈B <;> by_cases k : j∈U <;> simp [h,k,baseVector,bitVec]
  constructor
  · rintro ⟨y,⟨U,hU,rfl⟩,rfl⟩
    exact ⟨U,hU,(H U hU).symm⟩
  · rintro ⟨U,hU,rfl⟩
    exact ⟨_,⟨U,hU,rfl⟩,H U hU⟩

def ambientLattice (n : ℕ) (u : RootLattice n) : Fin (n+1)→ℝ :=
    (rootEmbed n (Additive.ofMul u) : RealZeroSum n)

theorem basisTangent_ambient_eq {M : Matroid (Fin (n+1))} {B : Set (Fin (n+1))}
    (hB : M.IsBase B) :
    tangentLattice (ambientLattice n) (matroidBasePolytope M) (baseVector B) =
      tangentLattice (fun u=>rootEmbed n (Additive.ofMul u)) (convexHull ℝ (basisRays M hB)) 0 := by
  classical
  funext u
  unfold tangentLattice
  have H : ∀ t : ℝ, baseVector B + t • ambientLattice n u =
      basedAffineChart B ((0 : RealZeroSum n) + t • rootEmbed n (Additive.ofMul u)) := by
    intro t; rw [zero_add,basedAffineChart_apply]; exact add_comm _ _
  have K : baseVector B=basedAffineChart B 0 := by simp [basedAffineChart_apply]
  have e : ambientLattice n u ∈ tangentAt (matroidBasePolytope M) (baseVector B) ↔
      rootEmbed n (Additive.ofMul u) ∈ tangentAt (convexHull ℝ (basisRays M hB)) 0 := by
    rw [←basedAffineChart_basisHull hB]
    unfold tangentAt
    change (_ ∈ _ ∧ ∃ t : ℝ, 0<t ∧ baseVector B + t • ambientLattice n u ∈ _) ↔ _
    simp only [H,(basedAffineChart_inj B).mem_set_image]
    conv_lhs => lhs; rw [K,(basedAffineChart_inj B).mem_set_image]
    rfl
  simp only [indicator,e]

theorem basisHilbert_ambient_exists {K : Type*} [Field K]
    (φ : ℚ[RootLattice n]→+*K) (hφ : ∀ i j : Fin (n+1),
      i≠j → φ (rootDifference (latticeRoot i j))≠0)
    (M : Matroid (Fin (n+1))) (hM : M.E=univ) (B : Set (Fin (n+1))) :
    ∃ W : EvalWitness etaLattice φ
      (tangentLattice (ambientLattice n) (matroidBasePolytope M) (baseVector B)),
      W.value = basisHilbert φ hφ M hM B := by
  classical
  by_cases hB : M.IsBase B
  · let W := Classical.choose (basisTangent_witness φ hφ M hM hB)
    exact ⟨W.congr (basisTangent_ambient_eq hB).symm, by rw [EvalWitness.value_congr,basisHilbert,dite_eq_left hB]⟩
  · have H : tangentLattice (ambientLattice n) (matroidBasePolytope M) (baseVector B)=0 := by
      funext u
      have no : ambientLattice n u ∉ tangentAt (matroidBasePolytope M) (baseVector B) :=
        fun e=>hB (baseVector_mem_polytope_iff.mp e.1)
      simp [tangentLattice,indicator,no]
    exact ⟨evalWitnessZero.congr H.symm, by simp [EvalWitness.value_congr,evalWitnessZero_value,basisHilbert,hB]⟩

#print axioms basisHilbert_ambient_exists
end KiwiLean.Speyer.Structure.Penultimate
