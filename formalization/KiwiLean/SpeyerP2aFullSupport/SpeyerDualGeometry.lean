module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumHilbert

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical MonoidAlgebra

theorem dual_base_compl {E : Type*} (M : Matroid E) (hM : M.E=univ) {B : Set E} :
    M✶.IsBase Bᶜ ↔ M.IsBase B := by
  rw [dual_isBase_iff (by rw [hM]; exact subset_univ _),hM,show (univ \ Bᶜ : Set E)=B by ext x; simp]

theorem dual_basis_diff {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    {B C : Set (Fin (n+1))} (hB : M.IsBase B) (hC : M.IsBase C) :
    basisDiff M✶ ((dual_base_compl M hM).mpr hB) ((dual_base_compl M hM).mpr hC) =
      -basisDiff M hB hC := by
  apply Subtype.ext; funext i
  change bitVec Cᶜ i - bitVec Bᶜ i = -(bitVec C i - bitVec B i)
  by_cases hb : i∈B <;> by_cases hc : i∈C <;> simp [bitVec,hb,hc]

theorem dual_basis_rays {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    {B : Set (Fin (n+1))} (hB : M.IsBase B) :
    basisRays M✶ ((dual_base_compl M hM).mpr hB) =
      (-(LinearMap.id : RealZeroSum n →ₗ[ℝ] RealZeroSum n)) '' basisRays M hB := by
  ext v
  constructor
  · rintro ⟨C,hC,rfl⟩
    have hc : M.IsBase Cᶜ := (dual_base_compl M hM).mp (by rwa [compl_compl])
    refine ⟨_,⟨Cᶜ,hc,rfl⟩,?_⟩
    have E := dual_basis_diff M hM hB hc
    have E' : basisDiff M✶ ((dual_base_compl M hM).mpr hB) hC = -basisDiff M hB hc := by
      convert E using 2
      rw [compl_compl]
    rw [E']
    simp
  · rintro ⟨_,⟨C,hC,rfl⟩,rfl⟩
    refine ⟨Cᶜ,(dual_base_compl M hM).mpr hC,?_⟩
    rw [dual_basis_diff M hM hB hC]
    simp

def invertRoot (n : ℕ) : RootLattice n →* RootLattice n where
  toFun x := x⁻¹
  map_one' := inv_one
  map_mul' := mul_inv

theorem invertRoot_injective (n : ℕ) : Function.Injective (invertRoot n) := inv_injective

theorem dual_tangentLattice {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    {B : Set (Fin (n+1))} (hB : M.IsBase B) :
    tangentLattice (fun x => rootEmbed n (Additive.ofMul x))
      (convexHull ℝ (basisRays M✶ ((dual_base_compl M hM).mpr hB))) 0 =
      latticeExtend (invertRoot n)
        (tangentLattice (fun x => rootEmbed n (Additive.ofMul x)) (convexHull ℝ (basisRays M hB)) 0) := by
  let L : RealZeroSum n →ₗ[ℝ] RealZeroSum n := -LinearMap.id
  have hL : Function.Injective L := neg_injective
  let S := convexHull ℝ (basisRays M hB)
  rw [dual_basis_rays M hM hB,←LinearMap.image_convexHull]
  have PL : tangentAt (L '' S) 0 = L '' tangentAt S 0 := by
    simpa only [map_zero] using tangentAt_image_of_inj L hL S 0
  apply latticeExtend_ext (invertRoot n)
  · intro x
    rw [latticeExtend_image _ (invertRoot_injective n),tangentLattice,tangentLattice]
    change indicator (tangentAt (L '' S) 0) (rootEmbed n (Additive.ofMul x⁻¹)) = _
    rw [PL,show rootEmbed n (Additive.ofMul x⁻¹) = L (rootEmbed n (Additive.ofMul x)) by
      exact map_neg (rootEmbed n) (Additive.ofMul x)]
    have H (y) : L y∈L '' tangentAt S 0 ↔ y∈tangentAt S 0 := by
      constructor
      · rintro ⟨a,ha,hy⟩
        exact hL hy ▸ ha
      · intro hy
        exact ⟨y,hy,rfl⟩
    unfold indicator
    exact if_congr (H _) rfl rfl
  · intro x h
    exact (h ⟨x⁻¹, inv_inv x⟩).elim

#print axioms dual_tangentLattice
end KiwiLean.Speyer.Structure
