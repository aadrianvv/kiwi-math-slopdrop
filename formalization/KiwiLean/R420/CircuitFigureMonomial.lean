module

public import KiwiLean.R420.FigureSlice

/-! # Orientation of a true squarefree facet under the wall figure map

At every genuine vertex figure the parent facet with the selected apex
deleted projects to its actual link facet. The multiplier is the product
of positive reciprocal peak slacks. This is a geometric orientation
check, not a choice of sign for either of the two trace functionals.
-/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.FaceRing.Stars MvPolynomial
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {v : V} {d e : ℕ}
    {Δ : Complex V} [Fintype (Δ.Neighbors v)] {ψ : Fin d→V→ℝ}
    {φ : Fin e→Δ.Neighbors v→ℝ} {x : V→ℝ}

theorem figure_facet_image (pk : Figure.Peak v x)
    (m : (Submodule.span ℝ (Set.range ψ)).map (Figure.restrict Δ v x) = Submodule.span ℝ (Set.range φ))
    (size : e+1=d) (F : Facet Δ d) (vF : v∈F.val) :
    ∃ G : Facet (Δ.link v) e,∃ c : ℝ,0<c ∧
        Figure.project pk m (square Δ ψ (F.val.erase v))=c • square (Δ.link v) φ G.val := by
  classical
  let S := Finset.univ.filter (fun j : Δ.Neighbors v=>j.val∈F.val)
  have read (j : Δ.Neighbors v) : j∈S ↔ j.val∈F.val := by simp [S]
  have same : S.image Subtype.val=F.val.erase v := by
    ext j
    rw [Finset.mem_image,Finset.mem_erase]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k.property.1.symm,(read k).mp hk⟩
    rintro ⟨ne,jF⟩
    let k : Δ.Neighbors v := ⟨j,ne.symm,Δ.down
      (Finset.insert_subset_iff.mpr ⟨vF,Finset.singleton_subset_iff.mpr jF⟩) F.property.1⟩
    exact ⟨k,(read k).mpr jF,rfl⟩
  have card : S.card=e := by
    have eq := congrArg Finset.card same
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at eq
    have h := Finset.card_erase_add_one vF
    have t := F.property.2
    omega
  have face : (Δ.link v).face S := by
    change Δ.face (insert v (S.image Subtype.val))
    rw [same,Finset.insert_erase vF]
    exact F.property.1
  let c (j : Δ.Neighbors v) : ℝ := (1-x j.val)⁻¹
  have image (j : Δ.Neighbors v) :
      Figure.project pk m (vertex Δ ψ j.val)=c j • vertex (Δ.link v) φ j := by
    let Q := Canonical.project (Δ.link v) φ
    change Q (Figure.down Δ v x (X j.val))=c j • Q (X j)
    rw [Figure.down,AlgHom.comp_apply,substitute_neighbor,Figure.scale,aeval_X,map_smul]
  refine ⟨⟨S,face,card⟩,∏j∈S,c j,Finset.prod_pos (fun j _=>inv_pos.mpr (Figure.pos pk j)),?_⟩
  rw [← same,square,Finset.prod_image (fun _ _ _ _ eq=>Subtype.val_injective eq),map_prod]
  simp_rw [image]
  exact Finset.prod_smul S c (vertex (Δ.link v) φ)

#print axioms figure_facet_image
end KiwiLean.R420.DualPivot
