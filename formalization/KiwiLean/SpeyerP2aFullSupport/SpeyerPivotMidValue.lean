module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTransferBasis

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical

noncomputable def basisHilbertFin : {k : ℕ} → (U : Fin k → ℝˣ) → Function.Injective U →
    (D : Matroid (Fin k)) → D.E = univ → Set (Fin k) → ℝ
  | 0, _, _, _, _, _ => 0
  | _+1, U, hu, D, hD, B => basisHilbert (torusScalar U) (torusScalar_root_ne U hu) D hD B

theorem zeroPivot_tangent_value {k : ℕ} (hk : k ≠ 0)
    (D : Matroid (Fin (k+1))) (r : Fin (k+1)) (hD : D.E = range r.succAbove)
    {F : Set (Fin (k+1))} (hF : D.IsBase F) (T : Fin (k+1) → ℝˣ) (ht : Function.Injective T) :
    let U : Fin k → ℝˣ := T ∘ r.succAbove
    ∃ W : EvalWitness etaLattice (torusScalar T)
      (tangentLattice (fun x => rootEmbed k (Additive.ofMul x)) (convexHull ℝ (basisRays D hF)) 0),
      W.value = basisHilbertFin U (ht.comp Fin.succAbove_right_injective) (D.comap r.succAbove)
        (chart_ground D r.succAbove hD.symm) (r.succAbove ⁻¹' F) := by
  cases k with
  | zero => exact (hk rfl).elim
  | succ k =>
    intro U
    have E : r.succAbove '' (r.succAbove ⁻¹' F) = F :=
      image_preimage_eq_of_subset (hF.subset_ground.trans hD.le)
    have hb := (zeroPivot_base_image D r hD).mpr (E.symm ▸ hF)
    obtain ⟨A,hA⟩ := zeroPivot_tangent_witness D r hD hb T ht
    have G (F₁ F₂ : Set (Fin (k+2))) (he : F₁ = F₂) (h₁ : D.IsBase F₁) (h₂ : D.IsBase F₂) :
        basisRays D h₁ = basisRays D h₂ := by subst F₂; rfl
    have K := G _ _ E ((zeroPivot_base_image D r hD).mp hb) hF
    let J := congrArg (fun S => tangentLattice (fun x => rootEmbed (k+1) (Additive.ofMul x)) (convexHull ℝ S) 0) K
    exact ⟨A.congr J, (EvalWitness.value_congr A J).trans hA⟩

#print axioms zeroPivot_tangent_value

end KiwiLean.Speyer.Structure
