module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTorus
public import KiwiLean.SpeyerP2aFullSupport.SpeyerShiftedConvexCut
public import KiwiLean.SpeyerP2aFullSupport.SpeyerTangentLaurent

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
open scoped MonoidAlgebra

variable {V W G H K : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable [CommGroup G] [CommGroup H] [Field K]

theorem tangentLattice_equiv_transport (e : G ≃* H) (L : V →ₗ[ℝ] W)
    (hL : Function.Injective L) (i : G→V) (j : H→W)
    (h : ∀ x, j (e x)=L (i x)) (S : Set V) (p : V) :
    tangentLattice i S p = latticeExtend e.symm.toMonoidHom (tangentLattice j (L '' S) (L p)) := by
  classical
  apply latticeExtend_ext e.symm.toMonoidHom
  · intro y
    rw [latticeExtend_image _ e.symm.injective,tangentLattice,tangentLattice,tangentAt_image_of_inj L hL S p]
    have K := h (e.symm y)
    rw [e.apply_symm_apply] at K
    have H (v) : L v∈L '' tangentAt S p ↔ v∈tangentAt S p := by
      constructor
      · rintro ⟨a,ha,he⟩
        exact hL he ▸ ha
      · intro hv
        exact ⟨v,hv,rfl⟩
    change indicator (tangentAt S p) (i (e.symm y)) = indicator (L '' tangentAt S p) (j y)
    rw [K]
    unfold indicator
    exact if_congr (H _).symm rfl rfl
  · intro x hx
    exact (hx ⟨e x,e.symm_apply_apply x⟩).elim

noncomputable def transportTangentEval (e : G ≃* H) (L : V →ₗ[ℝ] W)
    (hL : Function.Injective L) (i : G→V) (j : H→W)
    (h : ∀ x, j (e x)=L (i x)) (S : Set V) (p : V) (φ : ℚ[G] →+* K)
    (A : EvalWitness etaLattice (φ.comp (MonoidAlgebra.mapDomainRingHom ℚ e.symm.toMonoidHom))
      (tangentLattice j (L '' S) (L p))) : EvalWitness etaLattice φ (tangentLattice i S p) :=
  (extendEval e.symm.toMonoidHom e.symm.injective φ A).congr
    (tangentLattice_equiv_transport e L hL i j h S p).symm

theorem transportTangentEval_value (e : G ≃* H) (L : V →ₗ[ℝ] W)
    (hL : Function.Injective L) (i : G→V) (j : H→W)
    (h : ∀ x, j (e x)=L (i x)) (S : Set V) (p : V) (φ : ℚ[G] →+* K)
    (A : EvalWitness etaLattice (φ.comp (MonoidAlgebra.mapDomainRingHom ℚ e.symm.toMonoidHom))
      (tangentLattice j (L '' S) (L p))) :
    (transportTangentEval e L hL i j h S p φ A).value = A.value := rfl

#print axioms transportTangentEval_value
end KiwiLean.Speyer.Structure
