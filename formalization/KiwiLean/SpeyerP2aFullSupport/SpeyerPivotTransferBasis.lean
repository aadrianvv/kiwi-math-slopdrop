module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTransfer

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {m n : ℕ}

theorem pivot_transfer_basis_value (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (T : Fin (m+n+1) → ℝˣ) (ht : Function.Injective T) (S : Set (RealZeroSum m × RealZeroSum n))
    (D : Matroid (Fin (m+n+1))) (hD : D.E=univ) {F : Set (Fin (m+n+1))} (hF : D.IsBase F)
    (H : mergeRealLin p q r '' S = convexHull ℝ (basisRays D hF)) :
    ∃ W : EvalWitness etaLattice (mergedTorus p q r T) (tangentLattice (pivotEmbed m n) S 0),
      W.value = basisHilbert (torusScalar T) (torusScalar_root_ne T ht) D hD F := by
  let A := Classical.choose (basisTangent_witness (torusScalar T) (torusScalar_root_ne T ht) D hD hF)
  let A' : EvalWitness etaLattice (torusScalar T)
      (tangentLattice (fun x => rootEmbed (m+n) (Additive.ofMul x)) (mergeRealLin p q r '' S) 0) :=
    A.congr (by rw [H])
  obtain ⟨W,hW⟩ := pivot_transfer_witness p q r T S A'
  exact ⟨W,hW.trans (by rw [basisHilbert,dite_eq_left hF]; rfl)⟩

theorem pivot_transfer_zero_value {G V : Type*} [CommGroup G] [AddCommGroup V] [Module ℝ V]
    (φ : ℚ[G] →+* ℝ) (i : G→V) (S : Set V) (x : V) (hx : x∉S) :
    ∃ W : EvalWitness etaLattice φ (tangentLattice i S x), W.value=0 := by
  refine ⟨(zeroLatticeWitness φ).congr (tangentLattice_empty_center i S x hx).symm,?_⟩
  rw [EvalWitness.value_congr]
  simp [zeroLatticeWitness,EvalWitness.value]

#print axioms pivot_transfer_basis_value
end KiwiLean.Speyer.Structure
