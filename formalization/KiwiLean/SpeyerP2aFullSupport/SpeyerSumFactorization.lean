module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumHilbert

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {m n k : ℕ}

theorem witness_change_ring_value {G : Type*} [CommGroup G]
    {φ ψ : ℚ[G] →+* ℝ} (h : φ=ψ) {f : G → ℚ} (A : EvalWitness etaLattice ψ f) :
    (show EvalWitness etaLattice φ f from h.symm ▸ A).value = A.value := by
  subst ψ
  rfl

theorem sumHilbert_factor (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E = univ) (hN : N.E = univ)
    (hS : ((M.sum N).mapEquiv e).E = univ)
    (T : Fin (k+1) → ℝˣ) (hT : Function.Injective T)
    {B : Set (Fin (m+1))} {C : Set (Fin (n+1))} (hB : M.IsBase B) (hC : N.IsBase C) :
    let U : Fin (m+1) → ℝˣ := fun i => T (e (.inl i))
    let V : Fin (n+1) → ℝˣ := fun i => T (e (.inr i))
    let hU : Function.Injective U := hT.comp (e.injective.comp Sum.inl_injective)
    let hV : Function.Injective V := hT.comp (e.injective.comp Sum.inr_injective)
    basisHilbert (torusScalar T) (torusScalar_root_ne T hT) ((M.sum N).mapEquiv e) hS (joinBases e B C) =
      basisHilbert (torusScalar U) (torusScalar_root_ne U hU) M hM B *
      basisHilbert (torusScalar V) (torusScalar_root_ne V hV) N hN C := by
  intro U V hU hV
  let L : RootLattice m → RealZeroSum m := fun x => rootEmbed m (Additive.ofMul x)
  let R : RootLattice n → RealZeroSum n := fun x => rootEmbed n (Additive.ofMul x)
  let A := Classical.choose (basisTangent_witness (torusScalar U) (torusScalar_root_ne U hU) M hM hB)
  let D := Classical.choose (basisTangent_witness (torusScalar V) (torusScalar_root_ne V hV) N hN hC)
  let φ := sumTorus e T
  have E₁ : φ.comp latticeLeft = torusScalar U := sumTorus_left e T
  have E₂ : φ.comp latticeRight = torusScalar V := sumTorus_right e T
  let Ap : EvalWitness etaLattice (φ.comp latticeLeft)
      (tangentLattice L (convexHull ℝ (basisRays M hB)) 0) := E₁.symm ▸ A
  let Dp : EvalWitness etaLattice (φ.comp latticeRight)
      (tangentLattice R (convexHull ℝ (basisRays N hC)) 0) := E₂.symm ▸ D
  have Apv : Ap.value = A.value := witness_change_ring_value E₁ A
  have Dpv : Dp.value = D.value := witness_change_ring_value E₂ D
  let W := tangentProdEval L R (convex_convexHull ℝ _) (convex_convexHull ℝ _) 0 0 φ Ap Dp
  let J := extendEval (joinRoot e) (joinRoot_injective e) (torusScalar T) W
  let J' := J.congr (sumBasis_tangent_lattice e M N hB hC).symm
  have hBC := (joinBases_isBase e M N).mpr ⟨hB,hC⟩
  let F := Classical.choose (basisTangent_witness (torusScalar T) (torusScalar_root_ne T hT)
    ((M.sum N).mapEquiv e) hS hBC)
  rw [basisHilbert,dite_eq_left hBC,basisHilbert,dite_eq_left hB,basisHilbert,dite_eq_left hC]
  change F.value = A.value * D.value
  rw [EvalWitness.value_unique etaLattice_injective F J', show J'.value = J.value from rfl,
    show J.value = W.value from rfl, show W.value = Ap.value*Dp.value from tangentProdEval_value _ _ _ _ _ _ _ _ _,
    Apv,Dpv]

#print axioms sumHilbert_factor
end KiwiLean.Speyer.Structure
