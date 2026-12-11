module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerZeroPivotTangent
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotMiddleCap

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {m n : ℕ}

abbrev pivotEmbed (m n : ℕ) : RootLattice m × RootLattice n → RealZeroSum m × RealZeroSum n :=
  fun x => (rootEmbed m (Additive.ofMul x.1), rootEmbed n (Additive.ofMul x.2))

theorem tangentLattice_empty_center {G V : Type*} [AddCommGroup V] [Module ℝ V]
    (i : G→V) (S : Set V) (x : V) (hx : x∉S) : tangentLattice i S x=0 := by
  funext y
  have H : i y ∉ tangentAt S x := fun H => hx H.1
  simp [tangentLattice,indicator,H]

noncomputable def zeroLatticeWitness {G : Type*} [CommGroup G] (φ : ℚ[G] →+* ℝ) :
    EvalWitness etaLattice φ 0 where
  den := 1
  num := 0
  regular := by simp
  certificate := by simp

theorem pivot_product_witness (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    {B : Set (Fin (m+1))} {C : Set (Fin (n+1))} (hB : M.IsBase B) (hC : N.IsBase C)
    (T : Fin (m+n+1) → ℝˣ) (ht : Function.Injective T) :
    let U := pivotTorusLeft p r T
    let V := pivotTorusRight q r T
    let hU := pivotTorusLeft_inj p r T ht
    let hV := pivotTorusRight_inj q r T ht
    ∃ W : EvalWitness etaLattice (mergedTorus p q r T)
      (tangentLattice (pivotEmbed m n) (convexHull ℝ (basisRays M hB) ×ˢ convexHull ℝ (basisRays N hC)) 0),
      W.value = basisHilbert (torusScalar U) (torusScalar_root_ne U hU) M hM B *
        basisHilbert (torusScalar V) (torusScalar_root_ne V hV) N hN C := by
  intro U V hU hV
  let L : RootLattice m → RealZeroSum m := fun x => rootEmbed m (Additive.ofMul x)
  let R : RootLattice n → RealZeroSum n := fun x => rootEmbed n (Additive.ofMul x)
  let A := Classical.choose (basisTangent_witness (torusScalar U) (torusScalar_root_ne U hU) M hM hB)
  let B0 := Classical.choose (basisTangent_witness (torusScalar V) (torusScalar_root_ne V hV) N hN hC)
  let φ := mergedTorus p q r T
  have E₁ : φ.comp latticeLeft = torusScalar U := mergedTorus_left p q r T
  have E₂ : φ.comp latticeRight = torusScalar V := mergedTorus_right p q r T
  let Ap : EvalWitness etaLattice (φ.comp latticeLeft)
      (tangentLattice L (convexHull ℝ (basisRays M hB)) 0) := E₁.symm ▸ A
  let Bp : EvalWitness etaLattice (φ.comp latticeRight)
      (tangentLattice R (convexHull ℝ (basisRays N hC)) 0) := E₂.symm ▸ B0
  refine ⟨tangentProdEval L R (convex_convexHull ℝ _) (convex_convexHull ℝ _) 0 0 φ Ap Bp,?_⟩
  have EA : Ap.value = basisHilbert (torusScalar U) (torusScalar_root_ne U hU) M hM B := by
    rw [basisHilbert,dite_eq_left hB]
    exact witness_change_ring_value E₁ A
  have EB : Bp.value = basisHilbert (torusScalar V) (torusScalar_root_ne V hV) N hN C := by
    rw [basisHilbert,dite_eq_left hC]
    exact witness_change_ring_value E₂ B0
  exact (tangentProdEval_value L R (convex_convexHull ℝ _) (convex_convexHull ℝ _) 0 0 φ Ap Bp).trans
    (congrArg₂ (·*·) EA EB)

theorem pivot_transfer_witness (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (T : Fin (m+n+1) → ℝˣ) (S : Set (RealZeroSum m × RealZeroSum n))
    (A : EvalWitness etaLattice (torusScalar T)
      (tangentLattice (fun x => rootEmbed (m+n) (Additive.ofMul x)) (mergeRealLin p q r '' S) 0)) :
    ∃ W : EvalWitness etaLattice (mergedTorus p q r T) (tangentLattice (pivotEmbed m n) S 0),
      W.value=A.value := by
  let L := mergeRealLin p q r
  let e := mergeRootEquiv p q r
  let j : RootLattice (m+n) → RealZeroSum (m+n) := fun x => rootEmbed (m+n) (Additive.ofMul x)
  let φ := mergedTorus p q r T
  have E := mergedTorus_unmerge p q r T
  have J : tangentLattice j (L '' S) 0 = tangentLattice j (L '' S) (L 0) := by rw [map_zero]
  let A0 : EvalWitness etaLattice (torusScalar T)
      (tangentLattice j (L '' S) (L 0)) := A.congr J
  let A1 : EvalWitness etaLattice (φ.comp (MonoidAlgebra.mapDomainRingHom ℚ e.symm.toMonoidHom))
      (tangentLattice j (L '' S) (L 0)) := E.symm ▸ A0
  refine ⟨transportTangentEval e L (mergeRealLin_injective p q r) (pivotEmbed m n) j
      (merge_root_real_comm p q r) S 0 φ A1,?_⟩
  exact (transportTangentEval_value e L (mergeRealLin_injective p q r) (pivotEmbed m n) j
      (merge_root_real_comm p q r) S 0 φ A1).trans ((witness_change_ring_value E A0).trans (EvalWitness.value_congr A J))

#print axioms pivot_transfer_witness
#print axioms pivot_product_witness
end KiwiLean.Speyer.Structure
