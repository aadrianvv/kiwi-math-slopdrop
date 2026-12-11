module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerZeroPivotGeometry
public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumFactorization

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {n : ℕ}

theorem torusScalar_zeroPivot (p : Fin (n+2)) (T : Fin (n+2) → ℝˣ) :
    (torusScalar T).comp (MonoidAlgebra.mapDomainRingHom ℚ (zeroPivotRoot p)) =
      torusScalar (T ∘ p.succAbove) := by
  apply RingHom.ext
  intro u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add,hv,hw]
  | single x a =>
    change torusScalar T (MonoidAlgebra.mapDomain (zeroPivotRoot p) (MonoidAlgebra.single x a)) = _
    rw [MonoidAlgebra.mapDomain_single]
    simp only [torusScalar,MonoidAlgebra.liftNCRingHom_single]
    change (algebraMap ℚ ℝ) a * (torusUnit T (zeroPivotRoot p x) : ℝ) =
      (algebraMap ℚ ℝ) a * (torusUnit (T ∘ p.succAbove) x : ℝ)
    rw [torusUnit_zeroPivot]

theorem zeroPivot_lattice (M : Matroid (Fin (n+2))) (p : Fin (n+2))
    (hM : M.E=range p.succAbove) {B : Set (Fin (n+1))} (hB : (M.comap p.succAbove).IsBase B) :
    tangentLattice (fun x => rootEmbed (n+1) (Additive.ofMul x))
      (convexHull ℝ (basisRays M ((zeroPivot_base_image M p hM).mp hB))) 0 =
      latticeExtend (zeroPivotRoot p) (tangentLattice (fun x => rootEmbed n (Additive.ofMul x))
      (convexHull ℝ (basisRays (M.comap p.succAbove) hB)) 0) := by
  let L := zeroPivotReal p
  let S := convexHull ℝ (basisRays (M.comap p.succAbove) hB)
  rw [←zeroPivot_rays M p hM hB,←LinearMap.image_convexHull]
  have H : tangentAt (L '' S) 0 = L '' tangentAt S 0 := by
    simpa only [map_zero] using tangentAt_image_of_inj L (zeroPivotReal_inj p) S 0
  apply latticeExtend_ext (zeroPivotRoot p)
  · intro x
    rw [latticeExtend_image _ (zeroPivotRoot_inj p),tangentLattice,tangentLattice,H,zeroPivotRoot_real]
    have K (a) : L a∈L '' tangentAt S 0 ↔ a∈tangentAt S 0 := by
      constructor
      · rintro ⟨b,hb,h⟩
        exact zeroPivotReal_inj p h ▸ hb
      · intro H
        exact ⟨a,H,rfl⟩
    unfold indicator
    exact if_congr (K _) rfl rfl
  · intro x hx
    refine ⟨?_,latticeExtend_out _ _ hx⟩
    rw [tangentLattice,H]
    have K : rootEmbed (n+1) (Additive.ofMul x) ∉ L '' tangentAt S 0 := by
      rintro ⟨y,_,he⟩
      exact hx (rootInZeroPivot_of_realIn p x ⟨y,he⟩)
    simp [indicator,K]

theorem zeroPivot_tangent_witness (M : Matroid (Fin (n+2))) (p : Fin (n+2))
    (hM : M.E=range p.succAbove) {B : Set (Fin (n+1))} (hB : (M.comap p.succAbove).IsBase B)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) :
    let U : Fin (n+1) → ℝˣ := T ∘ p.succAbove
    let hU : Function.Injective U := hT.comp Fin.succAbove_right_injective
    ∃ W : EvalWitness etaLattice (torusScalar T)
      (tangentLattice (fun x => rootEmbed (n+1) (Additive.ofMul x))
        (convexHull ℝ (basisRays M ((zeroPivot_base_image M p hM).mp hB))) 0),
      W.value = basisHilbert (torusScalar U) (torusScalar_root_ne U hU) (M.comap p.succAbove)
        (chart_ground M p.succAbove hM.symm) B := by
  intro U hU
  have H := chart_ground M p.succAbove hM.symm
  let A := Classical.choose (basisTangent_witness (torusScalar U) (torusScalar_root_ne U hU)
    (M.comap p.succAbove) H hB)
  have E := torusScalar_zeroPivot p T
  let W₀ : EvalWitness etaLattice ((torusScalar T).comp
      (MonoidAlgebra.mapDomainRingHom ℚ (zeroPivotRoot p)))
      (tangentLattice (fun x => rootEmbed n (Additive.ofMul x))
        (convexHull ℝ (basisRays (M.comap p.succAbove) hB)) 0) := E.symm ▸ A
  let W := (extendEval (zeroPivotRoot p) (zeroPivotRoot_inj p) (torusScalar T) W₀).congr
    (zeroPivot_lattice M p hM hB).symm
  refine ⟨W,?_⟩
  rw [basisHilbert,dite_eq_left hB]
  change W₀.value = A.value
  exact witness_change_ring_value E A

#print axioms zeroPivot_tangent_witness
end KiwiLean.Speyer.Structure
