module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumRays
public import KiwiLean.SpeyerP2aFullSupport.SpeyerFinkSpeyerReplay

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {m n k : ℕ}

theorem torusUnit_join (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (T : Fin (k+1) → ℝˣ) (x : RootLattice m × RootLattice n) :
    torusUnit T (joinRoot e x) =
      torusUnit (fun i => T (e (.inl i))) x.1 * torusUnit (fun i => T (e (.inr i))) x.2 := by
  change (∏ i, T i^(Sum.elim x.1.toAdd.val x.2.toAdd.val (e.symm i))) = _
  rw [←Equiv.prod_comp e, Fintype.prod_sum_type]
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

noncomputable def sumTorus (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) (T : Fin (k+1) → ℝˣ) :
    ℚ[RootLattice m × RootLattice n] →+* ℝ :=
  (torusScalar T).comp (MonoidAlgebra.mapDomainRingHom ℚ (joinRoot e))

theorem sumTorus_left (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) (T : Fin (k+1) → ℝˣ) :
    (sumTorus e T).comp latticeLeft = torusScalar (fun i => T (e (.inl i))) := by
  apply RingHom.ext
  intro u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add,hv,hw]
  | single x a =>
    change torusScalar T (MonoidAlgebra.mapDomain (joinRoot e)
       (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (MonoidAlgebra.single x a))) = _
    rw [MonoidAlgebra.mapDomain_single,MonoidAlgebra.mapDomain_single]
    simp only [torusScalar,MonoidAlgebra.liftNCRingHom_single]
    change (algebraMap ℚ ℝ) a * (torusUnit T (joinRoot e (x,1)) : ℝ) =
      (algebraMap ℚ ℝ) a * (torusUnit (fun i => T (e (Sum.inl i))) x : ℝ)
    rw [torusUnit_join]
    simp

theorem sumTorus_right (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) (T : Fin (k+1) → ℝˣ) :
    (sumTorus e T).comp latticeRight = torusScalar (fun i => T (e (.inr i))) := by
  apply RingHom.ext
  intro u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add,hv,hw]
  | single x a =>
    change torusScalar T (MonoidAlgebra.mapDomain (joinRoot e)
       (MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (MonoidAlgebra.single x a))) = _
    rw [MonoidAlgebra.mapDomain_single,MonoidAlgebra.mapDomain_single]
    simp only [torusScalar,MonoidAlgebra.liftNCRingHom_single]
    change (algebraMap ℚ ℝ) a * (torusUnit T (joinRoot e (1,x)) : ℝ) =
      (algebraMap ℚ ℝ) a * (torusUnit (fun i => T (e (Sum.inr i))) x : ℝ)
    rw [torusUnit_join]
    simp

theorem sumBasis_tangent_lattice (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    {B : Set (Fin (m+1))} {C : Set (Fin (n+1))}
    (hB : M.IsBase B) (hC : N.IsBase C) :
    let S := convexHull ℝ (basisRays M hB) ×ˢ convexHull ℝ (basisRays N hC)
    tangentLattice (fun x => rootEmbed k (Additive.ofMul x))
      (convexHull ℝ (basisRays ((M.sum N).mapEquiv e) ((joinBases_isBase e M N).mpr ⟨hB,hC⟩))) 0 =
      latticeExtend (joinRoot e) (tangentLattice
        (fun x => (rootEmbed m (Additive.ofMul x.1), rootEmbed n (Additive.ofMul x.2))) S 0) := by
  dsimp only
  rw [joinBases_rays e M N hB hC,←LinearMap.image_convexHull,convexHull_prod]
  let S := convexHull ℝ (basisRays M hB) ×ˢ convexHull ℝ (basisRays N hC)
  let L := joinReal e
  have E : tangentAt (L '' S) 0 = L '' tangentAt S 0 := by
    simpa only [map_zero] using tangentAt_image_of_inj L (joinReal_injective e) S 0
  apply latticeExtend_ext (joinRoot e)
  · intro x
    rw [latticeExtend_image _ (joinRoot_injective e),tangentLattice,tangentLattice,E,joinRootReal_comm]
    unfold indicator
    have H (y) : L y ∈ L '' tangentAt S 0 ↔ y ∈ tangentAt S 0 := by
      constructor
      · rintro ⟨z,hz,hzy⟩
        exact (joinReal_injective e hzy) ▸ hz
      · intro h
        exact ⟨y,h,rfl⟩
    exact if_congr (H _) rfl rfl
  · intro x hx
    refine ⟨?_,latticeExtend_out _ _ hx⟩
    rw [tangentLattice,E]
    have hn : rootEmbed k (Additive.ofMul x) ∉ L '' tangentAt S 0 := by
      rintro ⟨y,_,hy⟩
      exact hx (rootInSum_of_realInSum e x ⟨y,hy⟩)
    simp [indicator,hn]

#print axioms sumBasis_tangent_lattice
end KiwiLean.Speyer.Structure
