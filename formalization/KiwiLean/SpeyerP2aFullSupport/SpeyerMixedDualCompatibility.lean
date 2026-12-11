module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedRootDual

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {J : Type*} [Fintype J] {n : ℕ}

noncomputable def objectivePair : Additive (RootLattice n) →+ (RealZeroSum n →ₗ[ℝ] ℝ) :=
  dotPair.toAddMonoidHom.comp (rootEmbed n)

theorem objectivePair_root (i j : Fin (n+1)) :
    objectivePair (Additive.ofMul (latticeRoot i j)) = diffRow j i := by
  change dotPair (intRealEmbed n (rootVector i j)) = _
  rw [intRealEmbed_root,dotPair_root]

theorem objective_rootDual_coordinate (l r : J → Fin (n+1))
    (h : Function.Bijective (integerRows l r)) (e : RealZeroSum n ≃ₗ[ℝ] (J → ℝ))
    (he : ∀ x j, e x j = diffRow (l j) (r j) x) (g : RootLattice n) (j : J) :
    objectivePair (Additive.ofMul g) (e.symm (celUnit j)) =
      ((rootDualChart l r h).symm g).toAdd j := by
  classical
  let c := rootDualChart l r h
  let x := e.symm (celUnit j)
  let ev : (RealZeroSum n →ₗ[ℝ] ℝ) →+ ℝ := { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let A : (J → ℤ) →+ ℝ := (ev.comp (objectivePair (n:=n))).comp c.toAdditive.toAddMonoidHom
  let z := (c.symm g).toAdd
  have K : A z = objectivePair (Additive.ofMul g) x := by
    change objectivePair (Additive.ofMul (c (c.symm g))) x = _
    rw [c.apply_symm_apply]
  have E : z = ∑ i, z i • Pi.single (M:=fun _ => ℤ) i 1 := by
    funext k
    simp [Pi.single_apply,Finset.sum_apply]
  rw [←K]
  conv_lhs => rw [E]
  rw [map_sum]
  have R (i : J) : A (Pi.single (M:=fun _ => ℤ) i 1) = celUnit j i := by
    change objectivePair (Additive.ofMul (c (axisGen i))) x = _
    rw [show c (axisGen i) = latticeRoot (r i) (l i) from rowDual_generator l r h i,objectivePair_root,
      ←he,e.apply_symm_apply]
  calc
    (∑ i, A (z i • Pi.single (M:=fun _ => ℤ) i 1)) = ∑ i, (z i : ℝ) * celUnit j i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [A.map_zsmul, R, zsmul_eq_mul]
    _ = (z j : ℝ) := by simp [celUnit,Pi.single_apply,mul_ite]

#print axioms objective_rootDual_coordinate
end KiwiLean.Speyer.Structure.Cells
