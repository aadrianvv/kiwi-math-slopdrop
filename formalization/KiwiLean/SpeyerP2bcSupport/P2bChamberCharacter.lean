module

public import KiwiLean.SpeyerP2bcSupport.P2bChamberPairScalar
public import KiwiLean.SpeyerP2bcSupport.P2bBraidInversion

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {E K : Type*} [Fintype E] [DecidableEq E] [Field K]

noncomputable def latticeCoordinateMonoid (T : E → Kˣ) : Multiplicative (E → ℤ) →* K where
  toFun x := ∏ e, ((T e)^(x.toAdd e) : Kˣ).val
  map_one' := by simp
  map_mul' x y := by
    change (∏ e, (((T e) ^ (x.toAdd e+y.toAdd e) : Kˣ).val)) =
      (∏ e, ((T e)^(x.toAdd e) : Kˣ).val) * ∏ e, ((T e)^(y.toAdd e) : Kˣ).val
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    rw [zpow_add,Units.val_mul]

noncomputable def latticeCoordinateEval (T : E → Kˣ) : LatticeRing (E → ℤ) →+* K :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom K) (latticeCoordinateMonoid T) (fun _ _=>Commute.all _ _)

theorem latticeCoordinateMonoid_unit (T : E → Kˣ) (a : E) :
    latticeCoordinateMonoid T (Multiplicative.ofAdd (basisCoord a)) = (T a : K) := by
  change (∏ e, ((T e)^(basisCoord a e) : Kˣ).val) = _
  rw [Finset.prod_eq_single a]
  · simp [basisCoord]
  · intro j _ hj
    simp [basisCoord,Pi.single_eq_of_ne hj]
  · simp

theorem latticeCoordinateEval_arrow (T : E → Kˣ) (a : RootArrow E) :
    latticeCoordinateEval T (AddMonoidAlgebra.single a.coords 1) = (T a.head : K)/(T a.tail : K) := by
  rw [latticeCoordinateEval,AddMonoidAlgebra.liftNCRingHom_single,map_one,one_mul,
    RootArrow.coords_sub]
  have h : Multiplicative.ofAdd (basisCoord a.head-basisCoord a.tail) =
      Multiplicative.ofAdd (basisCoord a.head) / Multiplicative.ofAdd (basisCoord a.tail) := rfl
  rw [h, div_eq_mul_inv,map_mul]
  have H := map_mul (latticeCoordinateMonoid T) (Multiplicative.ofAdd (basisCoord a.tail))
    ((Multiplicative.ofAdd (basisCoord a.tail))⁻¹)
  rw [mul_inv_cancel,map_one,latticeCoordinateMonoid_unit] at H
  rw [latticeCoordinateMonoid_unit,div_eq_mul_inv]
  have E : latticeCoordinateMonoid T ((Multiplicative.ofAdd (basisCoord a.tail))⁻¹) =
      ((T a.tail : K))⁻¹ := by
    rw [show ((T a.tail : K))⁻¹ = (1:K)/(T a.tail : K) from (one_div _).symm]
    apply (eq_div_iff (Units.ne_zero (T a.tail))).mpr
    exact (mul_comm _ _).trans H.symm
  rw [E]

#print axioms latticeCoordinateEval_arrow
end KiwiLean.Speyer.Structure.Cells
