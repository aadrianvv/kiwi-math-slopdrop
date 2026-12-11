module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedActualCharts
public import Mathlib.LinearAlgebra.Dual.Basis

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {J : Type*} [Fintype J] {n : ℕ}

noncomputable def piDotEquiv (J : Type*) [Fintype J] : (J → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (J → ℤ) :=
  (Pi.basisFun ℤ J).toDualEquiv

theorem piDotEquiv_apply (u v : J → ℤ) :
    piDotEquiv J u v = ∑ j, u j * v j := by
  let B := Pi.basisFun ℤ J
  have E : u = ∑ j, u j • B j := by
    funext j
    simp [B,Pi.basisFun_apply,Pi.single_apply,Finset.sum_apply]
  conv_lhs => rw [E]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change B.toDual (B i) v = v i
  rw [B.toDual_apply_right]
  rfl

noncomputable def rowsDual (l r : J → Fin (n+1)) (h : Function.Bijective (integerRows l r)) :
    (J → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
  let e := (AddEquiv.ofBijective (integerRows l r) h).toIntLinearEquiv
  (piDotEquiv J).trans (e.dualMap.trans (piDotEquiv (Fin n)).symm)

theorem rowsDual_dot (l r : J → Fin (n+1)) (h : Function.Bijective (integerRows l r))
    (u : J → ℤ) (x : Fin n → ℤ) :
    (∑ i, rowsDual l r h u i * x i) = ∑ j, u j * integerRows l r x j := by
  rw [←piDotEquiv_apply,←piDotEquiv_apply]
  change ((piDotEquiv (Fin n)) ((piDotEquiv (Fin n)).symm
    (((AddEquiv.ofBijective (integerRows l r) h).toIntLinearEquiv).dualMap (piDotEquiv J u)))) x =
      piDotEquiv J u (integerRows l r x)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.dualMap_apply]
  rfl

#print axioms rowsDual_dot
end KiwiLean.Speyer.Structure.Cells
