module

public import KiwiLean.P26a.GradedPencil
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

public section

/-!
# Anisotropy and the squarefree minimal polynomial

The semisimplicity step in §2 of P26a can be deduced without passing to a
splitting field. Each invariant subspace has its orthogonal complement as
an invariant complement, because the form is anisotropic. This gives
semisimplicity in the precise mathlib sense, and in particular squarefree
minimal polynomial, also for the restriction to the moving space.
We prove the latter space is invariant from the two first-derivative
range inclusions in the manuscript, not from an invariant-space oracle.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilSemisimple

open GradedPencil

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A squarefree minimal polynomial over the ground field. -/
@[expose] def SquarefreeMinpoly (Y : Module.End K V) : Prop := Squarefree (minpoly K Y)

theorem anisotropic_selfAdjoint_isSemisimple (B : LinearMap.BilinForm K V)
    (hs : ∀ a b, B a b = B b a) (an : ∀ a, B a a = 0 → a = 0)
    (Y : Module.End K V) (self : ∀ a b, B (Y a) b = B a (Y b)) : Y.IsSemisimple := by
  apply Module.End.isSemisimple_iff.mpr
  intro W hW
  have href : B.IsRefl := fun a b hab => (hs a b).symm.trans hab
  refine ⟨B.orthogonal W, ?_, (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint href).mpr ?_⟩
  · intro a ha b hb
    rw [← self]
    exact ha _ (hW hb)
  · exact Submodule.disjoint_def.mpr (fun x hx hox => an x (hox x hx))

variable {A : Type*} [CommRing A] [Algebra K A] (D : Pieces K A) (deg : A →ₗ[K] K)
  [FiniteDimensional K D.R] [FiniteDimensional K D.S]
  (ha : Anisotropic D deg) (hdim : Module.finrank K D.R = Module.finrank K D.S)

theorem multiplier_isSemisimple (y : D.T) : (multiplier D deg ha hdim y).IsSemisimple :=
  anisotropic_selfAdjoint_isSemisimple (pairing D deg) (pairing_symm D deg)
    (fun a h => ha a (by simpa only [pairing_apply] using h))
    _ (multiplier_self D deg ha hdim y)

/-- The first-derivative inputs are exactly `yT ⊆ J` and `wT ⊆ J`.
Here w is a chosen witness to the ring equation zy = ℓw. -/
theorem moving_invariant (y z w : D.T) (hw : (y : A) * z = (D.ell : A) * w)
    (hyJ : ∀ t, mul₁ D y t ∈ movingPieces D z)
    (hwJ : ∀ t, mul₁ D w t ∈ movingPieces D z) :
    movingPieces D z ∈ (multiplier D deg ha hdim y).invtSubmodule := by
  have mz (t : D.T) : multiplier D deg ha hdim y (mul₁ D z t) = mul₁ D w t := by
    apply middle_injective D deg ha
    apply Subtype.ext
    rw [mul₂_coe, multiplier_spec, mul₂_coe, mul₁_coe, mul₁_coe]
    calc
      (y : A) * ((z : A) * (t : A)) = ((y : A) * z) * t := (mul_assoc _ _ _).symm
      _ = ((D.ell : A) * w) * t := by rw [hw]
      _ = _ := mul_assoc _ _ _
  intro u hu
  change u ∈ LinearMap.range (mul₁ D D.ell) ⊔ LinearMap.range (mul₁ D z) at hu
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
  change multiplier D deg ha hdim y _ ∈ movingPieces D z
  rw [map_add, multiplier_on_linear, mz]
  exact (movingPieces D z).add_mem (hyJ a) (hwJ b)

set_option backward.isDefEq.respectTransparency.types false in
/-- No repeated factors for the restriction to the moving space. -/
theorem moving_minpoly_squarefree (y z w : D.T) (hw : (y : A) * z = (D.ell : A) * w)
    (hyJ : ∀ t, mul₁ D y t ∈ movingPieces D z)
    (hwJ : ∀ t, mul₁ D w t ∈ movingPieces D z) :
    SquarefreeMinpoly (K := K) (V := (movingPieces D z : Submodule K D.R)) ((multiplier D deg ha hdim y).restrict
      (moving_invariant D deg ha hdim y z w hw hyJ hwJ) : Module.End K (movingPieces D z)) :=
  ((multiplier_isSemisimple D deg ha hdim y).restrict
    (moving_invariant D deg ha hdim y z w hw hyJ hwJ)).minpoly_squarefree

end
end KiwiLean.P26a.PencilSemisimple
