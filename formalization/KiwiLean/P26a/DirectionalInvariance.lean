module

public import KiwiLean.P26a.PencilSemisimple
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.LinearCombination

public section

/-!
# Differentiating the incidence equation

The independent ℓ- and z-directions in P26a are genuine derivations:
they obey the Leibniz rule on the ambient algebra, and y and w are *not*
assumed to be constant. From `y*z = ℓ*w` this gives the two range
inclusions needed for invariance, and hence a squarefree minimal
polynomial for the restriction of `M_y` to `ℓT + zT`.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.DirectionalInvariance

open GradedPencil PencilSemisimple

noncomputable section

variable {F K A : Type*} [Field F] [Field K] [CommRing A] [Algebra F A] [Algebra K A]
  (D : Pieces K A)

/-- A family of coordinate directions realising independent variations of
z and ℓ. Derivations take degree-one forms to degree-one forms, rather
than necessarily killing their variable coefficients. `F` is the field of
constants, not the function field `K`. -/
structure Directions (F : Type*) [Field F] [Algebra F A] (z : D.T) where
  dz : D.T → Derivation F A A
  dl : D.T → Derivation F A A
  dz_z : ∀ t, dz t z = (t : A)
  dz_l : ∀ t, dz t D.ell = 0
  dl_z : ∀ t, dl t z = 0
  dl_l : ∀ t, dl t D.ell = (t : A)
  dz_mem : ∀ t (v : D.T), dz t v ∈ D.T
  dl_mem : ∀ t (v : D.T), dl t v ∈ D.T

variable {D} {z : D.T} (c : Directions D F z) {y w : D.T}
  (hw : (y : A) * z = (D.ell : A) * w)

include c hw in
/-- Differentiating z gives each `y*t` as `ℓ*dz(w) − z*dz(y)`. -/
theorem y_times_mem (t : D.T) : mul₁ D y t ∈ movingPieces D z := by
  let d := c.dz t
  have hv := congrArg d hw
  change d ((y : A) * z) = d ((D.ell : A) * w) at hv
  rw [d.leibniz, d.leibniz] at hv
  simp only [d, c.dz_z, c.dz_l, smul_eq_mul, mul_zero, add_zero] at hv
  have ht₁ := c.dz_mem t w
  have ht₂ := c.dz_mem t y
  let a : D.T := ⟨d w, ht₁⟩
  let b : D.T := -⟨d y, ht₂⟩
  apply Submodule.mem_sup.mpr
  refine ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_add, mul₁_coe]
  change (D.ell : A) * d w + (z : A) * -d y = y * (t : A)
  dsimp only [d]
  linear_combination -hv

include c hw in
/-- Differentiating ℓ gives each `w*t` as `z*dl(y) − ℓ*dl(w)`. -/
theorem w_times_mem (t : D.T) : mul₁ D w t ∈ movingPieces D z := by
  let d := c.dl t
  have hv := congrArg d hw
  change d ((y : A) * z) = d ((D.ell : A) * w) at hv
  rw [d.leibniz, d.leibniz] at hv
  simp only [d, c.dl_z, c.dl_l, smul_eq_mul, mul_zero, zero_add] at hv
  have ht₁ := c.dl_mem t w
  have ht₂ := c.dl_mem t y
  let a : D.T := -⟨d w, ht₁⟩
  let b : D.T := ⟨d y, ht₂⟩
  apply Submodule.mem_sup.mpr
  refine ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_add, mul₁_coe]
  change (D.ell : A) * -d w + (z : A) * d y = w * (t : A)
  dsimp only [d]
  linear_combination hv

variable (deg : A →ₗ[K] K) [FiniteDimensional K D.R] [FiniteDimensional K D.S]
  (ha : Anisotropic D deg) (hdim : Module.finrank K D.R = Module.finrank K D.S)

include c hw in
/-- Invariance of J derived from the incidence equation in the differential
algebra. -/
theorem differentiated_invariance :
    movingPieces D z ∈ (multiplier D deg ha hdim y).invtSubmodule :=
  moving_invariant D deg ha hdim y z w hw (y_times_mem c hw) (w_times_mem c hw)

set_option backward.isDefEq.respectTransparency.types false in
/-- Semisimplicity before scalar extension: applies over the original
function field. Nothing assumes anisotropy after passing to a splitting field. -/
theorem differentiated_minpoly_squarefree :
    SquarefreeMinpoly (K := K) (V := (movingPieces D z : Submodule K D.R)) ((multiplier D deg ha hdim y).restrict
      (differentiated_invariance c hw deg ha hdim) : Module.End K (movingPieces D z)) :=
  moving_minpoly_squarefree D deg ha hdim y z w hw (y_times_mem c hw) (w_times_mem c hw)

end
end KiwiLean.P26a.DirectionalInvariance
