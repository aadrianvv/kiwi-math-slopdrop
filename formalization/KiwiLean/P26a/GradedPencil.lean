module

public import KiwiLean.P26a.MovingSubspace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Bilinear

public section

/-!
# Compressing an actual graded multiplication pencil

We apply the moving-subspace argument to multiplication in a commutative
algebra, not an abstract family of symmetric matrices. Only the degree
1, 2 and 3 submodules are needed locally. An anisotropic degree pairing
and equality of the two middle graded dimensions give the middle
isomorphism.  All multiplier symmetries and commutation on degree-one
products are then proved, rather than assumed.

This is the moving-subspace/eigenblock part of §2 of P26a, not the
generic rigidity theorem or the subsequent moving-projector argument.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.GradedPencil

noncomputable section

open MovingSubspace

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Three successive pieces of a graded algebra and a fixed degree-one form. -/
structure Pieces (K A : Type*) [Field K] [CommRing A] [Algebra K A] where
  T : Submodule K A
  R : Submodule K A
  S : Submodule K A
  tt : ∀ (x y : T), (x : A) * (y : A) ∈ R
  tr : ∀ (x : T) (y : R), (x : A) * (y : A) ∈ S
  ell : T

variable (D : Pieces K A)

private def restrictMul (V W : Submodule K A) (a : A)
    (closed : ∀ v : V, a * (v : A) ∈ W) : V →ₗ[K] W where
  toFun v := ⟨a * v, closed v⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

/-- Multiplication from degree one to degree two. -/
def mul₁ (x : D.T) : D.T →ₗ[K] D.R := restrictMul _ _ (x : A) (D.tt x)

/-- Multiplication from degree two to degree three. -/
def mul₂ (x : D.T) : D.R →ₗ[K] D.S := restrictMul _ _ (x : A) (D.tr x)

@[simp] theorem mul₁_coe (x t : D.T) : ((mul₁ D x t : D.R) : A) = (x : A) * t := by rfl
@[simp] theorem mul₂_coe (x : D.T) (a : D.R) : ((mul₂ D x a : D.S) : A) = (x : A) * a := by rfl

variable (deg : A →ₗ[K] K)

/-- The socle trace restricted to `(a,b) ↦ deg(ℓab)`. -/
def pairing : LinearMap.BilinForm K D.R :=
  LinearMap.mk₂ K (fun a b : D.R => deg (((D.ell : A) * a) * b))
    (fun a b c => by simp [mul_add, add_mul])
    (fun _ _ _ => by simp)
    (fun a b c => by simp [mul_add])
    (fun _ _ _ => by simp)

@[simp] theorem pairing_apply (a b : D.R) :
    pairing D deg a b = deg (((D.ell : A) * a) * b) := by rfl

theorem pairing_symm (a b : D.R) : pairing D deg a b = pairing D deg b a := by
  simp only [pairing_apply]
  congr 1
  ac_rfl

/-- The arithmetic anisotropy hypothesis actually used here, not an
assumption that a Lefschetz map or any of the later commutators works. -/
@[expose] def Anisotropic : Prop := ∀ a : D.R, deg (((D.ell : A) * a) * a) = 0 → a = 0

theorem middle_injective (ha : Anisotropic D deg) : Function.Injective (mul₂ D D.ell) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha'
  apply ha a
  change mul₂ D D.ell a = 0 at ha'
  have hz : (D.ell : A) * a = 0 := congrArg (fun r : D.S => (r : A)) ha'
  rw [hz, zero_mul, map_zero]

variable [FiniteDimensional K D.R] [FiniteDimensional K D.S]
  (ha : Anisotropic D deg) (hdim : Module.finrank K D.R = Module.finrank K D.S)

/-- Gorenstein complementary dimensions turn anisotropy into a linear
isomorphism between the two middle degrees. -/
def middleIso : D.R ≃ₗ[K] D.S :=
  (mul₂ D D.ell).linearEquivOfInjective (middle_injective D deg ha) hdim

/-- The manuscript multiplier `M_x = (·ℓ)⁻¹ ∘ (·x)`. -/
def multiplier (x : D.T) : Module.End K D.R :=
  (middleIso D deg ha hdim).symm.toLinearMap.comp (mul₂ D x)

theorem multiplier_spec (x : D.T) (a : D.R) :
    (D.ell : A) * ((multiplier D deg ha hdim x a : D.R) : A) = (x : A) * a := by
  exact congrArg (fun r : D.S => (r : A))
    ((middleIso D deg ha hdim).apply_symm_apply (mul₂ D x a))

omit [FiniteDimensional K D.R] [FiniteDimensional K D.S] in
include ha in
private theorem cancel_ell {a b : D.R}
    (hab : (D.ell : A) * a = (D.ell : A) * b) : a = b :=
  middle_injective D deg ha (Subtype.ext hab)

theorem multiplier_on_linear (x t : D.T) :
    multiplier D deg ha hdim x (mul₁ D D.ell t) = mul₁ D x t := by
  apply cancel_ell D deg ha
  rw [multiplier_spec, mul₁_coe, mul₁_coe]
  ac_rfl

theorem multipliers_exchange (x t u : D.T) :
    multiplier D deg ha hdim x (multiplier D deg ha hdim t (mul₁ D D.ell u)) =
    multiplier D deg ha hdim t (multiplier D deg ha hdim x (mul₁ D D.ell u)) := by
  simp only [multiplier_on_linear]
  apply cancel_ell D deg ha
  simp only [multiplier_spec, mul₁_coe]
  ac_rfl

theorem multiplier_self (x : D.T) (a b : D.R) :
    pairing D deg (multiplier D deg ha hdim x a) b =
      pairing D deg a (multiplier D deg ha hdim x b) := by
  simp only [pairing_apply, multiplier_spec]
  congr 1
  calc
    (x : A) * a * b = a * ((x : A) * b) := by ac_rfl
    _ = a * ((D.ell : A) * ((multiplier D deg ha hdim x b : D.R) : A)) := by rw [multiplier_spec]
    _ = _ := by ac_rfl

private theorem exchange₁ (x t : D.T) :
    multiplier D deg ha hdim x (mul₁ D D.ell t) = multiplier D deg ha hdim t (mul₁ D D.ell x) := by
  rw [multiplier_on_linear, multiplier_on_linear]
  exact Subtype.ext (mul_comm _ _)

private theorem special_range {y z : D.T}
    (hs : ∃ w : D.T, (z : A) * y = (D.ell : A) * w) :
    multiplier D deg ha hdim y (mul₁ D D.ell z) ∈ LinearMap.range (mul₁ D D.ell) := by
  obtain ⟨w, hw⟩ := hs
  refine ⟨w, ?_⟩
  rw [multiplier_on_linear]
  exact Subtype.ext (hw.symm.trans (mul_comm _ _))

/-- The literal `ℓT + zT` in degree two. -/
@[expose] def movingPieces (z : D.T) : Submodule K D.R :=
  LinearMap.range (mul₁ D D.ell) ⊔ LinearMap.range (mul₁ D z)

private theorem moving_eq (z : D.T) :
    moving (mul₁ D D.ell) (multiplier D deg ha hdim) z = movingPieces D z := by
  have cmp : (multiplier D deg ha hdim z).comp (mul₁ D D.ell) = mul₁ D z :=
    LinearMap.ext (multiplier_on_linear D deg ha hdim z)
  simp only [moving, movingPieces, cmp]

/-- The socle pairing kills the commutator on the two-sided compression
to `ℓT + zT` for every y for which `zy ∈ ℓT` (equation (2)). -/
theorem ring_compressed_commutator [CharZero K] (x y z : D.T)
    (hs : ∃ w : D.T, (z : A) * y = (D.ell : A) * w)
    {a b : D.R} (ha' : a ∈ movingPieces D z) (hb' : b ∈ movingPieces D z) :
    pairing D deg (bracket (multiplier D deg ha hdim x) (multiplier D deg ha hdim y) a) b = 0 := by
  rw [← moving_eq D deg ha hdim] at ha' hb'
  exact compressed_commutator (pairing D deg) (pairing_symm D deg) (mul₁ D D.ell)
    (multiplier D deg ha hdim) (multiplier_self D deg ha hdim)
    (exchange₁ D deg ha hdim) (multipliers_exchange D deg ha hdim)
    y z (special_range D deg ha hdim hs) x ha' hb'

/-- Equation (3) for genuine graded-ring multipliers. -/
theorem ring_distinct_eigenblocks [CharZero K] (x y z : D.T)
    (hs : ∃ w : D.T, (z : A) * y = (D.ell : A) * w)
    {a b : D.R} (ha' : a ∈ movingPieces D z) (hb' : b ∈ movingPieces D z)
    {mu nu : K} (hne : mu ≠ nu)
    (hmu : multiplier D deg ha hdim y a = mu • a)
    (hnu : multiplier D deg ha hdim y b = nu • b) :
    pairing D deg (multiplier D deg ha hdim x a) b = 0 :=
  zero_between_eigenvectors (pairing D deg) _ _ (multiplier_self D deg ha hdim y)
    hne hmu hnu (ring_compressed_commutator D deg ha hdim x y z hs ha' hb')

end
end KiwiLean.P26a.GradedPencil
