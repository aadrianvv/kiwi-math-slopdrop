module

public import KiwiLean.P26a.ExtendPencil
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.FieldTheory.SplittingField.Construction

public section

/-!
# Derivations over the splitting field

Each coordinate derivation on the original field extends to the finite
splitting field. Their commutator vanishes by uniqueness of the extension
of the zero derivation. We then choose the splitting field of the actual
restriction to the moving space.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilBridge

noncomputable section

open Extension PencilAdvance GradedPencil

variable {F L K n T : Type*} [Field F] [Field L] [Field K] [Algebra F L]

namespace Extension

/-- Commutator of two scalar derivations. -/
@[expose] def commutator (a b : Derivation F L L) : Derivation F L L where
  toLinearMap := a.toLinearMap.comp b.toLinearMap - b.toLinearMap.comp a.toLinearMap
  map_one_eq_zero' := by
    change a (b 1) - b (a 1) = 0
    rw [a.map_one_eq_zero, b.map_one_eq_zero, map_zero, map_zero, sub_zero]
  leibniz' x y := by
    change a (b (x * y)) - b (a (x * y)) =
      x * (a (b y) - b (a y)) + y * (a (b x) - b (a x))
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring

variable [CharZero L] [Algebra L K] [FiniteDimensional L K]

/-- A derivation vanishing on the ground field is zero on the extension. -/
theorem zero_on_extension (L : Type*) [Field L] [CharZero L] [Algebra L K]
    [FiniteDimensional L K] (d : Derivation ℤ K K)
    (h : ∀ x : L, d (algebraMap L K x) = 0) : d = 0 := by
  let : Differential L := ⟨0⟩
  let U := {_e : Differential K // DifferentialAlgebra L K}
  let : Unique U := Differential.uniqueDifferentialAlgebraFiniteDimensional
  let a : U := ⟨⟨d⟩, by
    let _ : Differential K := ⟨d⟩
    refine ⟨fun x => ?_⟩
    change d (algebraMap L K x) = algebraMap L K 0
    rw [h, map_zero]⟩
  let b : U := ⟨⟨0⟩, by
    let _ : Differential K := ⟨0⟩
    refine ⟨fun x => ?_⟩
    change 0 = algebraMap L K 0
    rw [map_zero]⟩
  exact congrArg (fun x : U => x.val.deriv) (Subsingleton.elim a b)

variable [Algebra F K] [IsScalarTower F L K]
variable (K)

/-- The extension of a scalar derivation, still linear over the constants F. -/
theorem exists_derivation (d : Derivation F L L) :
    ∃ e : Derivation F K K, ∀ x, e (algebraMap L K x) = algebraMap L K (d x) := by
  let : Differential L := ⟨d.restrictScalars ℤ⟩
  let := Differential.differentialFiniteDimensional L K
  let e : Derivation ℤ K K := Differential.deriv
  have he (x : L) : e (algebraMap L K x) = algebraMap L K (d x) :=
    Differential.differentialAlgebraFiniteDimensional (F := L) (K := K) |>.deriv_algebraMap x
  have hf (a : F) : e (algebraMap F K a) = 0 := by
    rw [IsScalarTower.algebraMap_apply F L K, he, d.map_algebraMap, map_zero]
  let g : K →ₗ[F] K :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun a x => by
        change e (a • x) = a • e x
        rw [Algebra.smul_def, e.leibniz, hf, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def] }
  exact ⟨⟨g, e.map_one_eq_zero, e.leibniz⟩, he⟩

@[expose] def lift (d : Derivation F L L) : Derivation F K K :=
  (exists_derivation K d).choose

theorem lift_apply (d : Derivation F L L) (x : L) :
    lift K d (algebraMap L K x) = algebraMap L K (d x) :=
  (exists_derivation K d).choose_spec x

theorem lift_commute (a b : Derivation F L L) (h : ∀ x, a (b x) = b (a x)) (x : K) :
    lift K a (lift K b x) = lift K b (lift K a x) := by
  let d := (commutator (lift K a) (lift K b)).restrictScalars ℤ
  have hd : d = 0 := by
    apply zero_on_extension L
    intro u
    change lift K a (lift K b (algebraMap L K u)) - lift K b (lift K a (algebraMap L K u)) = 0
    rw [lift_apply, lift_apply, lift_apply, lift_apply, h, sub_self]
  apply sub_eq_zero.mp
  exact congrArg (fun e : Derivation ℤ K K => e x) hd

theorem dvec_up (d : Derivation F L L) (a : n → L) :
    dvec (lift K d) (up K a) = up K (dvec d a) :=
  funext fun _ => lift_apply K d _

end Extension

variable [CharZero L] [Fintype n] [Fintype T] [DecidableEq T] {A : Pencil L n T}
  [Algebra L K] [FiniteDimensional L K] [Algebra F K] [IsScalarTower F L K]
variable (K) (D : Directions F A)

@[expose] def Directions.extend : Directions F (A.extend K) where
  dl t := lift K (D.dl t)
  dz t := lift K (D.dz t)
  lell t := (dvec_up K _ _).trans (congrArg (up K) (D.lell t))
  zell t := (dvec_up K _ _).trans ((congrArg (up K) (D.zell t)).trans (map_zero _))
  zz t := (dvec_up K _ _).trans (congrArg (up K) (D.zz t))
  lC t i j := (dvec_up K _ _).trans ((congrArg (up K) (D.lC t i j)).trans (map_zero _))
  zC t i j := (dvec_up K _ _).trans ((congrArg (up K) (D.zC t i j)).trans (map_zero _))
  lX t i j := (dvec_up K _ _).trans ((congrArg (up K) (D.lX t i j)).trans (map_zero _))
  zX t i j := (dvec_up K _ _).trans ((congrArg (up K) (D.zX t i j)).trans (map_zero _))
  commute t u := lift_commute K _ _ (D.commute t u)

section GroundField

variable {R : Type*} [CommRing R] [Algebra L R] {P : Pieces L R} {deg : R →ₗ[L] L}
    [FiniteDimensional L P.R] [FiniteDimensional L P.S] {ha : Anisotropic P deg}
    {hdim : Module.finrank L P.R = Module.finrank L P.S} {y z : P.T}

@[expose] def Ground.polynomialY {V : Type*} [AddCommGroup V] [Module L V]
    (G : Ground L V A) : Polynomial L := minpoly L G.Y

set_option backward.isDefEq.respectTransparency.types false in
include D in
/-- The two-form assertion requires coordinate data only over the original
field. The finite splitting field and all extensions are chosen internally. -/
theorem Coordinates.two_form_over_ground [Nonempty n]
    (E : Coordinates P deg ha hdim y z A)
    (first : ∀ f : T → n → L, (∀ x t, (A.mt x).mulVecLin (f t) = (A.mt t).mulVecLin (f x)) →
      ∃ u : T → L, ∀ x, f x = (A.X x).mulVecLin u)
    (second : ∀ b : T → T → L, (∀ x t, (A.X x).mulVecLin (b t) = (A.X t).mulVecLin (b x)) →
      ∃ c : L, ∀ a, b a = c • A.basis a) :
    ∃ c : L, y = c • P.ell := by
  let p := (E.ground D).polynomialY
  let S := p.SplittingField
  have split : ((E.extend S).ground (D.extend S)).Splits := Polynomial.SplittingField.splits p
  exact (E.extend S).two_form (D.extend S) split (A.extend_first S first) (A.extend_second S second)

end GroundField

#print axioms Directions.extend
#print axioms Coordinates.two_form_over_ground

end
end KiwiLean.P26a.PencilBridge
