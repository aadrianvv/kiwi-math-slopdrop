module

public import KiwiLean.R401.PencilNecessity
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-!
# R401 §§1, 3: extension of scalars of the actual graded source

The source's generic pencils can be chosen after extending scalars.
The graded pieces are their actual submodule base changes inside
L⊗A; multiplication, powers and finranks agree. The perfect trace
is not postulated to persist: the new trace-dual map is identified on
pure tensors with base change of the old injection followed by the
dual base-change equivalence. Over a field tensoring is flat.
-/

namespace KiwiLean.R401.GradedScalarExtension

open scoped TensorProduct Pointwise
open TensorProduct Module
open KiwiLean.R401.PencilCost KiwiLean.R401.PencilNecessity

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (L : Type*) [Field L] [Algebra K L]

/-- The included old algebra, before taking the span over L. -/
def rightInclusion : A →ₐ[K] L ⊗[K] A :=
  Algebra.TensorProduct.includeRight

theorem baseChange_eq_span_image (U : Submodule K A) :
    U.baseChange L = Submodule.span L (rightInclusion L '' (U : Set A)) := by
  rw [Submodule.baseChange_eq_span]
  rfl

theorem baseChange_product (U V : Submodule K A) :
    (U*V).baseChange L = U.baseChange L * V.baseChange L := by
  calc
    _ = (Submodule.span K ((U : Set A) * (V : Set A))).baseChange L := by
      rw [← Submodule.span_mul_span,Submodule.span_eq,Submodule.span_eq]
    _ = Submodule.span L (rightInclusion L '' ((U : Set A) * (V : Set A))) := Submodule.baseChange_span _ _
    _ = _ := by
      rw [Set.image_mul (rightInclusion L),← Submodule.span_mul_span,
        ← baseChange_eq_span_image,← baseChange_eq_span_image]

theorem baseChange_power (U : Submodule K A) (n : ℕ) :
    (U^n).baseChange L = U.baseChange L ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Submodule.one_eq_span,Submodule.one_eq_span,Submodule.baseChange_span]
    simp only [Set.image_singleton,TensorProduct.mk_apply]
    rfl
  | succ n ih => rw [pow_succ,baseChange_product,ih,pow_succ]

theorem baseChange_finrank (U : Submodule K A) :
    finrank L (U.baseChange L) = finrank K U :=
  (Submodule.toBaseChange.toLinearEquiv L U).finrank_eq.symm.trans Module.finrank_baseChange

/-- The extension of the original trace, sending a⊗x to a times the
image in L of the original trace of x. -/
def extendTrace (trace : A →ₗ[K] K) : L ⊗[K] A →ₗ[L] L :=
  (TensorProduct.AlgebraTensorModule.rid K L L).toLinearMap.comp (trace.baseChange L)

@[simp] theorem extendTrace_tmul (trace : A →ₗ[K] K) (a : L) (x : A) :
    extendTrace L trace (a ⊗ₜ[K] x) = a * algebraMap K L (trace x) := by
  simp [extendTrace,Algebra.smul_def,mul_comm]

/-- Tensor a vector with 1 and regard it as an element of the
extended graded subspace. -/
def submoduleInclusion (U : Submodule K A) : U →ₗ[K] U.baseChange L :=
  ((U.toBaseChange L).restrictScalars K).comp (TensorProduct.mk K L U 1)

@[simp] theorem submoduleInclusion_coe (U : Submodule K A) (u : U) :
    (submoduleInclusion L U u : L ⊗[K] A) = 1 ⊗ₜ[K] (u:A) := rfl

theorem submoduleInclusion_isBaseChange (U : Submodule K A) :
    IsBaseChange L (submoduleInclusion L U) :=
  IsBaseChange.of_equiv (Submodule.toBaseChange.toLinearEquiv L U) (fun _ => rfl)

/-- The actual extended trace-dual map is still injective on the
extended subspace, by exact tensor and dual base change. -/
theorem traceDual_injective_after_baseChange [FiniteDimensional K A]
    (U V : Submodule K A) (trace : A →ₗ[K] K)
    (nondegenerate : Set.InjOn (traceDual V trace) (U : Set A)) :
    Set.InjOn (traceDual (V.baseChange L) (extendTrace L trace)) (U.baseChange L : Set (L ⊗[K] A)) := by
  let f := (traceDual V trace).domRestrict U
  have fInj : Function.Injective f := by
    intro x y same
    exact Subtype.ext (nondegenerate x.property y.property same)
  have baseInj : Function.Injective (f.baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) f fInj
  let equivalent := Submodule.toBaseChange.toLinearEquiv L U
  let dualEquivalent := (submoduleInclusion_isBaseChange L V).toDualBaseChange
  let target := (traceDual (V.baseChange L) (extendTrace L trace)).domRestrict (U.baseChange L)
  have same : target.comp equivalent.toLinearMap =
      dualEquivalent.toLinearMap.comp (f.baseChange L) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    apply (submoduleInclusion_isBaseChange L V).algHom_ext
    intro y
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.baseChange_tmul,
      dualEquivalent,IsBaseChange.toDualBaseChange_tmul]
    change (traceDual (V.baseChange L) (extendTrace L trace)
      ((Submodule.toBaseChange.toLinearEquiv L U) (a ⊗ₜ[K] x) : L ⊗[K] A))
      (submoduleInclusion L V y) = a * algebraMap K L (trace (x.val*y.val))
    rw [traceDual_apply,Submodule.toBaseChange.toLinearEquiv_apply,Submodule.coe_toBaseChange_tmul,
      submoduleInclusion_coe,Algebra.TensorProduct.tmul_mul_tmul,mul_one,extendTrace_tmul]
  have inj : Function.Injective (target.comp equivalent.toLinearMap) := by
    rw [same]
    exact dualEquivalent.injective.comp baseInj
  have targetInj : Function.Injective target := by
    intro x y h
    have upstream : (target.comp equivalent.toLinearMap) (equivalent.symm x) =
        (target.comp equivalent.toLinearMap) (equivalent.symm y) := by simpa using h
    exact equivalent.symm.injective (inj upstream)
  intro x hx y hy sameOutput
  have sameInSub : target ⟨x,hx⟩ = target ⟨y,hy⟩ := sameOutput
  exact congrArg Subtype.val (targetInj sameInSub)

/-- The actual source data after scalar extension. -/
def extendSource [FiniteDimensional K A] {d : ℕ} (S : GradedSource K A d) :
    GradedSource L (L ⊗[K] A) d where
  piece r := (S.piece r).baseChange L
  piece_mul r s := by rw [← baseChange_product]; exact Submodule.baseChange_mono L (S.piece_mul r s)
  generated r := by rw [← baseChange_power,S.generated]
  top_dimension := (baseChange_finrank L (S.piece d)).trans S.top_dimension
  trace := extendTrace L S.trace
  perfect r rd := traceDual_injective_after_baseChange L _ _ S.trace (S.perfect r rd)

@[simp] theorem extendSource_finrank [FiniteDimensional K A]
    {d : ℕ} (S : GradedSource K A d) (r : ℕ) :
    finrank L ((extendSource L S).piece r) = finrank K (S.piece r) :=
  baseChange_finrank L (S.piece r)

theorem extendSource_aboveTop [FiniteDimensional K A] {d : ℕ} (S : GradedSource K A d)
    (above : S.piece (d+1) = ⊥) : (extendSource L S).piece (d+1) = ⊥ := by
  change (S.piece (d+1)).baseChange L = ⊥
  rw [above,Submodule.baseChange_bot]

/-- The source's scalar and binomial nonzero conditions are preserved. -/
theorem extend_goodCharacteristic {d : ℕ} (char : GoodCharacteristic K d) :
    GoodCharacteristic L d := by
  constructor
  · intro a pos inside zero
    have vanishes : algebraMap K L (a : K) = algebraMap K L 0 := by simpa using zero
    exact char.scalar_nonzero a pos inside ((algebraMap K L).injective vanishes)
  · intro a b ba ad zero
    have vanishes : algebraMap K L ((-1 : K)^b * (a.choose b : K)) = algebraMap K L 0 := by
      simpa using zero
    exact char.binomial_nonzero a b ba ad ((algebraMap K L).injective vanishes)

end

end KiwiLean.R401.GradedScalarExtension
