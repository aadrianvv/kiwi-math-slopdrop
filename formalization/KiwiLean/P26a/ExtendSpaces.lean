module

public import KiwiLean.P26a.SumOfVariables
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

public section

/-!
# Scalar extension of graded subspaces

Multiplication, kernels, bases and dimensions under extension of the
coefficient field. These statements also apply to infinite-dimensional
ambient algebras such as the unreduced polynomial ring.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.Extension

noncomputable section

open TensorProduct Module

variable {F L R M N ι : Type*} [Field F] [Field L] [Algebra F L]
    [CommRing R] [Algebra F R] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

variable (L) in
theorem ker_extend (f : M →ₗ[F] N) :
    (f.baseChange L).ker = f.ker.baseChange L :=
  Module.Flat.ker_lTensor_eq L L f

variable (L) in
@[expose] def includeSub (U : Submodule F M) : U →ₗ[F] U.baseChange L :=
  ((TensorProduct.mk F L M 1).comp U.subtype).codRestrict ((U.baseChange L).restrictScalars F) (fun x =>
    Submodule.tmul_mem_baseChange_of_mem (1 : L) x.property)

@[simp] theorem includeSub_coe (U : Submodule F M) (x : U) :
    (includeSub L U x : L ⊗[F] M) = 1 ⊗ₜ[F] (x : M) := rfl

variable (L) in
@[expose] def basis {U : Submodule F M} (b : Basis ι F U) : Basis ι L (U.baseChange L) :=
  (b.baseChange L).map (Submodule.toBaseChange.toLinearEquiv L U)

variable (L) in
theorem basis_apply {U : Submodule F M} (b : Basis ι F U) (i : ι) :
    basis L b i = includeSub L U (b i) := by
  rw [basis, Basis.map_apply, Basis.baseChange_apply]
  rfl

variable (L) in
theorem basis_repr {U : Submodule F M} (b : Basis ι F U) (x : U) (i : ι) :
    (basis L b).repr (includeSub L U x) i = algebraMap F L (b.repr x i) := by
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply]
  have hx : (Submodule.toBaseChange.toLinearEquiv L U).symm (includeSub L U x) = 1 ⊗ₜ[F] x :=
    (Submodule.toBaseChange.toLinearEquiv L U).symm_apply_apply (1 ⊗ₜ[F] x)
  rw [hx]
  rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

variable (L) in
theorem dimension (U : Submodule F M) [FiniteDimensional F U] :
    finrank L (U.baseChange L) = finrank F U := by
  rw [finrank_eq_card_basis (basis L (Module.finBasis F U)), Fintype.card_fin]

variable (L) in
theorem span {U : Submodule F M} (v : ι → U)
    (h : Submodule.span F (Set.range v) = ⊤) :
    Submodule.span L (Set.range (fun i => includeSub L U (v i))) = ⊤ := by
  let f := Submodule.toBaseChange.toLinearEquiv L U
  have eq := congrArg (Submodule.baseChange L) h
  rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at eq
  have m := congrArg (Submodule.map f.toLinearMap) eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at m
  exact m

theorem mul_mem {U W Z : Submodule F R}
    (prod : ∀ a ∈ U, ∀ b ∈ W, a * b ∈ Z)
    {x y : L ⊗[F] R} (hx : x ∈ U.baseChange L) (hy : y ∈ W.baseChange L) :
    x * y ∈ Z.baseChange L := by
  rw [Submodule.baseChange_eq_span] at hx hy
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x x' _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | smul a x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y y' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
    | smul b y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      change ((1 : L) ⊗ₜ[F] a) * (1 ⊗ₜ[F] b) ∈ _
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem _ (prod _ ha _ hb)

#print axioms ker_extend
#print axioms span
#print axioms mul_mem

end
end KiwiLean.P26a.Extension
