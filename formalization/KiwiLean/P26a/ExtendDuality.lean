module

public import KiwiLean.P26a.ExtendGrading

public section

/-!
# Extension of the degree-one and degree-four pairing

Each coordinate functional on degree one is represented by a degree-four
element. The same representatives, after extension of scalars, still
detect all degree-one elements. We also express the original anisotropy
condition in the base-field matrix coordinates used for specialization.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.Extension

open GradedPencil FaceRing PencilBridge TensorProduct Module

variable {F L R T n : Type*} [Field F] [Field L] [Algebra F L] [CommRing R] [Algebra F R]
    [FiniteDimensional F R] {U W : Submodule F R} {tr : R →ₗ[F] F}

set_option backward.isDefEq.respectTransparency.types false in
private theorem represent (h : ∀ x : U, (∀ y ∈ W, tr ((x : R) * y) = 0) → x = 0)
    (ℓ : U →ₗ[F] F) : ∃ y ∈ W, ∀ x : U, tr ((x : R) * y) = ℓ x := by
  let f : U →ₗ[F] Dual F W :=
    LinearMap.mk₂ F (fun (x : U) (y : W) => tr ((x : R) * y))
      (fun a b c => by simp [add_mul]) (fun a b c => by simp)
      (fun a b c => by simp [mul_add]) (fun a b c => by simp)
  have ker : f.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply h
    intro y hy
    exact congrArg (fun g : Dual F W => g ⟨y,hy⟩) (LinearMap.mem_ker.mp hx)
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective ker
  let y := (evalEquiv F W).symm (ℓ.comp g)
  refine ⟨y.val, y.property, ?_⟩
  intro x
  change f x ((evalEquiv F W).symm (ℓ.comp g)) = _
  rw [apply_evalEquiv_symm_apply, LinearMap.comp_apply, ← LinearMap.comp_apply g f, hg]
  rfl

theorem separate [Fintype T] (t : Basis T F U)
    (h : ∀ x : U, (∀ y ∈ W, tr ((x : R) * y) = 0) → x = 0) (x : U.baseChange L)
    (hx : ∀ y ∈ W.baseChange L, degree L tr ((x : L ⊗[F] R) * y) = 0) : x = 0 := by
  classical
  apply (basis L t).equivFun.injective
  rw [map_zero]
  funext i
  obtain ⟨y, hy, eq⟩ := represent h (t.coord i)
  have zero := hx _ (Submodule.tmul_mem_baseChange_of_mem (1 : L) hy)
  conv_lhs at zero => rw [← (basis L t).sum_equivFun x]
  have coeff (j : T) : degree L tr (((basis L t j : U.baseChange L) : L ⊗[F] R) *
      (1 ⊗ₜ[F] y)) = if j = i then 1 else 0 := by
    rw [basis_apply, includeSub_coe, Algebra.TensorProduct.tmul_mul_tmul, degree_apply, eq]
    simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, eq_comm]
  simpa only [Submodule.coe_sum, Finset.sum_mul, map_sum, Submodule.coe_smul_of_tower,
    smul_mul_assoc, map_smul, coeff, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] using zero

variable {P : Pieces F R} [Fintype T] [Fintype n] (B : Based n T P)

/-- Coordinate form of anisotropy before extending the field. -/
theorem base_anisotropy : Specialization.Anisotropic
    (fun i j => ∑ k, B.t.equivFun P.ell k * B.deg (((B.t k : R) * B.r i) * B.r j)) := by
  have coeff (i j : n) :
      ∑ k, B.t.equivFun P.ell k * B.deg (((B.t k : R) * B.r i) * B.r j) = B.gram i j := by
    rw [show B.gram i j = B.deg (((P.ell : R) * B.r i) * B.r j) from pairing_apply _ _ _ _,
      ← B.tensor_eval j i P.ell, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  intro v hv
  apply B.r.equivFun.symm.injective
  rw [map_zero]
  apply pairing_zero B.an
  rw [B.pair, Matrix.mulVecLin_apply, dotProduct]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp only [Specialization.quad, coeff] at hv
  convert hv using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms separate
#print axioms base_anisotropy

end KiwiLean.P26a.Extension
