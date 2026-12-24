module

public import KiwiLean.P26a.ExtendIdeal

public section

/-!
# Regularity and evaluation kernels after scalar extension

A nonzero-divisor condition is an inclusion of kernels of linear maps
to the quotient. Flatness transports the inclusion without any finite
dimensionality hypothesis on the intermediate quotients.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.Extension

open TensorProduct MvPolynomial FaceRing

variable {F L V R : Type*} [Field F] [Field L] [Algebra F L] [CommRing R] [Algebra F R]

variable (L) in
theorem eval_kernel (φ : MvPolynomial V F →ₐ[F] R) :
    RingHom.ker (aeval (R := L) (fun v => (1 : L) ⊗ₜ[F] φ (X v))) =
      Ideal.map (MvPolynomial.map (algebraMap F L)) (RingHom.ker φ) := by
  let ψ := aeval (R := L) (fun v => (1 : L) ⊗ₜ[F] φ (X v))
  have mapped (q : MvPolynomial V F) :
      ψ (MvPolynomial.map (algebraMap F L) q) = 1 ⊗ₜ[F] φ q := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [map_C, algHom_C, algHom_C, Algebra.TensorProduct.algebraMap_apply]
      change (algebraMap F L a) ⊗ₜ[F] (1 : R) = _
      rw [← mul_one (algebraMap F L a), ← Algebra.smul_def, smul_tmul, Algebra.smul_def, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, tmul_add]
    | mul_X x i hx =>
      rw [map_mul, map_X, map_mul, hx, map_mul]
      simp only [ψ, aeval_X, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  let e := algebraTensorAlgEquiv (σ := V) F L
  have eq (p : L ⊗[F] MvPolynomial V F) :
      ψ (e p) = φ.toLinearMap.baseChange L p := by
    induction p using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a q =>
      rw [LinearMap.baseChange_tmul, algebraTensorAlgEquiv_tmul, map_smul, mapped,
        smul_tmul', smul_eq_mul, mul_one]
      rfl
  ext p
  rw [RingHom.mem_ker, ideal_change]
  change ψ p = 0 ↔ e.symm p ∈ (φ.toLinearMap.ker).baseChange L
  rw [← ker_extend, LinearMap.mem_ker, ← eq, AlgEquiv.apply_symm_apply]

variable (L) in
private theorem regular_at {I : Ideal (MvPolynomial V F)} {x : MvPolynomial V F}
    (h : ∀ p, x * p ∈ I → p ∈ I) (q : MvPolynomial V L)
    (hq : MvPolynomial.map (algebraMap F L) x * q ∈
      Ideal.map (MvPolynomial.map (algebraMap F L)) I) :
    q ∈ Ideal.map (MvPolynomial.map (algebraMap F L)) I := by
  let U := I.restrictScalars F
  let g := U.mkQ
  let f := g.comp (LinearMap.mulLeft F x)
  have incl : f.ker ≤ U := by
    intro p hp
    apply h
    change x * p ∈ U
    rwa [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
  have eq (p : L ⊗[F] MvPolynomial V F) :
      f.baseChange L p = g.baseChange L ((1 ⊗ₜ[F] x) * p) := by
    induction p using TensorProduct.inductionOn with
    | add p q hp hq => rw [map_add, hp, hq, mul_add, map_add]
    | tmul a p =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul]
      rfl
  rw [ideal_change, map_mul, algebraTensorAlgEquiv_symm_map] at hq
  rw [ideal_change]
  apply Submodule.baseChange_mono L incl
  rw [← ker_extend, LinearMap.mem_ker, eq, ← LinearMap.mem_ker, ker_extend]
  change _ ∈ U.mkQ.ker.baseChange L
  rw [Submodule.ker_mkQ]
  exact hq

variable [Fintype V] {d : ℕ} {Δ : Complex V} {θ : Fin d → V → F}

theorem regular (h : Δ.Regular d θ) :
    Δ.Regular d (fun i v => algebraMap F L (θ i v)) := by
  induction d with
  | zero => rw [Complex.Regular]; trivial
  | succ k ih =>
    rw [Complex.Regular] at h ⊢
    refine ⟨ih h.1, ?_⟩
    intro p hp
    rw [← reduced_map, ← form_map] at hp
    rw [← reduced_map]
    exact regular_at L h.2 p hp

#print axioms eval_kernel
#print axioms regular

end KiwiLean.P26a.Extension
