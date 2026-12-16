module

public import KiwiLean.R402.HomogeneousParameterCoordinates
public import KiwiLean.R402.GradedDeterminantLift

@[expose] public section

/-!
# Lift the genuine perfect residue trace using a homogeneous basis

The lift is obtained by writing the residue trace's values on the
residue basis as scalars in the parameter ring. Its degree shift
follows from homogeneous basis coordinates. Its multiplication
pairing is perfect because the graded determinant calculation
lifts the perfect residue matrix to a scalar unit.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FrobeniusTraceLift

open Module
open FrobeniusReduction PolynomialParameterReduction HomogeneousParameterCoordinates
open RegularLinearGradedReduction

noncomputable section

private theorem surjective_toMatrix_mulVec_iff {R V W ι : Type*}
    [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (b : Basis ι R V) (c : Basis ι R W) (f : V →ₗ[R] W) :
    Function.Surjective (LinearMap.toMatrix b c f).mulVec ↔ Function.Surjective f := by
  have comp (v : V) : (LinearMap.toMatrix b c f).mulVec (b.equivFun v) = c.equivFun (f v) := by
    rw [Basis.equivFun_apply, Basis.equivFun_apply]
    exact LinearMap.toMatrix_mulVec_repr b c f v
  constructor
  · intro h w
    obtain ⟨v, hv⟩ := h (c.equivFun w)
    refine ⟨b.equivFun.symm v, c.equivFun.injective ?_⟩
    rw [← comp, b.equivFun.apply_symm_apply, hv]
  · intro h v
    obtain ⟨a, ha⟩ := h (c.equivFun.symm v)
    refine ⟨b.equivFun a, ?_⟩
    rw [comp, ha, c.equivFun.apply_symm_apply]

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem origin_zero_of_positive_homogeneous {ρ : Type*} {p : MvPolynomial ρ K} {n : ℕ}
    (positive : 0 < n) (homogeneous : p.IsHomogeneous n) : polynomialOrigin K ρ p = 0 := by
  change MvPolynomial.aeval (fun _ : ρ => (0 : K)) p = 0
  rw [MvPolynomial.aeval_zero', Algebra.algebraMap_self_apply]
  change p.coeff 0 = 0
  by_contra nz
  have eq := homogeneous nz
  change Finsupp.weight (1 : ρ → ℕ) 0 = n at eq
  rw [map_zero] at eq
  omega

private theorem scalar_of_degree_zero {ρ : Type*} {p : MvPolynomial ρ K}
    (homogeneous : p.IsHomogeneous 0) :
    p = algebraMap K (MvPolynomial ρ K) (polynomialOrigin K ρ p) := by
  change p = algebraMap K (MvPolynomial ρ K) (MvPolynomial.aeval (fun _ : ρ => (0 : K)) p)
  rw [MvPolynomial.aeval_zero', Algebra.algebraMap_self_apply, MvPolynomial.algebraMap_eq]
  exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := p) |>.mpr homogeneous)

variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- Lift a perfect graded special-fiber trace to the actual polynomial
relative duality package. All basis, quotient, degree, and scalar
specialization data use the same parameter list. The perfect residue
trace is explicitly supplied; this is not a proof that an arbitrary
Gorenstein source has such a trace on its special fiber. -/
theorem relative_duality_of_perfect_special_fiber (generated : ∀ n, G 1^n = G n)
    (xs : List A) (linear : ∀ x ∈ xs, x ∈ G 1) (d r : ℕ)
    (b : letI : Algebra (MvPolynomial (Fin xs.length) K) A :=
      (parameterMap xs).toRingHom.toAlgebra
      Basis (Fin (r+1)) (MvPolynomial (Fin xs.length) K) A)
    (w : Fin (r+1) → ℕ) (basisHomogeneous : ∀ j, b j ∈ G (w j))
    (br : Basis (Fin (r+1)) K (A ⧸ Ideal.ofList xs))
    (reduces : ∀ j, Ideal.Quotient.mk (Ideal.ofList xs) (b j) = br j)
    (τ : (A ⧸ Ideal.ofList xs) →ₗ[K] K)
    (fiberSupport : ∀ n, n ≠ d → ∀ a ∈ quotientDegree G (Ideal.ofList xs) n, τ a = 0)
    (fiberPerfect : Function.Surjective (relativePairing τ)) :
    RelativeParameterDuality G xs d := by
  classical
  let P := MvPolynomial (Fin xs.length) K
  let _ : Algebra P A := (parameterMap xs).toRingHom.toAlgebra
  let I := Ideal.ofList xs
  let q := Ideal.Quotient.mkₐ K I
  let ε := polynomialOrigin K (Fin xs.length)
  let T : A →ₗ[P] P := b.constr P fun j => algebraMap K P (τ (br j))
  have tb (j : Fin (r+1)) : T (b j) = algebraMap K P (τ (br j)) := b.constr_basis P _ j
  have traceSum (a : A) : T a = ∑ j, b.repr a j * algebraMap K P (τ (br j)) := by
    calc
      T a = T (∑ j, b.repr a j • b j) := congrArg T (b.sum_repr a).symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, tb, smul_eq_mul]
  have tzero (j : Fin (r+1)) (off : w j ≠ d) : τ (br j) = 0 :=
    fiberSupport _ off _ ⟨b j, basisHomogeneous j, reduces j⟩
  have below (n : ℕ) (small : n < d) (a : A) (ha : a ∈ G n) : T a = 0 := by
    rw [traceSum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases eq : w j = d
    · have coeffzero := (basis_coordinate_shift G generated xs linear
        b w basisHomogeneous ha j).1 (by omega)
      rw [coeffzero, zero_mul]
    · rw [tzero j eq, map_zero, mul_zero]
  have homogeneous (n : ℕ) (large : d ≤ n) (a : A) (ha : a ∈ G n) :
      (T a).IsHomogeneous (n-d) := by
    change T a ∈ MvPolynomial.homogeneousSubmodule (Fin xs.length) K (n-d)
    rw [traceSum]
    apply Submodule.sum_mem
    intro j _
    by_cases eq : w j = d
    · have hj := (basis_coordinate_shift G generated xs linear
        b w basisHomogeneous ha j).2 (by omega)
      rw [eq] at hj
      rw [mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hj
    · rw [tzero j eq, map_zero, mul_zero]
      exact Submodule.zero_mem _
  have maps : q.comp (parameterMap xs) = (Algebra.ofId K (A ⧸ I)).comp ε := by
    ext j
    change q (MvPolynomial.aeval xs.get (MvPolynomial.X j)) =
      algebraMap K (A ⧸ I) (MvPolynomial.aeval (fun _ : Fin xs.length => (0 : K)) (MvPolynomial.X j))
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (List.get_mem xs j))
  have specialize (p : P) (a : A) : q (p • a) = ε p • q a := by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    have point := congrArg (fun f : P →ₐ[K] (A ⧸ I) => f p) maps
    change q (algebraMap P A p) = algebraMap K (A ⧸ I) (ε p) at point
    rw [point]
  have residue_agrees (a : A) : ε (T a) = τ (q a) := by
    have qSum : q a = ∑ j, ε (b.repr a j) • br j := by
      calc
        q a = q (∑ j, b.repr a j • b j) := congrArg q (b.sum_repr a).symm
        _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [specialize, show q (b j) = br j from reduces j]
    rw [traceSum, qSum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, ε.commutes, Algebra.algebraMap_self_apply, map_smul, smul_eq_mul]
  let M := LinearMap.toMatrix b b.dualBasis (relativePairing T)
  let M₀ := LinearMap.toMatrix br br.dualBasis (relativePairing τ)
  have entry (i j : Fin (r+1)) : M i j = T (b i * b j) := by
    simp [M, LinearMap.toMatrix_apply, mul_comm]
  have matrixAgrees : M.map ε = M₀ := by
    ext i j
    change ε (M i j) = M₀ i j
    rw [entry, residue_agrees, map_mul, show q (b i) = br i from reduces i,
      show q (b j) = br j from reduces j]
    simp [M₀, LinearMap.toMatrix_apply, mul_comm]
  have reducedUnit : IsUnit M₀ := Matrix.mulVec_surjective_iff_isUnit.mp
    ((surjective_toMatrix_mulVec_iff br br.dualBasis _).mpr fiberPerfect)
  have reducedDet : (M.map ε).det ≠ 0 := by
    rw [matrixAgrees]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M₀).mp reducedUnit)
  have actualDet : IsUnit M.det := by
    refine GradedDeterminantLift.det_isUnit_of_graded_pattern ε M w d ?_ ?_ ?_ reducedDet
    · intro i j small
      rw [entry]
      exact below _ small _ (SetLike.GradedMul.mul_mem (basisHomogeneous i) (basisHomogeneous j))
    · intro i j eq
      rw [entry]
      have h := homogeneous _ eq.ge _ (SetLike.GradedMul.mul_mem (basisHomogeneous i) (basisHomogeneous j))
      rw [eq, Nat.sub_self] at h
      exact scalar_of_degree_zero h
    · intro i j large
      rw [entry]
      exact origin_zero_of_positive_homogeneous (by omega)
        (homogeneous _ large.le _ (SetLike.GradedMul.mul_mem (basisHomogeneous i) (basisHomogeneous j)))
  have duality : Function.Surjective (relativePairing T) :=
    (surjective_toMatrix_mulVec_iff b b.dualBasis _).mp
      (Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr actualDet))
  exact ⟨r,b,T,duality,below,homogeneous⟩

end

end KiwiLean.R402.FrobeniusTraceLift
