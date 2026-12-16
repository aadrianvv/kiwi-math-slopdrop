module

public import KiwiLean.R402.CanonicalPolynomialRegular
public import KiwiLean.R402.PolynomialParameterReduction
public import KiwiLean.R402.RegularBasisLifting
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial basis lifting from a regular sequence

A lifted residue basis defines the honest polynomial-linear combination
map. After reduction each polynomial coefficient becomes its value at
the origin. Independence of the reduced vectors thus forces all
coefficients into the coordinate ideal; until reduction it forces
injectivity precisely when the parameter sequence is weakly regular.
-/

@[expose] public section

open Function RingTheory.Sequence
open scoped Pointwise

namespace KiwiLean.R402.PolynomialBasisLifts

open CanonicalPolynomialRegular PolynomialParameterReduction RegularBasisLifting

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The actual coordinate list generates the actual origin ideal. -/
private theorem coordinateIdeal_eq_ker (n : ℕ) :
    Ideal.ofList (coordinateList K n) = RingHom.ker (polynomialOrigin K (Fin n)).toRingHom := by
  rw [ker_polynomialOrigin, Ideal.ofList, MvPolynomial.idealOfVars, coordinateList]
  congr 1
  ext p
  simp [List.mem_ofFn, Set.mem_range]

private theorem eval_coordinates (xs : List A) :
    (coordinateList K xs.length).map (parameterMap (K := K) xs) = xs := by
  rw [coordinateList, List.map_ofFn]
  calc
    _ = List.ofFn xs.get := by
      apply congrArg List.ofFn
      funext i
      exact MvPolynomial.aeval_X _ _
    _ = xs := List.ofFn_get xs

/-- In the parameter quotient, action of a polynomial is action of
its constant coefficient. This is an equality of the two actual
algebra maps, checked at the coordinate variables. -/
private theorem parameter_origin_in_residue (xs : List A) :
    (Ideal.Quotient.mkₐ K (Ideal.ofList xs)).comp (parameterMap xs) =
      (Algebra.ofId K (A ⧸ Ideal.ofList xs)).comp (polynomialOrigin K (Fin xs.length)) := by
  ext i
  simp only [AlgHom.comp_apply, parameterMap, polynomialOrigin, MvPolynomial.aeval_X, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (List.get_mem xs i))

/-- A finite spanning family of lifts with independent residues is
already a basis over the given polynomial parameter algebra. -/
theorem exists_parameter_basis_of_regular_lifts {ι : Type*} [Fintype ι] (xs : List A)
    (regular : IsWeaklyRegular A xs) (lift : ι → A)
    (independent : LinearIndependent K (Ideal.Quotient.mk (Ideal.ofList xs) ∘ lift))
    (spanning : letI : Algebra (P K xs.length) A := (parameterMap xs).toRingHom.toAlgebra
      Submodule.span (P K xs.length) (Set.range lift) = ⊤) :
    letI : Algebra (P K xs.length) A := (parameterMap xs).toRingHom.toAlgebra
    ∃ b : Module.Basis ι (P K xs.length) A, (b : ι → A) = lift := by
  classical
  let S := P K xs.length
  let phi : S →ₐ[K] A := parameterMap xs
  let _ : Algebra S A := phi.toRingHom.toAlgebra
  let _ : IsScalarTower K S A := IsScalarTower.of_algHom phi
  let J := Ideal.ofList xs
  let ε := polynomialOrigin K (Fin xs.length)
  let q := Ideal.Quotient.mkₐ K J
  let qS := (Ideal.Quotient.mkₐ S J).toLinearMap
  let coords := coordinateList K xs.length
  let I := Ideal.ofList coords
  let f := Fintype.linearCombination S lift
  have kernel : I = RingHom.ker ε.toRingHom := coordinateIdeal_eq_ker xs.length
  have proper : I ≠ ⊤ := by
    intro hI
    have j : (1 : S) ∈ I := by rw [hI]; exact Submodule.mem_top
    rw [kernel] at j
    change ε 1 = 0 at j
    exact one_ne_zero ((map_one ε).symm.trans j)
  have exactList : coords.map (algebraMap S A) = xs := eval_coordinates xs
  have reg : IsWeaklyRegular A coords :=
    (isWeaklyRegular_map_algebraMap_iff (R := S) (S := A) (M := A) coords).mp (exactList.symm ▸ regular)
  have onto : Surjective f := by
    apply LinearMap.range_eq_top.mp
    rw [Fintype.range_linearCombination]
    exact spanning
  have action (p : S) (a : A) : q (p • a) = ε p • q a := by
    change q (phi p * a) = ε p • q a
    rw [map_mul, Algebra.smul_def]
    have value := DFunLike.congr_fun (parameter_origin_in_residue (K := K) xs) p
    exact congrArg (fun c : A ⧸ J => c * q a) value
  have annihilates : (I • ⊤ : Submodule S A) ≤ LinearMap.ker qS := by
    apply Submodule.smul_le.mpr
    intro p hp a _
    change q (p • a) = 0
    rw [action]
    rw [kernel] at hp
    change ε p = 0 at hp
    rw [hp, zero_smul]
  have red : Injective ((I • ⊤ : Submodule S (ι → S)).mapQ
      (I • ⊤ : Submodule S A) f (Submodule.smul_top_le_comap_smul_top _ _)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (I • ⊤ : Submodule S (ι → S)) u
    change (I • ⊤ : Submodule S (ι → S)).mapQ
      (I • ⊤ : Submodule S A) f _ (Submodule.Quotient.mk c) = 0 at hu
    rw [Submodule.mapQ_apply] at hu
    have residue : q (f c) = 0 := annihilates ((Submodule.Quotient.mk_eq_zero _).mp hu)
    rw [Fintype.linearCombination_apply, map_sum] at residue
    simp_rw [action] at residue
    have values : ∀ i, ε (c i) = 0 :=
      Fintype.linearIndependent_iff.mp independent (fun i => ε (c i)) residue
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← LinearMap.sum_single_apply (fun _ : ι => S) c]
    apply Submodule.sum_mem
    intro i _
    have hi : c i ∈ I := by
      rw [kernel]
      exact values i
    have one : Pi.single i (c i) = c i • (Pi.single i (1 : S) : ι → S) := by
      ext j
      by_cases same : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne same]
    rw [one]
    exact Submodule.smul_mem_smul hi Submodule.mem_top
  have inj : Injective f := injective_of_regular_reduced_injective f onto reg proper red
  let e := LinearEquiv.ofBijective f ⟨inj,onto⟩
  refine ⟨(Pi.basisFun S ι).map e, ?_⟩
  funext i
  change f ((Pi.basisFun S ι) i) = lift i
  rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]

end

end KiwiLean.R402.PolynomialBasisLifts
