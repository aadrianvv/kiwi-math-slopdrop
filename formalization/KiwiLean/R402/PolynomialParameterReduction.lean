module

public import KiwiLean.R402.FrobeniusReduction
public import KiwiLean.R402.GradedResiduePairing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section

/-!
# Gorenstein pairing from a supplied homogeneous relative duality

The parameters are the given list, not freely chosen new elements
in the quotient. We identify their ideal with the extension of
the polynomial origin ideal and descend the actual homogeneous
relative trace. No existence of systems of parameters, freeness,
or relative canonical-module self-duality is assumed from Mathlib.
Those geometric inputs are explicit in RelativeParameterDuality.
-/

set_option autoImplicit false

namespace KiwiLean.R402.PolynomialParameterReduction

open Module
open FrobeniusReduction
open RegularLinearGradedReduction
open R401.PencilCost

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The parameter ring evaluates its i-th variable at the i-th parameter. -/
abbrev parameterMap (xs : List A) : MvPolynomial (Fin xs.length) K →ₐ[K] A :=
  MvPolynomial.aeval xs.get

/-- The ground-field augmentation is evaluation at the origin. -/
abbrev polynomialOrigin (K : Type*) [Field K] (ρ : Type*) :
    MvPolynomial ρ K →ₐ[K] K :=
  MvPolynomial.aeval fun _ : ρ => 0

theorem ker_polynomialOrigin (K : Type*) [Field K] (ρ : Type*) :
    RingHom.ker (polynomialOrigin K ρ).toRingHom = MvPolynomial.idealOfVars ρ K := by
  ext p
  change (polynomialOrigin K ρ p = 0) ↔ p ∈ MvPolynomial.idealOfVars ρ K
  have test := MvPolynomial.mem_pow_idealOfVars_iff' 1 p
  rw [pow_one] at test
  rw [test]
  change (MvPolynomial.aeval (fun _ : ρ => (0 : K)) p = 0) ↔ _
  rw [MvPolynomial.aeval_zero', Algebra.algebraMap_self_apply]
  change (p.coeff 0 = 0) ↔ _
  constructor
  · intro h v small
    have vz : v = 0 := (Finsupp.degree_eq_zero_iff v).mp (by omega)
    rw [vz]
    exact h
  · intro h
    exact h 0 (by simp)

theorem extended_parameter_origin (xs : List A) :
    letI : Algebra (MvPolynomial (Fin xs.length) K) A := (parameterMap xs).toRingHom.toAlgebra
    augmentationIdeal A (polynomialOrigin K (Fin xs.length)) = Ideal.ofList xs := by
  let _ : Algebra (MvPolynomial (Fin xs.length) K) A := (parameterMap xs).toRingHom.toAlgebra
  change (RingHom.ker (polynomialOrigin K (Fin xs.length)).toRingHom).map
    (parameterMap xs).toRingHom = Ideal.ofList xs
  rw [ker_polynomialOrigin, MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
    change (MvPolynomial.aeval xs.get) (MvPolynomial.X i) ∈ xs
    rw [MvPolynomial.aeval_X]
    exact List.get_mem xs i
  · intro h
    obtain ⟨i, eq⟩ := List.mem_iff_get.mp h
    refine ⟨MvPolynomial.X i, ⟨i, rfl⟩, ?_⟩
    change (MvPolynomial.aeval xs.get) (MvPolynomial.X i) = a
    rw [MvPolynomial.aeval_X]
    exact eq

/-- The homogeneous relative duality input, as provided by a free
parameter-ring presentation and a canonical-module generator of degree -d.
For an input of degree n, its trace is zero for n<d, and of degree n-d
otherwise (the zero polynomial may have any degree). -/
def RelativeParameterDuality (G : ℕ → Submodule K A) (xs : List A) (d : ℕ) : Prop :=
  letI : Algebra (MvPolynomial (Fin xs.length) K) A := (parameterMap xs).toRingHom.toAlgebra
  ∃ rank : ℕ, ∃ _ : Basis (Fin (rank + 1)) (MvPolynomial (Fin xs.length) K) A,
    ∃ T : A →ₗ[MvPolynomial (Fin xs.length) K] MvPolynomial (Fin xs.length) K,
      Function.Surjective (relativePairing T) ∧
        (∀ n < d, ∀ x ∈ G n, T x = 0) ∧
        (∀ n, d ≤ n → ∀ x ∈ G n, (T x).IsHomogeneous (n-d))

variable (G : ℕ → Submodule K A) [GradedAlgebra G] [Module.Finite K (G 0)]

/-- The actual Artinian reduction has the source-specific graded
pairing, one-dimensional top, and no above-top pieces. The finite
free parameter basis provides finite-dimensionality of that quotient. -/
theorem actual_reduction_has_perfect_pairing (xs : List A) (d : ℕ)
    (connected : finrank K (G 0) = 1) (relative : RelativeParameterDuality G xs d) :
    ∃ trace : (A ⧸ Ideal.ofList xs) →ₗ[K] K,
      FiniteDimensional K (A ⧸ Ideal.ofList xs) ∧ Nontrivial (A ⧸ Ideal.ofList xs) ∧
      finrank K (quotientDegree G (Ideal.ofList xs) d) = 1 ∧
      (∀ n ≤ d, Set.InjOn (traceDual (quotientDegree G (Ideal.ofList xs) (d-n)) trace)
        (quotientDegree G (Ideal.ofList xs) n : Set (A ⧸ Ideal.ofList xs))) ∧
      (∀ n, d < n → quotientDegree G (Ideal.ofList xs) n = ⊥) := by
  let P := MvPolynomial (Fin xs.length) K
  let _ : Algebra P A := (parameterMap xs).toRingHom.toAlgebra
  let _ : IsScalarTower K P A := IsScalarTower.of_algHom (parameterMap xs)
  let ε := polynomialOrigin K (Fin xs.length)
  let I := augmentationIdeal A ε
  have exactIdeal : I = Ideal.ofList xs := extended_parameter_origin xs
  obtain ⟨rank, b, T, duality, below, homogeneous⟩ := relative
  let trace := residueTrace ε T
  have support : ∀ n, n ≠ d → ∀ x ∈ quotientDegree G I n, trace x = 0 := by
    intro n ne x hx
    obtain ⟨a, ha, eq⟩ := hx
    change Ideal.Quotient.mk I a = x at eq
    rw [← eq]
    change residueTrace ε T (Ideal.Quotient.mk I a) = 0
    rw [residueTrace_mk]
    by_cases low : n < d
    · rw [below n low a ha, map_zero]
    change (MvPolynomial.aeval (fun _ : Fin xs.length => (0 : K)) (T a)) = 0
    rw [MvPolynomial.aeval_zero', Algebra.algebraMap_self_apply]
    change (T a).coeff 0 = 0
    by_contra nz
    have degree := (homogeneous n (Nat.le_of_not_gt low) a ha) nz
    change Finsupp.weight (1 : Fin xs.length → ℕ) 0 = n - d at degree
    rw [map_zero] at degree
    omega
  have separates (x : A ⧸ I) (hx : x ≠ 0) : ∃ y, trace (x * y) ≠ 0 :=
    residueTrace_separates ε b T duality hx
  let finite : FiniteDimensional K (A ⧸ I) := residueQuotient_finite ε b
  let nontrivial : Nontrivial (A ⧸ I) := residueQuotient_nontrivial ε b T duality
  let conclusion (J : Ideal A) : Prop :=
    ∃ trace : (A ⧸ J) →ₗ[K] K,
      FiniteDimensional K (A ⧸ J) ∧ Nontrivial (A ⧸ J) ∧
      finrank K (quotientDegree G J d) = 1 ∧
      (∀ n ≤ d, Set.InjOn (traceDual (quotientDegree G J (d-n)) trace)
        (quotientDegree G J n : Set (A ⧸ J))) ∧
      (∀ n, d < n → quotientDegree G J n = ⊥)
  have combined : conclusion I :=
    ⟨trace, finite, nontrivial, GradedResiduePairing.top_dimension G I trace support separates connected,
      GradedResiduePairing.complementary_perfect G I trace support separates,
      fun _ above => GradedResiduePairing.above_top_is_zero G I trace support separates above⟩
  change conclusion (Ideal.ofList xs)
  rw [← exactIdeal]
  exact combined

end

end KiwiLean.R402.PolynomialParameterReduction
