module

public import KiwiLean.R402.LinearSystemParameters
public import KiwiLean.R402.FiniteOverLinearParameters
public import Mathlib.RingTheory.Ideal.GoingUp

public section

/-!
# Linear Noether normalization from dimension and graded lifting

The degree-one parameter list comes from the Krull-chain cut.
Homogeneous lifts give finiteness of the literal polynomial map.
If its kernel contained a nonzero polynomial, incomparability
for integral extensions would bound the original dimension by
the dimension of a proper hypersurface of the parameter space.
The length of the chosen list rules that out.
-/

set_option autoImplicit false

namespace KiwiLean.R402.LinearNoetherNormalization

open scoped nonZeroDivisors

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A finite polynomial parameter map whose variable count equals the
target's Krull dimension is injective. This uses strict contraction
into the zero locus of a kernel element, not going-up or a dimension
equality for a finite map already assumed injective. -/
theorem finite_parameter_map_injective_of_dimension (xs : List A)
    (dimension : ringKrullDim A = xs.length)
    (finite : (MvPolynomial.aeval (R := K) xs.get).Finite) :
    Function.Injective (MvPolynomial.aeval (R := K) xs.get) := by
  let P := MvPolynomial (Fin xs.length) K
  let phi : P →ₐ[K] A := MvPolynomial.aeval xs.get
  let _ : Algebra P A := phi.toRingHom.toAlgebra
  have : Module.Finite P A := finite
  have : Algebra.IsIntegral P A := inferInstance
  change Function.Injective phi.toRingHom
  apply (RingHom.injective_iff_ker_eq_bot phi.toRingHom).mpr
  rw [RingHom.ker_eq_bot_iff_eq_zero]
  intro x killed
  by_contra nonzero
  let J := Ideal.span ({x} : Set P)
  let contraction (p : PrimeSpectrum A) : PrimeSpectrum.zeroLocus (R := P) J :=
    ⟨PrimeSpectrum.comap phi.toRingHom p,
      by
        apply Ideal.span_le.mpr
        intro t h
        have eq : t = x := Set.mem_singleton_iff.mp h
        subst t
        change phi.toRingHom x ∈ p.asIdeal
        rw [killed]
        exact p.asIdeal.zero_mem⟩
  have strict : StrictMono contraction := by
    intro p q lt
    have : p.asIdeal.IsPrime := p.isPrime
    change p.asIdeal.under P < q.asIdeal.under P
    exact Ideal.IsIntegral.under_lt_under (show p.asIdeal < q.asIdeal from lt)
  have bound : ringKrullDim A ≤ ringKrullDim (P ⧸ J) := by
    rw [ringKrullDim_quotient]
    exact Order.krullDim_le_of_strictMono contraction strict
  have addone : ringKrullDim A + 1 ≤ ringKrullDim (P ⧸ J) + 1 := by gcongr
  have divisor : x ∈ P⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr nonzero
  have drops : ringKrullDim (P ⧸ J) + 1 ≤ ringKrullDim P :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor divisor
  have dimP : ringKrullDim P = xs.length := by
    change ringKrullDim (MvPolynomial (Fin xs.length) K) = xs.length
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field K, zero_add, Nat.card_fin]
  have impossible : ((xs.length+1 : ℕ) : WithBot ℕ∞) ≤ xs.length := by
    have raw := addone.trans drops
    rw [dimension, dimP] at raw
    simpa only [Nat.cast_add, Nat.cast_one] using raw
  exact (Nat.not_succ_le_self xs.length) (by exact_mod_cast impossible)

/-- Actual degree-one Noether normalization: the literal polynomial map
given by a list of linear forms is injective and finite. The number of
variables is exactly Krull dimension, and its actual origin fiber is a
nonzero finite-dimensional quotient. No CM hypothesis is used. -/
theorem exists_linear_noether_normalization [Infinite K] [Algebra.FiniteType K A] [Nontrivial A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] (generated : ∀ n, G 1 ^ n = G n) :
    ∃ xs : List A, ringKrullDim A = xs.length ∧ (∀ x ∈ xs, x ∈ G 1) ∧
      Function.Injective (MvPolynomial.aeval (R := K) xs.get) ∧
      (MvPolynomial.aeval (R := K) xs.get).Finite ∧
      Module.Finite K (A ⧸ Ideal.ofList xs) ∧ Nontrivial (A ⧸ Ideal.ofList xs) := by
  obtain ⟨xs, dim, linear, finiteQuotient, quotientNonzero⟩ :=
    LinearSystemParameters.exists_linear_system_of_parameters G generated
  have finite := FiniteOverLinearParameters.finite_parameter_map_of_finite_reduction
    G xs linear finiteQuotient
  exact ⟨xs, dim, linear, finite_parameter_map_injective_of_dimension xs dim finite,
    finite, finiteQuotient, quotientNonzero⟩

end

end KiwiLean.R402.LinearNoetherNormalization
