module

public import KiwiLean.R402.PolynomialParameterRegularity
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

@[expose] public section

/-!
# The size of a supplied finite free polynomial parameter system

For an injective integral algebra, incomparable primes cannot
collapse along a strict chain, and lying over followed by going up
lifts each base chain. Applying both bounds identifies the actual
Krull dimension. A nonempty finite polynomial-parameter basis
supplies both injectivity and integrality, so the given number
of parameters really is the dimension.
-/

set_option autoImplicit false

namespace KiwiLean.R402.IntegralParameterDimension

open Module Order
open CanonicalPolynomialRegular PolynomialParameterRegularity

noncomputable section

/-- Injective integral extensions preserve Krull dimension, by
actual contraction and lifting of finite prime chains. -/
theorem ringKrullDim_eq_of_injective_integral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (injective : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) (by
      intro p q strict
      change p.asIdeal.under R < q.asIdeal.under R
      exact Ideal.IsIntegral.under_lt_under (R := R) (show p.asIdeal < q.asIdeal from strict))
  · change (⨆ (l : LTSeries (PrimeSpectrum R)), (l.length : WithBot ℕ∞)) ≤
      Order.krullDim (PrimeSpectrum S)
    apply iSup_le
    intro l
    have surj := (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral R S)).comap_surjective injective
    obtain ⟨p, hp⟩ := surj l.head
    let _ : p.asIdeal.LiesOver l.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hp).symm⟩
    obtain ⟨lifted, length, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l p.asIdeal
    exact length ▸ Order.LTSeries.length_le_krullDim lifted

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A nonempty finite basis for the actual polynomial evaluation
algebra identifies the number of supplied parameters with dim A. -/
theorem ringKrullDim_eq_length_of_parameter_basis {ι : Type*} [Fintype ι] [Nonempty ι]
    (xs : List A) (basis :
      let _ : Algebra (P K xs.length) A := evaluationAlgebra (K := K) xs
      Basis ι (P K xs.length) A) :
    ringKrullDim A = (xs.length : WithBot ℕ∞) := by
  let R := P K xs.length
  let _ : Algebra R A := evaluationAlgebra (K := K) xs
  let _ : Module.Finite R A := Module.Finite.of_basis basis
  have injective : Function.Injective (algebraMap R A) := by
    intro r s same
    let j : ι := Classical.choice ‹Nonempty ι›
    have action : r • basis j = s • basis j := by
      rw [Algebra.smul_def,Algebra.smul_def,same]
    have compare := congrArg (fun a => basis.repr a j) action
    simpa only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] using compare
  calc
    _ = ringKrullDim R := ringKrullDim_eq_of_injective_integral injective
    _ = _ := by
      change ringKrullDim (MvPolynomial (Fin xs.length) K) = _
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field K,
        Nat.card_fin,zero_add]

end

end KiwiLean.R402.IntegralParameterDimension
