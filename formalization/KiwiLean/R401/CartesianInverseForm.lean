module

public import KiwiLean.R401.CartesianApolar
public import KiwiLean.R401.TaggedApolarForm
public import Mathlib.Algebra.MvPolynomial.Coeff

@[expose] public section

/-!
# R401 §6: the literal sum-of-powers inverse form

The point trace used by the Cartesian construction is the ordinary
apolar trace of the exact sum of d-th powers of the linear forms
with coefficients (1,a), divided by d!. The multinomial coefficient
cancels the exponent factorial on every degree-d monomial. This
identifies the ideals under the retained small-integer condition.
-/

namespace KiwiLean.R401.CartesianInverseForm

open scoped BigOperators
open Module MvPolynomial
open CartesianNewton CartesianApolar ApolarTrace ApolarMonomialMatrix TaggedApolarForm

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]

/-- The actual linear form with coefficients given by the Cartesian
projective point (1,a). -/
def pointLinearForm (K : Type*) [Field K] (a : CartesianNewton.Exponent σ) :
    MvPolynomial (Option σ) K :=
  ∑ i, point K a i • X i

/-- The literal inverse polynomial displayed in the source. -/
def inverseForm (K : Type*) [Field K] (U : Finset (CartesianNewton.Exponent σ)) (d : ℕ) :
    MvPolynomial (Option σ) K :=
  ∑ a : U, pointLinearForm K a.val ^ d

private theorem factorial_multinomial {d : ℕ}
    (a : ColexRealizationShadow.Exponent (Option σ) d) :
    factorialWeight (K:=K) a.val * ((exponentFinsupp a).multinomial : K) = (d.factorial : K) := by
  let e := exponentFinsupp a
  have sum : (∑ i, e i) = d := by
    simp only [e,exponentFinsupp_apply,a.property]
  have natural : (∏ i, (e i).factorial) * e.multinomial = d.factorial := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),Nat.multinomial_spec,sum]
  have cast := congrArg (fun n : ℕ => (n : K)) natural
  simpa only [Nat.cast_mul,Nat.cast_prod,factorialWeight,e,exponentFinsupp_apply] using cast

/-- At the level of actual linear maps on homogeneous degree d, the
ordinary apolar trace of the displayed inverse form is d! times
the point-evaluation trace. -/
theorem ordinaryTop_inverseForm (U : Finset (CartesianNewton.Exponent σ)) (d : ℕ) :
    ordinaryTop d (inverseForm K U d) = (d.factorial : K) • pointTop K U d := by
  classical
  apply (homogeneousBasis (K:=K) d).ext
  intro a
  rw [ordinaryTop,traceFromValues_on_basis]
  change (inverseForm K U d).coeff (exponentFinsupp a) * factorialWeight a.val =
    (d.factorial : K) *
      (∑ u : U, MvPolynomial.eval (point K u.val) (homogeneousBasis (K:=K) d a).val)
  rw [homogeneousBasis_apply,inverseForm,MvPolynomial.coeff_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have grade : (exponentFinsupp a).sum (fun (_ : Option σ) (m : ℕ) => m) = d :=
    (exponentFinsuppEquiv d a).property
  rw [pointLinearForm,coeff_linearCombination_X_pow_of_fintype,ite_eq_left grade,
    eval_monomial,one_mul]
  rw [← factorial_multinomial (K:=K) a]
  ac_rfl

/-- The verified actual apolar ideal is also exactly the ideal of the
literal sum of powers, not merely a construction with matching ranks. -/
theorem apolarIdeal_inverseForm_eq {d : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (U : Finset (CartesianNewton.Exponent σ)) :
    apolarIdeal (ordinaryTop d (inverseForm K U d)) = apolarIdeal (pointTop K U d) := by
  have nonzero := factorial_cast_ne_zero_through good (le_rfl : d ≤ d)
  rw [ordinaryTop_inverseForm]
  ext p
  change (∀ q : MvPolynomial (Option σ) K,
      (d.factorial : K) * extendTop (pointTop K U d) (p*q) = 0) ↔
    ∀ q : MvPolynomial (Option σ) K, extendTop (pointTop K U d) (p*q) = 0
  exact ⟨fun h q => (mul_eq_zero.mp (h q)).resolve_left nonzero,
    fun h q => by rw [h q,mul_zero]⟩

end

end KiwiLean.R401.CartesianInverseForm
