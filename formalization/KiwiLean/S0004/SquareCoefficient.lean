import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Powerset

/-! The coordinate-square coefficient in the two-chain construction. The squarefree
monomial can only come from complementary retained coordinates in the two factors. -/
namespace KiwiLean.S0004
open MvPolynomial
open scoped BigOperators
variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommSemiring R]

/-- Squarefree exponent vector of a finite set of coordinate directions. -/
noncomputable def subsetExponent (s : Finset ι) : ι →₀ ℕ := Finsupp.indicator s (fun _ _ => 1)

omit [Fintype ι] in
lemma subsetExponent_apply (s : Finset ι) (i : ι) : subsetExponent s i = if i∈s then 1 else 0 := by
  simp [subsetExponent]

/-- The box-volume polynomial, indexed by *retained* coordinates. -/
noncomputable def projectedVolumePolynomial (f : Finset ι → R) : MvPolynomial ι R :=
  ∑ s : Finset ι, monomial (subsetExponent sᶜ) (f s)

lemma complementary_exponents (s t : Finset ι) :
    subsetExponent sᶜ + subsetExponent tᶜ = subsetExponent Finset.univ ↔ t=sᶜ := by
  constructor
  · intro h
    ext i
    have H := congrArg (fun p : ι →₀ ℕ => p i) h
    simp only [Finsupp.add_apply,subsetExponent_apply,Finset.mem_compl,Finset.mem_univ,ite_true] at H ⊢
    by_cases hs : i∈s <;> by_cases ht : i∈t <;> simp_all
  · rintro rfl
    ext i
    by_cases hi : i∈s <;> simp [subsetExponent_apply,hi]

/-- The squarefree coefficient of the *product* is the sum over all actual
upper/lower complementary assignments, not a sum over independent pairs. -/
theorem squarefree_coefficient_complementary (f g : Finset ι → R) :
    (projectedVolumePolynomial f * projectedVolumePolynomial g).coeff (subsetExponent Finset.univ) =
      ∑ s : Finset ι, f s * g sᶜ := by
  simp only [projectedVolumePolynomial,Finset.sum_mul,Finset.mul_sum,MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single sᶜ]
  · rw [monomial_mul_monomial,coeff_monomial,ite_eq_left ((complementary_exponents s _).mpr rfl)]
  · intro t _ ht
    rw [monomial_mul_monomial,coeff_monomial,ite_eq_right (fun h => ht ((complementary_exponents s t).mp h))]
  · simp

omit [Fintype ι] in
lemma support_subsetExponent (s : Finset ι) : (subsetExponent s).support = s := by
  ext i
  by_cases h : i∈s <;> simp [Finsupp.mem_support_iff,subsetExponent_apply,h]

/-- Numerical evaluation gives exactly the weighted projection sum of the
coordinate-extrusion formula, including zero side lengths or an empty projection. -/
theorem eval_projectedVolumePolynomial (f : Finset ι → R) (t : ι → R) :
    eval t (projectedVolumePolynomial f) = ∑ s : Finset ι, f s * ∏ i ∈ sᶜ, t i := by
  simp only [projectedVolumePolynomial,map_sum,MvPolynomial.eval_monomial,Finsupp.prod,support_subsetExponent]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [subsetExponent_apply,ite_eq_left hi,pow_one]

#print axioms squarefree_coefficient_complementary
end KiwiLean.S0004
