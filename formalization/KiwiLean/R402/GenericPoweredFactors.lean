module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-!
# Generic powered factors before any chart specialization

The finite labels over the rational function field are the distinct
monic irreducible factors of the actual equation, not a list of
geometric roots. Group its normalized factor multiset by equality;
each exponent is its original count, hence positive. Distinct
monic irreducibles are coprime. The separate characteristic-zero
step makes each factor derivative-coprime, even when it appears
with a repeated power in the full equation.
-/

namespace KiwiLean.R402.GenericPoweredFactors

open scoped BigOperators
open Polynomial UniqueFactorizationMonoid

noncomputable section

variable {F : Type*} [Field F]

/-- The actual finite support of the normalized factor multiset. -/
def factorSupport (g : Polynomial F) : Finset (Polynomial F) := by
  classical
  exact (normalizedFactors g).toFinset

/-- Original exponents, not multiplicities inferred after specialization. -/
def factorCount (g f : Polynomial F) : ℕ := by
  classical
  exact (normalizedFactors g).count f

theorem factor_membership (g : Polynomial F) (nonzero : g ≠ 0) (f : Polynomial F) :
    f ∈ factorSupport g ↔ Irreducible f ∧ f.Monic ∧ f ∣ g := by
  classical
  unfold factorSupport
  rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff nonzero]

theorem count_positive {g f : Polynomial F} (present : f ∈ factorSupport g) :
    0 < factorCount g f := by
  classical
  unfold factorSupport at present
  rw [Multiset.mem_toFinset] at present
  unfold factorCount
  exact Multiset.count_pos.mpr present

theorem powered_factorization (g : Polynomial F) (monic : g.Monic) :
    g = ∏ f : ↥(factorSupport g), f.val ^ factorCount g f.val := by
  classical
  have product : (normalizedFactors g).prod = g := by
    simpa [monic.leadingCoeff] using Polynomial.leadingCoeff_mul_prod_normalizedFactors g
  calc
    g = (normalizedFactors g).prod := product.symm
    _ = ∏ f ∈ factorSupport g, f ^ factorCount g f := Finset.prod_multiset_count _
    _ = ∏ f : ↥(factorSupport g), f.val ^ factorCount g f.val :=
      (Finset.prod_coe_sort (factorSupport g) (fun f => f ^ factorCount g f)).symm

theorem factors_pairwise_coprime (g : Polynomial F) (nonzero : g ≠ 0)
    (i j : ↥(factorSupport g)) (distinct : i ≠ j) : IsCoprime i.val j.val := by
  have left := (factor_membership g nonzero i.val).mp i.property
  have right := (factor_membership g nonzero j.val).mp j.property
  apply left.1.coprime_iff_not_dvd.mpr
  intro divides
  have associated := left.1.associated_of_dvd right.1 divides
  exact distinct (Subtype.ext (Polynomial.eq_of_monic_of_associated left.2.1 right.2.1 associated))

/-- Only this step uses characteristic zero. The repeated whole
polynomial need not be separable. -/
theorem factor_derivative_coprime [CharZero F] (g : Polynomial F) (nonzero : g ≠ 0)
    (f : ↥(factorSupport g)) : IsCoprime f.val f.val.derivative :=
  ((factor_membership g nonzero f.val).mp f.property).1.separable

/-- The exact exponents and degrees account for the degree of the
original equation over the rational function field. -/
theorem degree_of_powered_factorization (g : Polynomial F) (monic : g.Monic) :
    g.natDegree = ∑ f : ↥(factorSupport g), factorCount g f.val * f.val.natDegree := by
  classical
  have equation := congrArg Polynomial.natDegree (powered_factorization g monic)
  rw [Polynomial.natDegree_prod_of_monic Finset.univ _
    (fun f _ => (((factor_membership g monic.ne_zero f.val).mp f.property).2.1).pow _)] at equation
  rw [equation]
  apply Finset.sum_congr rfl
  intro f _
  exact (((factor_membership g monic.ne_zero f.val).mp f.property).2.1).natDegree_pow _

end

end KiwiLean.R402.GenericPoweredFactors
