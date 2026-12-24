module

public import KiwiLean.R402.PolynomialBasisLifts
public import KiwiLean.R402.FiniteOverLinearParameters
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Homogeneous free basis over a regular linear parameter list

Homogeneous vectors span the residue quotient, so extract a basis
from their images and lift each basis vector homogeneously. Induction
on degree proves polynomial spanning for the same lifts. Regularity
then proves independence, giving an actual homogeneous polynomial
basis whose residue is the chosen ground-field basis.
-/

@[expose] public section

open FiniteDimensional Module Function RingTheory.Sequence

namespace KiwiLean.R402.HomogeneousParameterBasis

open CanonicalPolynomialRegular PolynomialParameterReduction PolynomialBasisLifts
open FiniteOverLinearParameters

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- The free rank is literally the ground-field dimension of the quotient,
and the resulting basis is homogeneous and reduces to a quotient basis. -/
theorem exists_homogeneous_parameter_basis (xs : List A)
    (linear : ∀ x ∈ xs, x ∈ G 1) (regular : IsWeaklyRegular A xs)
    (finite : Module.Finite K (A ⧸ Ideal.ofList xs)) :
    letI : Algebra (P K xs.length) A := (parameterMap xs).toRingHom.toAlgebra
    let Q := A ⧸ Ideal.ofList xs
    ∃ b : Basis (Fin (finrank K Q)) (P K xs.length) A,
      (∀ i, ∃ n, b i ∈ G n) ∧
      ∃ br : Basis (Fin (finrank K Q)) K Q,
        ∀ i, Ideal.Quotient.mk (Ideal.ofList xs) (b i) = br i := by
  classical
  let _ : Algebra (P K xs.length) A := (parameterMap xs).toRingHom.toAlgebra
  let J := Ideal.ofList xs
  let Q := A ⧸ J
  let _ : Module.Finite K Q := finite
  let q := Ideal.Quotient.mkₐ K J
  let H : Set A := {a | ∃ n, a ∈ G n}
  let R : Set Q := q '' H
  have hspans : Submodule.span K R = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a, za⟩ := Ideal.Quotient.mk_surjective (I := J) z
    have eq : q a = z := za
    rw [← eq, ← DirectSum.sum_support_decompose G a, map_sum]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.subset_span
      ⟨(DirectSum.decompose G a j : A), ⟨j,(DirectSum.decompose G a j).property⟩, rfl⟩
  obtain ⟨S, subset, spanEq, independent⟩ := exists_linearIndependent K R
  have spanS : Submodule.span K (Set.range (Subtype.val : S → Q)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact spanEq.trans hspans
  let res : Basis S K Q := Basis.mk independent (ge_of_eq spanS)
  let _ : Finite S := Module.Finite.finite_basis res
  let _ := Fintype.ofFinite S
  let e : Fin (finrank K Q) ≃ S :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis res).symm).symm
  let residues : Basis (Fin (finrank K Q)) K Q := res.reindex e.symm
  have res_eq (i : Fin (finrank K Q)) : residues i = (e i).val := by
    simp [residues, res]
  have choice (i : Fin (finrank K Q)) : ∃ a ∈ H, q a = residues i := by
    rw [res_eq]
    exact subset (e i).property
  choose lifts degrees values using choice
  have equalFamilies : Ideal.Quotient.mk J ∘ lifts = (residues : Fin (finrank K Q) → Q) :=
    funext values
  have ind : LinearIndependent K (Ideal.Quotient.mk J ∘ lifts) := by
    rw [equalFamilies]
    exact residues.linearIndependent
  have spansResidue : Submodule.span K (Ideal.Quotient.mk J '' Set.range lifts) = ⊤ := by
    rw [← Set.range_comp, equalFamilies]
    exact residues.span_eq
  have spans :=
    spans_over_parameter_algebra_of_homogeneous_lifts G xs linear (Set.range lifts)
      (by rintro a ⟨i,rfl⟩; exact degrees i) spansResidue
  obtain ⟨b, same⟩ := exists_parameter_basis_of_regular_lifts xs regular lifts ind spans
  refine ⟨b, ?_, residues, ?_⟩
  · intro i
    rw [show b i = lifts i from congrFun same i]
    exact degrees i
  · intro i
    rw [show b i = lifts i from congrFun same i]
    exact values i

/-- A nonzero quotient yields the positive finite basis used in the
relative polynomial-duality interface. -/
theorem exists_positive_homogeneous_parameter_basis (xs : List A)
    (linear : ∀ x ∈ xs, x ∈ G 1) (regular : IsWeaklyRegular A xs)
    (finite : Module.Finite K (A ⧸ Ideal.ofList xs))
    (nonzero : Nontrivial (A ⧸ Ideal.ofList xs)) :
    letI : Algebra (P K xs.length) A := (parameterMap xs).toRingHom.toAlgebra
    ∃ r : ℕ, ∃ b : Basis (Fin (r+1)) (P K xs.length) A,
      (∀ i, ∃ n, b i ∈ G n) ∧
      ∃ br : Basis (Fin (r+1)) K (A ⧸ Ideal.ofList xs),
        ∀ i, Ideal.Quotient.mk (Ideal.ofList xs) (b i) = br i := by
  let _ : Algebra (P K xs.length) A := (parameterMap xs).toRingHom.toAlgebra
  let Q := A ⧸ Ideal.ofList xs
  let _ : Module.Finite K Q := finite
  let _ : Nontrivial Q := nonzero
  obtain ⟨b, degrees, br, reduces⟩ := exists_homogeneous_parameter_basis G xs linear regular finite
  have rankPositive : 0 < finrank K Q := Module.finrank_pos
  obtain ⟨r, rankEq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt rankPositive)
  let e : Fin (finrank K Q) ≃ Fin (r+1) := finCongr rankEq
  refine ⟨r, b.reindex e, ?_, br.reindex e, ?_⟩
  · intro i
    simp only [Basis.reindex_apply]
    exact degrees (e.symm i)
  · intro i
    simp only [Basis.reindex_apply]
    exact reduces (e.symm i)

end

end KiwiLean.R402.HomogeneousParameterBasis
