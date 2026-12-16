module

public import KiwiLean.R402.FiniteHomogeneousReductionLocalization
public import Mathlib.RingTheory.LocalRing.Quotient

/-!
# The actual Artinian local reduction of a selected linear system

The same regular linear list ascends to the local ring by flatness,
and the images lie in its maximal ideal. Its literal quotient is
Artinian by the canonical finite global/local quotient equivalence.
For a nonzero local Artinian ring, the regular-sequence depth
formula forces depth zero.
-/

@[expose] public section

open Module ModuleCat RingTheory.Sequence

namespace KiwiLean.R402.LocalLinearParameterReduction

open IrrelevantLocalDepth FiniteHomogeneousReductionLocalization

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]
variable [(irrelevantIdeal G).IsPrime]

abbrev LocalParameterQuotient (xs : List A) :=
  let B := LocalRingAtIrrelevant G
  B ⧸ Ideal.ofList (xs.map (algebraMap A B))

/-- The actual mapped list, not a newly selected local regular system.
Flatness yields weak regularity; membership in the local maximal ideal
proves properness even if only global weak regularity was supplied. -/
theorem mapped_linear_parameters_regular (xs : List A)
    (linear : ∀ x ∈ xs, x ∈ G 1) (weak : IsWeaklyRegular A xs) :
    let B := LocalRingAtIrrelevant G
    IsRegular B (xs.map (algebraMap A B)) := by
  let B := LocalRingAtIrrelevant G
  let p := irrelevantIdeal G
  let ys := xs.map (algebraMap A B)
  have inMax (y : B) (hy : y ∈ ys) : y ∈ IsLocalRing.maximalIdeal B := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have inP : x ∈ p := HomogeneousIdeal.mem_irrelevant_of_mem G (by decide : 0 < 1) (linear x hx)
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p B]
    exact Ideal.mem_map_of_mem _ inP
  exact (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal inMax).mpr
    (PolynomialParameterRegularity.weaklyRegular_map_of_flat (A := B) weak)

/-- The exact quotient by the mapped list is Artinian, not merely
a zero-dimensional formal surrogate. -/
theorem localParameterQuotient_isArtinian (connected : G 0 = 1)
    (xs : List A) (linear : ∀ x ∈ xs, x ∈ G 1)
    (finite : Module.Finite K (A ⧸ Ideal.ofList xs)) :
    IsArtinianRing (LocalParameterQuotient G xs) := by
  let _ : Module.Finite K (A ⧸ Ideal.ofList xs) := finite
  let _ : IsArtinianRing (A ⧸ Ideal.ofList xs) := IsArtinianRing.of_finite K _
  exact (linearParameterQuotientEquivLocal G connected xs linear finite).isArtinianRing

/-- Over a local Artinian ring the only regular list is empty,
so the actual Mathlib depth of the regular module is zero. -/
theorem depth_zero_of_local_artinian (R : Type*) [CommRing R] [IsLocalRing R] [IsArtinianRing R] :
    IsLocalRing.depth (ModuleCat.of R R) = 0 := by
  rw [IsLocalRing.depth_eq_sSup_length_isRegular]
  apply nonpos_iff_eq_zero.mp
  refine sSup_le fun _ ⟨ys,reg,_,same⟩ => ?_
  rw [← same, eq_nil_of_isRegular_on_artinian reg]
  simp

/-- Exact local ring structure, Artinian property, and depth zero of
the same quotient occurring in iterated regular-sequence reduction. -/
theorem localParameterQuotient_artinian_depth_zero (connected : G 0 = 1)
    (xs : List A) (linear : ∀ x ∈ xs, x ∈ G 1)
    (finite : Module.Finite K (A ⧸ Ideal.ofList xs))
    (nonzero : Nontrivial (A ⧸ Ideal.ofList xs)) :
    let Q := LocalParameterQuotient G xs
    ∃ localRing : IsLocalRing Q,
      let _ := localRing
      IsArtinianRing Q ∧ IsLocalRing.depth (ModuleCat.of Q Q) = 0 := by
  let B := LocalRingAtIrrelevant G
  let J := Ideal.ofList (xs.map (algebraMap A B))
  let Q := LocalParameterQuotient G xs
  let _ : Nontrivial (A ⧸ Ideal.ofList xs) := nonzero
  have qNonzero : Nontrivial Q :=
    (linearParameterQuotientEquivLocal G connected xs linear finite).symm.toEquiv.nontrivial
  let _ : Nontrivial Q := qNonzero
  let localRing : IsLocalRing Q :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let _ : IsLocalRing Q := localRing
  let artinian : IsArtinianRing Q := localParameterQuotient_isArtinian G connected xs linear finite
  let _ : IsArtinianRing Q := artinian
  exact ⟨localRing,artinian,depth_zero_of_local_artinian Q⟩

end

end KiwiLean.R402.LocalLinearParameterReduction
