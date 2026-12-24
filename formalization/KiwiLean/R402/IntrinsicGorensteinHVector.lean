import KiwiLean.R402.DepthZeroSelfInjective
import KiwiLean.R402.FiberInjectiveDimensionHVector
import KiwiLean.R402.LocalLinearParameterReduction
import KiwiLean.R402.RegularSequenceInjectiveDimension

/-!
# Intrinsic h-vector unimodality: exact assembly around local inputs

Local Cohen–Macaulayness supplies the actual regular degree-one list.
The localized mapped list stays regular. Its finite quotient has depth
zero and, from a finite self-injective-dimension bound, is self-injective.
The canonical Artinian reduction equivalence descends self-injectivity
to the actual global quotient. This supplies the intrinsic input of
the proved graded Artinian h-vector and Hilbert-series transfer.
-/

set_option autoImplicit false

namespace KiwiLean.R402.IntrinsicGorensteinHVector

open CategoryTheory Module ModuleCat RingTheory.Sequence
open IrrelevantLocalDepth IrrelevantHeight LocalLinearParameterReduction
open FiniteHomogeneousReductionLocalization FiberInjectiveDimensionHVector
open RegularLinearHilbertSeries

noncomputable section

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Nontrivial A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G] [Module.Finite K (G 1)]

/-- The statement concerns the actual Krull-dimension Hilbert numerator.
Its top coefficient is one and its coefficient sequence is unimodal
with finite support. The parameter list is not part of the result. -/
def UnimodalDimensionNumerator : Prop :=
  ∃ r : ℕ, ringKrullDim A = (r : WithBot ℕ∞) ∧ ∃ d : ℕ,
    let h (n : ℕ) := PowerSeries.coeff n ((1 - PowerSeries.X)^r * hilbertSeries G)
    h d = 1 ∧ (∀ i j, i ≤ j → j ≤ d/2 → h i ≤ h j) ∧
    (∀ i j, d/2 ≤ i → i ≤ j → j ≤ d → h j ≤ h i) ∧
    (∀ n, d < n → h n = 0)

omit [CharZero K] [Nontrivial A] in
private theorem finiteType_of_standard (generated : ∀ n, (G 1)^n = G n) :
    Algebra.FiniteType K A := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (G 1))
  refine ⟨⟨s, ?_⟩⟩
  rw [← Algebra.adjoin_span, hs]
  exact LinearSystemParameters.adjoin_degree_one_eq_top G generated

omit [CharZero K] [Nontrivial A] [GradedAlgebra G] in
private theorem finiteGrades_of_standard (generated : ∀ n, (G 1)^n = G n) (n : ℕ) :
    Module.Finite K (G n) := by
  have finOne : (G 1).FG := Module.Finite.iff_fg.mp inferInstance
  exact Module.Finite.iff_fg.mpr (generated n ▸ finOne.pow n)

/-- The exact common assembly. Its two local hypotheses are the
intrinsic CM equality and quotient preservation of finite self
injective dimension for the actual regular list in the local ring. -/
theorem dimensionNumerator_of_local_reduction
    [(irrelevantIdeal G).IsPrime]
    (generated : ∀ n, (G 1)^n = G n)
    (embedding : (finrank K (G 1) : WithBot ℕ∞) ≤ ringKrullDim A + 4)
    (localCM : let B := LocalRingAtIrrelevant G
      (IsLocalRing.depth (ModuleCat.of B B) : WithBot ℕ∞) = ringKrullDim B)
    (quotientFinite : let B := LocalRingAtIrrelevant G
      ∀ ys : List B, IsRegular B ys →
        ∃ n : ℕ, HasInjectiveDimensionLE
          (ModuleCat.of (B ⧸ Ideal.ofList ys) (B ⧸ Ideal.ofList ys)) n) :
    UnimodalDimensionNumerator G := by
  let _ : Algebra.FiniteType K A := finiteType_of_standard G generated
  let _ : ∀ n, Module.Finite K (G n) := finiteGrades_of_standard G generated
  have connected : G 0 = 1 := (generated 0).symm.trans (pow_zero _)
  have connectedRank : finrank K (G 0) = 1 := by
    rw [connected, Submodule.one_eq_span, finrank_span_singleton one_ne_zero]
  obtain ⟨r, dimension⟩ := LinearSystemParameters.finite_natural_krull_dimension (A := A) K
  obtain ⟨xs, length, linear, regular, finite, nonzero⟩ :=
    exists_regular_linear_parameters_of_local_cm G generated dimension localCM
  let B := LocalRingAtIrrelevant G
  let ys := xs.map (algebraMap A B)
  have mapped : IsRegular B ys := mapped_linear_parameters_regular G xs linear regular.toIsWeaklyRegular
  obtain ⟨localRing, artinian, depthZero⟩ :=
    localParameterQuotient_artinian_depth_zero G connected xs linear finite nonzero
  let Qlocal := LocalParameterQuotient G xs
  let _ : IsLocalRing Qlocal := localRing
  let _ : IsArtinianRing Qlocal := artinian
  obtain ⟨n, bound⟩ := quotientFinite ys mapped
  have localSelf : Module.Injective Qlocal Qlocal :=
    (Module.injective_iff_injective_object Qlocal Qlocal).mpr
      (DepthZeroSelfInjective.self_injective_of_depth_zero depthZero n bound)
  let Q := A ⧸ Ideal.ofList xs
  let _ : FiniteDimensional K Q := finite
  let _ : Module.Injective Q Q :=
    selfInjective_parameterQuotient_of_local G connected xs linear finite localSelf
  let _ : HasInjectiveDimensionLE (ModuleCat.of Q Q) 0 :=
    (injective_iff_hasInjectiveDimensionLE_zero (ModuleCat.of Q Q)).mp
      (Module.injective_object_of_injective_module Q Q)
  have range : finrank K (G 1) ≤ xs.length+4 := by
    rw [length]
    have h : (finrank K (G 1) : WithBot ℕ∞) ≤ ((r+4 : ℕ) : WithBot ℕ∞) := by
      rw [Nat.cast_add, ← dimension]
      exact embedding
    exact_mod_cast h
  obtain ⟨_, top⟩ := hvector_unimodal_of_regular_fiber_injectiveDimension_zero
    G generated connectedRank xs linear regular range
  refine ⟨r,dimension,?_⟩
  rwa [length] at top

/-- Intrinsic local Cohen–Macaulayness and finite self-injective
dimension are enough: use the actual proved regular-list homological
descent, not an assumed provider for the finite Artinian quotient. -/
theorem dimensionNumerator_of_local_cm_and_finite_self_injdim
    [(irrelevantIdeal G).IsPrime]
    (generated : ∀ n, (G 1)^n = G n)
    (embedding : (finrank K (G 1) : WithBot ℕ∞) ≤ ringKrullDim A + 4)
    (localCM : let B := LocalRingAtIrrelevant G
      (IsLocalRing.depth (ModuleCat.of B B) : WithBot ℕ∞) = ringKrullDim B)
    (finite : let B := LocalRingAtIrrelevant G
      ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of B B) n) :
    UnimodalDimensionNumerator G :=
  dimensionNumerator_of_local_reduction G generated embedding localCM
    (fun ys regular =>
      RegularSequenceInjectiveDimension.exists_injectiveDimensionLE_quotient_of_regular
        ys regular finite)

end

end KiwiLean.R402.IntrinsicGorensteinHVector
