import KiwiLean.R402.IntrinsicGorensteinHVector
import KiwiLean.R402.LocalGorensteinDepth
import KiwiLean.R402.SelfInjectiveDimensionLocalization

/-!
# The dimension-normalized h-vector of an actual standard graded Gorenstein algebra

The Gorenstein hypothesis is expressed homologically, as finite
self-injective dimension in the usual local ring. In fact the only
required localization is the homogeneous irrelevant maximal ideal.
Its true Cohen–Macaulay equality follows from finite self-injective
dimension, so no regular-sequence, fiber, canonical trace, freeness,
or Cohen–Macaulay certificate remains an external hypothesis.
-/

set_option autoImplicit false

namespace KiwiLean.R402.PositiveDimensionalGorensteinHVector

open CategoryTheory Module ModuleCat
open IrrelevantLocalDepth IrrelevantHeight IntrinsicGorensteinHVector

noncomputable section

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Nontrivial A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- The usual local Gorenstein condition specialized to the actual
homogeneous irrelevant maximal ideal. -/
def FiniteSelfInjectiveDimensionAtIrrelevant (generated : ∀ n, (G 1)^n = G n) : Prop :=
  letI : (irrelevantIdeal G).IsPrime := (irrelevant_isMaximal_of_standard G generated).isPrime
  let B := LocalRingAtIrrelevant G
  ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of B B) n

variable [Module.Finite K (G 1)]

omit [CharZero K] [Nontrivial A] in
private theorem finiteType_of_standard (generated : ∀ n, (G 1)^n = G n) : Algebra.FiniteType K A := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (G 1))
  refine ⟨⟨s, ?_⟩⟩
  rw [← Algebra.adjoin_span, hs]
  exact LinearSystemParameters.adjoin_degree_one_eq_top G generated

/-- The dimension-normalized numerator of a standard graded algebra
of embedding codimension at most four is unimodal if its local ring
at the true irrelevant maximal ideal has finite self-injective dimension. -/
theorem hvector_unimodal_of_finite_self_injective_dimension_at_irrelevant
    (generated : ∀ n, (G 1)^n = G n)
    (embedding : (finrank K (G 1) : WithBot ℕ∞) ≤ ringKrullDim A + 4)
    (gorenstein : FiniteSelfInjectiveDimensionAtIrrelevant G generated) :
    UnimodalDimensionNumerator G := by
  let _ : (irrelevantIdeal G).IsPrime := (irrelevant_isMaximal_of_standard G generated).isPrime
  let B := LocalRingAtIrrelevant G
  let _ : Algebra.FiniteType K A := finiteType_of_standard G generated
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨n, bound⟩ := gorenstein
  have localCM := LocalGorensteinDepth.local_depth_eq_ringKrullDim_of_finite_self_injdim
    (R := B) n bound
  exact dimensionNumerator_of_local_cm_and_finite_self_injdim G generated embedding localCM ⟨n,bound⟩

/-- The same statement under the usual all-maximal-localizations
Gorenstein condition. The conclusion specifies actual global dimension,
finite support, top coefficient one and both monotonicity halves. -/
theorem hvector_unimodal_of_gorenstein
    (generated : ∀ n, (G 1)^n = G n)
    (embedding : (finrank K (G 1) : WithBot ℕ∞) ≤ ringKrullDim A + 4)
    (gorenstein : ∀ (p : Ideal A) (hp : p.IsMaximal),
      letI := hp.isPrime
      let B := Localization.AtPrime p
      ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of B B) n) :
    UnimodalDimensionNumerator G :=
  hvector_unimodal_of_finite_self_injective_dimension_at_irrelevant G generated embedding
    (gorenstein (irrelevantIdeal G) (irrelevant_isMaximal_of_standard G generated))

/-- A global finite self-injective-dimension bound also suffices,
because the actual irrelevant localization preserves that bound. -/
theorem hvector_unimodal_of_finite_self_injective_dimension
    (generated : ∀ n, (G 1)^n = G n)
    (embedding : (finrank K (G 1) : WithBot ℕ∞) ≤ ringKrullDim A + 4)
    (finite : injectiveDimension (ModuleCat.of A A) ≠ ⊤) :
    UnimodalDimensionNumerator G := by
  let _ : (irrelevantIdeal G).IsPrime := (irrelevant_isMaximal_of_standard G generated).isPrime
  let _ : Algebra.FiniteType K A := finiteType_of_standard G generated
  obtain ⟨n,bound⟩ := (injectiveDimension_ne_top_iff (ModuleCat.of A A)).mp finite
  exact hvector_unimodal_of_finite_self_injective_dimension_at_irrelevant G generated embedding
    ⟨n,SelfInjectiveDimensionLocalization.irrelevant_local_self_injective_bound G n bound⟩

end

end KiwiLean.R402.PositiveDimensionalGorensteinHVector
