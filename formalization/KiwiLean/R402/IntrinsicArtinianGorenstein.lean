module

public import KiwiLean.R402.ArtinianSocleTrace
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.CategoryTheory.Abelian.Injective.Dimension

@[expose] public section

/-!
# The injective-dimension-zero Artinian special fiber

This uses the intrinsic categorical injective dimension, not a
hypothesis already stated in terms of a perfect pairing or the socle.
Showing that a specific regular-sequence quotient has this dimension
belongs to the preceding change-of-rings step.
-/

namespace KiwiLean.R402.IntrinsicArtinianGorenstein

open ArtinianSocle ArtinianSocleTrace CategoryTheory

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  [IsLocalRing A] [Module.Finite k A]

/-- A connected-residue local finite algebra of injective dimension zero
has its actual one-dimensional socle and a perfect multiplication trace. -/
theorem specialFiber_of_injectiveDimensionLE_zero
    [HasInjectiveDimensionLE (ModuleCat.of A A) 0] (ε : A →ₐ[k] k) :
    Module.finrank k ((socle A : Submodule A A).restrictScalars k) = 1 ∧
      (∃ τ : A →ₗ[k] k, (∀ x : A, x ≠ 0 → ∃ y : A, τ (x * y) ≠ 0) ∧
        (multiplicationPairing τ).IsPerfPair) := by
  let : Module.Injective A A := Module.injective_module_of_injective_object A A
  exact ⟨socle_finrank_one_of_selfInjective k ε, exists_perfect_trace_of_selfInjective⟩

end KiwiLean.R402.IntrinsicArtinianGorenstein
