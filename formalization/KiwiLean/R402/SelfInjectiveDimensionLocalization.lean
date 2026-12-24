module

public import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.LocalProperties.InjectiveDimension
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Localizing the finite self-injective dimension premise of R402

The category-theoretic localization theorem returns the localized
module, not the regular module of the localized ring definitionally.
Identify them by the uniqueness of localization and extend scalars
along the same submonoid. The result preserves the actual finite
bound at the homogeneous irrelevant prime.
-/

@[expose] public section

namespace KiwiLean.R402.SelfInjectiveDimensionLocalization

open CategoryTheory ModuleCat

universe u v

/-- Any finite bound for the self-injective dimension of a Noetherian
ring passes to the regular module of its actual localization. -/
theorem localized_self_injective_bound {R : Type u} [CommRing R] [IsNoetherianRing R]
    (U : Submonoid R) (n : ℕ)
    (bound : HasInjectiveDimensionLE (ModuleCat.of R R) n) :
    HasInjectiveDimensionLE (ModuleCat.of (Localization U) (Localization U)) n := by
  let M := ModuleCat.of R R
  let B := Localization U
  let _ : HasInjectiveDimensionLE M n := bound
  have localized : HasInjectiveDimensionLE (M.localizedModule U) n :=
    ModuleCat.localizedModule_hasInjectiveDimensionLE n U M
  let _ : IsLocalizedModule U (M.localizedModuleMkLinearMap U) :=
    ModuleCat.localizedModule_isLocalizedModule M U
  let e : M.localizedModule U ≃ₗ[B] B :=
    (IsLocalizedModule.linearEquiv U (M.localizedModuleMkLinearMap U)
      (Algebra.linearMap R B)).extendScalarsOfIsLocalization U B
  exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv
    (M := M.localizedModule U) (N := ModuleCat.of B B) e n).mp localized

/-- Specialize the global finite self-injective dimension hypothesis to
the exact irrelevant localization used in the graded companion. -/
theorem irrelevant_local_self_injective_bound {K : Type v} {A : Type u}
    [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] [(HomogeneousIdeal.irrelevant G).toIdeal.IsPrime]
    (n : ℕ) (bound : HasInjectiveDimensionLE (ModuleCat.of A A) n) :
    let B := Localization.AtPrime (HomogeneousIdeal.irrelevant G).toIdeal
    HasInjectiveDimensionLE (ModuleCat.of B B) n := by
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  exact localized_self_injective_bound (HomogeneousIdeal.irrelevant G).toIdeal.primeCompl n bound

end KiwiLean.R402.SelfInjectiveDimensionLocalization
