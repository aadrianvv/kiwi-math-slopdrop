module

public import KiwiLean.R402.PrincipalQuotientAnnihilator
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Dimension

@[expose] public section

/-!
# Injective dimension of a divisible module's principal annihilator

For a regular x, coextension R → R/(x) sends any x-divisible module
of injective dimension at most n to a quotient module of the same bound.
Use an injective presentation; both the injective module and its quotient
are x-divisible. The explicit kernel correction preserves exactness
under coextension, so actual categorical dimension shifting applies.
-/

namespace KiwiLean.R402.PrincipalQuotientInjectiveDimension

open Function CategoryTheory CategoryTheory.Limits
open PrincipalQuotientAnnihilator

universe u
noncomputable section
variable {R : Type u} [CommRing R]

/-- The actual cokernel short exact sequence of an injective presentation. -/
def presentationComplex {M : ModuleCat.{u} R} (P : InjectivePresentation M) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk P.f (cokernel.π P.f) (cokernel.condition P.f)

theorem presentationComplex_shortExact {M : ModuleCat.{u} R} (P : InjectivePresentation M) :
    (presentationComplex P).ShortExact := by
  let : Mono P.f := P.mono
  let : Mono (presentationComplex P).f := inferInstanceAs (Mono P.f)
  let : Epi (presentationComplex P).g := inferInstanceAs (Epi (cokernel.π P.f))
  exact ⟨ShortComplex.exact_cokernel P.f⟩

theorem smul_surjective_of_surjective_hom {I J : ModuleCat.{u} R}
    (f : I ⟶ J) (surj : Surjective f) (x : R)
    (divisible : Surjective (fun z : I => x • z)) :
    Surjective (fun z : J => x • z) := by
  intro j
  obtain ⟨m, hm⟩ := surj j
  obtain ⟨a, ha⟩ := divisible m
  change x • a = m at ha
  refine ⟨f a, ?_⟩
  change x • f.hom a = j
  rw [← map_smul, ha]
  exact hm

/-- The principal-annihilator module has the same injective-dimension
bound as the given x-divisible R-module. -/
theorem injectiveDimensionLE_ann_of_smul_surjective (x : R)
    (regular : Injective (LinearMap.mulLeft R x)) (n : ℕ)
    (M : ModuleCat.{u} R) (divisible : Surjective (fun m : M => x • m))
    (hM : HasInjectiveDimensionLE M n) :
    HasInjectiveDimensionLE (Ann x M) n := by
  induction n generalizing M with
  | zero =>
    exact (injective_iff_hasInjectiveDimensionLE_zero _).mp
      (injective_ann x M ((injective_iff_hasInjectiveDimensionLE_zero _).mpr hM))
  | succ n ih =>
    let P := (EnoughInjectives.presentation M).some
    let C := presentationComplex P
    have sec : C.ShortExact := presentationComplex_shortExact P
    have injI : CategoryTheory.Injective C.X₂ := P.injective
    have dI : Surjective (fun i : C.X₂ => x • i) :=
      smul_surjective_of_injective x regular C.X₂ injI
    have dQ : Surjective (fun j : C.X₃ => x • j) :=
      smul_surjective_of_surjective_hom C.g sec.moduleCat_surjective_g x dI
    have dimQ : HasInjectiveDimensionLE C.X₃ n :=
      (sec.hasInjectiveDimensionLT_X₃_iff n injI).mpr hM
    have annDimQ := ih C.X₃ dQ dimQ
    have secAnn := map_shortExact_of_smul_surjective x C sec divisible
    exact (secAnn.hasInjectiveDimensionLT_X₃_iff n (injective_ann x C.X₂ injI)).mp annDimQ

end
end KiwiLean.R402.PrincipalQuotientInjectiveDimension
