import KiwiLean.R403PacketTests
import KiwiLean.R403NormalSpectralMass

/-!
# R403 Part II §4: compression across the section Fourier transform

The fibre projection and the inclusion are constant multipliers, so
the test intertwining law before inversion and the double compression
law after transformation combine without an additional commutation
hypothesis on the compressed test.
-/
open Set MeasureTheory FourierTransform TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403

namespace Trace

local notation "adj" => ContinuousLinearMap.adjoint

variable {L F G H : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem physical_compression {P : EndSec L H} {p : H →L[ℂ] H}
    {J : Sections L F →L[ℂ] Sections L G} {j : F →L[ℂ] G}
    {C : Sections L F →L[ℂ] Sections L H}
    {N : EndSec L G} {Z Z' : EndSec L H} {R' : EndSec L F}
    (hp : Acts P (fun _ ↦ p)) (hj : Acts J (fun _ ↦ j)) (hc : P ∘L C = C)
    (hz : ∀ x, P (Z (P x)) = P (Z' (P x)))
    (hr : ∀ f, R' f = adj J (N (J f)))
    (hi : ∀ f, C (𝓕⁻ (R' f)) = 𝓕⁻ (Z' (𝓕 (C (𝓕⁻ f))))) (f : Sections L F) :
    P (physical Z (C f)) = C (adj J (physical N (J f))) := by
  have fix (x : Sections L F) : P (C x) = C x :=
    congrArg (fun T : Sections L F →L[ℂ] Sections L H ↦ T x) hc
  have hx := hz (𝓕 (C f))
  rw [← fourier_const_lift hp,fix] at hx
  have hi' := hi (𝓕 f)
  rw [fourierInv_fourier_eq] at hi'
  rw [physical_apply, fourierInv_const_lift hp, hx, ← fourierInv_const_lift hp,
    ← hi',fix,hr,physical_apply, fourier_const_lift hj, fourierInv_const_lift hj.adjoint_of_const]

#print axioms physical_compression
end Trace

private theorem eq_starProjection_of_range
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : H →L[ℂ] H} (hp : IsStarProjection p) {V : Submodule ℂ H}
    [V.HasOrthogonalProjection] (he : V = p.range) :
    p = V.starProjection := by
  subst V
  exact (isStarProjection_iff_eq_starProjection_range.mp hp).choose_spec

namespace Transfer.Action

variable {E G X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] {μ : Measure X}
local notation "H" => Lp ℂ 2 μ

theorem normal_level_projection (a : Action E μ) (β : G →L[ℝ] E)
    {P : Set E → H →L[ℂ] H}
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman)
    (hi : ∀ x y, inner ℝ (β x) (β y) = inner ℝ x y) (g : G)
    [CompleteSpace (normalSpace a (β : G → E) (β g))] :
    P {θ | β.adjoint θ = g} = (normalSpace a (β : G → E) (β g)).starProjection := by
  have hm : MeasurableSet {θ | β.adjoint θ = g} :=
    measurableSet_eq_fun β.adjoint.continuous.measurable measurable_const
  exact eq_starProjection_of_range (hp _ hm)
    (a.normalSpace_eq_range β (ht.spectral hp) (fun _ h ↦ (hp _ h).isSelfAdjoint) ht hi g)

#print axioms normal_level_projection
end Transfer.Action
end KiwiLean.R403
