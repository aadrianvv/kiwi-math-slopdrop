import KiwiLean.R403InvariantDual

/-! Moving the pointwise lifted multiplier through inclusion and phase adjoint. -/

set_option autoImplicit false

open Set Filter MeasureTheory Topology TopologicalSpace SchwartzMap
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace Real

noncomputable section
namespace KiwiLean.R403.Transfer.Action.Invariant

open Trace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace X] {μ : Measure X} {a : Action E μ} {η : E}
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {F : Submodule ℂ (Lp ℂ 2 μ)}
local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint


set_option maxHeartbeats 600000 in
lemma lifted_inclusion {M : L → H →L[ℂ] H} {Z : EndSec L H}
    {m : L → F →L[ℂ] F} {R : EndSec L F} (hZ : Acts Z M) (hR : Acts R m)
    (he : ∀ x (g : F), (m x g : H) = M x g)
    (J : Sections L F →L[ℂ] Sections L H) (hJ : Acts J (fun _ ↦ F.subtypeL))
    (f : Sections L F) : J (R f) = Z (J f) := by
  apply Lp.ext
  filter_upwards [hJ (R f), hR f, hZ (J f), hJ f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  exact he x _

set_option maxHeartbeats 600000 in
private lemma lifted_phase {M : L → H →L[ℂ] H} {Z : EndSec L H}
    {m : L → F →L[ℂ] F} {R : EndSec L F} (hZ : Acts Z M) (hR : Acts R m)
    (he : ∀ x (g : F), (m x g : H) = M x g)
    {p : L → H} (hm : ∀ x g, ∀ᵐ ω ∂μ, M x g ω = p x ω * g ω)
    (u : X → ℂ) (U : F →L[ℂ] H) (hu : ∀ f, ∀ᵐ ω ∂μ, U f ω = u ω * (f : H) ω)
    (V : Sections L F →L[ℂ] Sections L H) (hV : Acts V (fun _ ↦ U)) :
    V ∘L R = Z ∘L V := by
  have he' (x : L) (f : F) : U (m x f) = M x (U f) := by
    apply Lp.ext
    filter_upwards [hu (m x f), hu f, hm x (U f), hm x f] with ω h₁ h₂ h₃ h₄
    rw [h₁, h₃, he, h₄, h₂]
    ring
  apply ContinuousLinearMap.ext
  intro f
  change V (R f) = Z (V f)
  apply Lp.ext
  filter_upwards [hV (R f), hR f, hZ (V f), hV f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, he']

set_option maxHeartbeats 800000 in
lemma lifted_phase_adjoint [CompleteSpace F] {M : L → H →L[ℂ] H}
    {Z Z' : EndSec L H} {m : L → F →L[ℂ] F} {R R' : EndSec L F}
    (hZ : Acts Z' M) (hR : Acts R' m) (he : ∀ x (g : F), (m x g : H) = M x g)
    {p : L → H} (hm : ∀ x g, ∀ᵐ ω ∂μ, M x g ω = p x ω * g ω)
    (hZ' : adj Z = Z') (hR' : adj R = R')
    (u : X → ℂ) (U : F →L[ℂ] H) (hu : ∀ f, ∀ᵐ ω ∂μ, U f ω = u ω * (f : H) ω)
    (V : Sections L F →L[ℂ] Sections L H) (hV : Acts V (fun _ ↦ U))
    (g : Sections L H) : adj V (Z g) = R (adj V g) := by
  have h := lifted_phase hZ hR he hm u U hu V hV
  rw [← hZ', ← hR'] at h
  have e := congrArg (fun W : Sections L F →L[ℂ] Sections L H => adj W) h
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at e
  exact congrArg (fun W : Sections L H →L[ℂ] Sections L F => W g) e.symm

end KiwiLean.R403.Transfer.Action.Invariant
