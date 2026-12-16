import KiwiLean.R403LiftedCuts
import KiwiLean.R403NormalPacketTrace
import KiwiLean.R403TranslationPlane
import KiwiLean.R403Realization

/-! # Lifting the stationary projection into the relative algebra

The same lifted twisted translations implement the shifted spectral
cuts and the stationary multiplier integral. Their commutation with
the packet generators follows from the actual Koopman translations
and the orbit kernel.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer.Action

open Trace

variable {E X I L : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [FiniteDimensional ℝ L] {a : Action E μ} {k : Kernel E X} {K : Set E} {ρ : Measure E}
    [ρ.IsAddHaarMeasure] {γ : ℝ}

local notation "H" => Lp ℂ 2 μ

set_option maxHeartbeats 2600000 in
theorem Realization.normal_lifts [SeparableSpace H] {M B : E → H →L[ℂ] H}
    {P : Set E → H →L[ℂ] H} (d : a.Realization k K ρ B M P γ)
    (normal : I → E) {t : L →L[ℝ] E} {F : Submodule ℂ H} [CompleteSpace F] {v : F}
    (D : PacketData a F v ((2 * π) • t)) (s : D.toTracePackets.system.Seeds)
    (inv : ∀ f : F, ∀ h : I, ∀ᵐ ω ∂μ, (f : H) (a.τ (normal h) ω) = (f : H) ω)
    (res : ∀ y : E, ∃ h : I, y - t (t.adjoint y) = normal h) (p : E) :
    Nonempty (LiftedCuts P t s.frame.ideal) ∧
      ∃ R : EndSec L H, Acts R (fun x => M (p+t x)) ∧ IsStarProjection R ∧
        R ∈ D.toTracePackets.alg := by
  choose Y hY using Slab.TranslationPlane.lifted_translations d.formula t
  choose Z hZ using fun y => Acts.const L (B y)
  have hc (i : ℕ) (y : E) : Commute (D.toTracePackets.X i) (Y y) ∧
      Commute (star (D.toTracePackets.X i)) (Y y) :=
    D.twist_translation_family normal inv y res (hY y) i
  have hint (f : H) : StronglyMeasurable (fun x => M (p+t x) f) :=
    ((d.continuous.comp (continuous_const.add t.continuous)).clm_apply
      continuous_const).stronglyMeasurable
  obtain ⟨R,hR⟩ := lift_projections (Q := fun x => M (p+t x))
    (fun x => d.projection _) hint
  have hrp := hR.projection (fun x => d.projection _)
  refine ⟨PacketSystem.lifted_cuts s d.projections d.moments hY hc,R,hR,hrp,
    PacketSystem.projection_mem hrp.isSelfAdjoint (fun _ _ h => hR.commute_scalar h) ?_⟩
  intro i
  exact d.formula.commute_plane p t hR hY hZ (fun y => (hc i y).1)
    (fun y => D.twist_multiplier (fun ω => k.k ω y) (d.multiplier y) (hZ y) i)

end KiwiLean.R403.Transfer.Action
