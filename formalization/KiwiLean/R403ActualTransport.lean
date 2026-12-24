import KiwiLean.R403FibreMove
import KiwiLean.R403PacketTransport

open MeasureTheory TopologicalSpace Set
open scoped ENNReal ComplexInnerProductSpace Real
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403
namespace Transfer.Action
open Trace Cotlar

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {l : L →L[ℝ] E}
    {F : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace F] {v : F}
local notation "H" => Lp ℂ 2 μ
variable [SeparableSpace (Lp ℂ 2 μ)]

set_option maxHeartbeats 2200000 in
theorem FibreMotion.transport [CompleteSpace E] (M : FibreMotion a L F)
    (D : PacketData a F v ((2 * π) • l))
    (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1)
    (hi : ∀ x y, Inner.inner ℝ (l x) (l y) = Inner.inner ℝ x y)
    {Y : E → EndSec L H} (hm : Motion Y) (hy : ∀ y, Acts (Y y) (twistedTranslation l a.koopman y)) :
    Transport D.toTracePackets.system Y (fun y ↦ M.V (residual l y)) := by
  exact PacketSystem.split_transport (W := D.toTracePackets) (U := M.W) (V := M.V) (l := l) (Y := Y) hm M.base
    (D.tangent_mem hi hm hy) (M.factor (l := l) (Y := Y) hi hy) (fun ha ↦ M.move_pair (D := D) hv ha)

variable [BorelSpace E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 2200000 in
theorem PacketData.halfspace_stable (D : PacketData a F v ((2 * π) • l))
    (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1)
    {I : Type*} {normal : I → E}
    (levels : ∀ g : H, g ∈ F ↔ ∀ i, ∀ᵐ ω ∂μ, g (a.τ (normal i) ω) = g ω)
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f))
    (hi : ∀ x y, inner ℝ (l x) (l y) = inner ℝ x y)
    {P : Set E → H →L[ℂ] H}
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman)
    (s : D.toTracePackets.system.Seeds) {h : E →L[ℝ] ℝ} {c : ℝ} {Q : EndSec L H}
    (hq : Acts Q (fun x ↦ P (frequencyShift l {z | h z < c} x))) :
    Q ∈ D.toTracePackets.system.stable s D.toTracePackets.additive := by
  obtain ⟨M⟩ := fibre_motion (a := a) (normal := normal) (F := F) L levels hT
  obtain ⟨Y,hm,hy⟩ := a.twisted_family l hT
  have tr := M.transport D hv hi hm hy
  exact PacketSystem.transport_halfspace (W := D.toTracePackets) (P := P) (l := l) (h := h) (c := c) (Q := Q) s tr hp ht hy hq

#print axioms FibreMotion.transport
#print axioms PacketData.halfspace_stable
end Transfer.Action
end KiwiLean.R403
