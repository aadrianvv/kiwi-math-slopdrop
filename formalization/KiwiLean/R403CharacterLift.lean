import KiwiLean.R403NormalizeTwists
import KiwiLean.R403ColumnCompression

/-! # The transverse lift on the concrete stationary probability space

F is the joint fixed space and G the fixed space for just α. Extend
a compressed F-column through the literal isometric inclusion F ⊆ G.
The only projection needed is a single β-character projection. No
pointwise decomposition of arbitrary bounded operators is used.
-/

set_option autoImplicit false

open Set Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer.Action

open Trace

local notation "adj" => ContinuousLinearMap.adjoint

variable {E X I I' I'' L : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {α : I → E} {β : I' → E} {n : I'' → E} {t : L →L[ℝ] E}

local notation "H" => Lp ℂ 2 μ
local notation "G" => normalSpace a α 0

local notation "F" => normalSpace a n 0

set_option maxHeartbeats 1800000 in
theorem lift_character_column [IsFiniteMeasure μ] [SeparableSpace H]
    (hT : ∀ f, Continuous (fun y => a.koopman y f))
    (he : F = normalSpace a (Sum.elim α β) 0)
    {v : F} (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1) (D : PacketData a F v t)
    {w : G} (hw : ∀ᵐ ω ∂μ, (w : H) ω = 1) (B : PacketData a G w t)
    {P : EndSec L H} {z : E} [CompleteSpace (normalSpace a β z)]
    (hP : Acts P (fun _ => (normalSpace a β z).starProjection))
    (hp : IsStarProjection P) (halg : P ∈ D.toTracePackets.alg) :
    D.toTracePackets.system.TransverseLift B.toTracePackets.system P := by
  have hfg : F ≤ G := by rw [he,invariants_inf]; exact inf_le_left
  let j := (F).subtypeL.codRestrict G (fun f => hfg f.2)
  have hj (f : F) : (j f : H) = f := rfl
  have vac : j v = w := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hv,hw] with ω h₁ h₂
    exact h₁.trans h₂.symm
  obtain ⟨K,hk⟩ := Acts.const L (G).subtypeL
  obtain ⟨J,hJ⟩ := Acts.const L j
  have T : PacketTests D.toTracePackets B.toTracePackets j J (TwistTest a α t K) :=
    ⟨hJ,fun _ => rfl,vac,TwistTest.paired hw,TwistTest.sample B hk,TwistTest.normalize hk⟩
  apply T.transverse hp halg
  intro C u hc hpc R Y h f
  obtain ⟨b,c,N,Z,hb,hc₀,hb',hz,hi,_,rfl,rfl⟩ := h
  exact column_compression hT he hb hc₀ hb' hk hj hJ hz hi hP D hc hpc f

#print axioms lift_character_column
end KiwiLean.R403.Transfer.Action
