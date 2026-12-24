import KiwiLean.R403LineBandPair
import KiwiLean.R403Transverse
import KiwiLean.R403Stable

/-! # A one-character block from the actual line packet frame

Apply the row estimate to one phase- and frequency-localized
column of the line system. The central propagation and the
right-hand single-character lift are the two analytic inputs.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer.Action.PacketData

open Trace

variable {E L X F₀ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [FiniteDimensional ℝ L] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    {a : Action E μ} {n : ℝ →L[ℝ] E} {t : L →L[ℝ] E}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

local notation "H" => Lp ℂ 2 μ
local notation "F" => normalSpace a (n : ℝ → E) 0

set_option maxHeartbeats 3200000 in
theorem line_block [SeparableSpace H]
    {W : PacketSystem L F₀ H} (s : W.system.Seeds)
    {v : F} (D : PacketData a F v ((2 * π) • t)) (b : D.toTracePackets.system.Seeds)
    (hi : ∀ x y, inner ℝ (t x) (t y) = inner ℝ x y)
    (hn : ∀ x y, inner ℝ (n x) (n y) = inner ℝ x y)
    (hz : ∀ r x, inner ℝ (n r) (t x) = 0)
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman)
    {g : ℝ} {B : Set L} (hb : IsCompact B) {Q Z V : EndSec L H}
    (ha : Acts Q (fun x => P (translatedBand n.adjoint t.adjoint g B x)))
    (hq : IsStarProjection Q) (hQ : Q ∈ W.alg)
    (hl : W.system.TransverseLift D.toTracePackets.system Z)
    (hZ : IsStarProjection Z) (hZ' : Z ∈ W.alg)
    (hd : V ∈ D.toTracePackets.system.stable b D.toTracePackets.additive)
    (hV : V ∈ W.alg) :
    Q * V * Z ∈ s.frame.ideal.comp := by
  obtain ⟨A,u,hA,hn',he⟩ := D.line_band_pair hi hn hz hp ht hb ha hq
  obtain ⟨d,hprop⟩ := (ColumnSystem.mem_stable b D.toTracePackets.additive).mp hd
  exact PacketSystem.transverse_compact s b hl (operator_norm_le_one hZ) hprop hA hn'
    he hq.isIdempotentElem.eq (operator_norm_le_one hq)
    (W.alg.mul_mem (W.alg.mul_mem hQ hV) hZ')

end KiwiLean.R403.Transfer.Action.PacketData
