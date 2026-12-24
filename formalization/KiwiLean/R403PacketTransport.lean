import Mathlib.MeasureTheory.Measure.SeparableMeasure
import KiwiLean.R403TangentMotion
import KiwiLean.R403Transport

/-!
# R403 Part II §3: genuine transport and half-space propagation

The direction translated in the invariant fibre is precisely the
residual, orthogonal to the tangent range. The tangent translation is
a left multiplier, so does not change the right coefficient algebra.
-/
open MeasureTheory TopologicalSpace Set
open scoped ENNReal ComplexInnerProductSpace Real
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403
open Trace Cotlar
namespace Trace.PacketSystem
variable {E H L F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {W : PacketSystem L F H} {V : E → EndSec L F} {Y U : E → EndSec L H}
    {l : L →L[ℝ] E}

theorem split_transport (hm : Motion Y) (hb : Motion V)
    (ht : ∀ s, Y (l s) ∈ W.alg)
    (hf : ∀ y, Y (l (l.adjoint y)) * U (Transfer.Action.residual l y) = Y y)
    (hmove : ∀ {A a}, W.Pair A a → ∀ y, W.Pair (U y ∘L A ∘L V (-y)) (U y a)) :
    Transport W.system Y (fun y ↦ V (Transfer.Action.residual l y)) := by
  let r := Transfer.Action.residual l
  refine ⟨hm,⟨?_,?_,fun _ ↦ hb.norm _,fun x ↦ (hb.cont x).comp r.continuous⟩,?_⟩
  · rw [map_zero,hb.zero]
  · intro y z
    rw [map_add,hb.add]
  · intro A a ha y z
    have hc := (hmove ha (r y)).left (scalar_multiple (ht (l.adjoint y)) z)
    have h : (z • Y (l (l.adjoint y))) * U (r y) = z • Y y := by
      rw [smul_mul_assoc,hf]
    change W.Pair ((z • Y y) ∘L A ∘L V (r (-y))) ((z • Y y) a)
    rw [map_neg,← h]
    exact hc

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
omit [CompleteSpace E] in
theorem transport_halfspace [SeparableSpace H]
    (s : W.system.Seeds) (tr : Transport W.system Y V)
    {P : Set E → H →L[ℂ] H} {T : E → H →L[ℂ] H}
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P T)
    (hy : ∀ y, Acts (Y y) (twistedTranslation l T y))
    {h : E →L[ℝ] ℝ} {c : ℝ} {Q : EndSec L H}
    (hq : Acts Q (fun x ↦ P (frequencyShift l {z | h z < c} x))) :
    Q ∈ W.system.stable s W.additive := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨hc,he⟩ := shifted_halfline hp ht hy hq
  exact ColumnSystem.halfline_stable s W.additive W.integrates W.separates
    (tr.line (backward h) c) hc he.isIdempotentElem

#print axioms split_transport
#print axioms transport_halfspace
end Trace.PacketSystem
end KiwiLean.R403

