import KiwiLean.R403PlanePhaseData
import KiwiLean.R403TwistedPackets
import KiwiLean.R403NormalResidual

/-! Given the bounded invariant packets produced by the actual Koopman action,
the complete dynamical input to the facet-area exchange is derived. -/

open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

open Trace

universe u v w

variable {E : Type u} {X : Type v} {L : Type w} {ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]

local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint

set_option maxHeartbeats 1600000 in
omit [BorelSpace E] [IsProbabilityMeasure μ] in
theorem PlanePhaseData.toTranslationPlane
    {a : Action E μ} {P : Set E → H →L[ℂ] H} {B : E → H →L[ℂ] H}
    {S : Slab E L ι} (d : PlanePhaseData a P S.height S.width)
    [CompleteSpace d.F]
    (D : PacketData a d.F d.v ((2 * π) • S.tangent))
    (residual : ∀ y : E, ∃ c : ℝ, y - S.tangent (S.tangent.adjoint y) = c • d.eta)
    (u : E → X → ℂ) (hB : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = u y ω * f ω) :
    Nonempty (S.TranslationPlane P B a.koopman d.F) := by
  refine ⟨{
    j := d.incl
    u := d.U
    v := d.v
    unit := d.unit
    isometry := d.isometry
    atom := d.atom
    invariant := d.invariant
    phase := d.phase
    b := D.b
    b' := D.b'
    continuous_b := D.continuous_b
    continuous_b' := D.continuous_b'
    dense_b := D.dense_b
    dense_b' := D.dense_b'
    lengths := D.lengths
    R := D.R
    acts := D.acts
    adjoint_acts := D.adjoint_acts
    X := D.twist
    translation := ?_
    multiplier := ?_
    inclusion := ?_
    phase_adjoint := ?_ }⟩
  · intro i y Y hY
    have result := D.twist_translation (fun f => (d.levels f).mp f.2) y residual hY i
    exact result
  · intro i y Z hZ
    exact D.twist_multiplier (u y) (hB y) hZ i
  · intro J hJ i g
    rw [d.incl_eq] at hJ
    exact D.twist_inclusion hJ i g
  · intro V hV i g
    have hU (f : d.F) : ∀ᵐ ω ∂μ, d.U f ω = d.u ω * (f : H) ω := by
      simpa only [d.incl_eq,Submodule.subtypeL_apply] using d.U_apply f
    exact D.twist_phase_adjoint d.u d.U hU hV i g

omit [BorelSpace E] [IsProbabilityMeasure μ] in
theorem PlanePhaseData.slab_residual
    {a : Action E μ} {P : Set E → H →L[ℂ] H}
    {f : E →L[ℝ] ℝ} {S : Slab E f.ker ι}
    (d : PlanePhaseData a P S.height S.width)
    (ht : S.tangent = f.ker.subtypeL) (hh : S.height = f ∨ S.height = -f) (y : E) :
    ∃ c : ℝ, y - S.tangent (S.tangent.adjoint y) = c • d.eta := by
  rw [ht]
  rcases hh with hh | hh
  · exact normal_residual (fun x => (d.eta_dual x).trans (congrArg (fun A : E →L[ℝ] ℝ => A x) hh)) y
  · have h (x : E) : inner ℝ x (-d.eta) = f x := by rw [inner_neg_right,d.eta_dual,hh,neg_apply,neg_neg]
    obtain ⟨c,hc⟩ := normal_residual h y
    exact ⟨-c, by simpa [smul_neg,neg_smul] using hc⟩

#print axioms PlanePhaseData.toTranslationPlane

end KiwiLean.R403.Transfer.Action
