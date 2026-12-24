import KiwiLean.R403ActualRelativeSeeds
import KiwiLean.R403ConditionalInvariants

/-! # Restricting the packet algebra to a subgroup of translations

A line of normal invariance need not contain the residual of every
ambient translation. It suffices to check this on the tangent group
and, separately, on that line. The scalar spectral measures push
forward by the adjoint, so no new spectral theorem is required.
-/

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

open Transfer Transfer.Action Trace

variable {E G L X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [FiniteDimensional ℝ G]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [FiniteDimensional ℝ L] [MeasurableSpace X] {μ : Measure X}

theorem HasMoments.pullback {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : Set E → H →L[ℂ] H} {T : E → H →L[ℂ] H}
    (ht : HasMoments P T) (k : G →L[ℝ] E) :
    HasMoments (fun B => P (k.adjoint ⁻¹' B)) (fun y => T (k y)) := by
  intro x
  obtain ⟨σ,hs,hσ,h⟩ := ht x
  refine ⟨σ.map k.adjoint,inferInstance,?_,?_⟩
  · intro B hb
    rw [Measure.map_apply k.adjoint.continuous.measurable hb]
    exact hσ _ (k.adjoint.continuous.measurable hb)
  intro y
  rw [← h, charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simp [ContinuousLinearMap.adjoint_inner_left]

namespace Transfer.Action.PacketData

local notation "H" => Lp ℂ 2 μ

variable {a : Action E μ} {n : ℝ →L[ℝ] E} {t : L →L[ℝ] E}

local notation "F" => normalSpace a (n : ℝ → E) 0

set_option maxHeartbeats 2200000 in
omit [BorelSpace E] [BorelSpace G] [MeasurableSpace G] [FiniteDimensional ℝ G] in
theorem subgroup_lifts {v : F} (D : PacketData a F v ((2 * π) • t))
    (k : G →L[ℝ] E) (u : L →L[ℝ] G)
    (pair : ∀ s y, inner ℝ (t s) (k y) = inner ℝ (u s) y)
    (res : ∀ y, ∃ r : ℝ, k y - t (t.adjoint (k y)) = n r) :
    ∃ Y : G → EndSec L H,
      (∀ y, Acts (Y y) (twistedTranslation u (fun z => a.koopman (k z)) y)) ∧
      ∀ i y, Commute (D.toTracePackets.X i) (Y y) ∧ Commute (star (D.toTracePackets.X i)) (Y y) := by
  have inv (f : F) (z : ℝ) : ∀ᵐ ω ∂μ, (f : H) (a.τ (n z) ω) = (f : H) ω := by
    simpa [normalWeight] using (normalSpace_iff a (n : ℝ → E) 0 f).mp f.2 z
  have lifts (y : G) : ∃ Z : EndSec L H, Acts Z (twistedTranslation t a.koopman (k y)) := by
    apply Acts.lift (c := 1)
    · intro g
      have h : Continuous (fun x : L => Complex.exp (↑(inner ℝ (t x) (k y)) * Complex.I)) :=
        by fun_prop
      exact h.aestronglyMeasurable.smul
        ((a.koopman (k y)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    · refine Eventually.of_forall fun x f => ?_
      change ‖Complex.exp (↑(inner ℝ (t x) (k y)) * Complex.I) • a.koopman (k y) f‖ ≤ _
      simp [norm_smul,Complex.norm_exp,a.norm_koopman]
  choose Y hY using lifts
  refine ⟨Y,fun y => ?_,fun i y => ?_⟩
  · have he : twistedTranslation t a.koopman (k y) =
        twistedTranslation u (fun z => a.koopman (k z)) y := by
      funext s
      simp only [twistedTranslation,pair]
    rw [← he]
    exact hY y
  have h := a.twisted_lift_adjoint t _ (hY y)
  rw [← map_neg] at h
  exact ⟨D.twist_translation_forward_family (n : ℝ → E) inv _ (res y) (hY y) i,
    (D.twist_translation_forward_family (n : ℝ → E) inv _ (res (-y)) h i).star_left⟩

end Transfer.Action.PacketData
end KiwiLean.R403
