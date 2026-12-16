import KiwiLean.R403Koopman

/-!
# R403: adjoints of the twisted translations

A lift of a twisted translation has adjoint given pointwise by the
opposite translation. Thus commutation with all forward translations
simultaneously gives commutation for the adjoint intertwiner as well.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer.Action

open Trace

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    (a : Action E μ) (t : L →L[ℝ] E)

local notation "H" => Lp ℂ 2 μ

omit [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] in
lemma twisted_adjoint (y : E) (x : L) :
    ContinuousLinearMap.adjoint (twistedTranslation t a.koopman y x) =
      twistedTranslation t a.koopman (-y) x := by
  change ContinuousLinearMap.adjoint (wave (t x) y • a.koopman y) =
    wave (t x) (-y) • a.koopman (-y)
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
    a.adjoint_koopman, StationaryFormula.wave_neg]
  rfl

theorem twisted_lift_adjoint (y : E) {Y : EndSec L H}
    (hY : Acts Y (twistedTranslation t a.koopman y)) :
    Acts (star Y) (twistedTranslation t a.koopman (-y)) := by
  obtain ⟨Z,hZ⟩ : ∃ Z : EndSec L H, Acts Z (twistedTranslation t a.koopman (-y)) := by
    apply Acts.lift (c := 1)
    · intro g
      have h : Continuous (fun x : L ↦ wave (t x) (-y)) := by unfold wave; fun_prop
      exact h.aestronglyMeasurable.smul
        ((a.koopman (-y)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    · refine Eventually.of_forall fun x f ↦ ?_
      change ‖wave (t x) (-y) • a.koopman (-y) f‖ ≤ _
      rw [norm_smul, StationaryFormula.norm_wave, a.norm_koopman]
  have he : star Y = Z := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro g
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hY f,hZ g] with x hx hz
    rw [hx, hz, ← a.twisted_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact he.symm ▸ hZ

theorem twisted_commutation {W : EndSec L H}
    (forward : ∀ y Y, Acts Y (twistedTranslation t a.koopman y) → Commute W Y)
    (y : E) (Y : EndSec L H) (hY : Acts Y (twistedTranslation t a.koopman y)) :
    Commute W Y ∧ Commute (star W) Y :=
  ⟨forward y Y hY, (forward (-y) (star Y) (a.twisted_lift_adjoint t y hY)).star_left⟩

#print axioms twisted_lift_adjoint
#print axioms twisted_commutation

end KiwiLean.R403.Transfer.Action
