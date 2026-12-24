import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
import KiwiLean.R404.Dec23GPSNativeEncoding
import KiwiLean.R404.Dec23GPSCofinalTrajectory

/-! Composition with original (verbatim) weak-state and mesh-law definitions. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane

theorem native_law_eq (R : ℝ) (rp : 0 < R) (p : GPSMarks.Bias) :
    nativeEncoding.probabilityLaw R rp p = meshStateLaw (⟨R,rp⟩,p) := by
  apply Subtype.ext
  change (siteLaw p).map (fun w => if h : 0 < R then encode R h w else encode 1 zero_lt_one w) =
    (siteLaw p).map (encode R rp)
  simp only [dite_eq_left rp]

/-- A common physical weak state for all times, proved from the positive
joint crossing tests alone and a cofinally positive arbitrary clock. -/
theorem native_state_from_crossings {fourArm : ℝ → ℝ} {d : Set (GPSQuad.Quad Plane)}
    (hd : Dense d) (pos : ∀ᶠ R in atTop, 0 < gpsFourArmClock fourArm R)
    (raw : positiveQuadInput d (gpsFourArmClock fourArm)) :
    ∃ law : ℝ → ProbabilityMeasure State, GPSWeakStateLimitInput nativeEncoding law fourArm := by
  obtain ⟨law,hl⟩ := state_law_from_positive_crossings pos hd raw
  refine ⟨law,fun p time inside t R hr inf => ?_⟩
  simp_rw [native_law_eq]
  exact (hl time).comp (GPSMarks.tendsto_approaching hr (fun n => p (R n)) inf (t.comp inf) (inf.eventually inside))

#print axioms native_law_eq
#print axioms native_state_from_crossings
end KiwiLean.R404.Triangular.GPSPlane
