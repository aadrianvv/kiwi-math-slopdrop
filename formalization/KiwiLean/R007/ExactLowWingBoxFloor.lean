import KiwiLean.R007.ExactTwoAreaLowCoordinates
import KiwiLean.R007.ExactAreaTailUnderCuts
/-! Genuine event-level union bound: a positive fraction of the
all-cuts mass gives two bounded INDIVIDUAL low charges, despite
conditioning. The sign orientation is reflected using the exact
unconditioned Gibbs symmetry only. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set Temperature
open scoped ENNReal Topology
def centeredRaw (M:ℝ)(p:0<M)(d:ℕ)(v:ℕ):ℝ:=
  ((v:ℝ)-chargeMean 1 (@rawRates d M p 0))/(M*sqrt M)
def lowWingBox {M:ℝ}(p:0<M)(d:ℕ)(R:ℝ):Set EarlyWingMark:=
  {z|0≤z.1 ∧ |centeredRaw M p d z.2.1|≤R ∧ |centeredRaw M p d z.2.2|≤R}
theorem low_wing_box_meas {M:ℝ}(p:0<M)(d:ℕ)(R:ℝ):MeasurableSet (lowWingBox p d R):=by
  let c:=centeredRaw M p d
  have cm:Measurable c:=measurable_of_countable _
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le (continuous_abs.measurable.comp (cm.comp (measurable_fst.comp measurable_snd))) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp (cm.comp (measurable_snd.comp measurable_snd))) measurable_const))
theorem low_wing_box_floor {M R X:ℝ}(p:0<M)(big:1≤M)(xp:0≤X){d:ℕ}(lp:0<d)(small:(d:ℝ)≤M)
    (ar:(pairLaw (boltzTilt M p) d).real (event d∩{v|R < |normalizedArea M d v|})≤1/4*signPrice p d)
    (tr:(pairLaw (boltzTilt M p) d).real (event d∩{v|X<rdgap d v/(2*M)/sqrt ((d:ℝ)+1)})≤1/4*signPrice p d):
    signPrice p d/2≤(earlyLaw (boltzTilt M p) lp).real (lowWingBox p d (R+4*X)):=by
  let Q:=pairLaw (boltzTilt M p) d;let E:=event d
  let A:=E∩{v|R < |normalizedArea M d v|};let T:=E∩{v|X<rdgap d v/(2*M)/sqrt ((d:ℝ)+1)}
  let B:=lowWingBox p d (R+4*X)
  let F:=fun v:ArrayPair d=>earlyTriple lp (Prod.swap v)
  have incl:E⊆ F ⁻¹' B∪(A∪T):=by
    intro v hv
    by_cases aa:R < |normalizedArea M d v|
    · exact Or.inr (.inl ⟨hv,aa⟩)
    by_cases tt:X<rdgap d v/(2*M)/sqrt ((d:ℝ)+1)
    · exact Or.inr (.inr ⟨hv,tt⟩)
    have W:=centered_wings_of_two_caps p big xp small v hv (le_of_not_gt aa) (le_of_not_gt tt)
    exact Or.inl ⟨(sign_reflect_tolerance lp v).mp hv,W.2,W.1⟩
  have S:MeasurePreserving Prod.swap Q Q:=Measure.measurePreserving_swap
  have mp:MeasurePreserving F Q (earlyLaw (boltzTilt M p) lp):=
    (show MeasurePreserving (earlyTriple lp) Q (earlyLaw (boltzTilt M p) lp) from
      ⟨measurable_of_countable _,rfl⟩).comp S
  have bm:MeasurableSet B:=low_wing_box_meas .. 
  have Bval:Q.real (F ⁻¹' B)=(earlyLaw (boltzTilt M p) lp).real B:=congrArg ENNReal.toReal (mp.measure_preimage bm.nullMeasurableSet)
  have H:Q.real E≤Q.real (F ⁻¹' B)+(Q.real A+Q.real T):=(measureReal_mono (μ:=Q) incl).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw[Bval] at H
  change signPrice p d≤_+(Q.real A+Q.real T) at H
  change Q.real A≤_ at ar;change Q.real T≤_ at tr
  change _≤(earlyLaw (boltzTilt M p) lp).real B
  linarith
#print axioms low_wing_box_floor
end KiwiLean.R007.BlockFourier.MacroBridge
