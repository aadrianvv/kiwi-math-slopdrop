import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
import KiwiLean.R404.Dec23GPSSignedWindowCore
import KiwiLean.R404.Dec23GPSShiftedGridKeep
import KiwiLean.R404.Dec23SignedSnapshotClock
/-! Fixed snapshots of the real mesh process and its important-site truncation,
as random variables of the original iid uniform labels. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real Metric MeasureTheory GPSMarks GPSLocal
open scoped ENNReal Topology

def snapshotScale (R:ℝ):ℝ:=max 1 R
theorem snapshotScale_pos (R:ℝ):0<snapshotScale R:=zero_lt_one.trans_le (le_max_left _ _)
theorem snapshotScale_eventually:∀ᶠ R:ℝ in atTop,snapshotScale R=R:=
  (eventually_ge_atTop (1:ℝ)).mono fun _ e=>max_eq_right e

def snapshotFull (t R:ℝ)(m:Marks):State:=
  encode (snapshotScale R) (snapshotScale_pos R) (process (snapshotRate R) (snapshotRate_nonneg R) m t)
def snapshotCut (t e R:ℝ)(shift:ℝ→ℂ)(m:Marks):State:=
  encode (snapshotScale R) (snapshotScale_pos R)
    (signedCut (snapshotRate R) (snapshotRate_nonneg R) (Absolute.shiftedKeep e R (shift e)) m t)

theorem measurable_snapshotFull (t R:ℝ):Measurable (snapshotFull t R):=
  (continuous_encode _ _).measurable.comp (measurePreserving_configuration _).measurable

theorem measurable_snapshotCut (t e R:ℝ)(shift:ℝ→ℂ):Measurable (snapshotCut t e R shift):=by
  apply (continuous_encode _ _).measurable.comp
  apply Measurable.of_eval
  intro i
  have B:Measurable (fun m:Marks=>(splitField m).1):=measurable_fst.comp physical_split_field.measurable
  have S:MeasurableSet {m:Marks|i∈Absolute.shiftedKeep e R (shift e) (splitField m).1}:=
    (Absolute.shiftedKeep_measurable e R (shift e) i).preimage B
  exact Measurable.ite S ((measurable_pi_apply i).comp (measurePreserving_configuration _).measurable)
    ((measurable_pi_apply i).comp B)

def markProbability : ProbabilityMeasure Marks:=⟨markLaw,inferInstance⟩
def signedMeshStateLaw (t R:ℝ):ProbabilityMeasure State:=
  meshStateLaw (⟨snapshotScale R,snapshotScale_pos R⟩,nearCriticalProbability t R)

theorem snapshot_full_law {t:ℝ}(sign:t=1 ∨ t= -1):
    ∀ᶠ R:ℝ in atTop,markProbability.map (snapshotFull t R)=signedMeshStateLaw t R:=by
  filter_upwards [physical_snapshots_exact] with R trueLaw
  apply Subtype.ext
  change markLaw.map (fun m=>encode _ _ (process _ _ m t))=(siteLaw (nearCriticalProbability t R)).map _
  rw [←(trueLaw t sign).map_eq,Measure.map_map (continuous_encode _ _).measurable (trueLaw t sign).measurable]
  rfl

#print axioms measurable_snapshotCut
#print axioms snapshot_full_law
end KiwiLean.R404.Triangular.GPSPlane