import KiwiLean.R404.Dec23TwoMovingDiskStates
import KiwiLean.R404.Dec23VolumeRadius
/-! Genuine ranked cardinality scale, with no bias parametrization.
The positive patch at m=0 is immaterial on every cofinal integer size
sequence. The displayed bias is definitionally the ranked leadingArgument. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Real MeasureTheory Metric GPSMarks GPSPlane RecordCross KiwiLean.R398.Arm
open scoped ENNReal Topology
def safeRadius (n:ℕ):ℝ:=volumeRadius (max 1 n)
theorem safe_pos (n:ℕ):0<safeRadius n:=volumeRadius_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
theorem safe_grows:Tendsto safeRadius atTop atTop:=
  volumeRadius_tendsto.comp (tendsto_atTop_mono (fun n=>le_max_right 1 n) tendsto_id)
theorem safe_power {n:ℕ}(np:0<n):(safeRadius n)^(3/4:ℝ)=(n:ℝ)^(36/91:ℝ):=by
  rw [safeRadius,max_eq_right np,volumeRadius,←Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num [volumeExponent]
variable {T:Type*}[PseudoMetricSpace T][MeasurableSpace T][OpensMeasurableSpace T]
theorem critical_moving_state_at_cardinality {U:ℝ→Set Site}{C d t:ℝ}
    (J:IntegerPathPrior (fun n=>Clock.weight (U n)) T) (ds:Clock.DiskInput U C d)
    (m:ℕ→ℕ) (mg:Tendsto m atTop atTop) (p:ℕ→Bias)
    (ranked:Tendsto (fun n=>((p n:ℝ)-1/2)*(m n:ℝ)^(36/91:ℝ)) atTop (𝓝 t)):
    Tendsto (fun i=>pairOfStates (safeRadius (m i)) (safe_pos _) critical (p i)) atTop (𝓝 (J.jointLaw (t*d))):=by
  apply critical_moving_state_at_disk_mask J ds _ _ (safe_grows.comp mg) p
  apply ranked.congr'
  filter_upwards [mg.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,safe_power hn]
#print axioms critical_moving_state_at_cardinality
end KiwiLean.R404.Triangular.DiskThreshold