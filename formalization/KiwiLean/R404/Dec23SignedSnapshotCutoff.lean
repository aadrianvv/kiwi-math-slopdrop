import KiwiLean.R404.Dec23GPSOriginalWeakWindow
import KiwiLean.R404.Dec23SignedSnapshotMeasurability
import KiwiLean.R404.Dec23SignedSampleCoupling
/-! Strengthening the single-coordinate estimate: ANY measurable companion
computed on the same original independent labels is retained unchanged.
In particular the joint critical/signed snapshot has no larger cutoff
bill. There is no independent recoupling of critical and signed fields. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real Metric MeasureTheory GPSMarks GPSLocal GPSQuad
open scoped ENNReal Topology

private theorem scale_identical {r s:ℝ}{rp:0<r}{sp:0<s}(eq:r=s):encode r rp=encode s sp:=by
  cases eq;rfl

theorem snapshot_one_time_error {D:ℝ→Set Site}{B:ℝ}{N:ℕ}(disks:PhysicalArm.DiskMasks D B)
    (mixed:UnmarkedMixedFour D N){t:ℝ}(sign:t=1 ∨ t= -1)(shift:ℝ→ℂ)
    (drift:∀e>0,‖shift e‖≤e/128){δ η:ℝ}(dp:0<δ)(ep:0<η):
    ∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R:ℝ in atTop,
      markLaw.real {m|δ<dist (snapshotFull t R m) (snapshotCut t e R shift m)}≤η:=by
  have B:=signed_window_of_mixed_disks disks mixed testFamily testFamily_dense dp
    (T:=1) (M:=4) (by norm_num) (by norm_num) snapshotRate_nonneg snapshot_rate_bound shift drift η ep
  have tmem:t∈Icc (-(1:ℝ)) 1:=by rcases sign with rfl|rfl <;> norm_num
  filter_upwards [B] with e good
  filter_upwards [good,snapshotScale_eventually,eventually_gt_atTop (0:ℝ)] with R hR eq rp
  apply (measureReal_mono (μ:=markLaw) ?_ (measure_ne_top _ _)).trans (hR rp)
  intro m bad
  refine ⟨t,tmem,?_⟩
  change δ<dist (encode _ _ _) (encode _ _ _) at bad
  rw [scale_identical (sp:=rp) eq] at bad
  exact bad.le

theorem snapshot_joint_cutoff {Y:Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    (x:ℝ→Marks→Y)(mx:∀R,Measurable (x R))
    {D:ℝ→Set Site}{B:ℝ}{N:ℕ}(disks:PhysicalArm.DiskMasks D B)(mixed:UnmarkedMixedFour D N)
    {t:ℝ}(sign:t=1 ∨ t= -1)(shift:ℝ→ℂ)(drift:∀e>0,‖shift e‖≤e/128)
    {δ:ℝ}(dp:0<δ):∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R:ℝ in atTop,GPSCutoff.CoupledWithin
       (markProbability.map (fun m=>(x R m,snapshotFull t R m)))
       (markProbability.map (fun m=>(x R m,snapshotCut t e R shift m))) δ:=by
  filter_upwards [snapshot_one_time_error disks mixed sign shift drift dp dp] with e hc
  filter_upwards [hc] with R clos
  apply GPSCutoff.coupled_map_of_sample markProbability ((mx R).prodMk (measurable_snapshotFull t R))
    ((mx R).prodMk (measurable_snapshotCut t e R shift)) dp.le
  change markLaw.real {m|δ<dist (x R m,snapshotFull t R m) (x R m,snapshotCut t e R shift m)}≤δ
  simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0≤dist _ _)] using clos

#print axioms snapshot_one_time_error
#print axioms snapshot_joint_cutoff
end KiwiLean.R404.Triangular.GPSPlane