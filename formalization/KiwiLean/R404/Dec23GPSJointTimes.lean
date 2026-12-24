import KiwiLean.R404.Dec23GPSMovingTime
/-! The two simultaneous ordinary quad times required for the signed area
do NOT require a decorated marked scaling limit or any independence. One
ordinary J1 trajectory law determines their joint weak distribution. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
namespace KiwiLean.R404.CofinalJ1
variable {State Traj:Type*}
  [PseudoMetricSpace State] [SecondCountableTopology State] [MeasurableSpace State] [OpensMeasurableSpace State]
  [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
  {enc:∀R:ℝ,0<R→Bias→ProbabilityMeasure State}{law:ℝ→ProbabilityMeasure State}{time:ℝ→Bias→ℝ}

theorem GPSCofinalTrajectoryInput.ordinary_joint_times
    (raw:GPSCofinalTrajectoryInput (Traj:=Traj) enc law time)
    (R:ℕ→ℝ)(rp:∀n,0<R n)(grow:Tendsto R atTop atTop)
    {t u:ℕ→ℝ}{a b:ℝ}(ta:Tendsto t atTop (𝓝 a))(ub:Tendsto u atTop (𝓝 b)):
    Tendsto (fun n=>(raw.mesh (R n) (rp n)).map (fun x=>(raw.eval x (t n),raw.eval x (u n))))
      atTop (𝓝 (raw.limit.map (fun x=>(raw.eval x a,raw.eval x b)))):=by
  let f:=fun n (x:Traj)=>(raw.eval x (t n),raw.eval x (u n))
  let F:=fun x:Traj=>(raw.eval x a,raw.eval x b)
  let good:=fun (v:ℝ)(y:Traj)=>ContinuousAt (raw.eval y) v ∧ ContinuousAt (raw.eval y) (v-1) ∧ ContinuousAt (raw.eval y) (v+1)
  have ga (v:ℝ):∀ᵐ y ∂(raw.limit:Measure Traj),good v y:=by
    filter_upwards [raw.continuousAt v,raw.continuousAt (v-1),raw.continuousAt (v+1)] with y h h₁ h₂
    exact ⟨h,h₁,h₂⟩
  let bad: Set Traj := {y|¬(good a y ∧ good b y)}
  have null:(raw.limit:Measure Traj) bad=0:=ae_iff.mp ((ga a).and (ga b))
  apply tendsto_probabilityMeasure_of_varying_map (raw.trajectoryWeak R rp grow) f F
    (fun n=>⟨(raw.measurable_eval (t n)).prodMk (raw.measurable_eval (u n)),rfl⟩)
    ⟨(raw.measurable_eval a).prodMk (raw.measurable_eval b),rfl⟩ bad null
  intro k x y incr conv ok
  have gy:good a y ∧ good b y:=not_not.mp ok
  have single {s:ℕ→ℝ}{v:ℝ}(toV:Tendsto s atTop (𝓝 v))(atV:good v y):
      Tendsto (fun n=>raw.eval (x n) (s (k n))) atTop (𝓝 (raw.eval y v)):=by
    obtain ⟨clk,near⟩:=raw.align_window v y atV.2.1 atV.2.2 x conv
    exact tendsto_varying_gps_absolute_clock (fun n=>raw.eval (x n)) (raw.eval y) clk (toV.comp incr) atV.1 near
  exact (single ta gy.1).prodMk_nhds (single ub gy.2)

#print axioms GPSCofinalTrajectoryInput.ordinary_joint_times
end KiwiLean.R404.CofinalJ1
end
