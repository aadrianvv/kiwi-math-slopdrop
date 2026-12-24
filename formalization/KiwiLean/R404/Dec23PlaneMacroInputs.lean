import KiwiLean.R404.Dec23PlaneSnapshotInput
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set Filter Real Metric MeasureTheory RecordCross ArmMenger PhysicalArm Pivotal RectPivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology
theorem plane_macro_inputs {ι σ State:Type*} [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State}(E:ShortcutCompactQuadStateEncoding D)(law:ℝ→ProbabilityMeasure State)
    (clock:ℝ→ℝ)(gps:GPSWeakStateLimitInput E law clock){c₄ c:ℝ}
    (cal:Tendsto (fun r:ℝ=>clock r*r^(5/4:ℝ)) atTop (𝓝 c₄))(arc:ShortcutArcStraightening PhysicalPlane)
    (paper:CriticalPaperLimits centerDisk)(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    {z:ι→PhysicalPlane}{o:ι}{lam:ℝ}(f:σ→NearCriticalMultipointPath z o lam):
    Nonempty (ShortcutWeakMacroInputs D (law (2*c₄*lam)) f):=by
  apply plane_macro_at_one_signed_state E _ arc paper hc disk f
  intro j
  exact gps (f j).p _ (f j).eventually_probability_interior ((f j).tendsto_gpsPhysicalTime cal)

#print axioms plane_macro_inputs
end KiwiLean.R404.Triangular.PlaneFusion
