import KiwiLean.R404.Dec23PlaneMacroInputs
import KiwiLean.R404.Dec23PlaneDiskCauchy
/-! Full original unrestricted signed all-k connection scaling from ordinary
weak GPS states, deterministic planar straightening, and critical powers.
No marked cluster ensemble, signed microsite ratios or volume priors. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set Filter Real Metric MeasureTheory RecordCross ArmMenger PhysicalArm Pivotal RectPivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem unrestricted_signed_point_law {ι σ State:Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ]
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State}(E:ShortcutCompactQuadStateEncoding D)(law:ℝ→ProbabilityMeasure State)
    (clock:ℝ→ℝ)(gps:GPSWeakStateLimitInput E law clock){c₄ c:ℝ}
    (cal:Tendsto (fun r:ℝ=>clock r*r^(5/4:ℝ)) atTop (𝓝 c₄))(arc:ShortcutArcStraightening PhysicalPlane)
    (paper:CriticalPaperLimits centerDisk)(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    {z:ι→PhysicalPlane}{o:ι}{lam:ℝ}(f:σ→NearCriticalMultipointPath z o lam)
    {r:ℝ}(rp:0<r)(separation:Pairwise fun i j=>4*r<dist (z i) (z j)):
    ∃A:ℝ,∀j,Tendsto (fun R:ℝ=>R^(armExponent*(Fintype.card ι:ℝ))*(siteLaw ((f j).p R)).real (pointLinks ((f j).points R) o))
      atTop (𝓝 A):=by
  obtain ⟨b,hb,C,q,T,C0,qp,q1,T1,micro,ord⟩:=true_common_ports f paper hc disk r rp
  have sep:Pairwise fun i j=>4*b<dist (z i) (z j):=fun _ _ h=>
    (mul_le_mul_of_nonneg_left hb.2 (by norm_num:0≤(4:ℝ))).trans_lt (separation h)
  obtain ⟨W⟩:=plane_macro_inputs E law clock gps cal arc paper hc disk f
  exact unrestricted_mass_from_ordinary_disk_laws f hb.1 hc C0 sep qp q1 T1 micro ord (plane_law_of_weak_state W hb.1 sep)

#print axioms unrestricted_signed_point_law
end KiwiLean.R404.Triangular.PlaneFusion
