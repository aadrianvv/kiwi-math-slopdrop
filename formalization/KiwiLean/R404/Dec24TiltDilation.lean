import KiwiLean.R404.Dec24ContinuousTiltLaw
/-! Exact joint scaling law for the full initial state and its signed
snapshot, not just for the separate marginals. Physically dilating the
plane at tilt c^(3/4) t gives back the law at tilt t. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory GPSPlane GPSQuad GPSMarks KiwiLean.R398.Arm TopologicalSpace
open scoped ENNReal Topology
def rescaleMesh (c:Factor)(x:Mesh):Mesh:=(⟨c.val*x.1.val,mul_pos c.2 x.1.2⟩,x.2)
theorem rescale_linearWindow (c:Factor)(t:ℝ):Tendsto (rescaleMesh c) (linearWindow t) (linearWindow (c.val^(3/4:ℝ)*t)) := by
  apply tendsto_inf.mpr
  refine ⟨tendsto_comap_iff.mpr ((radius_in_linearWindow t).const_mul_atTop c.2),tendsto_comap_iff.mpr ?_⟩
  apply ((raw_in_linearWindow t).const_mul (c.val^(3/4:ℝ))).congr
  intro x
  change _=((x.2:ℝ)-1/2)*(c.val*x.1.val)^(3/4:ℝ)
  rw [Real.mul_rpow c.2.le x.1.2.le]
  dsimp only [rawNormalized];ring
variable [MetrizableSpace Bound]
local instance rcMetric : MetricSpace Bound := metrizableSpaceMetric Bound
local instance rcNative : SecondCountableTopology State:=(quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
theorem coupled_tilt_dilation {Q:ℝ→ProbabilityMeasure (Bound×State)}
    (weak:∀ t,Tendsto (fun x:Mesh=>(markPair critical x.2).map (mixedEncode x.1.val x.1.property)) (linearWindow t) (𝓝 (Q t)))
    (c:Factor)(t:ℝ) : (Q (c.val^(3/4:ℝ)*t)).map (mixedDilation c)=Q t := by
  have act:Continuous (mixedDilation c):=
    ((continuous_dilateBound_fixed c).comp continuous_fst).prodMk ((continuous_dilate.comp (continuous_const.prodMk continuous_id)).comp continuous_snd)
  have old:=(weak (c.val^(3/4:ℝ)*t)).comp (rescale_linearWindow c t)
  have pushed:=((ProbabilityMeasure.continuous_map act).tendsto _).comp old
  apply tendsto_nhds_unique _ (weak t)
  apply pushed.congr
  intro x
  apply Subtype.ext
  exact (mixed_coupled_dilation c x.1.2 (markPair critical x.2)).map_eq
#print axioms rescale_linearWindow
#print axioms coupled_tilt_dilation
end KiwiLean.R404.Triangular.DiskThreshold
