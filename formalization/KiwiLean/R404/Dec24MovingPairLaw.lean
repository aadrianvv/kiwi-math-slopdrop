import KiwiLean.R404.Dec24MovingRawClock
import KiwiLean.R404.Dec24PublishedLatentDisk
/-! Native full critical and signed state limits on the *two-coordinate*
filter of mesh/bias pairs. A single limiting measure therefore works for
all paths with possibly changing normalized tilt, including λ = 0. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open TopologicalSpace Set Filter Topology MeasureTheory GPSPlane GPSBoundary GPSQuad GPSMarks KiwiLean.R398.Arm
open scoped ENNReal
variable [MetrizableSpace Bound]
local instance movingPairMetric : MetricSpace Bound := TopologicalSpace.metrizableSpaceMetric Bound
local instance movingPairSecond : SecondCountableTopology State := (quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem mixed_all_roaming_meshes {a:ℕ→ℝ}{d:ℝ} (P:BoundaryIntegerPathPrior literalSource a T)
    (dp:0<d)(sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d)) (t:ℝ) :
    ∃ Q:ProbabilityMeasure (Bound×State),Tendsto
     (fun x:Mesh=>(markPair critical x.2).map (mixedEncode x.1.val x.1.property))
     (linearWindow t) (𝓝 Q) := by
  let u:=P.limit.map (fun x=>(P.eval x 0,P.eval x (t*d)))
  let law:=fun x:Mesh=>markPair critical x.2
  have raw:=radius_in_linearWindow t
  have old:Tendsto (fun x:Mesh=>literalSource.pairOf ⌊x.1.val⌋₊ critical x.2) (linearWindow t) (𝓝 u):=by
    apply tendsto_of_seq_tendsto
    intro x moving
    have big:=raw.comp moving
    have zero:Tendsto (fun n=>linearTime a critical (integerRadius (x n).1.val)) atTop (𝓝 0):=
      tendsto_const_nhds.congr (fun n=>by simp [linearTime,critical])
    apply (P.pair_times (tendsto_nat_floor_atTop.comp big) zero ((roaming_disk_time sharp t).comp moving)).congr'
    filter_upwards [(integerRadius_diverges.comp big).eventually (positive_of_sharp dp sharp)] with n hn
    exact P.common_marks _ _ _ hn
  obtain ⟨Q,near⟩:=PhysicalGraphLaw.mixed_record_projection (A:=Bound) (B:=State)
    (sideMatched boundOrder BoundaryTest.raw) source_functional
    (fun x:Mesh=>literalSource.two ⌊x.1.val⌋₊) (fun x:Mesh=>encodeTwo (integerRadius x.1.val) (integerRadius_pos x.1.val))
    (fun _=>literalSource.measurable_two _) (fun _=>(continuous_encodeTwo _ _).measurable)
    (fun x w=>⟨literalSource.synchronized x.1.val w.1,literalSource.synchronized x.1.val w.2⟩) law u old
  refine ⟨Q,?_⟩
  apply tendsto_of_seq_tendsto
  intro x moving
  let R:=fun n:ℕ=>(x n).1.val
  have rp(n:ℕ):0<R n:=(x n).1.property
  let cs:=fun n:ℕ=>(⟨(integerRadius (R n):ℝ)/R n,div_pos (integerRadius_pos _) (rp n)⟩:Factor)
  have lim:Tendsto cs atTop (𝓝 ⟨1,zero_lt_one⟩):=tendsto_subtype_rng.mpr (integerRadius_ratio.comp (raw.comp moving))
  apply mixed_rounding cs lim R rp (fun n=>law (x n)) Q
  apply (near.comp moving).congr
  intro n
  have eq:(cs n).val*R n=integerRadius (R n):=div_mul_cancel₀ _ (rp n).ne'
  have same {a b:ℝ}(e:a=b)(ha:0<a)(hb:0<b):
       (law (x n)).map (mixedEncode a ha)=(law (x n)).map (mixedEncode b hb):=by cases e;rfl
  change (law (x n)).map (mixedEncode (integerRadius (R n)) (integerRadius_pos _)) = _
  exact same eq.symm (integerRadius_pos _) (mul_pos (cs n).2 (rp n))
#print axioms mixed_all_roaming_meshes
end KiwiLean.R404.Triangular.DiskThreshold
