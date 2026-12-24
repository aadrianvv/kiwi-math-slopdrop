import KiwiLean.R404.Dec24ActualLatentCritical
/-! Full unmarked critical GPS state and the native signed slice on a
single real iid label array. The limiting pair is independent of the
choice of positive cofinal real meshes and of the realization of the
critical cluster measure as a function of its *full* critical state. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open TopologicalSpace Set Filter Topology MeasureTheory GPSPlane GPSBoundary GPSQuad GPSMarks KiwiLean.R398.Arm
open scoped ENNReal
variable [MetrizableSpace Bound]
local instance mixEndMetric : MetricSpace Bound := TopologicalSpace.metrizableSpaceMetric Bound
local instance mixEndSecond : SecondCountableTopology State := (quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
omit [MetrizableSpace Bound] in
theorem mixed_labels_exact (R:ℝ)(rp:0<R)(p q:Bias) :
    ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure (Site → ℝ))
      (fun z=>(boundaryFullEncode R rp (shortcutThresholdConfig p z), encode R rp (shortcutThresholdConfig q z))) =
      (markPair p q).map (mixedEncode R rp) := by
  apply Subtype.ext
  let f := fun z:Site→ℝ=>(boundaryFullEncode R rp (shortcutThresholdConfig p z),encode R rp (shortcutThresholdConfig q z))
  have mf:Measurable f:=((continuous_boundaryFullEncode _ _).measurable.comp (measurePreserving_shortcutThresholdConfig p).measurable).prodMk
    ((continuous_encode _ _).measurable.comp (measurePreserving_shortcutThresholdConfig q).measurable)
  change shortcutUniformProduct.map f = (markLaw.map (setPair p q)).map (mixedEncode R rp)
  rw [←measurePreserving_realLabels.map_eq,Measure.map_map mf measurePreserving_realLabels.measurable,
    Measure.map_map (continuous_mixedEncode R rp).measurable (measurable_setPair p q)]
  apply congrArg (fun g : Marks→Bound×State => markLaw.map g)
  funext m
  exact Prod.ext (congrArg (boundaryFullEncode R rp) (realLabels_threshold p m)) (congrArg (encode R rp) (realLabels_threshold q m))

theorem mixed_ordinary_all_meshes {a:ℕ→ℝ}{d:ℝ} (P:BoundaryIntegerPathPrior literalSource a T)
    (dp:0<d)(sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d)) (t:ℝ) :
    ∃ Q:ProbabilityMeasure (Bound×State),∀(R:ℕ→ℝ)(rp:∀i,0<R i),Tendsto R atTop atTop →
     Tendsto (fun i=>ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩:ProbabilityMeasure (Site→ℝ))
       (fun z=>(boundaryFullEncode (R i) (rp i) (shortcutThresholdConfig critical z),
         encode (R i) (rp i) (shortcutThresholdConfig (nearCriticalProbability t (R i)) z)))) atTop (𝓝 Q) := by
  let u:=P.limit.map (fun x=>(P.eval x 0,P.eval x (t*d)))
  let p:=fun r:ℝ=>markPair critical (nearCriticalProbability t r)
  have old:Tendsto (fun r:ℝ=>literalSource.pairOf ⌊r⌋₊ critical (nearCriticalProbability t r)) atTop (𝓝 u):=by
    apply tendsto_of_seq_tendsto
    intro R big
    have zero:Tendsto (fun n=>linearTime a critical (integerRadius (R n))) atTop (𝓝 0):=
      tendsto_const_nhds.congr (fun n=>by simp [linearTime,critical])
    apply (P.pair_times (tendsto_nat_floor_atTop.comp big) zero ((disk_time sharp t).comp big)).congr'
    filter_upwards [(integerRadius_diverges.comp big).eventually (positive_of_sharp dp sharp)] with n hn
    exact P.common_marks _ _ _ hn
  obtain ⟨Q,near⟩:=PhysicalGraphLaw.mixed_record_projection (A:=Bound) (B:=State)
    (sideMatched boundOrder BoundaryTest.raw) source_functional
    (fun r:ℝ=>literalSource.two ⌊r⌋₊) (fun r:ℝ=>encodeTwo (integerRadius r) (integerRadius_pos r))
    (fun _=>literalSource.measurable_two _) (fun _=>(continuous_encodeTwo _ _).measurable)
    (fun r w=>⟨literalSource.synchronized r w.1,literalSource.synchronized r w.2⟩) p u old
  refine ⟨Q,?_⟩
  intro R rp cofin
  let cs:=fun n:ℕ=>(⟨(integerRadius (R n):ℝ)/R n,div_pos (integerRadius_pos _) (rp n)⟩:Factor)
  have lim:Tendsto cs atTop (𝓝 ⟨1,zero_lt_one⟩):=tendsto_subtype_rng.mpr (integerRadius_ratio.comp cofin)
  simp_rw [mixed_labels_exact]
  apply mixed_rounding cs lim R rp (fun n=>p (R n)) Q
  apply (near.comp cofin).congr
  intro n
  have eq:(cs n).val*R n=integerRadius (R n):=div_mul_cancel₀ _ (rp n).ne'
  have same {a b:ℝ}(e:a=b)(ha:0<a)(hb:0<b):
       (p (R n)).map (mixedEncode a ha)=(p (R n)).map (mixedEncode b hb):=by cases e;rfl
  change (p (R n)).map (mixedEncode (integerRadius (R n)) (integerRadius_pos _)) = _
  exact same eq.symm (integerRadius_pos _) (mul_pos (cs n).2 (rp n))
#print axioms mixed_labels_exact
#print axioms mixed_ordinary_all_meshes
end KiwiLean.R404.Triangular.DiskThreshold
