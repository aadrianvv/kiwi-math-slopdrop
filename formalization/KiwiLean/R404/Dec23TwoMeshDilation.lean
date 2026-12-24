import KiwiLean.R404.Dec23GPSPhysicalDilation
import KiwiLean.R404.Dec23DilationLawCore
/-! Simultaneous spatial rescaling on two genuinely dependent mesh
observations. The probability law of the pair of configurations is
arbitrary and can change with the mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
local instance dilationStateSecondCountable : SecondCountableTopology State:=(GPSQuad.quad_state_compact_metric (X:=Plane)).2.2
def encodeTwo (R:ℝ)(rp:0<R)(w:Config×Config):State×State:=(encode R rp w.1,encode R rp w.2)
theorem continuous_encodeTwo (R:ℝ)(rp:0<R):Continuous (encodeTwo R rp):=
  ((continuous_encode _ _).comp continuous_fst).prodMk ((continuous_encode _ _).comp continuous_snd)
def dilateTwo (c:Factor)(x:State×State):State×State:=(dilate c x.1,dilate c x.2)
theorem continuous_dilateTwo:Continuous (fun z:Factor×(State×State)=>dilateTwo z.1 z.2):=
  DiskRounding.double_action dilate continuous_dilate
theorem dilateTwo_one (x:State×State):dilateTwo ⟨1,zero_lt_one⟩ x=x:=by
  have clear (v:State):dilate ⟨1,zero_lt_one⟩ v=v:=by
    apply GPSHereditary.State.ext_crossed
    ext q
    change GPSQuad.pullQuad (scaleHomeo ⟨1,zero_lt_one⟩) q∈v.crossed ↔ q∈v.crossed
    have H:(scaleHomeo ⟨1,zero_lt_one⟩).trans q.chart=q.chart:=by
      apply Homeomorph.ext
      intro y
      change q.chart ((1:ℝ) • y)=q.chart y
      rw [one_smul]
    cases q with | mk ch l r w lr hw =>
      change (scaleHomeo ⟨1,zero_lt_one⟩).trans ch=ch at H
      simp only [GPSQuad.pullQuad,H]
  exact Prod.ext (clear x.1) (clear x.2)
theorem coupled_dilation (c:Factor)(R:ℝ)(rp:0<R)(p:ProbabilityMeasure (Config×Config)):
    MeasurePreserving (dilateTwo c) ((p.map (encodeTwo (c.val*R) (mul_pos c.property rp))):Measure (State×State))
      ((p.map (encodeTwo R rp)):Measure (State×State)):=by
  have ms:Measurable (dilateTwo c):=(continuous_dilateTwo.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨ms,?_⟩
  change ((p:Measure (Config×Config)).map _).map (dilateTwo c)=(p:Measure (Config×Config)).map _
  rw [Measure.map_map ms (continuous_encodeTwo _ _).measurable]
  apply congrArg (fun f:Config×Config→State×State=>(p:Measure (Config×Config)).map f)
  funext w
  exact Prod.ext (dilate_encode c rp w.1) (dilate_encode c rp w.2)

theorem rounding_two_observations {m:ProbabilityMeasure (State×State)}(R:ℕ→ℝ)(rp:∀i,0<R i)(xs:ℕ→Factor)
    (small:Tendsto xs atTop (𝓝 ⟨1,zero_lt_one⟩))(p:ℕ→ProbabilityMeasure (Config×Config))
    (near:Tendsto (fun n=>(p n).map (encodeTwo ((xs n).val*R n) (mul_pos (xs n).property (rp n)))) atTop (𝓝 m)):
    Tendsto (fun n=>(p n).map (encodeTwo (R n) (rp n))) atTop (𝓝 m):=
  DiskRounding.weak_unit_action dilateTwo continuous_dilateTwo dilateTwo_one small
    (fun n=>(p n).map (encodeTwo ((xs n).val*R n) (mul_pos (xs n).property (rp n))))
    (fun n=>(p n).map (encodeTwo (R n) (rp n))) m near (fun n=>coupled_dilation _ _ _ (p n))

#print axioms coupled_dilation
#print axioms rounding_two_observations
end KiwiLean.R404.Triangular.GPSPlane