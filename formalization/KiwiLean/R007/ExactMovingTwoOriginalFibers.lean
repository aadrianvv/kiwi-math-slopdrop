import KiwiLean.R007.ExactMovingProbeWall
import KiwiLean.R007.ExactTwoAreaRecordLaw
import KiwiLean.R007.ExactTruePairAreaMarks
/-! Genuine two original partition pins, with a vector of deterministic
thresholds varying along the early arrays and two Durfee sides. Even
the selected Borel event is allowed to change with the sample size. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.RankedIncoming
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology
theorem moving_two_original_fibers {a:ℝ}(p:0<a)(ab:a<SideCLT.b)(x y:RankedIncoming a)
    {i j:ℕ}(F G:ℝ→RecordSpace i)(H J:ℝ→RecordSpace j)(fc:Continuous F)(gc:Continuous G)(hc:Continuous H)(jc:Continuous J)
    {E:Type*}[MetricSpace E][SecondCountableTopology E][MeasurableSpace E][BorelSpace E]
    (d:ℕ→E)(b:E)(db:Tendsto d atTop (𝓝 b))(mark:(RecordSpace i×RecordSpace j)×E→ℝ)(mcont:Continuous mark)
    (null:(((x.seq p ab).gaussianRecord F G).prod ((y.seq p ab).gaussianRecord H J)) {z|mark (z,b)=0}=0):
    let X:=x.seq p ab;let Y:=y.seq p ab
    let V:=(X.gaussianRecord F G).prod (Y.gaussianRecord H J)
    let T:=fun k=>Prod.map (X.physicalRecord F G k) (Y.physicalRecord H J k)
    Tendsto (fun k=>SideCLT.originalScale k^2*((X.law k).prod (Y.law k)).real
      (((lateFiber (w:=x.w k) k (x.low k))×ˢ(lateFiber (w:=y.w k) k (y.low k)))∩{z|0≤mark (T k z,d k)}))
      atTop (𝓝 (areaDensity (areaCoeff a SideCLT.b) X.ξ*areaDensity (areaCoeff a SideCLT.b) Y.ξ*
        V.real {z|0≤mark (z,b)})):=by
  intro X Y V T
  let W:=fun k=>(X.originalConditional k).prod (Y.originalConditional k)
  have f(k):Measurable (T k):=measurable_of_countable _
  let ν:ProbabilityMeasure (RecordSpace i×RecordSpace j):=⟨V,inferInstanceAs (IsProbabilityMeasure ((X.gaussianRecord F G).prod (Y.gaussianRecord H J)))⟩
  let A (k:ℕ) : ProbabilityMeasure (RecordSpace i×RecordSpace j) :=
    ⟨(W k).map (T k),(Measure.isProbabilityMeasure_map_iff (μ:=W k) (f k).aemeasurable).mpr
      (inferInstanceAs (IsProbabilityMeasure ((X.originalConditional k).prod (Y.originalConditional k))))⟩
  have weak:Tendsto A atTop (𝓝 ν):=by
    have V':=(X.pair_record_limit Y SideCLT.temperature_large F G H J fc gc hc jc).tendsto
    simpa only [Measure.map_id] using V'
  have Crec:=moving_probe_wall A ν weak d b db mark mcont null
  have B(k):MeasurableSet {z:RecordSpace i×RecordSpace j|0≤mark (z,d k)}:=
    measurableSet_le measurable_const (mcont.measurable.comp (measurable_id.prodMk measurable_const))
  have B'(k):MeasurableSet {z|0≤mark (T k z,d k)}:=(f k) (B k)
  have Hk(k):(A k).toMeasure.real {z:RecordSpace i×RecordSpace j|0≤mark (z,d k)}=(W k).real {z|0≤mark (T k z,d k)}:=by
    change ((W k).map (T k)).real _=_;unfold Measure.real;rw [Measure.map_apply (f k) (B k)];rfl
  simp only [Hk] at Crec
  apply ((((X.modal_unmarked SideCLT.temperature_large).mul (Y.modal_unmarked SideCLT.temperature_large)).mul Crec)).congr'
  filter_upwards [x.pin_eventually p ab,y.pin_eventually p ab,X.eventually_feasible SideCLT.temperature_large,Y.eventually_feasible SideCLT.temperature_large] with k xk yk hx hy
  rw [xk,yk]
  have fee:=two_atom_price (X.law k) (Y.law k) (X.pin k) (Y.pin k) _ (B' k)
  have z:=congrArg ENNReal.toReal fee
  simp only [ENNReal.toReal_mul] at z
  dsimp only[W];rw [AreaMarkSequence.originalConditional,ite_eq_right hx,AreaMarkSequence.originalConditional,ite_eq_right hy]
  unfold Measure.real
  change _=(SideCLT.temperature k*sqrt (SideCLT.temperature k))^2*(((X.law k).prod (Y.law k)) ((X.pin k ×ˢ Y.pin k) ∩ {v|0≤mark (T k v,d k)})).toReal
  rw[z]
  ring
#print axioms moving_two_original_fibers
end KiwiLean.R007.BlockFourier.MacroBridge.RankedIncoming
