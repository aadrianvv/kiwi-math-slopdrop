import KiwiLean.R404.Dec23GPSClockedExterior
import KiwiLean.R404.TriangularGPSLiteralTimeNormalization
/-! The limiting-state existence is already forced by the dense
positive crossing input used for the main profile. The only extra
phase data below is the mass of one explicit closed test at one
negative time; no second trajectory, calibration or exterior
prelimit estimate is supplied. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad GPSMarks Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem positive_clock_eq {R:ℝ}(rp:0<R) (f:ℝ→ℝ):
    gpsFourArmClock f R=(R^2*f R)⁻¹ := by
  rw [gpsFourArmClock,Real.rpow_neg rp.le,show R^(2:ℝ)=R^2 by norm_num,mul_inv_rev,div_eq_mul_inv]
  ring

theorem physical_approaching (f:ℝ→ℝ)(t:ℝ):
    approaching (gpsFourArmClock f) t=approaching (fun R:ℝ=>(R^2*f R)⁻¹) t := by
  unfold approaching
  have H:(fun x:Mesh=>signedLogTime (gpsFourArmClock f x.1.val) x.2.val)=
    (fun x:Mesh=>signedLogTime ((x.1.val^2*f x.1.val)⁻¹) x.2.val):=by
    funext x;rw [positive_clock_eq x.1.property]
  rw [H]

/-- At the given negative time the limiting law gives less than one
percent to this fixed true rhombus crossing. Its existence is not part
of this assumption: it will be independently constructed below. -/
def RareTime (rate:ℝ→ℝ):Prop := ∃t:ℝ,t<0 ∧ ∀ν:ProbabilityMeasure State,
  Tendsto meshStateLaw (approaching rate t) (𝓝 ν) →
  (ν:Measure State) stationEvent<ENNReal.ofReal (1/100:ℝ)

theorem exterior_from_positive_quads_at_one_rare_time {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {d:Set (Quad Plane)}(dense:Dense d)(quad:positiveQuadInput d (gpsFourArmClock f))
    (rare:RareTime (gpsFourArmClock f)) : OffCriticalCrossingDecay := by
  have pos:∀ᶠ R:ℝ in atTop,0<gpsFourArmClock f R := by
    filter_upwards [(GPSPoisson.sharp_rate ap sharp).1,eventually_gt_atTop (0:ℝ)] with R h rp
    rwa [positive_clock_eq rp]
  obtain ⟨law,hl⟩:=state_law_from_positive_crossings pos dense quad
  obtain ⟨t,tn,hRare⟩:=rare
  have weak:=hl t
  exact exterior_from_one_negative_state ap sharp tn (by rwa [←physical_approaching]) (hRare _ weak)

#print axioms physical_approaching
#print axioms exterior_from_positive_quads_at_one_rare_time
end KiwiLean.R404.Triangular.GPSPlane