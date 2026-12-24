import KiwiLean.R404.Dec24GPSActualCenteredCovariance

/-! The second moment is the genuine mean squared error, not a sum
of proxy covariances premised on independent samples. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal BigOperators Classical

def occupiedBit {α : Type*} (E : Set α) (w : α) : ℝ := E.indicator (fun _=>1) w

private theorem bit_mul {α : Type*} (A B : Set α) (v : α) :
    occupiedBit A v*occupiedBit B v=occupiedBit (A∩B) v := by
  by_cases a:v∈A <;> by_cases b:v∈B <;> simp [occupiedBit,a,b]

private theorem bit_L1 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {A : Set α} (me : MeasurableSet A) : Integrable (occupiedBit A) μ := (integrable_const _).indicator me

private theorem bit_mean {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A : Set α} (me : MeasurableSet A) : (∫v,occupiedBit A v ∂μ)=μ.real A := by
  unfold occupiedBit
  rw [integral_indicator me,setIntegral_const,smul_eq_mul,mul_one]

namespace AreaProbe
variable {c : ℝ} {U : Set Site}

def resid (P : AreaProbe c U) (v : Config) := occupiedBit P.particle v-P.weight*occupiedBit P.boxHit v
def kernel (P Q : AreaProbe c U) :=
    let μ:=siteLaw critical
    μ.real (P.particle∩Q.particle)-P.weight*μ.real (P.boxHit∩Q.particle)-
      Q.weight*μ.real (P.particle∩Q.boxHit)+P.weight*Q.weight*μ.real (P.boxHit∩Q.boxHit)

theorem measurable_particle (P : AreaProbe c U) : MeasurableSet P.particle := by
  rw [show P.particle=shiftConfig P.center ⁻¹' occupiedSites (translatedRegion P.center U) {P.offset} from
    spatial_wired_occupied _ _ _]
  exact ((measurePreserving_shiftConfig critical _).measurable (occupiedSites_measurable P.dom.1 _))

theorem measurable_boxHit (P : AreaProbe c U) : MeasurableSet P.boxHit := by
  rw [show P.boxHit=shiftConfig P.center ⁻¹' reach (translatedRegion P.center U) (100*P.scale) from
    spatial_wired_coarse _ _ _]
  exact ((measurePreserving_shiftConfig critical _).measurable (reach_measurable P.dom.1 _))

private theorem prod_expand (P Q : AreaProbe c U) (w : Config) :
    P.resid w*Q.resid w=occupiedBit (P.particle∩Q.particle) w-
      P.weight*occupiedBit (P.boxHit∩Q.particle) w-Q.weight*occupiedBit (P.particle∩Q.boxHit) w+
      (P.weight*Q.weight)*occupiedBit (P.boxHit∩Q.boxHit) w := by
  simp only [resid,←bit_mul]
  ring

theorem residual_product_L1 (P Q : AreaProbe c U) :
    Integrable (fun w=>P.resid w*Q.resid w) (siteLaw critical) := by
  let μ:=siteLaw critical
  simp_rw [prod_expand]
  exact (((bit_L1 μ (P.measurable_particle.inter Q.measurable_particle)).sub
     ((bit_L1 μ (P.measurable_boxHit.inter Q.measurable_particle)).const_mul _)).sub
     ((bit_L1 μ (P.measurable_particle.inter Q.measurable_boxHit)).const_mul _)).add
     ((bit_L1 μ (P.measurable_boxHit.inter Q.measurable_boxHit)).const_mul _)

theorem residual_product_mean (P Q : AreaProbe c U) : (∫w,P.resid w*Q.resid w ∂(siteLaw critical))=P.kernel Q := by
  let μ:=siteLaw critical
  simp_rw [prod_expand]
  have F:=bit_L1 μ (P.measurable_particle.inter Q.measurable_particle)
  have H:=(bit_L1 μ (P.measurable_boxHit.inter Q.measurable_particle)).const_mul P.weight
  have K:=(bit_L1 μ (P.measurable_particle.inter Q.measurable_boxHit)).const_mul Q.weight
  have D:=(bit_L1 μ (P.measurable_boxHit.inter Q.measurable_boxHit)).const_mul (P.weight*Q.weight)
  let f := occupiedBit (P.particle∩Q.particle)
  let h := fun x=>P.weight*occupiedBit (P.boxHit∩Q.particle) x
  let k := fun x=>Q.weight*occupiedBit (P.particle∩Q.boxHit) x
  let d := fun x=>P.weight*Q.weight*occupiedBit (P.boxHit∩Q.boxHit) x
  change (∫ w,((f-h)-k) w+d w ∂μ)=_
  rw [integral_add ((F.sub H).sub K) D]
  change ((∫ w,(f-h) w-k w ∂μ)+(∫ w,d w ∂μ))=_
  rw [integral_sub (F.sub H) K]
  change (∫ w,f w-h w ∂μ)-(∫ w,k w ∂μ)+(∫ w,d w ∂μ)=_
  rw [integral_sub F H]
  dsimp only [f,h,k,d]
  rw [
    integral_const_mul,integral_const_mul,integral_const_mul,
    bit_mean μ (P.measurable_particle.inter Q.measurable_particle),
    bit_mean μ (P.measurable_boxHit.inter Q.measurable_particle),
    bit_mean μ (P.measurable_particle.inter Q.measurable_boxHit),
    bit_mean μ (P.measurable_boxHit.inter Q.measurable_boxHit)]
  rfl

theorem near_kernel_upper (P Q : AreaProbe c U) :
    P.kernel Q≤(siteLaw critical).real (P.particle∩Q.particle)+P.weight*Q.weight*(siteLaw critical).real (P.boxHit∩Q.boxHit) := by
  have hx:0≤P.weight*(siteLaw critical).real (P.boxHit∩Q.particle):=mul_nonneg measureReal_nonneg measureReal_nonneg
  have hy:0≤Q.weight*(siteLaw critical).real (P.particle∩Q.boxHit):=mul_nonneg measureReal_nonneg measureReal_nonneg
  unfold kernel;linarith only [hx,hy]

end AreaProbe
#print axioms AreaProbe.residual_product_mean
#print axioms AreaProbe.near_kernel_upper
end KiwiLean.R404.GPSOccupation
end
