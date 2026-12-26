import KiwiLean.S0003.BallChartCost
import KiwiLean.S0003.BallChartImage
import KiwiLean.S0003.BallPhysicalCap
/-! Genuine physical-scale chart, including the exact power multiplying
the real local squared-test mass.  A manifold comparison may consume this
on each of its coordinate targets, without forcing a global extension to
vanish or assuming a zero outer trace. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_physical_chart_cost (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (F:H→ℝ) (sm:ContDiff ℝ 1 F) (a:H) (e:sphere (0:H) 1)
    {ρ s L ε:ℝ} (rp:0<ρ) (sp:0≤s) (l50:50≤L) (ep:0<ε) (e1:ε≤1)
    (dom:∀x∈(closedBall a ρ ∪ closedBall (a+s • (e:H)) ρ),1≤F x) :
    ρ^β*((β:ℝ)*μ.toSphere.real univ)*(1+twoBallGain (Module.finrank ℝ H)*min (s/ρ) 1)*(1-ε) ≤
      (∫x in twoChart a (a+s • (e:H)) (2*(ρ*L)),‖fderiv ℝ F x‖^2 ∂μ) +
      ((β:ℝ)*50^β*ρ^β/(ε*(ρ*L)^(β+2)))*(∫x in twoChart a (a+s • (e:H)) (2*(ρ*L)),(F x)^2 ∂μ) :=by
  let B:=twoChart (0:H) ((s/ρ) • (e:H)) (2*L)
  let U:=twoChart a (a+s • (e:H)) (2*(ρ*L))
  have bm:MeasurableSet B:=measurableSet_closedBall.union measurableSet_closedBall
  have zz:Differentiable ℝ F:=sm.differentiable one_ne_zero
  have sg:ContDiff ℝ 1 (pullToUnit F a ρ):=sm.comp (contDiff_const.add (contDiff_const.smul contDiff_id))
  have hh:=actual_local_two_ball_energy μ β bp dim (pullToUnit F a ρ) (fderiv ℝ (pullToUnit F a ρ))
    (fun x=>(sg.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
    (sg.continuous_fderiv one_ne_zero) e (div_nonneg sp rp.le) l50 ep e1
    (fun z hz=>dom _ (physical_two_ball_image a (e:H) rp hz))
  have di:ρ*(s/ρ)=s:=by field_simp
  have ei:physicalImage a ρ B=U:=by
    change (fun x:H=>a+ρ • x) '' (_ ∪ _) = _
    rw [Set.image_union]
    change physicalImage a ρ (closedBall (0:H) (2*L)) ∪
      physicalImage a ρ (closedBall ((s/ρ) • (e:H)) (2*L))=U
    rw [physicalImage_closedBall a 0 rp,physicalImage_closedBall a _ rp]
    simp only [U,twoChart,smul_zero,add_zero,smul_smul,di]
    rw [show ρ*(2*L)=2*(ρ*L) by ring]
  have en:=physical_set_energy μ β dim F zz a rp B bm
  rw [ei] at en
  have mm:(∫x in B,(pullToUnit F a ρ x)^2 ∂μ)=(ρ^(β+2))⁻¹*(∫y in U,(F y)^2 ∂μ):=by
    simpa only [ei,dim,pullToUnit] using physical_set_integral μ a rp B bm (fun x=>(F x)^2)
  change _ ≤ (∫x in B,‖fderiv ℝ (pullToUnit F a ρ) x‖^2 ∂μ) +
    ((β:ℝ)*50^β/ε/L^(β+2))*(∫x in B,(pullToUnit F a ρ x)^2 ∂μ) at hh
  have scaled:=mul_le_mul_of_nonneg_left hh (pow_nonneg rp.le β)
  rw [mul_add (ρ^β) (∫x in B,‖fderiv ℝ (pullToUnit F a ρ) x‖^2 ∂μ) _,←en,mm] at scaled
  change _ ≤ (∫x in U,‖fderiv ℝ F x‖^2 ∂μ) + _*(∫x in U,(F x)^2 ∂μ)
  convert scaled using 1
  · ring
  · rw [mul_pow]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- Absorb the actual local squared test using whatever physical Poincaré
and chart distortion constants the manifold provides. -/
theorem actual_chart_poincare_floor (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (F:H→ℝ) (sm:ContDiff ℝ 1 F) (a:H) (e:sphere (0:H) 1)
    {ρ s L ε E Λ P:ℝ} (rp:0<ρ) (sp:0≤s) (l50:50≤L) (ep:0<ε) (e1:ε≤1)
    (dom:∀x∈(closedBall a ρ ∪ closedBall (a+s • (e:H)) ρ),1≤F x)
    (eng:(∫x in twoChart a (a+s • (e:H)) (2*(ρ*L)),‖fderiv ℝ F x‖^2 ∂μ)≤Λ*E)
    (poin:(∫x in twoChart a (a+s • (e:H)) (2*(ρ*L)),(F x)^2 ∂μ)≤P*E)
    (den:0<Λ+((β:ℝ)*50^β*ρ^β/(ε*(ρ*L)^(β+2)))*P) :
    (ρ^β*((β:ℝ)*μ.toSphere.real univ)*(1+twoBallGain (Module.finrank ℝ H)*min (s/ρ) 1)*(1-ε))/
      (Λ+((β:ℝ)*50^β*ρ^β/(ε*(ρ*L)^(β+2)))*P) ≤ E :=by
  have l0:0<L:=by linarith
  have c0:0≤((β:ℝ)*50^β*ρ^β/(ε*(ρ*L)^(β+2))):=by positivity
  apply (div_le_iff₀ den).mpr
  have h:=actual_physical_chart_cost μ β bp dim F sm a e rp sp l50 ep e1 dom
  exact h.trans ((add_le_add eng (mul_le_mul_of_nonneg_left poin c0)).trans_eq (by ring))

#print axioms actual_physical_chart_cost
#print axioms actual_chart_poincare_floor
end KiwiLean.S0003
