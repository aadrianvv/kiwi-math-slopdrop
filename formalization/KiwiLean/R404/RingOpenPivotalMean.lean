import KiwiLean.R404.RingLiteralOpenMass
import KiwiLean.R404.RingOpenAxialSquare
import KiwiLean.R404.Dec23SquareAmplitudeFromGPS
/-! Exact discrete mean in an open axial rhombus of the actual GPS annulus. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set Filter MeasureTheory ProbabilityTheory GPSBump KiwiLean.R398.Arm Clock
open scoped ENNReal NNReal Topology BigOperators Classical
def rawOpenMass (b R:ℝ)(w:Config):ℝ:=
 (((pivots (faceSites R) (atomScale R) (mesh R) (fun x=>important x R) w:FiniteMeasure ℂ):Measure ℂ)).real (axialOpen b)
def rawOpenLaw (b R:ℝ):Measure ℝ:=(siteLaw critical).map (rawOpenMass b R)
def openMean (b R:ℝ):ℝ:=(∑x∈openSitesAt (b*R),prob x R)/(R^2*fourArm R)
theorem rawOpenMass_measurable (b R:ℝ):Measurable (rawOpenMass b R):=by
 have form: rawOpenMass b R = fun w=>(atomScale R).val * ∑i∈faceSites R,(important i R).indicator
    (fun _=>(axialOpen b).indicator (fun _=>(1:ℝ)) (mesh R i)) w:=by
   funext w
   exact literal_set_mass (axialOpen_open b).measurableSet _ _ _ _ _
 rw [form]
 exact measurable_const.mul (Finset.measurable_sum _ (fun i hi=>measurable_const.indicator (measurable_important hi)))
theorem openSite_rad_lt {b R:ℝ} (bp:0<b)(rp:0<R){x:Site}(hx:x∈openSitesAt (b*R)):
    (siteRadius x:ℝ)<b*R:=by
 have h:axial (R⁻¹ • center x)<b:=(openSitesAt_mem bp rp x).mp hx
 rwa [axial_smul (inv_nonneg.mpr rp.le),axial_center,←div_eq_inv_mul,div_lt_iff₀ rp] at h
theorem mean_of_literal_open {b R:ℝ}(bp:0<b)(small:b<1/8)(big:2≤R):
    (∫x,x ∂rawOpenLaw b R)=openMean b R:=by
 have rp:0<R:=by linarith
 have sub:openSitesAt (b*R)⊆faceSites R:=by
   intro x hx
   have q:=openSite_rad_lt bp rp hx
   have t:2*b<1/2:=by linarith
   have deep:euclideanRadius x<R/2:=by nlinarith only [euclideanRadius_le_two_siteRadius x,q,mul_lt_mul_of_pos_right t rp]
   simpa only [faceSites,ite_eq_left big,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using deep
 have las:∑x∈faceSites R,prob x R*(axialOpen b).indicator (fun _=>(1:ℝ)) (mesh R x)
     =∑x∈openSitesAt (b*R),prob x R:=by
   rw [←Finset.sum_subset sub (fun x _ hx=>(show prob x R*(axialOpen b).indicator (fun _=>(1:ℝ)) (mesh R x)=0 by
     rw [indicator_of_notMem (fun h=>hx ((openSitesAt_mem bp rp x).mpr h)),mul_zero]))]
   exact Finset.sum_congr rfl fun x hx=>by rw [indicator_of_mem ((openSitesAt_mem bp rp x).mp hx),mul_one]
 change (∫x, id x ∂(siteLaw critical).map (rawOpenMass b R))=openMean b R
 rw [integral_map (rawOpenMass_measurable b R).aemeasurable aestronglyMeasurable_id]
 change (∫w,((pivots (faceSites R) (atomScale R) (mesh R) (fun x=>important x R) w:FiniteMeasure ℂ):Measure ℂ).real (axialOpen b) ∂(siteLaw critical))=_
 rw [expected_set_mass (siteLaw critical) (axialOpen_open b).measurableSet _ _ _ _ (fun _ hi=>measurable_important hi)]
 change (R^2*fourArm R)⁻¹*(∑x∈faceSites R,prob x R*(axialOpen b).indicator (fun _=>(1:ℝ)) (mesh R x))=_
 rw [las, openMean,div_eq_inv_mul]
#print axioms mean_of_literal_open
end KiwiLean.R404.Triangular.PivotalTest
