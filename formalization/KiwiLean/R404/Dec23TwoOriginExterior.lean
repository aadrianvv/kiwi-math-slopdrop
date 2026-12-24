import KiwiLean.R404.Dec23StationaryRectangleThreshold
import KiwiLean.R404.Dec23GPSRareTimeExterior
/-! Genuine physical signed clock, with a threshold on two ordinary 1:2 Cartesian rectangles at the origin; stationarity and all translated test costs are derived from the genuine iid triangular mesh. No continuum rotation law is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad GPSMarks Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem seed_from_two_cartesian_negative_state {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {t:ℝ}(tn:t<0){ν:ProbabilityMeasure State}
    (law:Tendsto meshStateLaw (approaching (fun R:ℝ=>(R^2*f R)⁻¹) t) (𝓝 ν))
    (rare:originPhaseRare ν) : Nolin.NearEasySeed := by
  let r (R:ℝ):=(R^2*f R)⁻¹
  let q (n:ℕ):=biasAt (max (r (stationR n).val) 0) (le_max_right _ _) t
  have near: (fun n:ℕ=>(stationR n).val)=ᶠ[atTop] (fun n:ℕ=>(n:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact max_eq_left (by exact_mod_cast hn)
  have Rinf:Tendsto (fun n:ℕ=>(stationR n).val) atTop atTop:=tendsto_natCast_atTop_atTop.congr' near.symm
  have L:=radius_clock_budget ap sharp
  have hp:0<(-t)/a:=div_pos (neg_pos.mpr tn) ap
  apply near_seed_from_two_cartesian q hp _ _ rare
  · filter_upwards [L,near] with n ⟨rp,budget⟩ align
    have db:(critical:ℝ)-(q n:ℝ) ≤ ((-t)/2)*r n := by
      change 1/2-rawBias (max (r (stationR n).val) 0) t ≤ _
      rw [align,max_eq_left (show 0≤r (n:ℝ) from rp.le),rawBias,ite_eq_left tn]
      linarith only [Real.add_one_le_exp (r n*t)]
    have n0:=Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (3/4:ℝ)
    calc ((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ) ≤ (((-t)/2)*r n)*(n:ℝ)^(3/4:ℝ) := mul_le_mul_of_nonneg_right db n0
         _ = ((-t)/2)*(r n*(n:ℝ)^(3/4:ℝ)) := mul_assoc _ _ _
         _ ≤ ((-t)/2)*(2/a) := mul_le_mul_of_nonneg_left budget (by linarith)
         _ = _ := by ring
  · apply law.comp
    apply tendsto_approaching (fun n=>(stationR n).property) q Rinf _ (Eventually.of_forall (fun n=>rawBias_interior _ _ (le_max_right _ _)))
    apply tendsto_const_nhds.congr'
    filter_upwards [near,L] with n align ⟨rp,_⟩
    change t=signedLogTime (r (stationR n).val) (rawBias (max (r (stationR n).val) 0) t)
    rw [align,max_eq_left (show 0≤r n from rp.le),signedLogTime_rawBias rp]

theorem exterior_from_two_cartesian_negative_state {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {t:ℝ}(tn:t<0){ν:ProbabilityMeasure State}
    (law:Tendsto meshStateLaw (approaching (fun R:ℝ=>(R^2*f R)⁻¹) t) (𝓝 ν))
    (rare:originPhaseRare ν) : OffCriticalCrossingDecay :=
  Nolin.outside_decay_from_one_measured_scale (seed_from_two_cartesian_negative_state ap sharp tn law rare)

def OriginRareTime (rate:ℝ→ℝ):Prop := ∃t:ℝ,t<0 ∧ ∀ν:ProbabilityMeasure State,
  Tendsto meshStateLaw (approaching rate t) (𝓝 ν) →
  originPhaseRare ν

theorem seed_from_two_ordinary_rectangles {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {d:Set (Quad Plane)}(dense:Dense d)(quad:positiveQuadInput d (gpsFourArmClock f))
    (rare:OriginRareTime (gpsFourArmClock f)) : Nolin.NearEasySeed := by
  have pos:∀ᶠ R:ℝ in atTop,0<gpsFourArmClock f R := by
    filter_upwards [(GPSPoisson.sharp_rate ap sharp).1,eventually_gt_atTop (0:ℝ)] with R h rp
    rwa [positive_clock_eq rp]
  obtain ⟨law,hl⟩:=state_law_from_positive_crossings pos dense quad
  obtain ⟨t,tn,hRare⟩:=rare
  have weak:=hl t
  exact seed_from_two_cartesian_negative_state ap sharp tn (by rwa [←physical_approaching]) (hRare _ weak)

theorem exterior_from_two_ordinary_rectangles {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {d:Set (Quad Plane)}(dense:Dense d)(quad:positiveQuadInput d (gpsFourArmClock f))
    (rare:OriginRareTime (gpsFourArmClock f)) : OffCriticalCrossingDecay :=
  Nolin.outside_decay_from_one_measured_scale (seed_from_two_ordinary_rectangles ap sharp dense quad rare)

#print axioms seed_from_two_ordinary_rectangles
#print axioms exterior_from_two_cartesian_negative_state
#print axioms exterior_from_two_ordinary_rectangles
end KiwiLean.R404.Triangular.GPSPlane