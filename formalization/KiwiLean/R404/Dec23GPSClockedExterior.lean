import KiwiLean.R404.Dec23GPSStationPortmanteau
import KiwiLean.R404.Dec23GPSSharpRate
import KiwiLean.R404.Dec23GPSCofinalCutoffs
/-! Genuine physical signed clock and the native closed-set crossing
readout. The all-parameter exterior estimate requires one weak limiting
state at a single negative time whose probability of the one axial
station is < 1%; no uniformity across times and no marked/time-path
convergence is used in this implication. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad GPSMarks Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem radius_clock_budget {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a)):
    ∀ᶠ n:ℕ in atTop,0<((n:ℝ)^2*f n)⁻¹ ∧ ((n:ℝ)^2*f n)⁻¹*(n:ℝ)^(3/4:ℝ)≤2/a := by
  filter_upwards [(sharp.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_nhds (half_lt_self ap)),
    eventually_gt_atTop (0:ℕ)] with n raw hp
  have np:0<(n:ℝ):=by exact_mod_cast hp
  change a/2 < f n*(n:ℝ)^(5/4:ℝ) at raw
  have p1:=Real.rpow_pos_of_pos np (5/4:ℝ)
  have fpos:0<f n:=pos_of_mul_pos_left ((half_pos ap).trans raw) p1.le
  have d:0<(n:ℝ)^2*f n:=mul_pos (sq_pos_of_pos np) fpos
  refine ⟨inv_pos.mpr d,?_⟩
  have both:(n:ℝ)^(5/4:ℝ)*(n:ℝ)^(3/4:ℝ)=(n:ℝ)^2 := by rw [←Real.rpow_add np];norm_num
  have inv:((n:ℝ)^2*f n)⁻¹*(n:ℝ)^(3/4:ℝ)=1/(f n*(n:ℝ)^(5/4:ℝ)):=by
    field_simp [d.ne',fpos.ne',p1.ne',np.ne'];nlinarith only [both]
  rw [inv];apply (div_le_div_iff₀ (mul_pos fpos p1) ap).mpr;linarith only [raw]

theorem exterior_from_one_negative_state {f:ℝ→ℝ}{a:ℝ}(ap:0<a)
    (sharp:Tendsto (fun R:ℝ=>f R*R^(5/4:ℝ)) atTop (𝓝 a))
    {t:ℝ}(tn:t<0){ν:ProbabilityMeasure State}
    (law:Tendsto meshStateLaw (approaching (fun R:ℝ=>(R^2*f R)⁻¹) t) (𝓝 ν))
    (rare:(ν:Measure State) stationEvent<ENNReal.ofReal (1/100:ℝ)) : OffCriticalCrossingDecay := by
  let r (R:ℝ):=(R^2*f R)⁻¹
  let q (n:ℕ):=biasAt (max (r (stationR n).val) 0) (le_max_right _ _) t
  have near: (fun n:ℕ=>(stationR n).val)=ᶠ[atTop] (fun n:ℕ=>(n:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact max_eq_left (by exact_mod_cast hn)
  have Rinf:Tendsto (fun n:ℕ=>(stationR n).val) atTop atTop:=tendsto_natCast_atTop_atTop.congr' near.symm
  have L:=radius_clock_budget ap sharp
  have hp:0<(-t)/a:=div_pos (neg_pos.mpr tn) ap
  apply exterior_from_one_weak_station q hp _ _ rare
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

#print axioms radius_clock_budget
#print axioms exterior_from_one_negative_state
end KiwiLean.R404.Triangular.GPSPlane