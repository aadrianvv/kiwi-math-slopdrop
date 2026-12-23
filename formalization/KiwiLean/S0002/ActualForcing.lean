import KiwiLean.S0002.CircleWeights
import KiwiLean.S0002.ActualKinetic

/-! Uniform integrated first-variation reduction for every genuine competitor.
Only squared position/velocity displacement and round excess are lost. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Spectral Pullback MeasureTheory
open scoped InnerProductSpace Interval

def Triple.lin (T : Triple) (c : RoundSpeedLoop E) (t : ℝ) :=
  fderiv ℝ fEuclidean (T.ePos t) (c.curve t-T.ePos t)-
  fderiv ℝ fEuclidean (T.eVel t) (deriv c.curve t-T.eVel t)

theorem projected_first_on_loop : ∃ B : ℝ,0≤B ∧ ∀T : Triple,∀c : RoundSpeedLoop E,
    |(∫ t in (0:ℝ)..period,T.lin c t)-(∫ t in (0:ℝ)..period,T.cCoord c.curve t*forcing T.A t)|≤
      B*((∫ t in (0:ℝ)..period,‖c.curve t-T.ePos t‖^2)+
        period*(c.speed^2-1)+(∫ t in (0:ℝ)..period,‖deriv c.curve t-T.eVel t‖^2)) := by
  obtain ⟨B,b0,ub⟩ := uniform_projected_weights
  refine ⟨B,b0,?_⟩
  intro T c
  let a := T.aCoord c.curve
  let b := T.bCoord c.curve
  let n := T.cCoord c.curve
  let X (t : ℝ) := ‖c.curve t-T.ePos t‖^2
  let Y (t : ℝ) := ‖deriv c.curve t-T.eVel t‖^2
  let δ := c.speed^2-1
  let J (t : ℝ) := a t*(T.U t-T.V t-deriv T.R t)-deriv b t*(T.V t+T.D t)
  have P : 0≤period := by positivity
  have ss := round_speed_ge_one c
  have d0 : 0≤δ := by dsimp [δ];nlinarith only [ss,sq_nonneg (c.speed-1)]
  obtain ⟨ha,hb,hc⟩ := T.coords_ac c
  obtain ⟨pa,pb,pc⟩ := T.coords_period c
  obtain ⟨pu,pv,pz,pd,pr,ps⟩ := T.weights_regular
  obtain ⟨dP,rP,sP⟩ := T.weights_period
  have id := projected_linear_identity T.U T.V T.D T.R T.A T.S a b n pu pv pz pd pr ps ha hb hc pa pb pc dP rP sP
  have eq : (∫ t in (0:ℝ)..period,T.lin c t)=(∫ t in (0:ℝ)..period,n t*forcing T.A t)+∫ t in (0:ℝ)..period,J t := by
    apply Eq.trans _ id
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le P]
    filter_upwards [c.speed_ae] with t ht
    have nz : deriv c.curve t≠0 := by intro h;rw [h,norm_zero] at ht;exact c.pos.ne ht
    exact T.linearTerm_eq _ _ t (differentiableAt_of_deriv_ne_zero nz).hasDerivAt
  have bnd : ∀ᵐ t ∂dμ,‖J t‖≤B*(X t+δ+Y t) := by
    filter_upwards [c.speed_ae] with t ht
    have nz : deriv c.curve t≠0 := by intro h;rw [h,norm_zero] at ht;exact c.pos.ne ht
    have E := orbit_unit _ _ T.e_unit T.g_unit T.eg t
    have R := sphere_radial_coordinate (e:=T.ePos t) (u:=c.curve t) E.1 (c.unit t)
    have G := sphere_tangential_deriv (u:=c.curve) (du:=deriv c.curve) (e:=T.ePos) (de:=T.eVel)
      (differentiableAt_of_deriv_ne_zero nz).hasDerivAt (deriv_point _ _ t) (deriv_velocity _ _ t) E.2
    change a t= -(X t)/2 at R
    change 2*(deriv b t+a t)=‖deriv c.curve t‖^2-1-Y t at G
    rw [ht,add_comm (deriv b t)] at G
    have q := projected_error_bound (s:=c.speed) (sq_nonneg ‖c.curve t-T.ePos t‖)
      (sq_nonneg ‖deriv c.curve t-T.eVel t‖) (by linarith only [R] : 2*a t= -X t) G (ub T t).1 (ub T t).2
    rw [Real.norm_eq_abs]
    apply q.trans
    rw [abs_of_nonneg d0];apply mul_le_mul_of_nonneg_left _ b0
    linarith only [d0,sq_nonneg ‖deriv c.curve t-T.eVel t‖]
  have xi : IntervalIntegrable X volume 0 period := ((c.ac.continuousOn.sub
    (show Continuous T.ePos by unfold Triple.ePos orbitPoint; fun_prop).continuousOn).norm.pow 2).intervalIntegrable
  obtain ⟨_,yi⟩ := round_velocity_integrable c T.e T.g T.e_unit T.g_unit T.eg
  have ci : IntervalIntegrable (fun _ : ℝ ↦ δ) volume 0 period := intervalIntegrable_const
  have ji : IntervalIntegrable (fun t ↦ B*(X t+δ+Y t)) volume 0 period := ((xi.add ci).add yi).const_mul B
  have absbd := intervalIntegral.norm_integral_le_of_norm_le (a:=(0:ℝ)) (b:=period) P
    ((ae_restrict_iff' measurableSet_Ioc).mp bnd) ji
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,intervalIntegral.integral_add (xi.add ci) yi,
    intervalIntegral.integral_add xi ci,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at absbd
  rw [eq,add_sub_cancel_left]
  exact absbd

#print axioms projected_first_on_loop
end
end KiwiLean.S0002.PhysicalFourier
