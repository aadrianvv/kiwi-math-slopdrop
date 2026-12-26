import KiwiLean.S0003.StarTrialGradient
import KiwiLean.S0003.StarRayEnergy
/-! Genuine one-ray energy of the smooth competitor, including the radial
Jacobian and the kernel integration all the way to infinity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Filter Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem star_weighted_charge (β:ℕ) (bp:0<β) {R r:ℝ} (rp:0<r) (R0:0<R)
    (g c:ℝ):r^(β+1)*((c*((β:ℝ)*(R/r)^(β-1)/r^2))^2*(g^2+R^2))/2=
      c^2*starRayEnergyDensity (β:ℝ) R g r:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bp.ne'
  unfold starRayEnergyDensity
  have E:2*((n+1:ℕ):ℝ)=((n*2+2:ℕ):ℝ):=by push_cast;ring
  have D:2*((n+1:ℕ):ℝ)-2=((n*2:ℕ):ℝ):=by push_cast;ring
  have G:-((n+1:ℕ):ℝ)-1 = -((n+2:ℕ):ℝ):=by push_cast;ring
  rw [D,E,G,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_neg rp.le,Real.rpow_natCast]
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,div_pow,pow_add,pow_mul,pow_one,Nat.cast_add,Nat.cast_one]
  field_simp [rp.ne',R0.ne']
  ring

theorem actual_star_ray_price (β:ℕ) (bp:0<β) {R:H→ℝ} {a:ℝ} {χ:ℝ→ℝ}
    (a1:a<1) (cs:ContDiff ℝ ∞ χ) (rs:ContDiff ℝ ∞ R) {L:ℝ}
    (right:∀t,1≤t→χ t=1) (sl:∀t,0≤deriv χ t ∧ deriv χ t≤L)
    {e:H} (unit:‖e‖=1) {g:ℝ} (R0:0<R e) (grad:‖fderiv ℝ R e‖≤g) :
    (∫r in Ioi (0:ℝ), r^(β+1)*(‖fderiv ℝ (starTrial R β χ a) (r • e)‖^2/2))≤
      (L/(1-a))^2*((β:ℝ)/2*((R e)^(β:ℝ)+(R e)^((β:ℝ)-2)*g^2)):=by
  let c:=L/(1-a)
  let h:=starRayEnergyDensity (β:ℝ) (R e) g
  let J:=fun r:ℝ=>c^2*(Ioi (R e)).indicator h r
  have pb:0<(β:ℝ):=by exact_mod_cast bp
  have integr:IntegrableOn h (Ioi (R e)):=by
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : -(β:ℝ)-1 < -1) R0).const_mul _
  have jInt:Integrable J:= (integrable_indicator_iff measurableSet_Ioi |>.mpr integr).const_mul _
  have mono:(∫r in Ioi (0:ℝ), r^(β+1)*(‖fderiv ℝ (starTrial R β χ a) (r • e)‖^2/2))
      ≤ ∫r in Ioi (0:ℝ), J r:=by
    refine integral_mono_of_nonneg ?_ jInt.integrableOn ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (pow_nonneg hr.out.le _) (div_nonneg (sq_nonneg _) (by norm_num))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (volume.ae_ne (R e))] with r hr ne
      rcases lt_or_gt_of_ne ne with below|above
      · rw [starTrial_zero_gradient_inside rs.continuous a1 right hr.out unit below]
        have out : r∉Ioi (R e) := not_lt.mpr below.le
        rw [show J r=0 from by rw [show J r=c^2*(Ioi (R e)).indicator h r from rfl,indicator_of_notMem out,mul_zero]]
        simp
      · have ray:=starTrial_gradient_ray (β:=β) a1 cs rs sl hr.out unit R0.le grad
        have cap:=mul_le_mul_of_nonneg_left ray (pow_nonneg hr.out.le (β+1))
        calc
          _ ≤ r^(β+1)*((c*((β:ℝ)*(R e/r)^(β-1)/r^2))^2*(g^2+(R e)^2))/2 := by dsimp only [c] at *;linarith
          _ = c^2*h r:=star_weighted_charge β bp hr.out R0 g c
          _ = J r:=by
            have within:r∈Ioi (R e):=above
            rw [show J r=c^2*(Ioi (R e)).indicator h r from rfl,indicator_of_mem within]
  rw [show (∫r in Ioi (0:ℝ),J r)=c^2*∫r in Ioi (R e),h r from ?_] at mono
  · rw [show (∫r in Ioi (R e),h r)=_ from starRayEnergy_exact _ _ _ pb R0] at mono
    exact mono
  · rw [show J=(fun r=>c^2*(Ioi (R e)).indicator h r) from rfl,integral_const_mul,
      integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi R0.le)]

#print axioms star_weighted_charge
#print axioms actual_star_ray_price
end KiwiLean.S0003
