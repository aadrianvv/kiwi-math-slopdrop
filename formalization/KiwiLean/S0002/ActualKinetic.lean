import KiwiLean.S0002.CoordinateRegularity
import KiwiLean.S0002.FirstCoefficientControl

/-! True co-moving coordinate identity for every absolute-continuous sphere
loop and sharp normal kinetic control, with only a quartic position error. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Spectral Pullback MeasureTheory
open scoped InnerProductSpace Interval

theorem Triple.kinetic_energy (T : Triple) (c : RoundSpeedLoop E) :
    (∫ t in (0:ℝ)..period,movingKinetic (T.aCoord c.curve) (T.bCoord c.curve) (T.cCoord c.curve) t)=
      period*(c.speed^2-1) := by
  let X (t : ℝ) := ‖c.curve t-T.ePos t‖^2
  let Y (t : ℝ) := ‖deriv c.curve t-T.eVel t‖^2
  obtain ⟨_,yi⟩ := round_velocity_integrable c T.e T.g T.e_unit T.g_unit T.eg
  change IntervalIntegrable Y volume 0 period at yi
  have xi : IntervalIntegrable X volume 0 period := ((c.ac.continuousOn.sub
    (show Continuous T.ePos by unfold Triple.ePos orbitPoint; fun_prop).continuousOn).norm.pow 2).intervalIntegrable
  have eq : (fun t ↦ movingKinetic (T.aCoord c.curve) (T.bCoord c.curve) (T.cCoord c.curve) t)=ᵐ[dμ]
      fun t ↦ Y t-X t := by
    filter_upwards [c.speed_ae] with t ht
    have nz : deriv c.curve t≠0 := by intro h;rw [h,norm_zero] at ht;exact c.pos.ne ht
    obtain ⟨A,B,C⟩ := T.coord_derivatives _ _ t (differentiableAt_of_deriv_ne_zero nz).hasDerivAt
    have x := (T.rotated t).norm_sq (c.curve t-T.ePos t)
    have y := (T.rotated t).norm_sq (deriv c.curve t-T.eVel t)
    change X t=(T.aCoord c.curve t)^2+(T.bCoord c.curve t)^2+(T.cCoord c.curve t)^2 at x
    change Y t=⟪_,T.ePos t⟫_ℝ^2+⟪_,T.eVel t⟫_ℝ^2+⟪_,T.n⟫_ℝ^2 at y
    rw [movingKinetic,A,B,C,y,x]; ring
  calc
    _ = ∫ t in (0:ℝ)..period,Y t-X t := by
      apply intervalIntegral.integral_congr_ae_restrict
      simpa only [uIoc_of_le (by positivity : 0≤period)] using eq
    _ = _ := by
      rw [intervalIntegral.integral_sub yi xi]
      change (∫ t in (0:ℝ)..period,‖deriv c.curve t-orbitVelocity T.e T.g t‖^2)-(∫ t in (0:ℝ)..period,‖c.curve t-orbitPoint T.e T.g t‖^2)=_
      rw [round_velocity_energy c _ _ T.e_unit T.g_unit T.eg];ring

/-- The non-normal kinetic error is uniformly quartic in the displacement,
including competitors with large velocity errors on small exceptional sets. -/
theorem Triple.normal_kinetic_lower (T : Triple) (c : RoundSpeedLoop E) {D : ℝ}
    (sup : ∀t∈Icc 0 period,‖c.curve t-T.ePos t‖^2≤D) :
    (∫ t in (0:ℝ)..period,(deriv (T.cCoord c.curve) t)^2-(T.cCoord c.curve t)^2)-period*D^2≤
      period*(c.speed^2-1) := by
  obtain ⟨ha,hb,hc⟩ := T.coords_ac c
  obtain ⟨da,db,dc⟩ := T.coords_deriv_L2 c
  obtain ⟨pa,pb,_⟩ := T.coords_period c
  have H := moving_kinetic_lower _ _ _ ha hb da db (hL2_of_ac hc) dc pa pb
  rw [T.kinetic_energy c] at H
  have P : 0≤period := by positivity
  have bound (t : ℝ) (ht : t∈Icc 0 period) : (T.aCoord c.curve t)^2≤D^2/4 := by
    have K := sphere_radial_coordinate (u:=c.curve t) (e:=T.ePos t) (orbit_unit _ _ T.e_unit T.g_unit T.eg t).1 (c.unit t)
    change T.aCoord c.curve t= -‖c.curve t-T.ePos t‖^2/2 at K
    have S := sup t ht
    have q := (sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans S)).2 S
    rw [K];nlinarith only [q]
  have ai : IntervalIntegrable (fun t ↦ (T.aCoord c.curve t)^2) volume 0 period := (ha.continuousOn.pow 2).intervalIntegrable
  have B := intervalIntegral.integral_mono_on (μ:=volume) P ai (intervalIntegrable_const (c:=D^2/4)) bound
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at B
  linarith only [B,H]

#print axioms Triple.kinetic_energy
#print axioms Triple.normal_kinetic_lower
end
end KiwiLean.S0002.PhysicalFourier
