import KiwiLean.S0002.AmbientLinearField
import KiwiLean.S0002.FirstCoefficientControl
import KiwiLean.S0002.LoopObservables
import KiwiLean.S0002.PhysicalJetEstimate

/-! Simultaneous integrated, globally valid Taylor control at a true moving
frame. Unlike a geodesic shooting argument, this remains valid on backwards
velocity excursions and on nonsmooth, merely rectifiable competitors. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Spectral Pullback MeasureTheory NormedSpace
open scoped InnerProductSpace Interval

private theorem integral_comparison {A B W : ℝ→ℝ} (ia : IntervalIntegrable A volume 0 period)
    (ib : IntervalIntegrable B volume 0 period) (iw : IntervalIntegrable W volume 0 period)
    (bd : ∀ᵐ t ∂dμ, |A t-B t|≤W t) :
    |(∫ t in (0:ℝ)..period,A t)-(∫ t in (0:ℝ)..period,B t)|≤∫ t in (0:ℝ)..period,W t := by
  have p := (by positivity : 0≤period)
  have b : ∀ᵐ t ∂volume.restrict (Ioc 0 period),‖A t-B t‖≤W t := by simpa only [Real.norm_eq_abs] using bd
  simpa only [intervalIntegral.integral_sub ia ib,Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le (a:=(0:ℝ)) (b:=period) p ((ae_restrict_iff' measurableSet_Ioc).mp b) iw

/-- The averaged first and second speed coefficients at a genuine frame,
with position/velocity L² and L¹ errors, respectively. -/
theorem integrated_frame_jets : ∃ B C : ℝ,0≤B ∧ 0≤C ∧ ∀T : Triple,∀c : RoundSpeedLoop E,c.speed≤2 →
    let X (t : ℝ) := ‖c.curve t-T.ePos t‖
    let Y (t : ℝ) := ‖deriv c.curve t-T.eVel t‖
    |c.speed*(∫ t in (0:ℝ)..period,jet₁ fEuclidean (unitPair c t))-(∫ t in (0:ℝ)..period,T.lin c t)|≤
      B*(period*(c.speed-1)+(∫ t in (0:ℝ)..period,X t^2)+(∫ t in (0:ℝ)..period,Y t^2)) ∧
    |c.speed*(∫ t in (0:ℝ)..period,jet₂ fEuclidean (unitPair c t))-Q (physicalF (xyz T.e) (xyz T.g))|≤
      C*(period*(c.speed-1)+(∫ t in (0:ℝ)..period,X t)+(∫ t in (0:ℝ)..period,Y t)) := by
  obtain ⟨B,b0,fb⟩ := first_jet_error fEuclidean (fEuclidean_smooth 2)
  obtain ⟨C,c0,sb⟩ := second_jet_error fEuclidean (fEuclidean_smooth 2)
  refine ⟨B,C,b0,c0,?_⟩
  intro T c h2
  let X (t : ℝ) := ‖c.curve t-T.ePos t‖
  let Y (t : ℝ) := ‖deriv c.curve t-T.eVel t‖
  let J (t : ℝ) := jet₁ fEuclidean (unitPair c t)
  let H (t : ℝ) := jet₂ fEuclidean (unitPair c t)
  let V (t : ℝ) := physSecond fEuclidean (T.ePos t,T.eVel t)
  have eC : Continuous T.ePos := by unfold Triple.ePos orbitPoint;fun_prop
  have gC : Continuous T.eVel := by unfold Triple.eVel orbitVelocity;fun_prop
  have L := (fEuclidean_smooth 2).continuous_fderiv (by decide)
  have F := (fEuclidean_smooth 1).continuous
  have line : IntervalIntegrable (T.lin c) volume 0 period := by
    apply ambient_observable_integrable c (fun p ↦ (fderiv ℝ fEuclidean (T.ePos p.1)) (p.2.1-T.ePos p.1)-
      (fderiv ℝ fEuclidean (T.eVel p.1)) (p.2.2-T.eVel p.1))
    fun_prop
  obtain ⟨_,j,h,_⟩ := observable_continuity fEuclidean (fEuclidean_smooth 1) 0
  have ji : IntervalIntegrable J volume 0 period := observable_integrable c j
  have hi : IntervalIntegrable H volume 0 period := observable_integrable c h
  have di : IntervalIntegrable T.D volume 0 period := ((F.comp eC).sub (F.comp gC)).intervalIntegrable _ _
  have vi : IntervalIntegrable V volume 0 period := (h.comp (eC.prodMk gC)).intervalIntegrable _ _
  have xi : ContinuousOn X (uIcc 0 period) := (c.ac.continuousOn.sub eC.continuousOn).norm
  obtain ⟨yi,yi2⟩ := round_velocity_integrable c T.e T.g T.e_unit T.g_unit T.eg
  let s := c.speed
  have ss : 1≤s := round_speed_ge_one c
  have ds : 0≤s-1 := sub_nonneg.mpr ss
  have ci : IntervalIntegrable (fun _ : ℝ ↦ s-1) volume 0 period := intervalIntegrable_const
  have xi2 := (xi.pow 2).intervalIntegrable (μ:=volume)
  have xi1 := xi.intervalIntegrable (μ:=volume)
  have r1 : ∀ᵐ t ∂dμ,|s*J t-(T.D t+T.lin c t)|≤B*(s-1+X t^2+Y t^2) := by
    filter_upwards [c.speed_ae] with t ht
    obtain ⟨e,g⟩ := orbit_unit _ _ T.e_unit T.g_unit T.eg t
    have H := fb (c.curve t) (deriv c.curve t) (T.ePos t) (T.eVel t) (c.unit t)
      (by rw [ht];linarith only [ss]) (ht.le.trans h2) e g
    rw [ht,abs_of_nonneg ds] at H
    dsimp only [Triple.lin,Triple.D,J,jet₁,unitPair];convert H using 2; ring
  have r2 : ∀ᵐ t ∂dμ,|s*H t-V t|≤C*(s-1+X t+Y t) := by
    filter_upwards [c.speed_ae] with t ht
    obtain ⟨e,g⟩ := orbit_unit _ _ T.e_unit T.g_unit T.eg t
    have q := sb (c.curve t) (deriv c.curve t) (T.ePos t) (T.eVel t) (c.unit t) (by rw [ht];linarith only [ss]) e g
    rw [ht,abs_of_nonneg ds] at q;exact q
  have u := integral_comparison (ji.const_mul s) (di.add line) (((ci.add xi2).add yi2).const_mul B) r1
  have v := integral_comparison (hi.const_mul s) vi (((ci.add xi1).add yi).const_mul C) r2
  have di0 : (∫ t in (0:ℝ)..period,T.D t)=0 := orbit_first_integral_zero _ F T.e T.g
  have vi0 : (∫ t in (0:ℝ)..period,V t)=Q (physicalF (xyz T.e) (xyz T.g)) := by
    unfold V physSecond
    rw [intervalIntegral.integral_div];exact physical_circle_second T.e T.g
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_add di line,di0,zero_add,
    intervalIntegral.integral_add (ci.add xi2) yi2,intervalIntegral.integral_add ci xi2,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at u
  simp only [intervalIntegral.integral_const_mul,vi0,intervalIntegral.integral_add (ci.add xi1) yi,
    intervalIntegral.integral_add ci xi1,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at v
  exact ⟨u,v⟩

#print axioms integrated_frame_jets
end
end KiwiLean.S0002.PhysicalFourier
