import KiwiLean.S0002.KineticLocalization
import KiwiLean.S0002.H1IntegralBound
import KiwiLean.S0002.SpeedObservables
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The true first coefficient is uniformly small for every competitor
with small round excess, even if its velocity points backwards on a
small exceptional set. Only L²-control, never pointwise C¹-control, is used. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Metric MeasureTheory NormedSpace Spectral Pullback
open scoped Interval InnerProductSpace

theorem round_velocity_integrable (c : RoundSpeedLoop E) (e g : E)
    (he : ‖e‖=1) (hg : ‖g‖=1) (hor : ⟪e,g⟫_ℝ=0) :
    let V (t : ℝ) := ‖deriv c.curve t-orbitVelocity e g t‖
    IntervalIntegrable V volume 0 period ∧ IntervalIntegrable (fun t ↦ V t^2) volume 0 period := by
  let V (t : ℝ) := ‖deriv c.curve t-orbitVelocity e g t‖
  have sm : StronglyMeasurable V := (stronglyMeasurable_deriv c.curve |>.sub
    (show Continuous (orbitVelocity e g) by unfold orbitVelocity;fun_prop).stronglyMeasurable).norm
  have v2 : MemLp V 2 dμ := by
    apply MemLp.of_bound sm.aestronglyMeasurable (c.speed+1)
    filter_upwards [c.speed_ae] with t ht
    dsimp [V];rw [abs_of_nonneg (norm_nonneg _)]
    simpa only [ht,(orbit_unit _ _ he hg hor t).2] using norm_sub_le (deriv c.curve t) (orbitVelocity e g t)
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr (v2.integrable (by norm_num)),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr v2.integrable_sq⟩

theorem first_coefficient_near_circle (F : E→ℝ) (hF : ContDiff ℝ 1 F) :
    ∃ B : ℝ,0≤B ∧ ∀c : RoundSpeedLoop E,
    (5/12:ℝ)*period^2*(c.speed^2-1)≤(1/100:ℝ)^2 →
    |∫t in (0:ℝ)..period,jet₁ F (unitPair c t)|≤B*Real.sqrt (c.speed^2-1) := by
  let U := closedBall (0:E) 1
  obtain ⟨L,lip⟩ := hF.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0:E) 1) (isCompact_closedBall _ _)
  let K := Real.sqrt (2*period^2*(1+2*frameConstant))
  have p := (by positivity : 0<period)
  have f0 : 0≤frameConstant := by unfold frameConstant;positivity
  have k0 : 0≤K := sqrt_nonneg _
  refine ⟨(L:ℝ)*(period+K),by positivity,?_⟩
  intro c hc
  obtain ⟨e,g,he,hg,ho,_,energy⟩ := round_H1_frame c hc
  let X (t : ℝ) := ‖c.curve t-orbitPoint e g t‖
  let Y (t : ℝ) := ‖deriv c.curve t-orbitVelocity e g t‖
  let J (t : ℝ) := jet₁ F (unitPair c t)
  let R (t : ℝ) := F (orbitPoint e g t)-F (orbitVelocity e g t)
  let δ := c.speed^2-1
  have s1 := round_speed_ge_one c
  have d0 : 0≤δ := by dsimp [δ];nlinarith only [s1,sq_nonneg (c.speed-1)]
  have ds : c.speed-1≤Real.sqrt δ := le_sqrt_of_sq_le (by dsimp [δ];nlinarith only [s1])
  have Xc : ContinuousOn X (uIcc 0 period) := (c.ac.continuousOn.sub
    (show Continuous (orbitPoint e g) by unfold orbitPoint;fun_prop).continuousOn).norm
  have Xi := Xc.intervalIntegrable (μ:=volume)
  have X2 := (Xc.pow 2).intervalIntegrable (μ:=volume)
  obtain ⟨Yi,Y2⟩ := round_velocity_integrable c e g he hg ho
  have av := (two_integral_sq X Y Xi Yi X2 Y2).trans (mul_le_mul_of_nonneg_left energy (by positivity))
  have xy : (∫ t in (0:ℝ)..period,X t)+(∫t in (0:ℝ)..period,Y t)≤K*sqrt δ := by
    apply (sq_le_sq₀ (add_nonneg (intervalIntegral.integral_nonneg p.le (fun _ _ ↦ norm_nonneg _))
      (intervalIntegral.integral_nonneg p.le (fun _ _ ↦ norm_nonneg _))) (mul_nonneg k0 (sqrt_nonneg _))).mp
    rw [mul_pow,sq_sqrt d0,show K^2=2*period^2*(1+2*frameConstant) from sq_sqrt (by positivity)]
    exact av.trans_eq (by dsimp [δ];ring)
  have M (x : E) (h : ‖x‖=1) : x∈U := by simp [U,mem_closedBall,dist_zero_right,h]
  have JI : IntervalIntegrable J volume 0 period := observable_integrable c (observable_continuity F hF 0).2.1
  have RI : IntervalIntegrable R volume 0 period := by
    apply Continuous.intervalIntegrable
    dsimp [R];have C := hF.continuous;unfold orbitPoint orbitVelocity;fun_prop
  have zero : (∫ t in (0:ℝ)..period,R t)=0 := orbit_first_integral_zero F hF.continuous e g
  let W (t : ℝ) := (L:ℝ)*(X t+(c.speed-1)+Y t)
  have WI : IntervalIntegrable W volume 0 period := ((Xi.add intervalIntegrable_const).add Yi).const_mul _
  have bound : ∀ᵐ t ∂dμ,‖J t-R t‖≤W t := by
    filter_upwards [c.speed_ae] with t ht
    let u := c.curve t
    let v := deriv c.curve t
    let z := NormedSpace.normalize v
    let E₁ := orbitPoint e g t
    let G₁ := orbitVelocity e g t
    have vn : ‖v‖=c.speed := ht
    have nz : v≠0 := norm_ne_zero_iff.mp (vn ▸ c.pos.ne')
    have z1 : ‖z‖=1 := norm_normalize nz
    obtain ⟨e1,g1⟩ := orbit_unit _ _ he hg ho t
    have ld := lip.dist_le_mul u (M _ (c.unit t)) E₁ (M _ e1)
    have rd := lip.dist_le_mul z (M _ z1) G₁ (M _ g1)
    have zv : dist z v=c.speed-1 := by
      have hk : z-v=(1-‖v‖)•z := by rw [sub_smul,one_smul,norm_smul_normalize]
      rw [dist_eq_norm,hk,norm_smul,Real.norm_eq_abs,z1,mul_one,vn,abs_of_nonpos (by linarith)];ring
    have tri := dist_triangle z v G₁
    rw [zv,dist_eq_norm v G₁] at tri
    rw [Real.dist_eq,dist_eq_norm] at ld
    rw [Real.dist_eq] at rd
    have lhs : J t-R t=(F u-F E₁)-(F z-F G₁) := by dsimp [J,R,jet₁,unitPair,u,z,v,E₁,G₁];ring
    rw [lhs,Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add ld (rd.trans (mul_le_mul_of_nonneg_left tri L.coe_nonneg))).trans_eq
      (by dsimp [W,X,Y,u,v,E₁,G₁];ring))
  have H := intervalIntegral.norm_integral_le_of_norm_le (a:=(0:ℝ)) (b:=period) p.le
    ((ae_restrict_iff' measurableSet_Ioc).mp bound) WI
  rw [intervalIntegral.integral_sub JI RI,zero,sub_zero,Real.norm_eq_abs] at H
  have expand : (∫ t in (0:ℝ)..period,W t)=(L:ℝ)*((∫ t in (0:ℝ)..period,X t)+period*(c.speed-1)+
      (∫ t in (0:ℝ)..period,Y t)) := by
    dsimp [W];rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (Xi.add intervalIntegrable_const) Yi,intervalIntegral.integral_add Xi intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [expand] at H
  apply H.trans
  rw [mul_assoc (L:ℝ) (period+K)]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  linarith only [xy,mul_le_mul_of_nonneg_left ds p.le]

#print axioms first_coefficient_near_circle
end
end KiwiLean.S0002.PhysicalFourier
