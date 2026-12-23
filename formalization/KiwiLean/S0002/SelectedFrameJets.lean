import KiwiLean.S0002.IntegratedFrameJets
import KiwiLean.S0002.ActualForcing
import KiwiLean.S0002.ActualKinetic

/-! Simultaneous genuine normal kinetic, first and second coefficient bounds
for a selected true frame. All constants are independent of the competitor. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Spectral Pullback MeasureTheory Jacobi
open scoped InnerProductSpace Interval

def firstAverage (c : RoundSpeedLoop E) := c.speed*∫ t in (0:ℝ)..period,jet₁ fEuclidean (unitPair c t)
def secondAverage (c : RoundSpeedLoop E) := c.speed*∫ t in (0:ℝ)..period,jet₂ fEuclidean (unitPair c t)
def Triple.normalForce (T : Triple) (c : RoundSpeedLoop E) := ∫ t in (0:ℝ)..period,T.cCoord c.curve t*forcing T.A t
def Triple.normalKinetic (T : Triple) (c : RoundSpeedLoop E) := ∫ t in (0:ℝ)..period,(deriv (T.cCoord c.curve) t)^2-(T.cCoord c.curve t)^2

theorem Triple.physical_action_split (T : Triple) (c : RoundSpeedLoop E) (ε : ℝ) :
    action (fun t ↦ ε*forcing T.A t) (T.cCoord c.curve) (deriv (T.cCoord c.curve))=
      T.normalKinetic c/2+ε*T.normalForce c := by
  obtain ⟨_,_,a⟩ := T.coords_ac c
  obtain ⟨_,_,d⟩ := T.coords_deriv_L2 c
  have K : IntervalIntegrable (fun t ↦ (deriv (T.cCoord c.curve) t)^2-(T.cCoord c.curve t)^2) volume 0 period :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr (d.integrable_sq.sub (hL2_of_ac a).integrable_sq)
  obtain ⟨_,_,AA,_,_,SS⟩ := T.weights_regular
  have F : Continuous (forcing T.A) := AA.add (SS.continuous_deriv (by decide))
  have W : IntervalIntegrable (fun t ↦ T.cCoord c.curve t*forcing T.A t) volume 0 period :=
    (a.continuousOn.mul F.continuousOn).intervalIntegrable
  unfold action Triple.normalKinetic Triple.normalForce
  simp_rw [show ∀t : ℝ, ε*forcing T.A t*T.cCoord c.curve t=ε*(T.cCoord c.curve t*forcing T.A t) by intro t;ring]
  rw [intervalIntegral.integral_add (K.div_const 2) (W.const_mul ε),intervalIntegral.integral_div,intervalIntegral.integral_const_mul]

/-- Universal constants A,B,C. Each near-optimal loop yields a single frame
which realizes all three estimates and hence the actual positive second variation. -/
theorem selected_frame_jets : ∃ A B C : ℝ,0≤A ∧ 0≤B ∧ 0≤C ∧ ∀c : RoundSpeedLoop E,c.speed≤2 →
    (5/12:ℝ)*period^2*(c.speed^2-1)≤(1/100:ℝ)^2 →∃T : Triple,
    let δ := c.speed^2-1
    |firstAverage c-T.normalForce c|≤A*δ ∧
    |secondAverage c-Q (physicalF (xyz T.e) (xyz T.g))|≤B*Real.sqrt δ ∧
    T.normalKinetic c≤period*δ+C*δ^2 := by
  obtain ⟨B,C,b0,c0,jets⟩ := integrated_frame_jets
  obtain ⟨M,m0,proj⟩ := projected_first_on_loop
  let E0 := period*(1+2*frameConstant)
  let W := Real.sqrt (2*period*E0)
  have p := (by positivity : 0<period)
  have q : 0≤frameConstant := by unfold frameConstant;positivity
  have e0 : 0≤E0 := by dsimp [E0];positivity
  have w0 : 0≤W := Real.sqrt_nonneg _
  refine ⟨(B+M)*(period+E0),C*(period+W),period*frameConstant^2,by positivity,by positivity,by positivity,?_⟩
  intro c two close
  obtain ⟨e,g,he,hg,ho,sup,energy⟩ := round_H1_frame c close
  let T := orientedTriple e g he hg ho
  let δ := c.speed^2-1
  let X (t : ℝ) := ‖c.curve t-T.ePos t‖
  let Y (t : ℝ) := ‖deriv c.curve t-T.eVel t‖
  let XX := ∫ t in (0:ℝ)..period,X t^2
  let YY := ∫ t in (0:ℝ)..period,Y t^2
  have ss := round_speed_ge_one c
  have d0 : 0≤δ := by dsimp [δ];nlinarith only [ss,sq_nonneg (c.speed-1)]
  have sd : c.speed-1≤δ := by dsimp [δ];nlinarith only [ss,sq_nonneg (c.speed-1)]
  have srt : c.speed-1≤sqrt δ := le_sqrt_of_sq_le (by dsimp [δ];nlinarith only [ss])
  have S : ∀ t∈Icc 0 period,X t^2≤frameConstant*δ := sup
  have E1 : XX+YY≤E0*δ := energy
  obtain ⟨J,H⟩ := jets T c two
  have P := proj T c
  let V := ∫ t in (0:ℝ)..period,T.lin c t
  have J' : |firstAverage c-V|≤B*(period*(c.speed-1)+XX+YY) := J
  have P' : |V-T.normalForce c|≤M*(XX+period*δ+YY) := P
  have D : period*(c.speed-1)+XX+YY≤(period+E0)*δ := by nlinarith only [E1,mul_le_mul_of_nonneg_left sd p.le]
  have I : XX+period*δ+YY≤(period+E0)*δ := by nlinarith only [E1]
  have H' := T.normal_kinetic_lower c S
  refine ⟨T,?_,?_,?_⟩
  · have F := abs_sub_le (firstAverage c) V (T.normalForce c)
    nlinarith only [F,J'.trans (mul_le_mul_of_nonneg_left D b0),P'.trans (mul_le_mul_of_nonneg_left I m0)]
  · have xi : ContinuousOn X (uIcc 0 period) := (c.ac.continuousOn.sub
      (show Continuous T.ePos by unfold Triple.ePos orbitPoint; fun_prop).continuousOn).norm
    obtain ⟨yi,yi2⟩ := round_velocity_integrable c T.e T.g T.e_unit T.g_unit T.eg
    let L := (∫ t in (0:ℝ)..period,X t)+(∫ t in (0:ℝ)..period,Y t)
    have ls : L^2≤2*period*(XX+YY) := two_integral_sq X Y xi.intervalIntegrable yi (xi.pow 2).intervalIntegrable yi2
    have l0 : 0≤L := add_nonneg (intervalIntegral.integral_nonneg p.le (fun _ _ ↦ norm_nonneg _))
      (intervalIntegral.integral_nonneg p.le (fun _ _ ↦ norm_nonneg _))
    have le : L≤W*sqrt δ := by
      apply (sq_le_sq₀ l0 (mul_nonneg w0 (sqrt_nonneg _))).mp
      rw [mul_pow,sq_sqrt d0,show W^2=2*period*E0 from sq_sqrt (by positivity)]
      nlinarith only [ls,mul_le_mul_of_nonneg_left E1 (show 0≤2*period by positivity)]
    apply H.trans
    rw [mul_assoc C (period+W)];apply mul_le_mul_of_nonneg_left _ c0
    change period*(c.speed-1)+_+_≤_
    linarith only [le,mul_le_mul_of_nonneg_left srt p.le]
  · change T.normalKinetic c-period*(frameConstant*δ)^2≤period*δ at H'
    nlinarith only [H']

#print axioms Triple.physical_action_split
#print axioms selected_frame_jets
end
end KiwiLean.S0002.PhysicalFourier
