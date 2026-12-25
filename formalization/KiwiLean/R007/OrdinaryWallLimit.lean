import KiwiLean.R007.OrdinaryWallError

/-! Uniform removal of the retained soft wall at a fixed positive
temperature ratio. Clipping the input below at zero allows one family
limit to cover both the weak and graphical comparisons. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def ordinaryNormalized (a : ℝ) : OrdinaryPrice := fun m M b =>
  exp (a * log ((m : ℝ)+1)) * ordinaryFullMass m M (fun k => max 0 (b k))

theorem ordinary_wall_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r : ℝ} (ar : 1/sqrt 2 < r) (r1 : r < 1) (br : packetGain < r)
    {a C θ : ℝ} (cp : 0 < C)
    (hard : Tendsto (fun t => exp (a*t)*P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0})
      atTop (𝓝 C))
    (soft : ∀ D : ℝ, 0 ≤ D → ∃ d : ℝ, 0 < d ∧
      Tendsto (fun t => exp (a*t)*softMass P J t D (-log r)) atTop (𝓝 d))
    (retained : ∀ D : ℝ, 0 ≤ D → ∃ c, OrdinaryFamilyLimit (ordinaryRetainedPrice J D (-log r)) θ c) :
    ∃ c, OrdinaryFamilyLimit (ordinaryNormalized a) θ c := by
  obtain ⟨K,q,kp,qp,q1,U⟩ := ordinary_wall_error J law ar r1 br
  apply ordinary_family_approximation
  intro ε ep
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one qp q1).const_mul (2*C*K)
  rw [mul_zero] at decay
  obtain ⟨j,hj⟩ := (decay.eventually_lt_const (half_pos ep)).exists
  obtain ⟨d,dp,L⟩ := soft (2^j) (by positivity)
  obtain ⟨c,H⟩ := retained (2^j) (by positivity)
  have cont : ContinuousAt (fun z : ℝ × ℝ => z.1 * z.2) (d,c) :=
    (continuous_fst.mul continuous_snd).continuousAt
  obtain ⟨δ,pos,close⟩ := Metric.continuousAt_iff.mp cont (ε/2) (half_pos ep)
  refine ⟨d*c,?_⟩
  intro m M ml cap heat
  have tl := ordinary_side_log_tendsto ml
  have B := hard.comp tl
  have S := L.comp tl
  filter_upwards [ml.eventually_gt_atTop 0,cap,tl.eventually_ge_atTop 1,
    B.eventually_lt_const (show C < 2*C by linarith),
    S.eventually_const_lt dp,Metric.tendsto_nhds.mp S δ pos,
    H ml cap heat (δ/2) (half_pos pos)] with n hm lim time hardUpper softPos softClose estimate
  intro b bound
  let T := log ((m n:ℝ)+1)
  let Z := P.real {z | ∀ q : ℚ, J (interior T (grid T q)) z ≤ 0}
  let v := fun k => max 0 (b k)
  let A := ordinaryRetainedMass J (2^j) (-log r) (m n) (M n) v
  let R := softMass P J T (2^j) (-log r)
  have mp : 0 < M n := lt_of_lt_of_le (by exact_mod_cast hm) lim
  have capV (k) (hk : k ≤ m n) : |v k| ≤ k := by
    rw [abs_of_nonneg (le_max_left _ _ : (0:ℝ) ≤ v k)]
    exact max_le (Nat.cast_nonneg _) ((le_abs_self _).trans (bound k hk))
  have small : dist (A/R) c < δ := by
    rw [Real.dist_eq]
    exact (estimate v capV).trans_lt (half_lt_self pos)
  have distPair : dist (exp (a*T)*R,A/R) (d,c) < δ := by
    rw [Prod.dist_eq]
    exact max_lt softClose small
  have D := close distPair
  change dist (exp (a*T)*R*(A/R)) (d*c) < ε/2 at D
  have nz : R ≠ 0 := by
    change 0 < exp (a*T)*R at softPos
    exact right_ne_zero_of_mul softPos.ne'
  rw [Real.dist_eq,mul_assoc,mul_div_cancel₀ _ nz] at D
  apply (abs_sub_le _ (exp (a*T)*A) _).trans
  apply le_trans _ (add_halves ε).le
  apply add_le_add _ D.le
  change |exp (a*T)*ordinaryFullMass (m n) (M n) v - exp (a*T)*A| ≤ ε/2
  rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  have err := U hm mp lim time j v (fun _ _ => le_max_left _ _)
  change exp (a*T)*Z < 2*C at hardUpper
  calc _ ≤ exp (a*T)*(Z*K*q^j) := mul_le_mul_of_nonneg_left err (exp_pos _).le
       _ = (exp (a*T)*Z)*K*q^j := by ring
       _ ≤ 2*C*K*q^j := mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_right hardUpper.le kp) (pow_nonneg qp _)
       _ ≤ ε/2 := hj.le

#print axioms ordinary_wall_limit
end KiwiLean.R007.Gaussian
