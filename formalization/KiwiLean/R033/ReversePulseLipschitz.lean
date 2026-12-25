import KiwiLean.R033.PhysicalSplitClock

/-! A deterministic modulus in log time for the endpoint and integral
terms of a clipped Brownian pulse. The bounds use the original Brownian
primitive on the complete cell, including for a cropped final cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

def timePulse (k y t : ℝ) : ℝ := exp (-k*t) * pulse t y

theorem timePulse_deriv (k y t : ℝ) : HasDerivAt (timePulse k y)
    ((exp (-t)*y-(k+1/2))*timePulse k y t) t := by
  have a := ((hasDerivAt_id t).const_mul (-k)).exp
  have b := ((hasDerivAt_id t).neg.div_const 2).exp.const_mul (sqrt 2)
  have c := (((hasDerivAt_id t).neg.exp.neg).mul_const y).exp
  convert! a.mul (b.mul c) using 1
  unfold timePulse pulse
  dsimp only [Pi.neg_apply,Pi.mul_apply,id_eq]
  ring

theorem timePulse_bound {k y l t : ℝ} (kn : 0 ≤ k) (ku : k ≤ 1) (yn : 0 ≤ y) (lt : l ≤ t) :
    ‖(exp (-t)*y-(k+1/2))*timePulse k y t‖ ≤ 3 * sqrt 2 * exp (-l/2) * exp (-k*l) := by
  let z := exp (-t) * y
  have zn : 0 ≤ z := mul_nonneg (exp_pos _).le yn
  have hz : |z-(k+1/2)| * exp (-z) ≤ 3 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),abs_le]
    constructor <;> linarith only [add_one_le_exp z,kn,ku,zn]
  have e : timePulse k y t = exp (-k*t) * (sqrt 2 * exp (-t/2) * exp (-z)) := by
    simp only [timePulse,pulse,z,neg_mul]
  rw [Real.norm_eq_abs,e,abs_mul,abs_of_pos (by positivity : 0 < exp (-k*t) *
    (sqrt 2 * exp (-t/2) * exp (-z)))]
  calc
    _ = (|z-(k+1/2)| * exp (-z)) * sqrt 2 * exp (-t/2) * exp (-k*t) := by
      unfold z; ring
    _ ≤ _ := by
      have h : -k*t ≤ -k*l := mul_le_mul_of_nonpos_left lt (neg_nonpos.mpr kn)
      gcongr

theorem timePulse_lipschitz {k y l x t : ℝ} (kn : 0 ≤ k) (ku : k ≤ 1)
    (yn : 0 ≤ y) (lx : l ≤ x) (lt : l ≤ t) :
    |timePulse k y x - timePulse k y t| ≤ 3 * sqrt 2 * exp (-l/2) * exp (-k*l) * |x-t| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (timePulse_deriv k y z).hasDerivWithinAt)
    (fun _ hz => timePulse_bound kn ku yn hz) (convex_Ici l)
    (mem_Ici.mpr lt) (mem_Ici.mpr lx)

theorem primitiveOutput_lipschitz {a b M l x t : ℝ} (ap : 0 < a) (ab : a ≤ b) (cap : b ≤ a+a)
    (W : ℝ → ℝ) (cw : Continuous W) (bound : ∀ y ∈ Icc a b, |W y| ≤ M)
    (lx : l ≤ x) (lt : l ≤ t) :
    |primitiveOutput a b x W - primitiveOutput a b t W| ≤
      3 * sqrt 2 * exp (-l/2) * M * (1 + exp (-l) * a) * |x-t| := by
  let C := 3 * sqrt 2 * exp (-l/2)
  have mn : 0 ≤ M := (abs_nonneg _).trans (bound b ⟨ab,le_rfl⟩)
  have cp : 0 ≤ C := by dsimp only [C]; positivity
  have endTerm : |(pulse x b - pulse t b)*W b| ≤ C * |x-t| * M := by
    rw [abs_mul]
    apply mul_le_mul _ (bound b ⟨ab,le_rfl⟩) (abs_nonneg _) (by positivity)
    simpa only [C,timePulse,neg_zero,zero_mul,exp_zero,one_mul,mul_one] using
      timePulse_lipschitz (k:=0) le_rfl zero_le_one (ap.le.trans ab) lx lt
  have integralTerm : |∫ y in a..b,(timePulse 1 y x - timePulse 1 y t) * W y| ≤
      C * exp (-l) * |x-t| * M * a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (show b-a ≤ a by linarith only [cap])
      (by positivity : 0 ≤ C * exp (-l) * |x-t| * M))
    rw [← abs_of_nonneg (sub_nonneg.mpr ab),← Real.norm_eq_abs (∫ y in a..b,_)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le ab] at hy
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul _ (bound y ⟨hy.1.le,hy.2⟩) (abs_nonneg _) (by positivity)
    simpa only [C,neg_mul,one_mul] using
      timePulse_lipschitz (k:=1) zero_le_one le_rfl (ap.trans hy.1).le lx lt
  have cont (u : ℝ) : Continuous (fun y => timePulse 1 y u * W y) := by
    unfold timePulse pulse; fun_prop
  have eq : primitiveOutput a b x W - primitiveOutput a b t W =
      (pulse x b - pulse t b)*W b +
        ∫ y in a..b,(timePulse 1 y x - timePulse 1 y t) * W y := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub ((cont x).intervalIntegrable _ _)
      ((cont t).intervalIntegrable _ _)]
    simp only [timePulse,neg_mul,one_mul,mul_assoc,intervalIntegral.integral_const_mul,
      primitiveOutput]
    ring
  rw [eq]
  exact (abs_add_le ..).trans ((add_le_add endTerm integralTerm).trans_eq (by unfold C; ring))

#print axioms primitiveOutput_lipschitz
end KiwiLean.R033
