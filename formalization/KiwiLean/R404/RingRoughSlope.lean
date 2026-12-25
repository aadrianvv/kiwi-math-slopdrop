import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-! A quantitative interior estimate for the actual transition map.
Its derivative at zero is real and approaches one from below. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric

theorem real_mobius_bound {a : ℝ} (ap : 0 ≤ a) (a1 : a < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖w-a‖ ≤ ‖1-(a:ℂ)*w‖ ∧ 1-(a:ℂ)*w ≠ 0 := by
  have eq : ‖1-(a:ℂ)*w‖^2 - ‖w-a‖^2 = (1-a^2)*(1-‖w‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← sub_nonneg,eq]
    exact mul_nonneg (by nlinarith only [ap,a1]) (by nlinarith only [hw,norm_nonneg w])
  apply sub_ne_zero.mpr
  have low : ‖(a:ℂ)*w‖ < ‖(1:ℂ)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ap,norm_one]
    exact (mul_le_of_le_one_right ap hw).trans_lt a1
  exact fun e => low.ne' (congrArg norm e)

theorem slope_near_one {f : ℂ → ℂ} {a r : ℝ} (ap : 0 ≤ a) (a1 : a < 1)
    (diff : DifferentiableOn ℂ f (ball 0 1)) (base : f 0 = 0)
    (image : MapsTo f (ball 0 1) (closedBall 0 1)) (slope : deriv f 0 = a)
    (r1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    dist (f z) z * (1-r) ≤ 3*(1-a) := by
  let g := dslope f 0
  have eq : g 0 = a := (dslope_same f 0).trans slope
  have dg : DifferentiableOn ℂ g (ball (0:ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr diff
  have size (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : ‖g w‖ ≤ 1 := by
    simpa only [one_div,inv_one] using
      Complex.norm_dslope_le_div_of_mapsTo_ball diff (show MapsTo f (ball 0 1) (closedBall (f 0) 1)
        by rwa [base]) hw
  let F := fun w => (g w-a)/(1-(a:ℂ)*g w)
  have reg : DifferentiableOn ℂ F (ball (0:ℂ) 1) :=
    (dg.sub_const _).div ((dg.const_mul _).const_sub _)
      (fun w hw => (real_mobius_bound ap a1 (size w hw)).2)
  have zero : F 0 = 0 := by simp [F,eq]
  have bounded : MapsTo F (ball (0:ℂ) 1) (closedBall (F 0) 1) := by
    intro w hw
    obtain ⟨le,ne⟩ := real_mobius_bound ap a1 (size w hw)
    rw [zero,mem_closedBall_zero_iff]
    exact (norm_div _ _).trans_le ((div_le_one (norm_pos_iff.mpr ne)).mpr le)
  have mem := mem_ball_zero_iff.mpr (hz.trans_lt r1)
  have s := Complex.dist_le_dist_of_mapsTo_ball reg bounded mem
  rw [zero,dist_zero_right,dist_zero_right] at s
  unfold F at s
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (real_mobius_bound ap a1 (size _ mem)).2)] at s
  have up : ‖1-(a:ℂ)*g z‖ ≤ 2*(1-a)+‖g z-a‖ := by
    have e : 1-(a:ℂ)*g z = (1-a:ℂ) + ((1-a:ℂ)*g z-(g z-a)) := by ring
    have v : ‖1-(a:ℂ)‖ = 1-a := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr a1)]
    rw [e]
    refine (norm_add_le ..).trans ((add_le_add le_rfl (norm_sub_le ..)).trans ?_)
    rw [norm_mul,v]
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr a1.le) (size _ mem)]
  have cap : ‖g z-a‖*(1-r) ≤ 2*(1-a) := by
    have sr := mul_le_mul_of_nonneg_right hz (norm_nonneg (1-(a:ℂ)*g z))
    have top := mul_le_mul_of_nonneg_left up ((norm_nonneg _).trans hz)
    linarith only [s,sr,top,mul_le_of_le_one_right (sub_nonneg.mpr a1.le) r1.le]
  have mul := sub_smul_dslope f 0 z
  rw [sub_zero,base,sub_zero,smul_eq_mul] at mul
  have step : dist (f z) z ≤ ‖g z-a‖+(1-a) := by
    have fix : f z-z = z*(g z-1) := by rw [mul_sub,mul_one]; exact congrArg (· - z) mul.symm
    rw [dist_eq_norm,fix,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hz.trans r1.le)).trans ?_
    have q := dist_triangle (g z) (a:ℂ) 1
    rw [dist_comm (a:ℂ),dist_eq_norm,dist_eq_norm,dist_eq_norm,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr a1)] at q
    exact q
  linarith only [mul_le_mul_of_nonneg_right step (sub_nonneg.mpr r1.le),cap,
    mul_nonneg (sub_nonneg.mpr a1.le) ((norm_nonneg _).trans hz)]

#print axioms slope_near_one
end KiwiLean.R404.RingTransfer
