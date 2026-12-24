import KiwiLean.R033.TruncatedCorrelation
/-! A scale-uniform lower bound on the actual finite white-noise
standard deviation including *both* edge unit blocks. In the normalizer
used here sqrt(2) is included in the pulse. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real
def windowFloor:ℝ:=exp (-1)*(1-exp (-(1:ℝ)/2))
theorem windowFloor_pos:0 < windowFloor:=by
  unfold windowFloor;apply mul_pos (exp_pos _) (sub_pos.mpr ?_)
  exact exp_lt_one_iff.mpr (by norm_num)
theorem windowScale_uniform {a b t:ℝ} (ha:0 < a) (ab:2*a≤b) (lo:a≤exp t) (hi:exp t≤b):
    windowFloor≤windowScale a b t:=by
  have ab':a < b:=by linarith
  have H:0 < exp t:=exp_pos _
  have E:exp (-1)≤edge t a:=by
    apply exp_le_exp.mpr
    rw [exp_neg]
    have h:a/exp t≤1:=(div_le_one H).2 lo
    linarith only [show (exp t)⁻¹*a≤1 by simpa [div_eq_inv_mul] using h]
  have F:exp (-exp (-t)*(b-a))≤exp (-(1:ℝ)/2):=by
    apply exp_le_exp.mpr
    have h:(1:ℝ)/2≤(b-a)/exp t:=(le_div_iff₀ H).2 (by linarith only [hi,ab])
    rw [exp_neg]
    linarith only [show (1:ℝ)/2≤(exp t)⁻¹*(b-a) by simpa [div_eq_inv_mul] using h]
  have D:edge t b=edge t a * exp (-exp (-t)*(b-a)):=by
    unfold edge;rw [←exp_add];congr 1;ring
  have Fpos:0≤1-exp (-(1:ℝ)/2):=sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
  have floor:windowFloor≤edge t a-edge t b:=by
    rw [D,←mul_one_sub]
    apply mul_le_mul E (sub_le_sub_left F 1) Fpos (edge_pos _ _).le
  apply floor.trans
  apply (sq_le_sq₀ (sub_nonneg.mpr (edge_lt t ab').le) (scale_pos t ab').le).1
  rw [scale_sq t ab']
  nlinarith only [mul_nonneg (edge_pos t b).le (sub_nonneg.mpr (edge_lt t ab').le)]
#print axioms windowScale_uniform
end KiwiLean.R033
