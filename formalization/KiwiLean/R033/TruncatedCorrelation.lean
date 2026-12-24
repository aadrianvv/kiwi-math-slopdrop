import KiwiLean.R033.NoiseGram
/-! Truncation on a spatial interval increases *normalized* correlations
of the Kac Laplace features. Both endpoint effects are retained; the
determinant identity below is exact and uniform in the window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real
def edge (t a:ℝ):ℝ:=exp (-exp (-t)*a)
def windowKernel (a b s t:ℝ):ℝ:=stationary s t*(exp (-(decay s t)*a)-exp (-(decay s t)*b))
def windowScale (a b t:ℝ):ℝ:=sqrt ((edge t a)^2-(edge t b)^2)
theorem edge_pos (t a:ℝ):0<edge t a:=exp_pos _
theorem edge_lt (t:ℝ) {a b:ℝ} (h:a<b):edge t b<edge t a:=by
  apply exp_lt_exp.mpr;exact mul_lt_mul_of_neg_left h (neg_neg_of_pos (exp_pos _))
theorem edge_at_most_one (t:ℝ) {a:ℝ} (ha:0≤a) : edge t a ≤ 1:=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) ha)
theorem window_factors (a b s t:ℝ):windowKernel a b s t=
    stationary s t*(edge s a*edge t a-edge s b*edge t b):=by
  have E (w:ℝ):exp (-(decay s t)*w)=edge s w*edge t w:=by
    unfold edge decay;rw [←exp_add];congr 1;ring
  simp only [windowKernel,E]
private theorem diffpos (t:ℝ) {a b:ℝ} (ab:a<b):0<(edge t a)^2-(edge t b)^2:=by
  nlinarith [mul_pos (sub_pos.mpr (edge_lt t ab)) (add_pos (edge_pos t a) (edge_pos t b))]
theorem scale_pos (t:ℝ) {a b:ℝ} (ab:a<b):0<windowScale a b t:=sqrt_pos_of_pos (diffpos t ab)
theorem scale_sq (t:ℝ) {a b:ℝ} (ab:a<b):(windowScale a b t)^2=(edge t a)^2-(edge t b)^2:=
  sq_sqrt (diffpos t ab).le
theorem scale_le_one (t:ℝ) {a b:ℝ} (ha:0≤a) (ab:a<b):windowScale a b t ≤ 1:=by
  nlinarith [scale_sq t ab,sq_nonneg (edge t b),mul_self_le_mul_self (edge_pos t a).le (edge_at_most_one t ha)]
theorem window_diag (t:ℝ) {a b:ℝ} (ab:a<b):windowKernel a b t t=(windowScale a b t)^2:=by
  rw [window_factors,scale_sq t ab];simp [stationary,sq]
theorem window_comparison (s t:ℝ) {a b:ℝ} (ab:a<b):
    windowScale a b s * windowScale a b t * stationary s t ≤ windowKernel a b s t := by
  rw [window_factors,mul_comm (windowScale a b s * windowScale a b t)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (cosh_pos _)).le
  have dd:0≤edge s a*edge t a-edge s b*edge t b:=sub_nonneg.mpr
    (mul_le_mul (edge_lt _ ab).le (edge_lt _ ab).le (edge_pos _ _).le (edge_pos _ _).le)
  have ss:=scale_sq s ab
  have tt:=scale_sq t ab
  have p:(windowScale a b s*windowScale a b t)^2≤(edge s a*edge t a-edge s b*edge t b)^2:=by
    rw [mul_pow,ss,tt]
    nlinarith [sq_nonneg (edge s a*edge t b-edge t a*edge s b)]
  exact (sq_le_sq₀ (mul_nonneg (scale_pos _ ab).le (scale_pos _ ab).le) dd).1 p
#print axioms window_comparison
#print axioms window_diag
end KiwiLean.R033
