import KiwiLean.R007.GaussianExportMoment
/-! An explicit, finite L² bound for the density envelope under the
unconditioned marginal; the two boundary exports need not be independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped NNReal ENNReal
def exportSquareBound (B α A:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal (B^2*exp (2*α*(1+2*A)))*(4*ENNReal.ofReal (exp ((4*α*A)^2/4)))
theorem exportSquareBound_finite (B α A:ℝ):exportSquareBound B α A≠⊤:=by
  simp [exportSquareBound,ENNReal.mul_ne_top]
theorem gaussian_export_square {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω}
    {X Y:Ω→ℝ} {v u:ℝ≥0} (mx:Measurable X) (my:Measurable Y)
    (hx:HasLaw X (gaussianReal 0 v) P) (hy:HasLaw Y (gaussianReal 0 u) P)
    (vx:(v:ℝ)≤1/2) (vy:(u:ℝ)≤1/2) {B α A:ℝ} (bp:0<B) (ap:0≤α) (aa:0≤A):
    (∫⁻x,ENNReal.ofReal (B*(1+A*(2+|X x|+|Y x|))^α)^(2:ℝ) ∂P) ≤exportSquareBound B α A := by
  let s:=4*α*A
  let K:=B^2*exp (2*α*(1+2*A))
  let C:=ENNReal.ofReal (exp (s^2/4))
  let E:=fun (t:ℝ) (Z:Ω→ℝ) w=>ENNReal.ofReal (exp (t*Z w))
  have em (t:ℝ) (Z:Ω→ℝ) (m:Measurable Z):Measurable (E t Z):=(m.const_mul t).exp.ennreal_ofReal
  have bound {Z:Ω→ℝ} {l:ℝ≥0} (m:HasLaw Z (gaussianReal 0 l) P) (vl:(l:ℝ)≤1/2) (t:ℝ) (ht:t^2=s^2):
      (∫⁻w,E t Z w ∂P)≤C:=by simpa only [E,C,ht] using gaussian_export_mgf m vl t
  have point (x:Ω):ENNReal.ofReal (B*(1+A*(2+|X x|+|Y x|))^α)^(2:ℝ)≤
      ENNReal.ofReal K*(E s X x+E (-s) X x+E s Y x+E (-s) Y x):=by
    have H:=mul_le_mul_of_nonneg_left (packet_weight_scalar α A (X x) (Y x) ap aa) (sq_nonneg B)
    have J:(B*(1+A*(2+|X x|+|Y x|))^α)^2≤K*(exp (s*X x)+exp (-s*X x)+exp (s*Y x)+exp (-s*Y x)):=by
      rw [mul_pow];dsimp [K,s];rw [mul_assoc];exact H
    have pos:0≤B*(1+A*(2+|X x|+|Y x|))^α:=by positivity
    rw [ENNReal.rpow_two,←ENNReal.ofReal_pow pos]
    refine (ENNReal.ofReal_le_ofReal J).trans_eq ?_
    dsimp [E]
    rw [ENNReal.ofReal_mul (show 0≤K by dsimp [K];positivity)]
    rw [ENNReal.ofReal_add (p:=exp (s*X x)+exp (-s*X x)+exp (s*Y x)) (by positivity) (exp_pos _).le,
      ENNReal.ofReal_add (p:=exp (s*X x)+exp (-s*X x)) (by positivity) (exp_pos _).le,
      ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  calc
    _ ≤ _ := lintegral_mono point
    _ = ENNReal.ofReal K*((∫⁻x,E s X x ∂P)+(∫⁻x,E (-s) X x ∂P)+(∫⁻x,E s Y x ∂P)+(∫⁻x,E (-s) Y x ∂P)):=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right _ (em (-s) Y my),lintegral_add_right _ (em s Y my),lintegral_add_right _ (em (-s) X mx)]
    _≤ ENNReal.ofReal K*(C+C+C+C):=by
      apply mul_le_mul_right _ (ENNReal.ofReal K)
      exact add_le_add (add_le_add (add_le_add (bound hx vx s rfl) (bound hx vx (-s) (by ring))) (bound hy vy s rfl)) (bound hy vy (-s) (by ring))
    _=exportSquareBound B α A :=by dsimp [exportSquareBound,C,K,s];ring
#print axioms gaussian_export_square
end KiwiLean.R007.Gaussian
