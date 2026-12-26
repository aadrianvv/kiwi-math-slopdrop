import KiwiLean.R033.QuantileGrid
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
/-! An actual L² distance bound for the monotone coupling of two
arbitrary real laws. A fourth-moment truncation turns the grid estimate
into a strong (not only distributional) comparison. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
theorem fourth_sub_bound (x y:ℝ):(x-y)^4≤8*(x^4+y^4):=by
  have p:(x-y)^2≤2*(x^2+y^2):=by nlinarith only [sq_nonneg (x+y)]
  have q:=pow_le_pow_left₀ (sq_nonneg (x-y)) p 2
  nlinarith only [q,sq_nonneg (x^2-y^2)]
theorem two_thresholds (x y:ℝ) {h L:ℝ} (_hh:0≤h) (hL:0<L):
    (x-y)^2 ≤ h^2+(if h< |x-y| then L^2 else 0)+8*(x^4+y^4)/L^2:=by
  have q0:0≤8*(x^4+y^4)/L^2:=by positivity
  split_ifs with k
  · by_cases s:|x-y|≤L
    · have g:=(pow_le_pow_left₀ (abs_nonneg _) s 2)
      rw [sq_abs] at g;linarith only [g,q0,sq_nonneg h]
    · have s2:L^2≤(x-y)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ hL.le (le_of_not_ge s) 2
      have j:(x-y)^2≤8*(x^4+y^4)/L^2:=(le_div_iff₀ (sq_pos_of_pos hL)).mpr
        ((mul_le_mul_of_nonneg_left s2 (sq_nonneg _)).trans (by nlinarith only [fourth_sub_bound x y]))
      linarith only [j,sq_nonneg h,sq_nonneg L]
  · have j:=pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt k) 2
    rw [sq_abs] at j;linarith only [j,q0]
theorem quantile_moment_bound (ν ρ:Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (M:ℕ) {R h e L:ℝ} (hh:0<h) (hL:0<L) (cap:2*R≤(M:ℝ)*h)
    (kd:∀i:Fin (M+1),|cdf ν (cutGrid R h i)-cdf ρ (cutGrid R h i)|≤e)
    (v:MemLp (fun x:ℝ=>x) 2 ν) (r:MemLp (fun x:ℝ=>x) 2 ρ)
    (v4:Integrable (fun x:ℝ=>x^4) ν) (r4:Integrable (fun x:ℝ=>x^4) ρ):
    (∫u,(quantVal ν u-quantVal ρ u)^2 ∂quantUniform) ≤
      h^2+L^2*(ν.real {x:ℝ|R< |x|}+ρ.real {x:ℝ|R< |x|}+2*(M+1)*e)+
      (8/L^2)*((∫x,x^4 ∂ν)+(∫x,x^4 ∂ρ)):=by
  let X:=quantVal ν
  let Y:=quantVal ρ
  let B:Set ℝ:={u|h< |X u-Y u|}
  have me:MeasurableSet B:=measurableSet_lt measurable_const (continuous_abs.measurable.comp ((quant_meas ν).sub (quant_meas ρ)))
  have intX:MemLp X 2 quantUniform:=v.comp_measurePreserving (quantile_law ν)
  have intY:MemLp Y 2 quantUniform:=r.comp_measurePreserving (quantile_law ρ)
  have power (μ:Measure ℝ) [IsProbabilityMeasure μ] (a:Integrable (fun x:ℝ=>x^4) μ):
      Integrable (fun u=>(quantVal μ u)^4) quantUniform ∧
      (∫u,(quantVal μ u)^4 ∂quantUniform)=∫x,x^4 ∂μ:=by
    have H:=quantile_law μ
    have U:Integrable (fun x:ℝ=>x^4) (quantUniform.map (quantVal μ)):=H.map_eq.symm ▸ a
    refine ⟨U.comp_measurable H.measurable,?_⟩
    exact (integral_map H.measurable.aemeasurable U.aestronglyMeasurable).symm.trans (congrArg (fun m:Measure ℝ=>∫x,x^4 ∂m) H.map_eq)
  obtain ⟨iX,pX⟩:=power ν v4
  obtain ⟨iY,pY⟩:=power ρ r4
  have ind:Integrable (B.indicator (fun _:ℝ=>L^2)) quantUniform:=(integrable_const _).indicator me
  have both:Integrable (fun u=>X u^4+Y u^4) quantUniform:=iX.add iY
  have ub:∀u,(X u-Y u)^2≤h^2+B.indicator (fun _=>L^2) u+(8/L^2)*(X u^4+Y u^4):=by
    intro u
    have T:=two_thresholds (X u) (Y u) hh.le hL
    simpa only [Set.indicator,Set.mem_ofPred_eq,B,div_eq_mul_inv,mul_right_comm] using T
  have H:=integral_mono (intX.sub intY).integrable_sq (((integrable_const _).add ind).add (both.const_mul (8/L^2))) ub
  let F₁:ℝ→ℝ:=fun _=>h^2
  let F₂:ℝ→ℝ:=B.indicator (fun _:ℝ=>L^2)
  let F₃:ℝ→ℝ:=fun w=>(8/L^2)*(X w^4+Y w^4)
  change _≤∫u,((F₁+F₂)+F₃) u ∂quantUniform at H
  rw [integral_add' ((integrable_const (h^2)).add ind) (both.const_mul (8/L^2)),
    integral_add' (integrable_const (h^2)) ind,integral_const,probReal_univ,one_smul,integral_indicator_const _ me,smul_eq_mul,
    integral_const_mul,integral_add iX iY] at H
  change _≤h^2+quantUniform.real B*L^2+(8/L^2)*((∫u,(quantVal ν u)^4 ∂quantUniform)+(∫u,(quantVal ρ u)^4 ∂quantUniform)) at H
  rw [pX,pY,mul_comm (quantUniform.real B)] at H
  exact H.trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (quantile_grid_error ν ρ M hh cap kd) (sq_nonneg L)) _) _)
#print axioms quantile_moment_bound
end KiwiLean.R033
