import KiwiLean.R033.QuantileMoment
/-! Effective one-dimensional transport from Kolmogorov distance and
fourth moments, with absolute constants and both marginal laws exact.
The bound suffices at exponentially growing block scales. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
theorem fourth_cdf_tail (ν:Measure ℝ) [IsProbabilityMeasure ν] {R:ℝ} (pos:0<R)
    (int:Integrable (fun x:ℝ=>x^4) ν):R^4*ν.real {x:ℝ|R< |x|} ≤ ∫x,x^4 ∂ν:=by
  let S:=fun x:ℝ=>x^4
  have H:=mul_meas_ge_le_integral_of_nonneg (μ:=ν) (f:=S) (ae_of_all _ (fun x=>by dsimp only [S];positivity)) int (R^4)
  have incl:{x:ℝ|R< |x|}⊆ {x:ℝ|R^4≤S x}:=by
    intro x hx
    change R^4≤x^4
    simpa only [S,(show Even (4:ℕ) by decide).pow_abs] using pow_le_pow_left₀ pos.le (le_of_lt hx) 4
  exact (mul_le_mul_of_nonneg_left (measureReal_mono incl) (by positivity)).trans H

theorem quantile_grid_transport (ν ρ:Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (k:ℕ) (hk:0<k) {e:ℝ} (dist:∀x:ℝ,|cdf ν x-cdf ρ x|≤e)
    (v:MemLp (fun x:ℝ=>x) 2 ν) (r:MemLp (fun x:ℝ=>x) 2 ρ)
    (v4:Integrable (fun x:ℝ=>x^4) ν) (r4:Integrable (fun x:ℝ=>x^4) ρ):
    (∫u,(quantVal ν u-quantVal ρ u)^2 ∂quantUniform) ≤
      (1+9*((∫x,x^4 ∂ν)+(∫x,x^4 ∂ρ)))/(k:ℝ)^2+6*(k:ℝ)^4*e:=by
  let R:ℝ:=k
  have pos:0<R:=by dsimp only [R];exact_mod_cast hk
  have one:1≤R:=by dsimp only [R];exact_mod_cast hk
  have ep:0≤e:=(abs_nonneg _).trans (dist 0)
  have cap:2*R≤((2*k^2:ℕ):ℝ)*(1/R):=by push_cast;change 2*R≤(2*R^2)*(1/R);field_simp;linarith
  have Q:=quantile_moment_bound ν ρ (2*k^2) (R:=R) (h:=1/R) (L:=R) (one_div_pos.mpr pos) pos cap
    (fun i=>dist _) v r v4 r4
  have T:=add_le_add (fourth_cdf_tail ν pos v4) (fourth_cdf_tail ρ pos r4)
  have K:R^2*(ν.real {x:ℝ|R< |x|}+ρ.real {x:ℝ|R< |x|}) ≤
      ((∫x,x^4 ∂ν)+(∫x,x^4 ∂ρ))/R^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
    nlinarith only [T]
  have F:2*((2*k^2:ℕ):ℝ)+2≤6*R^2:=by
    push_cast;change 2*(2*R^2)+2≤6*R^2
    nlinarith only [one, sq_nonneg (R-1)]
  have price:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right F ep) (sq_nonneg R)
  have calcprice:(1/R)^2+R^2*(ν.real {x:ℝ|R< |x|}+ρ.real {x:ℝ|R< |x|}+2*(((2*k^2:ℕ):ℝ)+1)*e)+
      (8/R^2)*((∫x,x^4 ∂ν)+(∫x,x^4 ∂ρ))≤
      (1+9*((∫x,x^4 ∂ν)+(∫x,x^4 ∂ρ)))/R^2+6*R^4*e:=by
    have X:(1+9*((∫x,x^4 ∂ν)+(∫x,x^4 ∂ρ)))/R^2=(1/R)^2+
        ((∫x,x^4 ∂ν)+(∫x,x^4 ∂ρ))/R^2+(8/R^2)*((∫x,x^4 ∂ν)+(∫x,x^4 ∂ρ)):=by ring
    rw [X]
    nlinarith only [K,price]
  exact Q.trans calcprice
#print axioms quantile_grid_transport
end KiwiLean.R033
