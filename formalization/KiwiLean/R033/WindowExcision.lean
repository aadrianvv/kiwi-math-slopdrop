import KiwiLean.R033.SechShift
/-! Excising any block of length T from the finite-noise test costs at
most the reciprocal of actual full, stationary sech survival on [0,T].
This direct finite-dimensional Slepian + Gaussian association argument
is independent of the endpoint translation and of the rarity or shape
of the other constraints. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem window_interval_lower (L:PathLaw stationary) {a b:ℝ} (ha:0≤a) (ab:a<b)
    (Q:PathLaw (windowKernel a b)) (u:ℝ) {T:ℝ} (ht:0≤T):
    survival L.samples L.μ T ≤ Q.μ.real (below Q.X (Icc u (u+T)) 0):=by
  let Z:=fun w t=>Q.X (u+t) w
  have hc:∀ᵐ w ∂Q.μ,Continuous (Z w):=ae_of_all _ (fun w=>(Q.cont w).comp (continuous_const.add continuous_id))
  have g (s:Finset ℝ):gridProb L.samples L.μ s≤gridProb Z Q.μ s:=by
    rw [←sech_grid_shift L u s]
    exact finite_window_dominates ha ab L Q (fun i:s=>u+(i:ℝ)) 0 (fun _=>le_rfl)
  have f:=survival_le_of_grid (X:=L.samples) (Y:=Z) ht (show (0:ℝ)≤1 by norm_num)
    L.meas (ae_of_all _ L.cont) (fun t=>Q.meas (u+t)) hc (fun s _=>by simpa only [Real.rpow_one] using g s)
  rw [Real.rpow_one] at f
  apply f.trans_eq
  unfold survival;apply congrArg Q.μ.real;ext w;constructor
  · intro h t ht';simpa [Z] using h (t-u) ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  · intro h t ht';exact h (u+t) ⟨by linarith [ht'.1],by linarith [ht'.2]⟩

theorem kac_window_excision (L:PathLaw stationary) {a b:ℝ} (ha:0≤a) (ab:a<b)
    (Q:PathLaw (windowKernel a b)) (u:ℝ) {T:ℝ} (ht:0≤T) (outside:Set ℝ) (ne:outside.Nonempty)
    {k c:ℝ→ℝ} (ck:Continuous k) (hc:∀t∈Icc u (u+T),0≤c t):
    Q.μ.real (below Q.X outside k)*survival L.samples L.μ T ≤
    Q.μ.real (below Q.X outside k∩below Q.X (Icc u (u+T)) c):=by
  have pos (s t:ℝ):0≤cov[Q.X s,Q.X t;Q.μ]:=by
    rw [Q.covar]
    exact (mul_nonneg (mul_nonneg (scale_pos s ab).le (scale_pos t ab).le)
      (inv_pos.mpr (cosh_pos _)).le).trans (window_comparison s t ab)
  have g:=continuous_blocks Q.gaussian Q.mean pos Q.meas (ae_of_all _ Q.cont) ne
    (nonempty_Icc.mpr (le_add_of_nonneg_right ht : u≤u+T)) ck (continuous_const (y:=(0:ℝ)))
  exact (mul_le_mul_of_nonneg_left (window_interval_lower L ha ab Q u ht) measureReal_nonneg).trans
    (g.trans (measureReal_mono (fun w hw=>⟨hw.1,fun t hit=>(hw.2 t hit).trans (hc t hit)⟩)))
#print axioms window_interval_lower
#print axioms kac_window_excision
end KiwiLean.R033

