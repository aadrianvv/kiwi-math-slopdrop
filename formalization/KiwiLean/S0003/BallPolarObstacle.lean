import KiwiLean.S0003.BallSoftNear
/-! Genuine first-variation *lower* mechanism for a nonradial star obstacle.
No perimeter, smooth boundary, small-perturbation optimizer or shape derivative
is assumed. The actual radial obstacle β∫R(θ)^β appears with sharp constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_star_collar_lower (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x)
    (dc:Continuous D) (R:sphere (0:H) 1→ℝ) (rc:Continuous R)
    {B L ε:ℝ} (pos:∀θ,0<R θ) (bound:∀θ,R θ≤B) (bl:B≤L) (lp:0<L) (ep:0<ε) (e1:ε≤1)
    (dom:∀θ:sphere (0:H) 1,1≤F (R θ • θ.val)):
    (β:ℝ)*(1-ε)*(∫θ:sphere (0:H) 1,(R θ)^β ∂μ.toSphere) ≤
      ballDirichlet μ D 0 (2*L) +
      ((β:ℝ)*B^β/ε/L^(β+2))*(∫x in closedBall (0:H) (2*L),(F x)^2 ∂μ) :=by
  let c:=(β:ℝ)*B^β/ε/L^(β+2)
  let f:=fun θ:sphere (0:H) 1=>rayRead β D θ.val (2*L)
  let g:=fun θ:sphere (0:H) 1=>massRead β F θ.val (2*L)
  let z:=fun θ:sphere (0:H) 1=>(R θ)^β
  have t0:0≤2*L:=by linarith
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have fi:Integrable f μ.toSphere :=by simpa only [integrableOn_univ] using
    (rayRead_continuous β D dc (2*L)).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have gi:Integrable g μ.toSphere :=by simpa only [integrableOn_univ] using
    (massRead_continuous β F fc (2*L)).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have zc:Continuous z:=by unfold z;fun_prop
  have zi:Integrable z μ.toSphere:=integrableOn_univ.mp
    (zc.continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ)
  have p (θ:sphere (0:H) 1):(β:ℝ)*(1-ε)*z θ ≤ f θ+c*g θ :=by
    have sn:‖(θ:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using θ.property
    have price:=actual_ray_soft_price β bp (pos θ) ((bound θ).trans bl) ep e1 F D hd dc θ.val sn (dom θ)
    have cut:((β:ℝ)*(R θ)^β/ε/L^(β+2))*g θ ≤ c*g θ:=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos θ).le (bound θ) β) (Nat.cast_nonneg β)) ep.le)
        (pow_nonneg lp.le _)) (massRead_nonneg β F θ.val t0)
    calc
      _ = (β:ℝ)*(R θ)^β*(1-ε) :=by unfold z;ring
      _ ≤ f θ+((β:ℝ)*(R θ)^β/ε/L^(β+2))*g θ := price
      _ ≤ _ :=add_le_add le_rfl cut
  have q:=integral_mono (zi.const_mul ((β:ℝ)*(1-ε))) (fi.add (gi.const_mul c)) p
  change (∫θ:sphere (0:H) 1,(β:ℝ)*(1-ε)*z θ ∂μ.toSphere)≤
    ∫θ:sphere (0:H) 1,f θ+c*g θ ∂μ.toSphere at q
  rw [integral_const_mul,integral_add fi (gi.const_mul c),integral_const_mul] at q
  rw [actual_centered_energy μ β dim D dc 0 t0,actual_origin_mass μ β dim F fc t0]
  simpa only [zero_add] using q

#print axioms actual_star_collar_lower
end KiwiLean.S0003
