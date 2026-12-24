import KiwiLean.R007.DurfeeCompactProfile
/-! Ratio form of the Durfee-side local central limit theorem: this
is the actual probability ratio of any two standardized near-central
sides, not just the bound on a postulated Gaussian measure. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open Real Filter MeasureTheory
open scoped Topology

theorem side_relative_gaussian (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop)
    (u v:ℕ→ℕ) {x y:ℝ}
    (hu:Tendsto (fun n=>loc (M n) (u n)) atTop (𝓝 x))
    (hv:Tendsto (fun n=>loc (M n) (v n)) atTop (𝓝 y)):
    Tendsto (fun n=>(sideLaw (expTilt (M n) (P n))).real {u n}/
      (sideLaw (expTilt (M n) (P n))).real {v n}) atTop (𝓝 (exp (-2*(x^2-y^2)))) := by
  let W n:=fun i=>sideWeight (expTilt (M n) (P n)) i
  let Y n:=loc (M n) (u n)
  let Z n:=loc (M n) (v n)
  let C:=2+|x|+|y|
  have Cp:0<C:=by dsimp [C];positivity
  have Bx:|x|<C:=by dsimp [C];linarith only [abs_nonneg y]
  have By:|y|<C:=by dsimp [C];linarith only [abs_nonneg x]
  have us:∀ᶠ n in atTop,|Y n|≤C:=((continuous_abs.continuousAt.tendsto.comp hu).eventually_lt_const Bx).mono fun _ h=>h.le
  have vs:∀ᶠ n in atTop,|Z n|≤C:=((continuous_abs.continuousAt.tendsto.comp hv).eventually_lt_const By).mono fun _ h=>h.le
  have st:=Real.tendsto_sqrt_atTop.comp large
  let err n:=log (W n (u n))-log (W n (v n))+2*(Y n)^2-2*(Z n)^2
  have E:Tendsto err atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr;intro ε ep
    let e:=ε/(16*(C^2+1))
    have e0:0<e:=by dsimp [e];positivity
    obtain ⟨r,rp,H⟩:=shape_linear e0
    have ts:Tendsto (fun n=>C/sqrt (M n)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop st
    have A:4*e*C^2≤ε/4:=by
      dsimp [e];have D:0<C^2+1:=by positivity
      rw [show 4*(ε/(16*(C^2+1)))*C^2=(ε*C^2/4)/(C^2+1) by field_simp [D.ne'];ring]
      apply (div_le_iff₀ D).mpr;nlinarith only [ep]
    filter_upwards [us,vs,ts.eventually_lt_const rp,ts.eventually_lt_const (show 0<ε/8 by positivity)] with n a b k t
    have S:=compact_log_ratio (P n) Cp.le e0.le H k (u n) (v n) a b
    change |err n|≤_ at S
    rw [Real.dist_eq,sub_zero]
    rw [mul_div_assoc] at S
    linarith only [S,A,t,ep]
  have G: Tendsto (fun n=>log (W n (u n))-log (W n (v n))) atTop (𝓝 (-2*(x^2-y^2))) := by
    have H:=((E.sub ((hu.pow 2).const_mul 2)).add ((hv.pow 2).const_mul 2))
    convert H using 1
    · funext i;dsimp [err,Y,Z];ring
    · congr 1;ring
  have final:=Real.continuous_exp.continuousAt.tendsto.comp G
  apply final.congr'
  filter_upwards with n
  change exp (log (W n (u n))-log (W n (v n)))=_
  rw [Real.exp_sub,Real.exp_log (sideWeight_pos _ _),Real.exp_log (sideWeight_pos _ _),
    sideLaw_atom,sideLaw_atom,div_div_div_cancel_right₀ (normalizer_pos _).ne']
#print axioms side_relative_gaussian
end KiwiLean.R007.SideCLT
