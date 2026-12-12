import RadialLogParameter
namespace KiwiLean.P3a
open Polynomial Filter
open scoped Topology BigOperators

noncomputable def radialPoint (ζ : ℂ) (x : ℝ) : ℂ :=
  (radialParameter x : ℂ) * ζ

theorem radialPoint_norm {ζ : ℂ} (hζ : ‖ζ‖=1) (x : ℝ) :
    ‖radialPoint ζ x‖=radialParameter x := by
  rw [radialPoint,norm_mul,hζ,mul_one,Complex.norm_real,Real.norm_of_nonneg (radialParameter_pos x).le]

theorem radialPoint_tendsto (ζ : ℂ) :
    Tendsto (radialPoint ζ) atTop (𝓝 ζ) := by
  have H := (Complex.continuous_ofReal.continuousAt.tendsto.comp radialParameter_tendsto_one).mul
    (tendsto_const_nhds (x:=ζ))
  simpa only [Complex.ofReal_one,one_mul] using (show
    Tendsto (fun x => radialPoint ζ x) atTop (𝓝 ((↑(1:ℝ):ℂ)*ζ)) from H)

theorem radialPoint_sub_norm {ζ : ℂ} (hζ : ‖ζ‖=1) (x : ℝ) :
    ‖radialPoint ζ x - ζ‖=1-radialParameter x := by
  have H : radialPoint ζ x - ζ = ((radialParameter x : ℂ)-1)*ζ := by unfold radialPoint; ring
  rw [H,norm_mul,hζ,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (radialParameter_lt_one x).le)]
  ring

/-- On a radial path approaching a point of the unit circle, a polynomial
has precisely its root multiplicity as the negative logarithmic slope. -/
theorem radial_polynomial_log_slope (P : ℂ[X]) (hP : P≠0) {ζ : ℂ} (hζ : ‖ζ‖=1) :
    Tendsto (fun x : ℝ => Real.log ‖P.eval (radialPoint ζ x)‖/x) atTop
      (𝓝 (-(P.rootMultiplicity ζ : ℝ))) := by
  obtain ⟨V,hV,hnt⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP ζ
  have hn : V.eval ζ≠0 := by
    intro he
    exact hnt (Polynomial.dvd_iff_isRoot.mpr he)
  have heval : Tendsto (fun x => V.eval (radialPoint ζ x)) atTop (𝓝 (V.eval ζ)) :=
    V.continuous.continuousAt.tendsto.comp (radialPoint_tendsto ζ)
  have hnz : ∀ᶠ x in atTop, V.eval (radialPoint ζ x) ≠ 0 := heval.eventually_ne hn
  have hnorm := heval.norm
  have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hn)).tendsto.comp hnorm
  have hp := hlog.div_atTop tendsto_id
  have hprod := (radial_log_gap_slope.const_mul (P.rootMultiplicity ζ:ℝ)).add hp
  have hprod' : Tendsto
    (fun x : ℝ => (P.rootMultiplicity ζ:ℝ)*(Real.log (1-radialParameter x)/x) +
      (Real.log ‖V.eval (radialPoint ζ x)‖/x)) atTop (𝓝 (-(P.rootMultiplicity ζ:ℝ))) := by
    simpa only [mul_neg,mul_one,add_zero,Function.comp_def,id_eq] using hprod
  apply hprod'.congr'
  filter_upwards [hnz] with x hx
  have hr := sub_pos.mpr (radialParameter_lt_one x)
  rw [show P.eval (radialPoint ζ x) =
      (radialPoint ζ x-ζ)^P.rootMultiplicity ζ * V.eval (radialPoint ζ x) by
        conv_lhs => rw [hV,eval_mul,eval_pow,eval_sub,eval_X,eval_C],norm_mul,norm_pow,
    radialPoint_sub_norm hζ,Real.log_mul (pow_ne_zero _ hr.ne') (norm_ne_zero_iff.mpr hx),
    Real.log_pow,add_div]
  ring

/-- The factor 1−z contributes exactly one to the order at 1 and zero at
any other point of the unit circle. -/
theorem radial_one_sub_log_slope {ζ : ℂ} (hζ : ‖ζ‖=1) :
    Tendsto (fun x : ℝ => Real.log ‖1-radialPoint ζ x‖/x) atTop
      (𝓝 (if ζ=1 then -1 else 0)) := by
  classical
  by_cases h : ζ=1
  · subst ζ
    rw [ite_eq_left rfl]
    have he (x : ℝ) : ‖1-radialPoint 1 x‖ = 1-radialParameter x := by
      rw [norm_sub_rev,radialPoint_sub_norm (norm_one : ‖(1:ℂ)‖=1)]
    simpa only [he] using radial_log_gap_slope
  · rw [ite_eq_right h]
    have hsub : Tendsto (fun x => 1-radialPoint ζ x) atTop (𝓝 (1-ζ)) :=
      tendsto_const_nhds.sub (radialPoint_tendsto ζ)
    have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))).tendsto.comp hsub.norm
    exact hlog.div_atTop tendsto_id

#print axioms radial_polynomial_log_slope
#print axioms radial_one_sub_log_slope
end KiwiLean.P3a
