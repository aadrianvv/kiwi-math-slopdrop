import KiwiLean.P4a.TiltField

/-! Any fixed rank-one Gaussian translation loses an arbitrarily
small power of probability, uniformly over all countable tests. -/
namespace KiwiLean.P4a.Isonormal
open Set MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P} {b : E}

private theorem tilt_moment {X : Ω → ℝ} (hX : Measurable X)
    (hg : HasLaw X (gaussianReal 0 1) P) (a r : ℝ) :
    (∫⁻ ω, (ENNReal.ofReal (tilt a (X ω)))^r ∂P) ≠ ∞ := by
  have hh : Integrable (fun x ↦ exp ((r*a)*x)) (P.map X) := by
    rw [hg.map_eq]
    exact integrable_exp_mul_gaussianReal _
  have hi : Integrable (fun ω ↦ (tilt a (X ω))^r) P := by
    refine ((hh.comp_measurable hX).mul_const (exp (-(r*a^2/2)))).congr ?_
    exact Eventually.of_forall fun ω ↦ by
      simp only [Function.comp_apply,tilt,← Real.exp_add,← Real.exp_mul]
      ring_nf
  have ht (x : ℝ) : 0 < tilt a x := exp_pos _
  simp_rw [ENNReal.ofReal_rpow_of_pos (ht _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ ↦ (Real.rpow_pos_of_pos (ht _) _).le)]
  exact ENNReal.ofReal_ne_top

theorem tilt_cost {X : Ω → ℝ} (hX : Measurable X)
    (hg : HasLaw X (gaussianReal 0 1) P) (a r : ℝ) (hr : 1 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : Set Ω, MeasurableSet A →
      (P.withDensity (fun ω ↦ ENNReal.ofReal (tilt a (X ω)))).real A ≤
        K*(P.real A)^(1-1/r) := by
  let _ := hg.hasGaussianLaw.isProbabilityMeasure
  let d := fun ω ↦ ENNReal.ofReal (tilt a (X ω))
  have hd : Measurable d := ((tilt_meas _).comp hX).ennreal_ofReal
  let B := (∫⁻ ω, (d ω)^r ∂P)^(1/r)
  have hr' : 0 < r := zero_lt_one.trans hr
  have hh : 0 ≤ 1 - 1/r := sub_nonneg.mpr ((div_le_iff₀ hr').mpr (by linarith))
  have hB : B ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (tilt_moment hX hg a r)).ne
  refine ⟨B.toReal+1,by positivity,fun A hA ↦ ?_⟩
  have hc := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := P.restrict A)
    (by norm_num : (0:ℝ) < 1) hr.le hd.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_enorm,enorm_eq_self,
    ENNReal.rpow_one,div_one,Measure.restrict_apply_univ] at hc
  have hu : (P.withDensity d) A ≤ B*(P A)^(1-1/r) := by
    rw [withDensity_apply _ hA]
    exact hc.trans (mul_le_mul' (ENNReal.rpow_le_rpow
      (setLIntegral_le_lintegral _ _) (by positivity)) le_rfl)
  have hf := ENNReal.mul_ne_top hB
    (ENNReal.rpow_lt_top_of_nonneg hh (measure_ne_top P A)).ne
  refine (ENNReal.toReal_mono hf hu).trans ?_
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow (P A)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)

theorem tilt_tests (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (hb : ‖b‖ = 1) (a r : ℝ) (hr : 1 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [Countable ι] (u : ι → E) (g : ι → ℝ),
      P.real {ω | ∀ i, J (u i) ω - a*⟪u i,b⟫ ≤ g i} ≤
        K*(P.real {ω | ∀ i, J (u i) ω ≤ g i})^(1-1/r) := by
  obtain ⟨K,hK,h⟩ := tilt_cost (eval_meas J b) (standard_coord hJ hb) (-a) r hr
  refine ⟨K,hK,?_⟩
  intro ι _ u g
  let A := {z : ι → ℝ | ∀ i, z i ≤ g i}
  have hA : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
  have hm : Measurable (fun ω i ↦ J (u i) ω) := Measurable.of_eval (fun _ ↦ eval_meas _ _)
  have hT : Measurable (fun ω i ↦ J (u i) ω + -a*⟪u i,b⟫) :=
    Measurable.of_eval (fun _ ↦ (eval_meas _ _).add_const _)
  have he := congrArg (fun Q : Measure (ι → ℝ) ↦ Q.real A) (tilt_field hJ hb u (-a))
  rw [map_measureReal_apply hT hA,map_measureReal_apply hm hA] at he
  simp only [neg_mul,← sub_eq_add_neg] at he
  exact he.trans_le (h _ (hm hA))

#print axioms tilt_cost
#print axioms tilt_tests
end
end KiwiLean.P4a.Isonormal
