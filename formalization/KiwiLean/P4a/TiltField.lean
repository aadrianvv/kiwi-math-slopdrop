import KiwiLean.P4a.TiltScalar

/-! Exact rank-one translation formula for a countable block. The
density depends only on the chosen standard normal coordinate. -/
namespace KiwiLean.P4a.Isonormal
open Set MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P} {b : E}

theorem standard_coord (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (hb : ‖b‖ = 1) : HasLaw ⇑(J b) (gaussianReal 0 1) P := by
  have he : ‖b‖₊ = 1 := NNReal.coe_injective hb
  simpa only [he,one_pow] using hJ b

theorem tilt_field [Countable ι] (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (hb : ‖b‖ = 1) (u : ι → E) (a : ℝ) :
    P.map (fun ω i ↦ J (u i) ω + a * ⟪u i,b⟫) =
      (P.withDensity (fun ω ↦ ENNReal.ofReal (tilt a (J b ω)))).map
        (fun ω i ↦ J (u i) ω) := by
  let _ := (hJ b).hasGaussianLaw.isProbabilityMeasure
  let c := fun i ↦ ⟪u i,b⟫
  let v := fun i ↦ u i - c i • b
  let Y := fun ω i ↦ J (v i) ω
  have hv (i : ι) : ⟪b,v i⟫ = 0 := by
    rw [real_inner_comm]
    simp only [v,c,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hb,one_pow,mul_one,sub_self]
  have hi : IndepFun ⇑(J b) Y P :=
    (eval_indep hJ (fun _ : Unit ↦ b) v (fun _ ↦ hv)).comp
      (measurable_pi_apply ()) measurable_id
  have hy : Measurable Y := Measurable.of_eval (fun _ ↦ eval_meas _ _)
  let F := fun (p : ℝ × (ι → ℝ)) i ↦ p.2 i + c i * p.1
  have hm : Measurable F := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).add (measurable_fst.const_mul _)
  have hr : ∀ᵐ ω ∂P, ∀ i, Y ω i = J (u i) ω - c i * J b ω := by
    refine ae_all_iff.mpr fun i ↦ ?_
    dsimp only [Y,v]
    rw [map_sub,map_smul]
    filter_upwards [Lp.coeFn_sub (J (u i)) (c i • J b),Lp.coeFn_smul (c i) (J b)]
      with ω h₁ h₂
    exact h₁.trans (congrArg (fun z ↦ J (u i) ω - z) h₂)
  have hs := congrArg (Measure.map F) (tilt_pair (eval_meas J b) (standard_coord hJ hb) hy hi a)
  rw [Measure.map_map hm (((eval_meas J b).add_const a).prodMk hy),
    Measure.map_map hm ((eval_meas J b).prodMk hy)] at hs
  have h₀ : (F ∘ (fun ω ↦ (J b ω,Y ω))) =ᵐ[P] (fun ω i ↦ J (u i) ω) := by
    filter_upwards [hr] with ω hω
    funext i
    exact (congrArg (· + c i * J b ω) (hω i)).trans (sub_add_cancel _ _)
  have h₁ : (F ∘ (fun ω ↦ (J b ω + a,Y ω))) =ᵐ[P]
      (fun ω i ↦ J (u i) ω + a * ⟪u i,b⟫) := by
    filter_upwards [hr] with ω hω
    funext i
    change Y ω i + c i * (J b ω + a) = J (u i) ω + a * c i
    rw [hω i]
    ring
  rwa [Measure.map_congr (h₀.filter_mono (withDensity_absolutelyContinuous _ _).ae_le),
    Measure.map_congr h₁] at hs

#print axioms tilt_field
end
end KiwiLean.P4a.Isonormal
