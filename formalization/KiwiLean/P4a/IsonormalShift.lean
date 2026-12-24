import KiwiLean.P4a.IsonormalLaw

/-! A rank-one Cameron–Martin change of law for countably many observations.
Only a one-dimensional normal needs to be translated: its orthogonal
remainder is independent of it even if the observation law is singular. -/
namespace KiwiLean.P4a.Isonormal
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
noncomputable section

variable {E Ω ι α : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P}

omit [InnerProductSpace ℝ E] in
private theorem scalar_shift [IsProbabilityMeasure P] [MeasurableSpace α]
    {X : Ω → ℝ} {Y : Ω → α} (hX : Measurable X) (hY : Measurable Y)
    {b : E} (hb : b ≠ 0) (hg : HasLaw X (gaussianReal 0 (‖b‖₊^2)) P)
    (hi : IndepFun X Y P) (a : ℝ) :
    P.map (fun ω ↦ (X ω + a,Y ω)) ≪ P.map (fun ω ↦ (X ω,Y ω)) := by
  have hf : Measurable (fun ω ↦ X ω + a) := hX.add_const _
  have hi' : IndepFun (fun ω ↦ X ω + a) Y P :=
    hi.comp (measurable_id.add_const a) measurable_id
  rw [hi'.map_prod_eq_prod_map_map hf.aemeasurable hY.aemeasurable,
    hi.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    (gaussianReal_add_const hg a).map_eq,hg.map_eq]
  have hv : ‖b‖₊^2 ≠ 0 := pow_ne_zero _ (nnnorm_ne_zero_iff.mpr hb)
  exact ((gaussianReal_absolutelyContinuous _ hv).trans
    (gaussianReal_absolutelyContinuous' _ hv)).prod (le_refl _).absolutelyContinuous

theorem shift_ac [Countable ι] (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : ι → E) (b : E) (m : ℝ) :
    P.map (fun ω i ↦ J (u i) ω + m * ⟪u i,b⟫) ≪ P.map (fun ω i ↦ J (u i) ω) := by
  by_cases hb : b = 0
  · subst b
    simp
    exact (le_refl _).absolutelyContinuous
  let _ := (hJ b).hasGaussianLaw.isProbabilityMeasure
  let c := fun i ↦ ⟪u i,b⟫ / ‖b‖^2
  let v := fun i ↦ u i - c i • b
  let Y := fun ω i ↦ J (v i) ω
  have hc : ‖b‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
  have he (i : ι) : c i * ‖b‖^2 = ⟪u i,b⟫ := div_mul_cancel₀ _ hc
  have hv (i : ι) : ⟪b,v i⟫ = 0 := by
    rw [real_inner_comm]
    simp only [v,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,sub_self]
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
  let a := m * ‖b‖^2
  have hs := (scalar_shift (eval_meas J b) hy hb (hJ b) hi a).map hm
  rw [Measure.map_map hm (((eval_meas J b).add_const a).prodMk hy),
    Measure.map_map hm ((eval_meas J b).prodMk hy)] at hs
  have h₀ : (F ∘ (fun ω ↦ (J b ω,Y ω))) =ᵐ[P] (fun ω i ↦ J (u i) ω) := by
    filter_upwards [hr] with ω hω
    funext i
    exact (congrArg (· + c i * J b ω) (hω i)).trans (sub_add_cancel _ _)
  have h₁ : (F ∘ (fun ω ↦ (J b ω + a,Y ω))) =ᵐ[P]
      (fun ω i ↦ J (u i) ω + m * ⟪u i,b⟫) := by
    filter_upwards [hr] with ω hω
    funext i
    change Y ω i + c i * (J b ω + m * ‖b‖^2) = _
    rw [hω i,← he i]
    ring
  rwa [Measure.map_congr h₀,Measure.map_congr h₁] at hs

#print axioms shift_ac
end
end KiwiLean.P4a.Isonormal
