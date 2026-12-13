import KiwiLean.P4a.TiltField

/-! Translate a countable two-part barrier by a rank-one tilt.
Only the future part must have a prescribed deterministic response. -/
namespace KiwiLean.P4a.Isonormal
open Set MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E Ω ι κ : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →ₗᵢ[ℝ] Lp ℝ 2 P} {b : E}
    [Countable ι] [Countable κ]

theorem barrier_meas (J : E →ₗᵢ[ℝ] Lp ℝ 2 P) (u : ι → E) (d : ι → ℝ) :
    MeasurableSet {ω | ∀ i, J (u i) ω ≤ d i} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (eval_meas J _) measurable_const

theorem barrier_tilt (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (hb : ‖b‖ = 1) (u : ι → E) (v : κ → E) (a : ℝ)
    (d : ι → ℝ) (e : κ → ℝ) (hv : ∀ j, a * ⟪v j,b⟫ = -e j) :
    P {ω | (∀ i, J (u i) ω ≤ d i) ∧ (∀ j, J (v j) ω ≤ e j)} =
      ∫⁻ ω in {ω | ∀ j, J (v j) ω ≤ 0},
        {ω | ∀ i, J (u i) ω ≤ d i + a * ⟪u i,b⟫}.indicator
          (fun ω ↦ ENNReal.ofReal (tilt a (J b ω))) ω ∂P := by
  let U := Sum.elim u v
  let F (z : ι ⊕ κ → ℝ) := (∀ i, z (.inl i) ≤ d i + a * ⟪u i,b⟫) ∧
    (∀ j, z (.inr j) ≤ 0)
  have hm : MeasurableSet {z | F z} := by
    simp only [F,ofPred_and,ofPred_forall]
    exact (MeasurableSet.iInter fun i ↦
      measurableSet_le (measurable_pi_apply (Sum.inl i : ι ⊕ κ)) measurable_const).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_pi_apply (Sum.inr j : ι ⊕ κ)) measurable_const)
  have h := congrArg (fun μ : Measure (ι ⊕ κ → ℝ) ↦ μ {z | F z}) (tilt_field hJ hb U a)
  have h₁ : Measurable (fun ω i ↦ J (U i) ω + a * ⟪U i,b⟫) :=
    Measurable.of_eval fun i ↦ (eval_meas J _).add_const _
  have h₂ : Measurable (fun ω i ↦ J (U i) ω) :=
    Measurable.of_eval fun i ↦ eval_meas J _
  rw [Measure.map_apply h₁ hm,Measure.map_apply h₂ hm,withDensity_apply _ (h₂ hm)] at h
  rw [lintegral_indicator (barrier_meas J u (fun i ↦ d i + a * ⟪u i,b⟫)),
    Measure.restrict_restrict (barrier_meas J u (fun i ↦ d i + a * ⟪u i,b⟫))]
  refine Eq.trans ?_ h
  congr 1
  ext ω
  simp only [mem_ofPred_eq,mem_preimage,F,U,Sum.elim_inl,Sum.elim_inr,hv,
    add_le_add_iff_right,← sub_eq_add_neg,sub_nonpos]

#print axioms barrier_tilt
end
end KiwiLean.P4a.Isonormal
