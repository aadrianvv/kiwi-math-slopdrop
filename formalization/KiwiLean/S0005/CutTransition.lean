import KiwiLean.S0005.CutHeat
import KiwiLean.S0005.ModeMeasurable

/-! # Heat evolution tested against events determined by the past -/
noncomputable section
namespace KiwiLean.S0005.Cut
open ProbabilityTheory MeasureTheory Real Set
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  [IsProbabilityMeasure μ]

def Past (W : ℝ → Ω → ℂ) (s : ℝ) (A : Set Ω) : Prop :=
  MeasurableSet[MeasurableSpace.comap (history W s) inferInstance] A

omit [IsProbabilityMeasure μ] in
theorem Past.meas {s : ℝ} {A : Set Ω} (p : Past W s A) (h : Brownian μ W) :
    MeasurableSet A := (h.history_meas s).comap_le A p

theorem heat_test (h : Brownian μ W) {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ 1) {A : Set Ω} (p : Past W s A) :
    ∫ ω in A, heat a (W t ω) ∂μ = ∫ ω in A, heat (a+(t-s)) (W s ω) ∂μ := by
  classical
  have m := p.meas h
  obtain ⟨B,mB,rfl⟩ := p
  let f (z : (ℝ → ℂ) × ℂ) := if z.1 ∈ B then heat a (z.1 s + z.2) else 0
  have mf : Measurable f := by
    exact Measurable.ite (measurable_fst mB) (by unfold heat; fun_prop) measurable_const
  have hf : Integrable f ((μ.map (history W s)).prod (planeNormal (t-s))) := by
    refine Integrable.of_bound mf.aestronglyMeasurable (1/a) (ae_of_all _ fun z => ?_)
    unfold f
    split
    · rw [Real.norm_of_nonneg (heat_pos ha _).le]
      exact heat_le ha _
    · rw [norm_zero]; positivity
  have mp := h.history_meas s
  have md := (h.at_meas t).sub (h.at_meas s)
  have he := (h.indep hs hst ht).map_prod_eq_prod_map_map mp.aemeasurable md.aemeasurable
  rw [(h.increment hs hst ht).map_eq] at he
  have eq (ω : Ω) : history W s ω s = W s ω := by simp [history,max_eq_right hs]
  rw [← integral_indicator m, ← integral_indicator m]
  calc
    _ = ∫ z, f z ∂μ.map (fun ω => (history W s ω, (W t - W s) ω)) := by
      rw [integral_map (mp.prodMk md).aemeasurable mf.aestronglyMeasurable]
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by simp [f,indicator,eq]
    _ = _ := by
      rw [he,integral_prod f hf,integral_map mp.aemeasurable
        hf.integral_prod_left.aestronglyMeasurable]
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        by_cases b : history W s ω ∈ B
        · simp only [f,b,ite_true,indicator_of_mem (show ω ∈ history W s ⁻¹' B from b),eq]
          exact heat_step ha (sub_nonneg.mpr hst.le) _
        · simp [f,b,indicator]

#print axioms heat_test
end KiwiLean.S0005.Cut
