import KiwiLean.S0005.RawMoments
import KiwiLean.S0005.StoppedPath

/-! # Gaussian transition against arbitrary products of past occupations -/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  [IsProbabilityMeasure μ]

private theorem indep_integral {X : Type*} [MeasurableSpace X] {P : Ω → X} {D : Ω → ℂ}
    {ν : Measure ℂ} [IsProbabilityMeasure ν] (hp : Measurable P) (hd : Measurable D)
    (hl : HasLaw D ν μ) (hind : IndepFun P D μ) {f : X × ℂ → ℂ} (hm : Measurable f)
    (hi : Integrable (fun ω => f (P ω,D ω)) μ) :
    (∫ ω, f (P ω,D ω) ∂μ) = ∫ ω, (∫ z, f (P ω,z) ∂ν) ∂μ := by
  have he := hind.map_prod_eq_prod_map_map hp.aemeasurable hd.aemeasurable
  rw [hl.map_eq] at he
  have hpd := hp.prodMk hd
  have hfi : Integrable f ((μ.map P).prod ν) := by
    rw [← he,integrable_map_measure hm.aestronglyMeasurable hpd.aemeasurable]
    exact hi
  calc
    _ = ∫ x, f x ∂μ.map (fun ω => (P ω,D ω)) :=
      (integral_map hpd.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := by
      rw [he,integral_prod f hfi]
      exact integral_map hp.aemeasurable hfi.integral_prod_left.aestronglyMeasurable

theorem Brownian.transition (h : Brownian μ W) (a i : Mode) (I : List Mode)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (∫ ω, a.H (W t ω) * (Observations.atTime W s).raw i I ω ∂μ) =
      ∫ ω, (∫ z, a.H (W s ω + z) ∂planeNormal (t-s)) *
        (Observations.atTime W s).raw i I ω ∂μ := by
  let f (x : (ℝ → ℂ) × ℂ) := a.H (x.1 s + x.2) * rawPath s i I x.1
  have hm : Measurable f :=
    (a.measurable_H.comp (((measurable_pi_apply (X := fun _ : ℝ => ℂ) s).comp measurable_fst).add measurable_snd)).mul
      ((rawPath_meas s i I).comp measurable_fst)
  have hc := h.rawPath_history ⟨hs,hst.le.trans ht⟩ i I
  have he : (fun ω => f (history W s ω, (W t - W s) ω)) =ᵐ[μ]
      (fun ω => a.H (W t ω) * (Observations.atTime W s).raw i I ω) := by
    filter_upwards [hc] with ω hω
    simp only [Function.comp_apply] at hω
    simp only [f,hω,history_eval (s:=s) ⟨hs,le_rfl⟩,Pi.sub_apply,add_sub_cancel]
  have ha : MemLp (fun ω => a.H (W t ω)) 2 μ := by
    simpa using (h.terminalBounds a).mem (a.measurable_H.comp h.measurable)
      (m:=2) (by decide) ⟨hs.trans hst.le,ht⟩
  have hi := (ha.integrable_mul (h.raw_mem i I ⟨hs,hst.le.trans ht⟩)).congr he.symm
  rw [← integral_congr_ae he,indep_integral (h.history_meas s) ((h.at_meas t).sub (h.at_meas s))
    (h.increment hs hst ht) (h.indep hs hst ht) hm hi]
  apply integral_congr_ae
  filter_upwards [hc] with ω hω
  simp only [Function.comp_apply] at hω
  simp only [f,hω,history_eval (s:=s) ⟨hs,le_rfl⟩,integral_mul_const]

#print axioms Brownian.transition
end KiwiLean.S0005
