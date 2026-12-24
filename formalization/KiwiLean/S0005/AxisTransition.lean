import KiwiLean.S0005.AxisScaled

/-! S0005. Conditional averaging of an integrable future test against
an arbitrary product of stopped observations, with an L¹ bound. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {d : ℕ} {e : Space d} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ → Ω → Space d}

private theorem indep_integral {X : Type*} [MeasurableSpace X] {P : Ω → X} {D : Ω → Space d}
    {ν : Measure (Space d)} [IsProbabilityMeasure ν] (hp : Measurable P) (hd : Measurable D)
    (hl : HasLaw D ν μ) (hind : IndepFun P D μ) {f : X × Space d → ℂ} (hm : Measurable f)
    (hi : Integrable (fun ω => f (P ω,D ω)) μ) :
    Integrable (fun ω => ∫ z, f (P ω,z) ∂ν) μ ∧
    (∫ ω, f (P ω,D ω) ∂μ) = (∫ ω, (∫ z, f (P ω,z) ∂ν) ∂μ) ∧
    (∫ ω, ‖∫ z, f (P ω,z) ∂ν‖ ∂μ) ≤ ∫ ω, ‖f (P ω,D ω)‖ ∂μ := by
  have he := hind.map_prod_eq_prod_map_map hp.aemeasurable hd.aemeasurable
  rw [hl.map_eq] at he
  have hpd := hp.prodMk hd
  have hfi : Integrable f ((μ.map P).prod ν) := by
    rw [← he,integrable_map_measure hm.aestronglyMeasurable hpd.aemeasurable]
    exact hi
  have hj := hfi.integral_prod_left
  refine ⟨(integrable_map_measure hj.aestronglyMeasurable hp.aemeasurable).mp hj, ?_, ?_⟩
  · calc
      _ = ∫ x, f x ∂μ.map (fun ω => (P ω,D ω)) :=
        (integral_map hpd.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by
        rw [he,integral_prod f hfi]
        exact integral_map hp.aemeasurable hj.aestronglyMeasurable
  · calc
      _ = ∫ x, ‖∫ z, f (x,z) ∂ν‖ ∂μ.map P :=
        (integral_map hp.aemeasurable hj.norm.aestronglyMeasurable).symm
      _ ≤ ∫ x, (∫ z, ‖f (x,z)‖ ∂ν) ∂μ.map P :=
        integral_mono hj.norm hfi.norm.integral_prod_left
          (fun x => norm_integral_le_integral_norm (fun z => f (x,z)))
      _ = ∫ x, ‖f x‖ ∂μ.map (fun ω => (P ω,D ω)) := by
        rw [he,integral_prod _ hfi.norm]
      _ = _ := integral_map hpd.aemeasurable hm.norm.aestronglyMeasurable

def kernel (f : Space d → ℂ) (s t : ℝ) (z : Space d) :=
  ∫ v, f (z + Real.sqrt (t-s) • v) ∂stdGaussian (Space d)

theorem Brownian.transfer (h : Brownian μ W) (e : Space d) (l : Test) (a : Mode) (I : List Factor)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) {f : Space d → ℂ} (hm : Measurable f)
    (hi : Integrable (fun ω => f (W t ω) * (obs e W s).raw l a I ω) μ) :
    Integrable (fun ω => kernel f s t (W s ω) * (obs e W s).raw l a I ω) μ ∧
    (∫ ω, f (W t ω) * (obs e W s).raw l a I ω ∂μ) =
      (∫ ω, kernel f s t (W s ω) * (obs e W s).raw l a I ω ∂μ) ∧
    (∫ ω, ‖kernel f s t (W s ω) * (obs e W s).raw l a I ω‖ ∂μ) ≤
      ∫ ω, ‖f (W t ω) * (obs e W s).raw l a I ω‖ ∂μ := by
  let q (x : (ℝ → Space d) × Space d) := f (x.1 s + x.2) * (obs e sample s).raw l a I x.1
  have hq : Measurable q :=
    (hm.comp (((measurable_pi_apply (X := fun _ : ℝ => Space d) s).comp measurable_fst).add
      measurable_snd)).mul ((sample_raw_meas e s l a I).comp measurable_fst)
  have hc := h.raw_stopped e ⟨hs,hst.le.trans ht⟩ l a I
  have he : (fun ω => q (stopped W s ω, (W t - W s) ω)) =ᵐ[μ]
      (fun ω => f (W t ω) * (obs e W s).raw l a I ω) := by
    filter_upwards [hc] with ω hω
    simp only [Function.comp_apply] at hω
    simp only [q,hω,stopped_eval (s:=s) ⟨hs,le_rfl⟩,Pi.sub_apply,add_sub_cancel]
  have hg : (fun ω => ∫ z, q (stopped W s ω,z) ∂scaledGaussian d (t-s)) =ᵐ[μ]
      (fun ω => kernel f s t (W s ω) * (obs e W s).raw l a I ω) := by
    filter_upwards [hc] with ω hω
    simp only [Function.comp_apply] at hω
    simp only [q,hω,stopped_eval (s:=s) ⟨hs,le_rfl⟩,integral_mul_const]
    have hu : Measurable (fun z => f (W s ω + z)) := hm.comp (measurable_const.add measurable_id)
    exact congrArg (· * (obs e W s).raw l a I ω)
      ((scaled_law d (t-s)).integral_comp hu.aestronglyMeasurable).symm
  have H := indep_integral (h.stopped_meas s) ((h.at_meas t).sub (h.at_meas s))
    (h.increment hs hst ht) (h.indep hs hst ht) hq (hi.congr he.symm)
  rw [←integral_congr_ae he,←integral_congr_ae hg,←integral_congr_ae (he.mono fun _ eq => congrArg norm eq),
    ←integral_congr_ae (hg.mono fun _ eq => congrArg norm eq)]
  exact ⟨H.1.congr hg,H.2⟩

#print axioms Brownian.transfer
end KiwiLean.S0005.Axis.Polar
