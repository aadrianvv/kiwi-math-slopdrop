import KiwiLean.S0005.AxisTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! S0005. Integrate the Gaussian transition law over all future times.
The L¹ contraction for conditional averaging gives the Fubini bound. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {d : ℕ} {e : Space d} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ → Ω → Space d}

omit [IsProbabilityMeasure μ] in
private theorem fixed {f : ℝ → Ω → ℂ} (h : Measurable (Function.uncurry f)) (s : ℝ) :
    Measurable (f s) := h.comp (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure μ] in
private theorem kernel_meas (h : Brownian μ W) {f : Space d → ℂ} (hm : Measurable f) (s : ℝ) :
    Measurable (fun x : ℝ × Ω => kernel f s x.1 (W s x.2)) := by
  have H : Measurable (fun y : (ℝ × Ω) × Space d =>
      f (W s y.1.2 + Real.sqrt (y.1.1 - s) • y.2)) :=
    hm.comp (((h.at_meas s).comp measurable_fst.snd).add
      ((measurable_fst.fst.sub measurable_const).sqrt.smul measurable_snd))
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem Brownian.heat_pair (h : Brownian μ W) (e : Space d) (l : Test) (a : Mode)
    (I : List Factor) {s : ℝ} (hs : 0 ≤ s) {f : Space d → ℂ} (hm : Measurable f)
    (hi : Integrable (Function.uncurry fun t ω => f (W t ω) * (obs e W s).raw l a I ω)
      ((volume.restrict (Icc s 1)).prod μ)) :
    (∫ ω, (∫ t in Icc s 1, f (W t ω)) * (obs e W s).raw l a I ω ∂μ) =
      ∫ ω, (∫ t in Icc s 1, kernel f s t (W s ω)) * (obs e W s).raw l a I ω ∂μ := by
  let R := (obs e W s).raw l a I
  let ν := volume.restrict (Icc s 1)
  let F (t : ℝ) (ω : Ω) := f (W t ω) * R ω
  let G (t : ℝ) (ω : Ω) := kernel f s t (W s ω) * R ω
  have hR : Measurable R :=
    fixed (f := fun u => (obs e W u).raw l a I) (raw_meas e h.measurable l a I) s
  have m : Measurable (Function.uncurry G) := (kernel_meas h hm s).mul (hR.comp measurable_snd)
  have he : ∀ᵐ t ∂ν, Integrable (G t) μ ∧ (∫ ω, F t ω ∂μ) = (∫ ω, G t ω ∂μ) ∧
      (∫ ω, ‖G t ω‖ ∂μ) ≤ ∫ ω, ‖F t ω‖ ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (ae_restrict_of_ae (show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ s by simp [ae_iff])),
      hi.prod_right_ae] with t ht he hi'
    exact h.transfer e l a I hs (lt_of_le_of_ne ht.1 (Ne.symm he)) ht.2 hm hi'
  have hg : Integrable (Function.uncurry G) (ν.prod μ) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨he.mono fun _ h' => h'.1,?_⟩
    refine hi.norm.integral_prod_left.mono'
      m.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [he] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact ht.2.2
  simp_rw [←integral_mul_const]
  rw [←integral_integral_swap hi, ←integral_integral_swap hg]
  exact integral_congr_ae (he.mono fun _ ht => ht.2.1)

theorem Brownian.value_joint (h : Brownian μ W) (p : Heat e) (l : Test) (i : Mode) :
    MemLp (fun x : ℝ × Ω => value e l i (W x.1 x.2)) 2
      ((volume.restrict (Icc (0:ℝ) 1)).prod μ) :=
  (memLp_two_iff_integrable_sq_norm
    ((value_meas e l i).comp h.measurable).aestronglyMeasurable).mpr
      ((h.valueBounds p l i).on_unit ((value_meas e l i).comp h.measurable) 2)

theorem Brownian.pure_joint (h : Brownian μ W) (p : Heat e) (i : Mode) :
    MemLp (fun x : ℝ × Ω => val e i (W x.1 x.2)) 2
      ((volume.restrict (Icc (0:ℝ) 1)).prod μ) := by
  simpa only [value_one] using h.value_joint p .one i

@[fun_prop] theorem drift_meas (e : Space d) (i : Mode) : Measurable (drift e i) := by
  unfold drift lap
  fun_prop

theorem Brownian.drift_joint (h : Brownian μ W) (p : Heat e) (i : Mode) :
    MemLp (fun x : ℝ × Ω => drift e i (W x.1 x.2)) 2
      ((volume.restrict (Icc (0:ℝ) 1)).prod μ) := by
  unfold drift lap
  simp only [div_eq_mul_inv]
  exact ((((h.pure_joint p i).const_mul _).sub ((h.value_joint p .axis i).const_mul _)).sub
    ((h.value_joint p .belt i).const_mul _)).mul_const _

theorem Brownian.drift_pair (h : Brownian μ W) (p : Heat e) (i : Mode) (l : Test) (a : Mode)
    (I : List Factor) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ ω, (∫ t in Icc s 1, drift e i (W t ω)) * (obs e W s).raw l a I ω ∂μ) =
      ∫ ω, (∫ t in Icc s 1, kernel (drift e i) s t (W s ω)) * (obs e W s).raw l a I ω ∂μ := by
  apply h.heat_pair e l a I hs.1 (drift_meas e i)
  have hr := ((h.scaled p).raw_mem l a I hs).comp_snd (volume.restrict (Icc s 1))
  have hd := (h.drift_joint p i).mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hs.1 le_rfl) le_rfl) le_rfl)
  exact hd.integrable_mul hr

#print axioms Brownian.drift_pair
end KiwiLean.S0005.Axis.Polar
