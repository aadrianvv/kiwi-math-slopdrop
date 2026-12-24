import KiwiLean.S0005.PlanarMoments
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! # Uniform moments of occupation integrals and their products -/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  {F G : ℝ → Ω → ℂ}

theorem PowerBounds.mul (hf : PowerBounds μ F) (hg : PowerBounds μ G)
    (mf : Measurable (Function.uncurry F)) (mg : Measurable (Function.uncurry G)) :
    PowerBounds μ (fun t ω => F t ω * G t ω) := by
  intro m
  obtain ⟨C,hC⟩ := hf (m*2)
  obtain ⟨D,hD⟩ := hg (m*2)
  refine ⟨C+D, fun t ht => ?_⟩
  have it := (hC t ht).1.add (hD t ht).1
  have mt : Measurable (F t) := mf.comp (measurable_const.prodMk measurable_id)
  have nt : Measurable (G t) := mg.comp (measurable_const.prodMk measurable_id)
  have hb (ω : Ω) : ‖F t ω * G t ω‖ ^ m ≤ ‖F t ω‖ ^ (m*2) + ‖G t ω‖ ^ (m*2) := by
    rw [norm_mul,mul_pow,pow_mul,pow_mul]
    nlinarith [sq_nonneg (‖F t ω‖ ^ m - ‖G t ω‖ ^ m)]
  have hi : Integrable (fun ω => ‖F t ω * G t ω‖ ^ m) μ := by
    refine it.mono' (((mt.mul nt).norm.pow_const m).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hb ω
  refine ⟨hi,(integral_mono hi it hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hC t ht).1 (hD t ht).1]
  exact add_le_add (hC t ht).2 (hD t ht).2

theorem PowerBounds.on_unit [SFinite μ] (hf : PowerBounds μ F)
    (mf : Measurable (Function.uncurry F)) (m : ℕ) :
    Integrable (fun x : ℝ × Ω => ‖F x.1 x.2‖ ^ m)
      ((volume.restrict (Icc (0:ℝ) 1)).prod μ) := by
  obtain ⟨C,hC⟩ := hf m
  have hm := (mf.norm.pow_const m).stronglyMeasurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact (hC t ht).1
  refine (integrable_const C).mono' hm.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  have he (ω : Ω) : ‖‖F t ω‖ ^ m‖ = ‖F t ω‖ ^ m := Real.norm_of_nonneg (by positivity)
  simp only [Function.uncurry, he]
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => by positivity))]
  exact (hC t ht).2

variable [IsProbabilityMeasure μ]

theorem Brownian.occupationBounds (h : Brownian μ W) (a : Mode) :
    PowerBounds μ (fun t => (Observations.atTime W t).U a) := by
  intro m
  let ν := volume.restrict (Icc (0:ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  have hf := (h.terminalBounds a).on_unit (a.measurable_H.comp h.measurable) m
  have hf1 := (h.terminalBounds a).on_unit (a.measurable_H.comp h.measurable) 1
  let g (ω : Ω) := ∫ s, ‖a.H (W s ω)‖ ^ m ∂ν
  have hg : Integrable g μ := hf.integral_prod_right
  refine ⟨∫ ω, g ω ∂μ, fun t ht => ?_⟩
  let f (ω : Ω) := ‖(Observations.atTime W t).U a ω‖ ^ m
  have hm : Measurable f := by
    have hu : Measurable ((Observations.atTime W t).U a) :=
      (occupation_meas h.measurable a).comp ((measurable_const (a:=t)).prodMk measurable_id)
    exact hu.norm.pow_const _
  have hb : ∀ᵐ ω ∂μ, f ω ≤ g ω := by
    filter_upwards [hf.prod_left_ae, hf1.prod_left_ae] with ω hi hi1
    have hj : Integrable (fun s => ‖a.H (W s ω)‖) ν := by simpa [ν] using hi1
    have hl : ‖(Observations.atTime W t).U a ω‖ ≤ ∫ s, ‖a.H (W s ω)‖ ∂ν := by
      refine (norm_integral_le_integral_norm (fun s => a.H (W s ω))).trans ?_
      apply integral_mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hj
    exact (pow_le_pow_left₀ (norm_nonneg _) hl m).trans
      ((convexOn_pow m).map_integral_le (continuousOn_pow m) isClosed_Ici
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hj hi)
  have hi : Integrable f μ := by
    refine hg.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f ω by unfold f; positivity)]
  exact ⟨hi,integral_mono_ae hi hg hb⟩

theorem Brownian.occupationsBounds (h : Brownian μ W) (I : List Mode) :
    PowerBounds μ (fun t ω => (I.map (fun i => (Observations.atTime W t).U i ω)).prod) := by
  induction I with
  | nil =>
    intro m
    exact ⟨1, fun _ _ => by simp⟩
  | cons i I ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (h.occupationBounds i).mul ih (occupation_meas h.measurable i)
      (occupations_meas h.measurable I)

theorem Brownian.rawBounds (h : Brownian μ W) (a : Mode) (I : List Mode) :
    PowerBounds μ (fun t => (Observations.atTime W t).raw a I) :=
  (h.terminalBounds a).mul (h.occupationsBounds I) (a.measurable_H.comp h.measurable)
    (occupations_meas h.measurable I)

omit [IsProbabilityMeasure μ] in
theorem PowerBounds.mem (hf : PowerBounds μ F) (mf : Measurable (Function.uncurry F))
    {m : ℕ} (hm : m ≠ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    MemLp (F t) m μ := by
  have mt : Measurable (F t) := mf.comp (measurable_const.prodMk measurable_id)
  obtain ⟨_,hC⟩ := hf m
  rw [← integrable_norm_rpow_iff mt.aestronglyMeasurable (by simp [hm]) (by simp)]
  simpa using (hC t ht).1

theorem Brownian.raw_mem (h : Brownian μ W) (a : Mode) (I : List Mode)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    MemLp ((Observations.atTime W t).raw a I) 2 μ := by
  simpa using (h.rawBounds a I).mem (h.raw_meas a I) (m:=2) (by decide) ht

theorem Brownian.raw_int (h : Brownian μ W) (a : Mode) (I : List Mode)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable ((Observations.atTime W t).raw a I) μ :=
  (h.raw_mem a I ht).integrable (by norm_num)

theorem Brownian.raw_bound (h : Brownian μ W) (a : Mode) (I : List Mode) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      (∫ ω, ‖(Observations.atTime W t).raw a I ω‖ ^ 2 ∂μ) ≤ C := by
  obtain ⟨C,hC⟩ := h.rawBounds a I 2
  exact ⟨C, fun t ht => (hC t ht).2⟩

theorem Brownian.regular (h : Brownian μ W) : Regular μ (Observations.path W) := by
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨h.nonzero zero_lt_one le_rfl, fun i =>
    Filter.Eventually.of_forall (Observations.path_bar W i), ?_, ?_⟩
  · intro a
    change MemLp (fun ω => a.H (W 1 ω)) 4 μ
    simpa using (h.terminalBounds a).mem (a.measurable_H.comp h.measurable) (m:=4) (by decide) h1
  · intro a
    change MemLp ((Observations.atTime W 1).U a) 4 μ
    simpa using (h.occupationBounds a).mem (occupation_meas h.measurable a) (m:=4) (by decide) h1

#print axioms Brownian.rawBounds
#print axioms Brownian.regular
end KiwiLean.S0005
