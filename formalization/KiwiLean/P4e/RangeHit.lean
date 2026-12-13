import KiwiLean.P4e.PathMoments

/-! A zero after a scalar Gaussian regression is an interval event.
Both directions use continuity, including equality at the extrema. -/
namespace KiwiLean.P4e
open Set ProbabilityTheory MeasureTheory
open scoped unitInterval
noncomputable section

def peak (f : Trajectory) : ℝ := sSup (Set.range f)

theorem attains_peak (f : Trajectory) : ∃ t, f t = peak f :=
  (isCompact_range f.continuous).sSup_mem (Set.range_nonempty f)

theorem le_peak (f : Trajectory) (t : I) : f t ≤ peak f :=
  le_csSup (isCompact_range f.continuous).bddAbove ⟨t,rfl⟩

theorem abs_peak_le (f : Trajectory) : |peak f| ≤ ‖f‖ := by
  obtain ⟨t,ht⟩ := attains_peak f
  rw [← ht, ← Real.norm_eq_abs]
  exact f.norm_coe_le_norm t

theorem peak_sub_le (f g : Trajectory) : peak f - peak g ≤ ‖f - g‖ := by
  obtain ⟨t,ht⟩ := attains_peak f
  rw [← ht]
  exact (sub_le_sub_left (le_peak g t) (f t)).trans <|
    (le_abs_self _).trans ((f-g).norm_coe_le_norm t)

theorem peak_dist (f g : Trajectory) : |peak f - peak g| ≤ ‖f-g‖ := by
  rw [abs_sub_le_iff]
  exact ⟨peak_sub_le f g, (norm_sub_rev g f) ▸ peak_sub_le g f⟩

@[fun_prop] theorem continuous_peak : Continuous peak := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro f g
  rw [Real.dist_eq, dist_eq_norm]
  exact peak_dist f g

def width (f : Trajectory) : ℝ := peak f + peak (-f)

theorem width_nonneg (f : Trajectory) : 0 ≤ width f := by
  have h := le_peak (-f) 0
  change -f 0 ≤ _ at h
  unfold width
  linarith [le_peak f 0]

theorem width_le (f : Trajectory) : width f ≤ 2*‖f‖ := by
  have h := (le_abs_self _).trans (abs_peak_le (-f))
  rw [norm_neg] at h
  unfold width
  linarith [(le_abs_self _).trans (abs_peak_le f)]

theorem width_dist (f g : Trajectory) : |width f - width g| ≤ 2*‖f-g‖ := by
  have h := peak_dist (-f) (-g)
  rw [neg_sub_neg, norm_sub_rev] at h
  unfold width
  rw [add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (peak_dist f g) h)

def hits (u : ℝ) (f : Trajectory) : Set ℝ := Icc (-u * peak f) (u * peak (-f))

theorem mem_hits_iff {u z : ℝ} (hu : 0 < u) (f : Trajectory) :
    z ∈ hits u f ↔ ∃ t : I, z + u * f t = 0 := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have hc : Continuous (fun t ↦ -u * f t) := by fun_prop
    have h : z ∈ range (fun t ↦ -u * f t) := by
      apply (isConnected_range hc).Icc_subset _ _ (show z ∈ Icc _ _ from ⟨h₁,h₂⟩)
      · obtain ⟨t,ht⟩ := attains_peak f
        exact ⟨t, by dsimp only; rw [ht]⟩
      · obtain ⟨t,ht⟩ := attains_peak (-f)
        change -f t = _ at ht
        exact ⟨t, by dsimp only; rw [← ht, neg_mul, mul_neg]⟩
    obtain ⟨t,ht⟩ := h
    change -u * f t = z at ht
    exact ⟨t, by rw [← ht, neg_mul, neg_add_cancel]⟩
  · rintro ⟨t,ht⟩
    have h := le_peak (-f) t
    change -f t ≤ _ at h
    constructor
    · linarith [mul_le_mul_of_nonneg_left (le_peak f t) hu.le]
    · linarith [mul_le_mul_of_nonneg_left h hu.le]

def sectionMass (u : ℝ) (f : Trajectory) := (gaussianReal 0 1).real (hits u f)

theorem measurable_hits (u : ℝ) :
    MeasurableSet {z : Trajectory × ℝ | z.2 ∈ hits u z.1} := by
  exact ((isClosed_le (by fun_prop : Continuous (fun z : Trajectory × ℝ ↦ -u * peak z.1))
    continuous_snd).inter (isClosed_le continuous_snd
      (by fun_prop : Continuous (fun z : Trajectory × ℝ ↦ u * peak (-z.1))))).measurableSet

@[fun_prop] theorem measurable_sectionMass (u : ℝ) : Measurable (sectionMass u) :=
  (measurable_measure_prodMk_left (ν := gaussianReal 0 1) (measurable_hits u)).ennreal_toReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integrable_sectionMass (u : ℝ) {X : Ω → Trajectory} (hx : Measurable X) :
    Integrable (fun ω ↦ sectionMass u (X ω)) P := by
  apply (integrable_const (1:ℝ)).mono' ((measurable_sectionMass u).comp hx).aestronglyMeasurable
  apply ae_of_all
  intro ω
  change ‖(gaussianReal 0 1).real (hits u (X ω))‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem independent_zero_event {V : Ω → ℝ} {X : Ω → Trajectory} (hv : Measurable V)
    (hx : Measurable X) (hi : IndepFun V X P) (hV : P.map V = gaussianReal 0 1)
    {u : ℝ} (hu : 0 < u) :
    P.real {ω | ∃ t : I, V ω + u * X ω t = 0} =
      ∫ ω, sectionMass u (X ω) ∂P := by
  let S := {z : Trajectory × ℝ | z.2 ∈ hits u z.1}
  have hs : MeasurableSet S := measurable_hits u
  have he : {ω | ∃ t : I, V ω + u * X ω t = 0} =
      (fun ω ↦ (X ω,V ω)) ⁻¹' S := by
    ext ω
    exact (mem_hits_iff hu (X ω)).symm
  have hI : Integrable (S.indicator (1 : Trajectory × ℝ → ℝ))
      ((P.map X).prod (gaussianReal 0 1)) := (integrable_const (1:ℝ)).indicator hs
  rw [he, ← map_measureReal_apply (hx.prodMk hv) hs,
    hi.symm.map_prod_eq_prod_map_map hx.aemeasurable hv.aemeasurable, hV,
    ← integral_indicator_one hs, integral_prod _ hI,
    ← integral_map hx.aemeasurable (measurable_sectionMass u).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
  exact integral_indicator_one (μ := gaussianReal 0 1) (s := hits u f) measurableSet_Icc

#print axioms peak_dist
#print axioms mem_hits_iff
#print axioms independent_zero_event
end
end KiwiLean.P4e
