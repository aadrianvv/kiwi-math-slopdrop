import KiwiLean.S0005.PlaneLaw
import KiwiLean.S0005.Mode

/-! S0005. Recover planar occupation from any observable that recovers
the countably many even radial, integer angular modes. The decoder is
Borel for the weak topology on probability measures. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Metric Filter
set_option autoImplicit false

def unitTime : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc 0 1),by
    constructor
    simp [Real.volume_Icc]⟩

def occupation (w : ℝ → ℂ) : PlaneLaw := unitTime.map w

theorem bounded_occupation {w : ℝ → ℂ} (mw : Measurable w) (hw : ContinuousOn w (Icc 0 1)) :
    occupation w ∈ ⋃ n, range (forget n) := by
  obtain ⟨R,hR⟩ := (isCompact_Icc.image_of_continuousOn hw).isBounded.subset_closedBall (0:ℂ)
  obtain ⟨n,hn⟩ := exists_nat_ge R
  let T := Icc (0:ℝ) 1
  have b (t : ℝ) (ht : t ∈ T) : w t ∈ closedBall (0:ℂ) (n:ℝ) :=
    closedBall_subset_closedBall hn (hR ⟨t,ht,rfl⟩)
  let g : ℝ → Disk n := fun t => if h : t ∈ T then ⟨w t,b t h⟩ else
    ⟨0,mem_closedBall_self (Nat.cast_nonneg _)⟩
  have eq (t : ℝ) : (g t : ℂ) = T.indicator w t := by
    unfold g
    split
    · exact (indicator_of_mem ‹_› w).symm
    exact (indicator_of_notMem ‹_› w).symm
  have mg : Measurable g := by
    have m : Measurable (fun t => (g t : ℂ)) := by
      simp_rw [eq]
      exact mw.indicator measurableSet_Icc
    exact m.subtype_mk
  refine mem_iUnion.mpr ⟨n,unitTime.map g,ProbabilityMeasure.toMeasure_injective ?_⟩
  simp only [forget,occupation,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_subtype_coe mg]
  apply Measure.map_congr
  filter_upwards [show ∀ᵐ t ∂(unitTime : Measure ℝ), t ∈ T from
    ae_restrict_mem measurableSet_Icc] with t ht
  exact (eq t).trans (indicator_of_mem ht w)

theorem moment_occupation {w : ℝ → ℂ} (hw : Measurable w) (i : ℕ × ℕ) :
    moments (occupation w) i =
      ∫ t in Icc (0:ℝ) 1, harmonic (2*(i.1+i.2)) ((i.1:ℤ)-i.2) (w t) := by
  rw [moments,occupation,ProbabilityMeasure.toMeasure_map,integral_map hw.aemeasurable]
  · simp only [radial_monomial]
    rfl
  apply Continuous.aestronglyMeasurable
  unfold radial
  fun_prop

theorem occupation_of_modes {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {g : Ω → Y} {W : ℝ → Ω → ℂ}
    (mw : ∀ ω, Measurable (fun t => W t ω))
    (hw : ∀ᵐ ω ∂μ, ContinuousOn (fun t => W t ω) (Icc 0 1))
    (h : ∀ i, Recoverable μ g ((Observations.path W).U i)) :
    ∃ D : Y → PlaneLaw, @Measurable _ _ _ (borel PlaneLaw) D ∧
      ∀ᵐ ω ∂μ, D (g ω) = occupation (fun t => W t ω) := by
  let mode (i : ℕ × ℕ) : Mode := ⟨i.1+i.2,(i.1:ℤ)-i.2⟩
  choose f mf hf using fun i => h (mode i)
  obtain ⟨D,m,dec⟩ := plane_decoder
  refine ⟨fun y => D (fun i => f i y),Measurable.comp m (Measurable.of_eval (f := fun y i => f i y) mf),?_⟩
  filter_upwards [hw,ae_all_iff.mpr hf] with ω cw e
  have eq : (fun i => f i (g ω)) = moments (occupation (fun t => W t ω)) := by
    funext i
    rw [moment_occupation (mw ω)]
    exact e i
  rw [eq]
  exact dec _ (bounded_occupation (mw ω) cw)

#print axioms occupation_of_modes
end KiwiLean.S0005
