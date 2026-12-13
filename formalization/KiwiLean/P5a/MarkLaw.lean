import KiwiLean.P5a.MarkedReduction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A dominated nonzero sublaw may be marked on an iid copy, while
preserving the entire unmarked path law. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

abbrev Mark := Bool × ℝ
def good : Set Mark := {a | a.1 = true}

theorem measurable_good : MeasurableSet good :=
  (measurableSet_singleton true).preimage measurable_fst

def markLaw (ν σ : Measure ℝ) : Measure Mark :=
  (ν-σ).map (Prod.mk false) + σ.map (Prod.mk true)

theorem markLaw_unmark {ν σ : Measure ℝ} [IsProbabilityMeasure ν] (h : σ ≤ ν) :
    (markLaw ν σ).map Prod.snd = ν := by
  let _ : IsFiniteMeasure σ := isFiniteMeasure_of_le ν h
  rw [markLaw,Measure.map_add _ _ measurable_snd,
    Measure.map_map measurable_snd measurable_prodMk_left,
    Measure.map_map measurable_snd measurable_prodMk_left]
  change (ν-σ).map id + σ.map id = ν
  rw [Measure.map_id,Measure.map_id,Measure.sub_add_cancel_of_le h]

theorem markLaw_good (ν σ : Measure ℝ) {U : Set ℝ} (hu : MeasurableSet U) :
    markLaw ν σ (good ∩ Prod.snd ⁻¹' U) = σ U := by
  have he := measurable_good.inter (hu.preimage measurable_snd)
  rw [markLaw,Measure.add_apply,Measure.map_apply measurable_prodMk_left he,
    Measure.map_apply measurable_prodMk_left he]
  have hf : Prod.mk false ⁻¹' (good ∩ Prod.snd ⁻¹' U) = ∅ := by ext x; simp [good]
  have ht : Prod.mk true ⁻¹' (good ∩ Prod.snd ⁻¹' U) = U := by ext x; simp [good]
  rw [hf,ht,measure_empty,zero_add]

theorem marked_representation {ν σ : Measure ℝ} [IsProbabilityMeasure ν]
    (h : σ ≤ ν) (hp : 0 < σ Set.univ) (hz : σ {0} = 0) :
    ∃ μ : Measure (ℕ → Mark), IsProbabilityMeasure μ ∧ PathLaw μ ∧
      μ.map (increments Prod.snd 0) = ν ∧ missProb μ good < 1 ∧
      0 < μ {ω | ω 0 ∈ good ∧ (ω 0).2 ≠ 0} ∧
      ∀ U : Set ℝ, MeasurableSet U → μ {ω | ω 0 ∈ good ∧ (ω 0).2 ∈ U} = σ U := by
  let _ : IsFiniteMeasure σ := isFiniteMeasure_of_le ν h
  have hun := markLaw_unmark h
  let _ : IsProbabilityMeasure (markLaw ν σ) := by
    constructor
    have H := congrArg (fun m : Measure ℝ ↦ m Set.univ) hun
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,
      Set.preimage_univ,measure_univ] using H
  let P := fun _ : ℕ ↦ markLaw ν σ
  let μ := Measure.infinitePi P
  have hpi (i : ℕ) : μ.map (fun ω ↦ ω i) = markLaw ν σ :=
    Measure.infinitePi_map_eval P i
  have hl : PathLaw μ := by
    refine ⟨iIndepFun_infinitePi (P := P) (X := fun _ ↦ id) (fun _ ↦ measurable_id),?_⟩
    exact fun i j ↦ ⟨(measurable_pi_apply i).aemeasurable,(measurable_pi_apply j).aemeasurable,
      (hpi i).trans (hpi j).symm⟩
  have hg (U : Set ℝ) (hu : MeasurableSet U) :
      μ {ω | ω 0 ∈ good ∧ (ω 0).2 ∈ U} = σ U := by
    rw [← markLaw_good ν σ hu,← hpi 0,Measure.map_apply (measurable_pi_apply 0)
      (measurable_good.inter (hu.preimage measurable_snd))]
    rfl
  refine ⟨μ,inferInstance,hl,?_,?_,?_,hg⟩
  · rw [← hun,← hpi 0,Measure.map_map measurable_snd (measurable_pi_apply 0)]
    rfl
  · have H : μ {ω | ω 0 ∈ good} = σ Set.univ := by simpa using hg Set.univ MeasurableSet.univ
    have hpos : 0 < μ.real {ω | ω 0 ∈ good} := by
      rw [measureReal_def,H]
      exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
    change μ.real ({ω | ω 0 ∈ good}ᶜ) < 1
    have hg₀ : MeasurableSet {ω : ℕ → Mark | ω 0 ∈ good} :=
      measurable_good.preimage (show Measurable (fun ω : ℕ → Mark ↦ ω 0) from measurable_pi_apply 0)
    rw [measureReal_compl hg₀,probReal_univ]
    exact sub_lt_self _ hpos
  · have H := hg {0}ᶜ (measurableSet_singleton (0:ℝ)).compl
    rw [measure_compl (measurableSet_singleton (0:ℝ)) (measure_ne_top _ _),hz,tsub_zero] at H
    exact hp.trans_eq H.symm

#print axioms marked_representation
end
end KiwiLean.P5a.Renewal
