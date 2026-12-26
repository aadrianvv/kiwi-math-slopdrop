import KiwiLean.S0003.OpenPathOccupation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace KiwiLean.S0003
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
noncomputable section
variable {Ω M : Type*} [MeasurableSpace Ω] [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- The actual occupation mass of each sample path in the open obstacle is
measurable under joint measurability of the original path coordinates. -/
theorem measurable_open_occupation (X : Ω→ℝ→M) (hX : Measurable (fun z : Ω×ℝ=>X z.1 z.2))
    (T : ℝ) (U : Set M) (op : IsOpen U) :
    Measurable (fun ω : Ω=> volume.real (Icc 0 T ∩ X ω ⁻¹' U)) := by
  let S : Set (Ω×ℝ) := Prod.snd ⁻¹' Icc 0 T ∩ (fun z : Ω×ℝ=>X z.1 z.2) ⁻¹' U
  have hS : MeasurableSet S := (measurable_snd measurableSet_Icc).inter (hX op.measurableSet)
  have H := (measurable_measure_prodMk_left (ν:=volume) hS).ennreal_toReal
  convert H using 1
  funext ω
  rfl

/-- The original no-visit event of an open obstacle (including both time
endpoints) is measurable, without separately postulating hitting-time
measurability. It is the exact zero set of the measurable occupation mass. -/
theorem measurable_open_vacancy (X : Ω→ℝ→M) (hX : Measurable (fun z : Ω×ℝ=>X z.1 z.2))
    {T : ℝ} (tp : 0<T) (U : Set M) (op : IsOpen U)
    (hc : ∀ ω, ContinuousOn (X ω) (Icc 0 T)) :
    MeasurableSet {ω : Ω | ∀ t∈Icc 0 T, X ω t∉U} := by
  have H : {ω : Ω | ∀ t∈Icc 0 T,X ω t∉U} =
      (fun ω => volume.real (Icc 0 T ∩ X ω ⁻¹' U)) ⁻¹' ({0}:Set ℝ) := by
    ext ω
    change (∀ t∈Icc 0 T,X ω t∉U) ↔ volume.real (Icc 0 T ∩ X ω ⁻¹' U)=0
    have fin : volume (Icc 0 T ∩ X ω ⁻¹' U)<⊤ := (measure_mono inter_subset_left).trans_lt isCompact_Icc.measure_lt_top
    rw [Measure.real,ENNReal.toReal_eq_zero_iff,or_iff_left fin.ne]
    exact (open_zero_occupation_iff tp (X ω) (hc ω) U op).symm
  rw [H]
  exact measurable_open_occupation X hX T U op (measurableSet_singleton (0:ℝ))

/-- Dominated convergence of the actual open-obstacle occupation penalties to
its exact no-visit probability. No Markov property, generator, boundary
regularity, or independent spatial marks are assumed in this pathwise step. -/
theorem soft_open_vacancy_expectation (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω→ℝ→M) (hX : Measurable (fun z : Ω×ℝ=>X z.1 z.2))
    {T : ℝ} (tp : 0<T) (U : Set M) (op : IsOpen U)
    (hc : ∀ ω, ContinuousOn (X ω) (Icc 0 T)) :
    Tendsto (fun n : ℕ => ∫ ω, (Real.exp (-(volume.real (Icc 0 T ∩ X ω ⁻¹' U))))^n ∂μ)
      atTop (𝓝 (μ.real {ω : Ω | ∀ t∈Icc 0 T,X ω t∉U})) := by
  classical
  let V : Set Ω := {ω | ∀ t∈Icc 0 T,X ω t∉U}
  let q := fun ω => volume.real (Icc 0 T ∩ X ω ⁻¹' U)
  have hq : Measurable q := measurable_open_occupation X hX T U op
  have hV : MeasurableSet V := measurable_open_vacancy X hX tp U op hc
  change Tendsto (fun n : ℕ => ∫ ω,(Real.exp (-q ω))^n ∂μ) atTop (𝓝 (μ.real V))
  rw [← integral_indicator_one hV]
  apply tendsto_integral_of_dominated_convergence (fun _=>1)
  · intro n
    exact ((hq.neg.exp).pow_const n).aestronglyMeasurable
  · exact integrable_const 1
  · intro n
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (exp_pos _).le _)]
    apply pow_le_one₀ (exp_pos _).le
    exact exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  · apply Eventually.of_forall
    intro ω
    have H := soft_open_vacancy_limit tp (X ω) (hc ω) U op
    simpa [q,V,Set.indicator_apply] using H

#print axioms measurable_open_occupation
#print axioms measurable_open_vacancy
#print axioms soft_open_vacancy_expectation
end
end KiwiLean.S0003
