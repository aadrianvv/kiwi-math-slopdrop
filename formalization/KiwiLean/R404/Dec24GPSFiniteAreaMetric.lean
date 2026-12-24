import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! The area in GPS is a finite measure with its usual weak topology, not a
probability law with fixed total mass. Encode it by adjoining a fixed probability
measure and recording the resulting mass together with the normalized law.
This gives a compatible metrization even where the original area is zero. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped NNReal Topology

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    [SecondCountableTopology E]

private def anchor : ProbabilityMeasure E := ⟨Measure.dirac (Classical.arbitrary E),inferInstance⟩

private def packed (m : FiniteMeasure E) : ProbabilityMeasure E × ℝ≥0 :=
  ((m+anchor.toFiniteMeasure).normalize,(m+anchor.toFiniteMeasure).mass)

omit [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem add_anchor_ne_zero (m : FiniteMeasure E) : m+anchor.toFiniteMeasure ≠ 0 := by
  apply (FiniteMeasure.mass_nonzero_iff _).1
  change (m+anchor.toFiniteMeasure : FiniteMeasure E) univ ≠ 0
  simp only [FiniteMeasure.coeFn_add,Pi.add_apply]
  change m.mass + (anchor : ProbabilityMeasure E).toFiniteMeasure.mass ≠ 0
  rw [ProbabilityMeasure.mass_toFiniteMeasure]
  positivity

omit [SecondCountableTopology E] in
private theorem pack_test {I : Type*} {l : Filter I} {w : I → FiniteMeasure E} {v : FiniteMeasure E} :
    Tendsto (fun n => packed (w n)) l (𝓝 (packed v)) ↔ Tendsto w l (𝓝 v) := by
  constructor
  · intro h
    have H : Tendsto (fun n => w n + anchor.toFiniteMeasure) l (𝓝 (v + anchor.toFiniteMeasure)) :=
      (FiniteMeasure.tendsto_normalize_iff_tendsto (add_anchor_ne_zero v)).mp ⟨h.fst_nhds,h.snd_nhds⟩
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    let a := (anchor : ProbabilityMeasure E).toFiniteMeasure
    have J := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp H f
    have I (u : FiniteMeasure E) : (∫ x, f x ∂((u+a : FiniteMeasure E) : Measure E)) =
        (∫ x, f x ∂(u : Measure E))+(∫ x, f x ∂(a : Measure E)) :=
      integral_add_measure (f.integrable _) (f.integrable _)
    change Tendsto (fun n => ∫ x, f x ∂((w n+a : FiniteMeasure E):Measure E)) l
      (𝓝 (∫ x, f x ∂((v+a : FiniteMeasure E):Measure E))) at J
    simp_rw [I] at J
    simpa only [add_sub_cancel_right] using J.sub_const (∫ x, f x ∂(a : Measure E))
  · intro h
    have boosted := h.add_const anchor.toFiniteMeasure
    exact (FiniteMeasure.tendsto_normalize_of_tendsto boosted (add_anchor_ne_zero v)).prodMk_nhds boosted.mass

theorem finite_area_compatible_metric : MetrizableSpace (FiniteMeasure E) := by
  have P : IsInducing (packed (E := E)) := by
    refine isInducing_iff_nhds.mpr (fun x => le_antisymm ?_ ?_)
    · exact (pack_test.mpr (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id)).le_comap
    · change Tendsto id (comap packed (𝓝 (packed x))) (𝓝 x)
      exact pack_test.mp tendsto_comap
  let : PseudoMetrizableSpace (FiniteMeasure E) := P.pseudoMetrizableSpace
  infer_instance

#print axioms finite_area_compatible_metric
end KiwiLean.R404.UnmarkedArea
end
