import KiwiLean.S0006.CrossoverDirectionLaw

/-! The exact physical coordinate distribution used for the quartic and
Gaussian arguments is the uniform Lebesgue law of the actual Euclidean
hourglass body, transported by the L² product equivalence. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure Metric Set WithLp
open scoped ENNReal
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
set_option linter.unusedSectionVars false

noncomputable def crossoverAmbientBody (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (α : ℝ) : Set (WithLp 2 (ℝ × F)) :=
  {x | paramGauge α (axial (axis F)) x≤1}

lemma crossoverAmbientBody_measurable (α : ℝ) :
    MeasurableSet (crossoverAmbientBody F α) := by
  unfold crossoverAmbientBody paramGauge
  exact measurableSet_le (by fun_prop) measurable_const

theorem crossoverAmbientBody_preimage (α : ℝ) (ha : 0≤α) :
    (toLp 2 : ℝ × F → WithLp 2 (ℝ × F)) ⁻¹' crossoverAmbientBody F α =
      axisRadius ⁻¹' crossoverBodyShape α := by
  ext ⟨z,y⟩
  exact crossover_slice_iff α z ha y

theorem crossover_uniform_transport (α : ℝ) (ha : 0≤α) :
    MeasurePreserving (toLp 2 : ℝ × F → WithLp 2 (ℝ × F))
      (uniformIn (axisRadius ⁻¹' crossoverBodyShape α))
      (uniformIn (crossoverAmbientBody F α)) := by
  let T := crossoverAmbientBody F α
  have hp := WithLp.volume_preserving_toLp ℝ F
  have hc : (toLp 2 : ℝ × F → WithLp 2 (ℝ × F)) ⁻¹' T =
      axisRadius ⁻¹' crossoverBodyShape α := crossoverAmbientBody_preimage α ha
  have hr := Measure.restrict_map (μ:=(volume : Measure (ℝ × F))) hp.measurable
      (crossoverAmbientBody_measurable (F:=F) α)
  change _ = (volume.restrict ((toLp 2) ⁻¹' T)).map (toLp 2) at hr
  rw [hc,hp.map_eq] at hr
  have hv := bad_volume_equiv T (crossoverAmbientBody_measurable (F:=F) α)
  rw [hc] at hv
  refine ⟨hp.measurable,?_⟩
  rw [uniformIn,Measure.map_smul _ hp.measurable.aemeasurable,←hr,hv,uniformIn]

/-- The transformation preserves the entire independent sample tuple law. -/
theorem crossover_iid_transport {ι : Type*} [Fintype ι] (α : ℝ) (ha : 0<α) (ha1 : α<1)
    [Nontrivial F] :
    (Measure.pi (fun _ : ι => uniformIn (axisRadius ⁻¹' crossoverBodyShape α : Set (ℝ × F)))).map
      (fun p i => (toLp 2 : ℝ × F → WithLp 2 (ℝ × F)) (p i)) =
    Measure.pi (fun _ : ι => uniformIn (crossoverAmbientBody F α)) := by
  let _ := crossoverVolume_prob (F:=F) α ha ha1
  have h := crossover_uniform_transport (F:=F) α ha.le
  let _ : IsProbabilityMeasure (uniformIn (crossoverAmbientBody F α)) := by
    rw [← h.map_eq]; infer_instance
  rw [Measure.pi_map_pi (f:=fun _ => toLp 2) (fun _ => h.measurable.aemeasurable)]
  congr 1
  funext i
  exact h.map_eq

#print axioms crossover_iid_transport
end KiwiLean.S0006
