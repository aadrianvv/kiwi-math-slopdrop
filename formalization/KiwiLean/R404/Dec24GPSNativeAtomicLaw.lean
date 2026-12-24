import KiwiLean.R404.Dec24GPSNativeAreaCell

/-! A microscopic annular area is a weighted sum of Dirac measures on a
random finite subset of a countable lattice. Measurability of each site's
inclusion gives measurability of the original state paired with that
atomic measure for the Borel sigma-field of the literal weak product
topology. It does not require independence or a coordinatewise selection
of couplings. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology

theorem finite_atom_fiber {Z J : Type*} [MeasurableSpace Z] [Countable J]
    (vertices : Z → Finset J) (mh : ∀ i, MeasurableSet {z | i ∈ vertices z}) (C : Finset J) :
    MeasurableSet {z | vertices z = C} := by
  classical
  have E : {z | vertices z = C} = ⋂ i : J, if i ∈ C then {z | i ∈ vertices z} else {z | i ∈ vertices z}ᶜ := by
    ext z
    constructor
    · intro h
      apply Set.mem_iInter.mpr
      intro i
      change vertices z = C at h
      by_cases q : i ∈ C <;> simp [q,h]
    · intro h
      change vertices z = C
      apply Finset.ext
      intro i
      have g := Set.mem_iInter.mp h i
      by_cases q : i ∈ C <;> simpa [q] using g
  rw [E]
  apply MeasurableSet.iInter
  intro i
  by_cases q : i ∈ C
  · simpa only [q,ite_true] using mh i
  · simpa only [q,ite_false] using (mh i).compl

section
variable {X E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
local instance atomicPairMeasurable : MeasurableSpace (X × FiniteMeasure E) := borel _
local instance atomicPairBorel : BorelSpace (X × FiniteMeasure E) := ⟨rfl⟩

theorem original_state_and_atomic_area_measurable {Z J : Type*} [MeasurableSpace Z] [Countable J]
    (state : Z → X) (meas : Measurable state) (vertices : Z → Finset J)
    (mh : ∀ i, MeasurableSet {z | i ∈ vertices z}) (weight : Finset J → FiniteMeasure E) :
    Measurable (fun z => (state z,weight (vertices z))) := by
  intro B mB
  have E : (fun z => (state z,weight (vertices z))) ⁻¹' B =
      ⋃ C : Finset J, {z | vertices z = C} ∩ (fun z => (state z,weight C)) ⁻¹' B := by
    ext z
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨vertices z,rfl,h⟩
    · intro h
      rcases mem_iUnion.mp h with ⟨C,e,h⟩
      change vertices z = C at e
      change (state z,weight (vertices z)) ∈ B
      change (state z,weight C) ∈ B at h
      rw [e]
      exact h
  rw [E]
  apply MeasurableSet.iUnion
  intro C
  have m : Measurable (fun x : X => (x,weight C)) := (continuous_id.prodMk continuous_const).measurable
  exact (finite_atom_fiber vertices mh C).inter ((m.comp meas) mB)

private theorem map_pair_twice {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (Q : ProbabilityMeasure A) (f : A → B) (g : B → C) (mf : Measurable f) (mg : Measurable g) :
    (Q.map f).map g = Q.map (fun x => g (f x)) := by
  apply Subtype.ext
  exact Measure.map_map mg mf

/-- Only one original joint state/finite-area law appears. The continuum
area is the GPS measurable function of the *same* limiting state. -/
theorem observed_cell_from_original_annulus {Z : Type*} [MeasurableSpace Z]
    [SecondCountableTopology X] [SecondCountableTopology E] [Nonempty E]
    (μ : ProbabilityMeasure Z) (Q : ProbabilityMeasure X)
    (raw : ℕ → Z → X × FiniteMeasure E) (mr : ∀ n, Measurable (raw n))
    (area : X → FiniteMeasure E) (ma : Measurable (fun x => (x,area x)))
    (joint : Tendsto (fun n => μ.map (raw n)) atTop (𝓝 (Q.map (fun x => (x,area x)))))
    (cell : Set E) (mc : MeasurableSet cell)
    (edge : ∀ᵐ x ∂(Q : Measure X), (area x : Measure E) (frontier cell) = 0) :
    Tendsto (fun n => μ.map (fun z => ((raw n z).1,((raw n z).2 : Measure E).real cell))) atTop
      (𝓝 (Q.map (fun x => (x,(area x : Measure E).real cell)))) := by
  have asnd : Measurable (fun p : X × FiniteMeasure E => p.2) :=
    finite_area_measurable_of_continuous continuous_snd
  have mRead (s : Set E) (ms : MeasurableSet s) :
      Measurable (fun p : X × FiniteMeasure E => (p.2 : Measure E) s) :=
    (Measure.measurable_coe ms).comp (measurable_subtype_coe.comp asnd)
  have read : Measurable (fun p : X × FiniteMeasure E => (p.1,(p.2 : Measure E).real cell)) :=
    continuous_fst.measurable.prodMk (ENNReal.measurable_toReal.comp (mRead cell mc))
  let bad : Set (X × FiniteMeasure E) := {w | (w.2 : Measure E) (frontier cell) ≠ 0}
  have mb : MeasurableSet bad :=
    (measurableSet_eq_fun (mRead _ isClosed_frontier.measurableSet) measurable_const).compl
  have clear : (Q.map (fun x => (x,area x)) : Measure (X × FiniteMeasure E)) bad = 0 := by
    change ((Q : Measure X).map (fun x => (x,area x))) bad = 0
    rw [Measure.map_apply ma mb]
    exact ae_iff.mp edge
  have obs := published_state_area_cell joint cell mc clear
  rw [map_pair_twice Q _ _ ma read] at obs
  exact obs.congr (fun n => map_pair_twice μ _ _ (mr n) read)


end
#print axioms observed_cell_from_original_annulus
#print axioms original_state_and_atomic_area_measurable
end KiwiLean.R404.UnmarkedArea
end
