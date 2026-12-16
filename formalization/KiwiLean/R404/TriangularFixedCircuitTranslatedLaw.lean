import KiwiLean.R404.TriangularFixedCircuitTranslatedMass

/-! Marginal law identity for the actual fixed-circuit variable, proved
by translation of the raw site law and restriction to the finite
translated interior. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l : ℕ} (C : AnnularCandidate 0 l)

theorem measurable_fixedInteriorCount (seed : Site) : Measurable (C.fixedInteriorCount seed) := by
  apply (measurable_of_countable ENat.toNat).comp
  apply measurable_encard_family
  intro x
  by_cases hx : x ∈ C.inside
  · have he : {ω : Config | x ∈ C.inside ∩
        {x | Walk (openSites (C.forceCircuit ω)) seed x}} =
        {ω | Walk (openSites (C.forceCircuit ω)) seed x} := by ext ω; simp [hx]
    rw [he]
    apply measurableSet_walk (U := fun ω => openSites (C.forceCircuit ω))
    intro y
    by_cases hB : y ∈ C.boundary
    · have hh : {ω : Config | y ∈ openSites (C.forceCircuit ω)} = Set.univ := by
        ext ω
        simp [openSites,forceCircuit,hB]
      rw [hh]
      exact MeasurableSet.univ
    · by_cases hI : y ∈ C.inside
      · have hh : {ω : Config | y ∈ openSites (C.forceCircuit ω)} =
            (fun ω : Config => ω y) ⁻¹' {true} := by
          ext ω
          simp [openSites,forceCircuit,hB,hI]
        rw [hh]
        exact (measurableSet_singleton true).preimage (measurable_pi_apply y)
      · have hh : {ω : Config | y ∈ openSites (C.forceCircuit ω)} = ∅ := by
          ext ω
          simp [openSites,forceCircuit,hB,hI]
        rw [hh]
        exact MeasurableSet.empty
  · have he : {ω : Config | x ∈ C.inside ∩
        {x | Walk (openSites (C.forceCircuit ω)) seed x}} = ∅ := by ext ω; simp [hx]
    rw [he]
    exact MeasurableSet.empty

theorem fixedInteriorCount_law_eq_wiredMassLaw {z : Site} (h0 : 0 ∉ boxAround z l)
    {seed : Site} (hs : seed ∈ C.boundary) (p : Set.Icc (0:ℝ) 1) :
    Measure.map (C.fixedInteriorCount seed) (siteLaw p) =
      (C.translatedSingleGeometry z h0).wiredMassLaw () p := by
  let G := C.translatedSingleGeometry z h0
  have hf : (G.interior ()).Finite :=
    (finite_boxAround z l).subset (C.translatedInterior_subset_box z)
  have hz := measurePreserving_shiftConfig p z
  have hR := measurePreserving_readColors (G.interior ()) p
  calc
    _ = Measure.map (C.fixedInteriorCount seed) (Measure.map (shiftConfig z) (siteLaw p)) := by
      rw [hz.map_eq]
    _ = Measure.map (C.fixedInteriorCount seed ∘ shiftConfig z) (siteLaw p) :=
      Measure.map_map (C.measurable_fixedInteriorCount seed) hz.measurable
    _ = Measure.map (G.wiredMass () ∘ readColors (G.interior ())) (siteLaw p) := by
      congr 1
      funext ω
      exact (C.translated_wiredMass_eq_fixedInteriorCount h0 hs ω).symm
    _ = _ := by
      rw [← Measure.map_map (G.measurable_wiredMass hf) hR.measurable,hR.map_eq]
      rfl

#print axioms fixedInteriorCount_law_eq_wiredMassLaw
end AnnularCandidate
end KiwiLean.R404.Triangular
