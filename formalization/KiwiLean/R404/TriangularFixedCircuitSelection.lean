import KiwiLean.R404.TriangularForcedStripCount
import KiwiLean.R404.TriangularBoundedReservoirSelection
import KiwiLean.R404.TriangularReservoirArmMoments

/-! The literal fixed-circuit strip exploration instantiates the finite
record framework on the original raw product law. -/

noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l t : ℕ} (C : AnnularCandidate 0 l) (ht : 0 < t) (h : 1200*t ≤ l)

def fixedCircuitSelection
    (henv : ∀ j : Fin (reservoirStripCount l t), ExteriorEnvelope (C.forcedStripCenter ht h j) t)
    {seed : Site} (hs : seed ∈ C.boundary) : BoundedReservoirSelection l (C.ForcedStripMode ht h) where
  size := C.forceStripSize ht h
  layout := C.forceStripLayout ht h
  seed := seed
  seed_visible := fun m => C.forceStripLayout_seed_visible ht h m hs
  force := C.forceCircuit
  force_local := by
    intro m ω ω' ha x hx
    by_cases hB : x ∈ C.boundary
    · simp [forceCircuit,hB]
    · by_cases hI : x ∈ C.inside
      · simpa [forceCircuit,hB,hI] using ha hx
      · simp [forceCircuit,hB,hI]
  force_hidden := by
    intro m i ω x hx
    exact C.forceCircuit_agrees_inside ω
      (C.forcedStripBox_subset_inside ht h _ ((C.forcePickedCandidate ht h m i).inside_subset_box hx))
  select := fun ω => some (C.forceStripModeOf ht h ω)
  stable := by
    intro ω ω' m hm ha
    have hm' : C.forceStripModeOf ht h ω = m := Option.some.inj hm
    subst m
    exact congrArg some (C.forceStripMode_stable ht h henv ha)
  opened := by
    intro ω m hm
    have hm' : C.forceStripModeOf ht h ω = m := Option.some.inj hm
    subst m
    exact C.forceStripLayout_opened ht h ω
  bounded := by
    intro ω m _hm x hx
    have ho := (show Walk (openSites (C.forceCircuit ω)) seed x from hx).target_mem
    rw [C.forceCircuit_open_support ω] at ho
    have hB : x ∈ boxAround 0 l := ho.elim (fun hb => C.boundary_subset_box hb) (fun hi => C.inside_subset_box hi.2)
    change siteRadius (x-0) ≤ l at hB
    change siteRadius x ≤ l
    simpa only [sub_zero] using hB
  finite_interior := fun m i => (C.forcePickedCandidate ht h m i).finite_inside


theorem fixedCircuitSelection_successful
    (henv : ∀ j : Fin (reservoirStripCount l t), ExteriorEnvelope (C.forcedStripCenter ht h j) t)
    {seed : Site} (hs : seed ∈ C.boundary) :
    (C.fixedCircuitSelection ht h henv hs).successful = Set.univ :=
  Set.eq_univ_of_forall (fun ω => ⟨C.forceStripModeOf ht h ω,rfl⟩)

theorem fixedCircuitSelection_trialCount_le_count
    (henv : ∀ j : Fin (reservoirStripCount l t), ExteriorEnvelope (C.forcedStripCenter ht h j) t)
    {seed : Site} (hs : seed ∈ C.boundary)
    {q : (C.fixedCircuitSelection ht h henv hs).Code} {ω : Config}
    (hq : ω ∈ (C.fixedCircuitSelection ht h henv hs).record q) :
    trialCount (C.chosenStripEvent ht h) ω ≤
      ((C.fixedCircuitSelection ht h henv hs).count q : ℝ) := by
  let X := C.fixedCircuitSelection ht h henv hs
  have hm : C.forceStripModeOf ht h ω = q.1 := Option.some.inj (X.select_of_mem hq)
  obtain ⟨m,code⟩ := q
  change C.forceStripModeOf ht h ω = m at hm
  subst m
  have hcard := C.card_goodStrip_le_card_forceAttached ht h henv hs (ω := ω)
  have he (i : Fin (C.forceStripSize ht h (C.ForceSelected ht h ω))) :
      C.ForceAttached ht h ω seed i ↔
        ∃ c ∈ (X.layout (C.forceStripModeOf ht h ω)).boundary i,
          c ∈ X.localReach (C.forceStripModeOf ht h ω)
            (X.force (X.complete ⟨C.forceStripModeOf ht h ω,code⟩)) :=
    X.active_iff_attached hq i
  have hcount :
      Fintype.card {i : Fin (C.forceStripSize ht h (C.ForceSelected ht h ω)) //
        C.ForceAttached ht h ω seed i} =
      X.count ⟨C.forceStripModeOf ht h ω,code⟩ :=
    Fintype.card_congr (Equiv.subtypeEquivRight he)
  rw [hcount] at hcard
  have htrial : trialCount (C.chosenStripEvent ht h) ω =
      (Fintype.card {j : Fin (reservoirStripCount l t) //
        ω ∈ C.chosenStripEvent ht h j} : ℝ) := by
    rw [Fintype.card_subtype]
    simp [trialCount, Set.indicator]
  rw [htrial]
  exact_mod_cast hcard


theorem fixedCircuitSelection_volume_measurable
    (henv : ∀ j : Fin (reservoirStripCount l t), ExteriorEnvelope (C.forcedStripCenter ht h j) t)
    {seed : Site} (hs : seed ∈ C.boundary) :
    Measurable (C.fixedCircuitSelection ht h henv hs).volume := by
  change Measurable (fun ω : Config => {x | Walk (openSites (C.forceCircuit ω)) seed x}.encard)
  apply measurable_encard_family
  intro x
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

#print axioms fixedCircuitSelection
#print axioms fixedCircuitSelection_trialCount_le_count
end AnnularCandidate
end KiwiLean.R404.Triangular
