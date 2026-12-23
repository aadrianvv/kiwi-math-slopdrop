import KiwiLean.R404.Dec23StrictInteriorField
import KiwiLean.R404.TriangularReservoirStripContraction
import KiwiLean.R404.TriangularAttachmentReplacement

/-! Fixed outer circuit: wire its vertices, retain the input exactly in
its strict interior, and close every other site. The strip's original
fresh event really yields a walled component reaching the wired circuit. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l t : ℕ} (C : AnnularCandidate 0 l)

theorem chosenStrip_attached_forceCircuit (ht : 0 < t) (h : 1200*t ≤ l)
    (j : Fin (reservoirStripCount l t)) {ω : Config}
    (hω : ω ∈ C.chosenStripEvent ht h j) {seed : Site} (hs : seed ∈ C.boundary) :
    ∃ D : AnnularCandidate (C.chosenReservoirStrip ht h j).center t,
      D.boundary ⊆ openSites (C.forceCircuit ω) ∧
        ∃ a ∈ D.boundary, Walk (openSites (C.forceCircuit ω)) seed a := by
  change readColors (C.chosenStripSites j) ω ∈
    C.val.wiredStripAttachment 0 t (reservoirStripCenter j)
      (C.chosenReservoirStrip ht h j).center at hω
  obtain ⟨D,hD,a,ha,x,y,hax,hxy,hy⟩ := hω
  have hsub : localOpenSites (C.chosenStripSites j) (readColors (C.chosenStripSites j) ω) ⊆
      openSites (C.forceCircuit ω) := by
    rw [localOpenSites_read,C.forceCircuit_open_support ω]
    intro b hb
    exact Or.inr ⟨hb.1,hb.2.1⟩
  have hy' := C.boundary_subset_forceCircuit ω hy
  have hya := ((hax.mono hsub).tail hxy hy').symm
  have hsy := (C.val.walk_vertices hs hy).mono (C.boundary_subset_forceCircuit ω)
  exact ⟨D,hD.trans hsub,a,ha,hsy.trans hya⟩

/-- Replacing a strip's successful witness by the actually selected
outermost small circuit does not discard that successful strip. -/
theorem chosenStrip_selected_attached_forceCircuit (ht : 0 < t) (h : 1200*t ≤ l)
    (j : Fin (reservoirStripCount l t))
    (henv : ExteriorEnvelope (C.chosenReservoirStrip ht h j).center t)
    {ω : Config} (hω : ω ∈ C.chosenStripEvent ht h j)
    {seed : Site} (hs : seed ∈ C.boundary) :
    ∃ D : AnnularCandidate (C.chosenReservoirStrip ht h j).center t,
      select (C.chosenReservoirStrip ht h j).center t (C.forceCircuit ω) = some D ∧
        ∃ a ∈ D.boundary, Walk (openSites (C.forceCircuit ω)) seed a := by
  obtain ⟨D,hD,a,ha,hw⟩ := C.chosenStrip_attached_forceCircuit ht h j hω hs
  have hout : seed ∉ boxAround (C.chosenReservoirStrip ht h j).center t := by
    intro hb
    exact Set.disjoint_left.mp (C.val.inside_disjoint_vertices 0)
      ((C.chosenReservoirStrip ht h j).boxFresh hb).1 hs
  exact selected_boundary_reachable_of_test henv (D := D) hD hD ha hout hw.symm

#print axioms chosenStrip_attached_forceCircuit
#print axioms chosenStrip_selected_attached_forceCircuit
end AnnularCandidate
end KiwiLean.R404.Triangular
