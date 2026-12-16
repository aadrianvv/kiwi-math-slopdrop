import KiwiLean.R404.TriangularContourBoxes
import KiwiLean.R404.TriangularCentralCircuitGap

/-! R404: a literal closed simple triangular cycle in the central
annulus gives the geometric shield used by monotone resampling.
The eligible shield condition is now derived from the usual planar
circuit witness. Its RSW probability bound is the probabilistic input. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Classical ProbabilityTheory

namespace KiwiLean.R404.Triangular.ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

/-- Actual closed central annular circuit. Surrounds uses the
bounded complement component of the center; all colors read are
strict-interior sites in B_(t/4). -/
def closedAnnularCircuit (i : ι) (center : Site) (t : ℕ) :
    Set (G.CoreSite i (boxAround center (t/4)) → Bool) :=
  {b | ∃ C : LatticeCycle, C.Surrounds center ∧
    (∀ x ∈ C.vertices, t/8 ≤ latticeDist center x) ∧
    ∀ x ∈ C.vertices, ∃ (hi : x ∈ G.interior i) (hd : x ∈ boxAround center (t/4)),
      b ⟨⟨x,hi⟩,hd⟩ = false}

theorem measurableSet_closedAnnularCircuit {i : ι} (hfin : (G.interior i).Finite)
    (center : Site) (t : ℕ) : MeasurableSet (G.closedAnnularCircuit i center t) := by
  let _ : Finite (G.interior i) := hfin.to_subtype
  exact (Set.to_countable _).measurableSet

/-- A genuine closed circuit in the manuscript's annulus supplies all
shield edge-exit certificates. Crossing an edge of the polygon really
does require crossing at a lattice vertex by the earlier planar check. -/
theorem closedAnnularCircuit_subset_coreShield {i : ι} {t : ℕ} (ht : 20 ≤ t) (center : Site)
    (hBoundary : ∀ b ∈ G.boundary i, t/2 ≤ latticeDist center b) :
    G.closedAnnularCircuit i center t ⊆ G.coreShield i (boxAround center (t/4)) (reservoirCore center t) := by
  rintro bits ⟨C,hS,hR,hclosed⟩
  have h₁ : ∀ x ∈ C.vertices, t/20 < latticeDist center x := by
    intro x hx
    have hh := hR x hx
    omega
  have h₂ : ∀ x ∈ C.vertices, latticeDist center x ≤ t/4 := by
    intro x hx
    obtain ⟨_,hb,_⟩ := hclosed x hx
    exact hb
  obtain ⟨hinner,houter⟩ := C.annular_inside_sandwich hS h₁ h₂
  refine ⟨C.inside center,?_,?_,?_⟩
  · intro x hx
    exact hinner (mem_reservoirCore.mp hx)
  · apply Set.disjoint_left.mpr
    intro x hx hb
    have hhi : latticeDist center x ≤ t/4 := houter hx
    have hlo := hBoundary x hb
    omega
  · intro x hx y hy hxy
    exact hclosed y (C.adjacent_leave_inside hx hxy hy)

/-- Moderate-frequency wired gap with a standard closed annular
circuit probability input. The monotone coupling, its domination,
the two wired difference cutoffs, and the conversion from a planar
cycle to a shield are all proved. -/
theorem wiredMassLaw_phaseCoupling_of_originArm_and_closedAnnularCircuit
    {i : ι} {t : ℕ} (ht : 20 ≤ t) (center : Site) (p : Set.Icc (0 : ℝ) 1)
    (hInterior : G.interior i ⊆ boxAround center t)
    (hCore : boxAround center (t/20) ⊆ G.interior i)
    (hBoundary : ∀ b ∈ G.boundary i, t/2 ≤ latticeDist center b)
    {c K k : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hk : 0 < k)
    (hCircuit : c ≤ (G.coreLaw i (boxAround center (t/4)) p).real (G.closedAnnularCircuit i center t))
    (harmUpper : ∀ (L : ℕ), 0 < L → L ≤ 3*t →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent))
    (harmLower : k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
      (siteLaw p).real {ω | ((3*t : ℕ) : ℝ≥0∞) ≤ clusterRadius ω})
    {θ b : ℝ}
    (hθlo : b ≤ |θ| * ((coreFirstConstant k/2) * (t : ℝ)^volumeExponent))
    (hθhi : |θ| *
      (resamplingUpperConstant K (coreFirstConstant k) (coreSecondConstant K) *
        (t : ℝ)^volumeExponent) ≤ Real.pi) :
    PhaseCouplingCertificate (G.wiredMassLaw i p) θ b (1/c)
      (resamplingSuccess (coreFirstConstant k) (coreSecondConstant K) / 2) := by
  have h := hCircuit.trans (measureReal_mono (G.closedAnnularCircuit_subset_coreShield ht center hBoundary)
    (measure_ne_top _ _))
  exact G.wiredMassLaw_phaseCoupling_of_originArm_and_shield ht center p hInterior hCore hBoundary
    hc hK hk h harmUpper harmLower hθlo hθhi

#print axioms closedAnnularCircuit_subset_coreShield
#print axioms wiredMassLaw_phaseCoupling_of_originArm_and_closedAnnularCircuit

end KiwiLean.R404.Triangular.ReservoirGeometry
