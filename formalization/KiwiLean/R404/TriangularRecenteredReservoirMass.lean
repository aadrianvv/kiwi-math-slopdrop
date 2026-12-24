import KiwiLean.R404.TriangularAnnularCandidateTranslation
import KiwiLean.R404.TriangularFixedCircuitTranslatedLaw

/-! Any actual selected reservoir from §8 has the same wired mass law
as the strict interior count of its origin-centered candidate from §7. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l : ℕ} {center : Site} (C : AnnularCandidate center l)

def recenter : AnnularCandidate 0 l :=
  ⟨C.val.translate (-center), by
    have H := (C.translate (-center)).property
    change (C.val.translate (-center)).Surrounds (-center+center) ∧
      ∀ x ∈ (C.val.translate (-center)).vertices,
        l/2 ≤ latticeDist (-center+center) x ∧ x ∈ boxAround (-center+center) l at H
    simpa only [neg_add_cancel] using H⟩

theorem recenter_inside_iff {x : Site} : -center+x ∈ C.recenter.inside ↔ x ∈ C.inside := by
  have H := C.val.translate_inside_iff (-center) center x
  rwa [neg_add_cancel] at H

theorem recenter_boundary_iff {x : Site} : -center+x ∈ C.recenter.boundary ↔ x ∈ C.boundary := by
  change -center+x ∈ (C.val.translate (-center)).vertices ↔ _
  rw [C.val.translate_vertices]
  exact ⟨fun ⟨a,ha,he⟩ => (add_left_cancel he) ▸ ha,fun h => ⟨x,h,rfl⟩⟩

variable {ι : Type*} (G : ReservoirGeometry ι) (i : ι)
  (hI : G.interior i = C.inside) (hB : G.boundary i = C.boundary)
include hI hB

theorem recentered_wiredSites_iff (ω : Config) (x : Site) :
    x ∈ G.wiredSites i (G.restrictBits ω i) ↔
      -center+x ∈ openSites (C.recenter.forceCircuit (shiftConfig center ω)) := by
  change x ∈ G.boundary i ∨ (∃ h : x ∈ G.interior i, ω x = true) ↔ _
  rw [C.recenter.forceCircuit_open_support,hB]
  change (x ∈ C.boundary ∨ (∃ h : x ∈ G.interior i, ω x = true)) ↔
    (-center+x ∈ C.recenter.boundary ∨
      (-center+x ∈ openSites (shiftConfig center ω) ∧ -center+x ∈ C.recenter.inside))
  rw [C.recenter_boundary_iff]
  have hw : -center+x ∈ openSites (shiftConfig center ω) ↔ ω x = true := by
    change ω (center+(-center+x)) = true ↔ _
    rw [show center+(-center+x) = x by abel]
  rw [hw,C.recenter_inside_iff]
  exact or_congr_right ⟨fun ⟨hi,hω⟩ => ⟨hω,hI ▸ hi⟩,
    fun ⟨hω,hi⟩ => ⟨hI.symm ▸ hi,hω⟩⟩

theorem recentered_wiredCluster_image {seed : Site} (hs : seed ∈ C.recenter.boundary)
    (ω : Config) :
    (fun x => -center+x) '' (G.wiredCluster i (G.restrictBits ω i)) =
      C.recenter.inside ∩ {y | Walk (openSites (C.recenter.forceCircuit (shiftConfig center ω))) seed y} := by
  let U := G.wiredSites i (G.restrictBits ω i)
  let W := openSites (C.recenter.forceCircuit (shiftConfig center ω))
  ext y
  constructor
  · rintro ⟨x,⟨hx,a,ha,hw⟩,rfl⟩
    refine ⟨C.recenter_inside_iff.mpr (hI ▸ hx),?_⟩
    have ha' : -center+a ∈ C.recenter.boundary := C.recenter_boundary_iff.mpr (hB ▸ ha)
    have hsa := (C.recenter.val.walk_vertices hs ha').mono
      (C.recenter.boundary_subset_forceCircuit (shiftConfig center ω))
    exact hsa.trans (hw.add_left (-center)
      (fun z hz => (C.recentered_wiredSites_iff G i hI hB ω z).mp hz))
  · rintro ⟨hy,hw⟩
    have hy' : center+y ∈ C.inside := by
      apply C.recenter_inside_iff.mp
      rwa [show -center+(center+y) = y by abel]
    have hs' : center+seed ∈ C.boundary := by
      apply C.recenter_boundary_iff.mp
      rwa [show -center+(center+seed) = seed by abel]
    have hstep : ∀ a ∈ W, center+a ∈ U := by
      intro a ha
      apply (C.recentered_wiredSites_iff G i hI hB ω (center+a)).mpr
      rwa [show -center+(center+a) = a by abel]
    refine ⟨center+y,⟨hI.symm ▸ hy',center+seed,hB.symm ▸ hs',?_⟩,by abel⟩
    exact (show Walk W seed y from hw).add_left center hstep

theorem recentered_wiredMass_eq_fixedInteriorCount {seed : Site} (hs : seed ∈ C.recenter.boundary)
    (ω : Config) :
    G.wiredMass i (G.restrictBits ω i) = C.recenter.fixedInteriorCount seed (shiftConfig center ω) := by
  unfold ReservoirGeometry.wiredMass fixedInteriorCount
  rw [← C.recentered_wiredCluster_image G i hI hB hs ω,
    Set.ncard_image_of_injective _ (fun x y h => add_left_cancel h)]

theorem recentered_wiredMassLaw_eq_fixedInterior {seed : Site} (hs : seed ∈ C.recenter.boundary)
    (p : Set.Icc (0:ℝ) 1) :
    G.wiredMassLaw i p = Measure.map (C.recenter.fixedInteriorCount seed) (siteLaw p) := by
  have hf : (G.interior i).Finite := hI ▸ C.finite_inside
  have hz := measurePreserving_shiftConfig p center
  have hR := measurePreserving_readColors (G.interior i) p
  calc
    _ = Measure.map (G.wiredMass i ∘ readColors (G.interior i)) (siteLaw p) := by
      rw [← Measure.map_map (G.measurable_wiredMass hf) hR.measurable,hR.map_eq]
      rfl
    _ = Measure.map (C.recenter.fixedInteriorCount seed ∘ shiftConfig center) (siteLaw p) := by
      congr 1
      funext ω
      exact C.recentered_wiredMass_eq_fixedInteriorCount G i hI hB hs ω
    _ = Measure.map (C.recenter.fixedInteriorCount seed) (Measure.map (shiftConfig center) (siteLaw p)) :=
      (Measure.map_map (C.recenter.measurable_fixedInteriorCount seed) hz.measurable).symm
    _ = _ := by rw [hz.map_eq]

#print axioms recentered_wiredMassLaw_eq_fixedInterior
end AnnularCandidate
end KiwiLean.R404.Triangular
