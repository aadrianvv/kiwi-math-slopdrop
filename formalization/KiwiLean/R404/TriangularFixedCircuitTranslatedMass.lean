import KiwiLean.R404.TriangularFixedCircuitTranslatedGeometry
import KiwiLean.R404.TriangularFreshTrialProbability

/-! The translated ordinary wired mass is the exact fixed-circuit
interior mass, with only a measure-preserving translation of the raw
Bernoulli coordinates. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l : ℕ} (C : AnnularCandidate 0 l) {z : Site} (h0 : 0 ∉ boxAround z l)

theorem translated_wiredSites_add_mem (ω : Config) (x : Site) :
    let G := C.translatedSingleGeometry z h0
    z+x ∈ G.wiredSites () (G.restrictBits ω ()) ↔
      x ∈ openSites (C.forceCircuit (shiftConfig z ω)) := by
  let G := C.translatedSingleGeometry z h0
  change (z+x ∈ C.translatedBoundary z ∨
    (∃ h : z+x ∈ C.translatedInterior z, ω (z+x) = true)) ↔ _
  rw [C.forceCircuit_open_support (shiftConfig z ω),
    C.translatedBoundary_add_mem]
  constructor
  · rintro (hb | ⟨hi,hw⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨hw,C.translatedInterior_add_mem.mp hi⟩
  · rintro (hb | ⟨hw,hi⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨C.translatedInterior_add_mem.mpr hi,hw⟩

theorem translated_wiredCluster_eq_image {seed : Site} (hs : seed ∈ C.boundary)
    (ω : Config) :
    let G := C.translatedSingleGeometry z h0
    G.wiredCluster () (G.restrictBits ω ()) = (fun x => z+x) ''
      (C.inside ∩ {x | Walk (openSites (C.forceCircuit (shiftConfig z ω))) seed x}) := by
  let G := C.translatedSingleGeometry z h0
  let U := G.wiredSites () (G.restrictBits ω ())
  let W := openSites (C.forceCircuit (shiftConfig z ω))
  ext y
  constructor
  · rintro ⟨hy,c,hc,hcy⟩
    refine ⟨y-z,⟨hy,?_⟩,by abel⟩
    have hc' : c-z ∈ C.boundary := hc
    have hsc : Walk W seed (c-z) :=
      (C.val.walk_vertices hs hc').mono (C.boundary_subset_forceCircuit (shiftConfig z ω))
    have hshift : ∀ a ∈ U, -z+a ∈ W := by
      intro a ha
      apply (C.translated_wiredSites_add_mem h0 ω (-z+a)).mp
      rwa [show z+(-z+a) = a by abel]
    have hw := (show Walk U c y from hcy).add_left (-z) hshift
    rw [show -z+c = c-z by abel,show -z+y = y-z by abel] at hw
    exact hsc.trans hw
  · rintro ⟨x,⟨hx,hw⟩,rfl⟩
    have hs' : z+seed ∈ G.boundary () := C.translatedBoundary_add_mem.mpr hs
    have hshift : ∀ a ∈ W, z+a ∈ U := fun a ha =>
      (C.translated_wiredSites_add_mem h0 ω a).mpr ha
    exact ⟨C.translatedInterior_add_mem.mpr hx,z+seed,hs',
      (show Walk W seed x from hw).add_left z hshift⟩

theorem translated_wiredMass_eq_fixedInteriorCount {seed : Site} (hs : seed ∈ C.boundary)
    (ω : Config) :
    let G := C.translatedSingleGeometry z h0
    G.wiredMass () (G.restrictBits ω ()) = C.fixedInteriorCount seed (shiftConfig z ω) := by
  let G := C.translatedSingleGeometry z h0
  change (G.wiredCluster () (G.restrictBits ω ())).ncard = _
  rw [C.translated_wiredCluster_eq_image h0 hs ω,
    Set.ncard_image_of_injective _ (fun x y h => add_left_cancel h)]
  rfl

#print axioms translated_wiredMass_eq_fixedInteriorCount
end AnnularCandidate
end KiwiLean.R404.Triangular
