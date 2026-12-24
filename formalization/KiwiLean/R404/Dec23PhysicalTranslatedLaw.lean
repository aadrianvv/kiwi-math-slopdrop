import KiwiLean.R404.Dec23StrictInteriorField
import KiwiLean.R404.TriangularReservoirGeometry
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.TriangularFreshTrialProbability

/-! Translate the fixed outer circuit so that the distinguished lattice
origin is outside its box. The existing wired-law moment and coupling
lemmas can then be used without weakening their layout hypotheses. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l : ℕ} (C : AnnularCandidate 0 l)

def translatedInterior (z : Site) : Set Site := {x | x-z ∈ C.inside}
def translatedBoundary (z : Site) : Set Site := {x | x-z ∈ C.boundary}

theorem translatedInterior_add_mem {z x : Site} :
    z+x ∈ C.translatedInterior z ↔ x ∈ C.inside := by
  change z+x-z ∈ C.inside ↔ _
  rw [show z+x-z = x by abel]

theorem translatedBoundary_add_mem {z x : Site} :
    z+x ∈ C.translatedBoundary z ↔ x ∈ C.boundary := by
  change z+x-z ∈ C.boundary ↔ _
  rw [show z+x-z = x by abel]

theorem translatedInterior_subset_box (z : Site) :
    C.translatedInterior z ⊆ boxAround z l := by
  intro x hx
  have H := C.inside_subset_box (show x-z ∈ C.inside from hx)
  change latticeDist z x ≤ l
  rw [← show z+0 = z from add_zero z, ← show z+(x-z) = x by abel, latticeDist_add_left]
  exact H

theorem translatedBoundary_far {z x : Site} (hx : x ∈ C.translatedBoundary z) :
    l/2 ≤ latticeDist z x := by
  have H := C.boundary_lower (show x-z ∈ C.boundary from hx)
  rw [← show z+0 = z from add_zero z, ← show z+(x-z) = x by abel, latticeDist_add_left]
  exact H

theorem box_subset_translatedInterior {z : Site} (hl : 20 ≤ l) :
    boxAround z (l/4) ⊆ C.translatedInterior z := by
  intro x hx
  change x-z ∈ C.inside
  apply C.inner_box_inside hl
  change latticeDist 0 (x-z) ≤ l/4
  rw [← latticeDist_add_left z,add_zero,show z+(x-z) = x by abel]
  exact hx

def translatedSingleGeometry (z : Site) (h0 : 0 ∉ boxAround z l) :
    ReservoirGeometry Unit where
  interior := fun _ => C.translatedInterior z
  boundary := fun _ => C.translatedBoundary z
  disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  boundary_visible := fun _ _ => Set.disjoint_left.mpr
    (fun _ hx hy => Set.disjoint_left.mp (C.val.inside_disjoint_vertices 0) hy hx)
  separates := by
    intro _ x y hx hxy hy
    have H := (adjacent_add_left_iff (-z) x y).mpr hxy
    have E : adjacent (x-z) (y-z) := by
      simpa only [sub_eq_add_neg,add_comm (-z)] using H
    exact C.val.adjacent_leave_inside hx E hy
  connected := by
    intro _ x y hx hy
    have H := (C.val.walk_vertices hx hy).add_left z
      (fun a ha => (C.translatedBoundary_add_mem (z := z) (x := a)).mpr ha)
    rwa [show z+(x-z) = x by abel,show z+(y-z) = y by abel] at H
  origin_visible := fun _ hx => h0 (C.translatedInterior_subset_box z hx)

#print axioms translatedSingleGeometry
end AnnularCandidate
end KiwiLean.R404.Triangular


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