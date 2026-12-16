import KiwiLean.R404.TriangularReservoirLargeTail
import KiwiLean.R404.TriangularArmIndependence

/-! The three underlying grid tests really are increasing cylinder events:
annular circuits, boxes crossed by open paths, and large local arm counts. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular
namespace SupportedColorTest

def annularOpenTest (z : Site) (t : ℕ) : SupportedColorTest where
  sites := (finite_boxAround z t).toFinset
  event := {ω | ∃ C : AnnularCandidate z t, C.boundary ⊆ openSites ω}
  reads := by
    intro ω ω' he
    apply propext
    constructor
    · rintro ⟨C,hC⟩
      exact ⟨C,fun x hx => (he (by simpa using C.boundary_subset_box hx)).symm.trans (hC hx)⟩
    · rintro ⟨C,hC⟩
      exact ⟨C,fun x hx => (he (by simpa using C.boundary_subset_box hx)).trans (hC hx)⟩

theorem annularOpenTest_increasing (z : Site) (t : ℕ) :
    IncreasingColors (annularOpenTest z t).event := by
  rintro ω ω' ⟨C,hC⟩ he
  exact ⟨C,fun x hx => he x (hC hx)⟩

def openWalkTest (region : Finset Site) (initial terminal : Set Site) : SupportedColorTest where
  sites := region
  event := {ω | ∃ x ∈ initial, ∃ y ∈ terminal, Walk (openSites ω ∩ ↑region) x y}
  reads := by
    intro ω ω' he
    have H : openSites ω ∩ (↑region : Set Site) = openSites ω' ∩ ↑region := by
      ext x
      exact ⟨fun ⟨hx,hR⟩ => ⟨(he hR).symm.trans hx,hR⟩,
        fun ⟨hx,hR⟩ => ⟨(he hR).trans hx,hR⟩⟩
    change (∃ x ∈ initial, ∃ y ∈ terminal, Walk (openSites ω ∩ ↑region) x y) =
      (∃ x ∈ initial, ∃ y ∈ terminal, Walk (openSites ω' ∩ ↑region) x y)
    rw [H]

theorem openWalkTest_increasing (region : Finset Site) (initial terminal : Set Site) :
    IncreasingColors (openWalkTest region initial terminal).event := by
  rintro ω ω' ⟨x,hx,y,hy,hw⟩ he
  have hh : openSites ω' ∩ (↑region : Set Site) ⊆ openSites ω ∩ ↑region :=
    fun a ha => ⟨he a ha.1,ha.2⟩
  exact ⟨x,hx,y,hy,hw.mono hh⟩

def armCountTest (A : Finset Site) (R u : ℕ) : SupportedColorTest where
  sites := A.biUnion fun z => (finite_boxAround z R).toFinset
  event := {ω | u ≤ fullPlaneArmCount A R ω}
  reads := by
    intro ω ω' he
    have H : fullPlaneArmCount A R ω = fullPlaneArmCount A R ω' := by
      unfold fullPlaneArmCount
      congr 1
      ext z
      simp only [Finset.mem_filter]
      refine and_congr_right fun hz => ?_
      have H : openSites ω ∩ boxAround z R = openSites ω' ∩ boxAround z R := by
        ext x
        constructor
        · rintro ⟨ho,hx⟩
          have hm : x ∈ A.biUnion (fun z => (finite_boxAround z R).toFinset) :=
            Finset.mem_biUnion.mpr ⟨z,hz,by simpa using hx⟩
          exact ⟨(he hm).symm.trans ho,hx⟩
        · rintro ⟨ho,hx⟩
          have hm : x ∈ A.biUnion (fun z => (finite_boxAround z R).toFinset) :=
            Finset.mem_biUnion.mpr ⟨z,hz,by simpa using hx⟩
          exact ⟨(he hm).trans ho,hx⟩
      rw [fullPlaneArm_iff_localized,fullPlaneArm_iff_localized,H]
    change (u ≤ fullPlaneArmCount A R ω) = (u ≤ fullPlaneArmCount A R ω')
    rw [H]

theorem armCountTest_increasing (A : Finset Site) (R u : ℕ) :
    IncreasingColors (armCountTest A R u).event := by
  classical
  intro ω ω' hω he
  change u ≤ fullPlaneArmCount A R ω
  refine (show u ≤ fullPlaneArmCount A R ω' from hω).trans ?_
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzA,y,hy,hw⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hzA,y,hy,hw.mono (fun x hx => he x hx)⟩

#print axioms annularOpenTest_increasing
#print axioms openWalkTest_increasing
#print axioms armCountTest_increasing

end SupportedColorTest
end KiwiLean.R404.Triangular
