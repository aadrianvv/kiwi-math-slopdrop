import KiwiLean.R404.TriangularForcedStripLayout
import KiwiLean.R404.TriangularReservoirShell

/-! The selected circuit list reads only the visible raw colors, even
though each small circuit is selected in the wired outer configuration. -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l t : ℕ} (C : AnnularCandidate 0 l) (ht : 0 < t) (h : 1200*t ≤ l)

theorem forcedStripBox_subset_inside (j : Fin (reservoirStripCount l t)) :
    C.forcedStripBox ht h j ⊆ C.inside :=
  (C.chosenReservoirStrip ht h j).boxFresh.trans inter_subset_left

theorem forceStripLayout_seed_visible (m : C.ForcedStripMode ht h)
    {seed : Site} (hs : seed ∈ C.boundary) :
    seed ∈ (C.forceStripLayout ht h m).exterior := by
  intro i hi
  have hb := (C.forcePickedCandidate ht h m i).inside_subset_box hi
  exact Set.disjoint_left.mp (C.val.inside_disjoint_vertices 0)
    (C.forcedStripBox_subset_inside ht h _ hb) hs

theorem forceStripLayout_opened (ω : Config) :
    (C.forceStripLayout ht h (C.forceStripModeOf ht h ω)).BoundariesOpen (C.forceCircuit ω) := by
  intro i
  exact (select_some_spec
    (Option.some_get (C.forcePickedByIndex ht h (C.forceStripModeOf ht h ω) i).property).symm).1

theorem exposed_forceStrip_subset_visible (m : C.ForcedStripMode ht h)
    (j : Fin (reservoirStripCount l t)) :
    exposed (C.forcedStripCenter ht h j) t (m j) ⊆
      (C.forceStripLayout ht h m).visibleBox l := by
  intro x hx
  have hxbox : x ∈ C.forcedStripBox ht h j := by
    cases he : m j with
    | none => simpa [exposed,he,forcedStripBox] using hx
    | some a =>
      have h' : x ∈ C.forcedStripBox ht h j \ a.inside := by
        simpa [exposed,he,forcedStripBox] using hx
      exact h'.1
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases hj : j = (C.forcePickedByIndex ht h m i).val
    · subst j
      let D := C.forcePickedCandidate ht h m i
      have hh : m (C.forcePickedByIndex ht h m i).val = some D :=
        (Option.some_get (C.forcePickedByIndex ht h m i).property).symm
      have hx' : x ∈ C.forcedStripBox ht h (C.forcePickedByIndex ht h m i).val \ D.inside := by
        simpa [exposed,hh,forcedStripBox] using hx
      exact hx'.2 hi
    · exact Set.disjoint_left.mp (C.forcedStripBox_pairwise ht h hj)
        hxbox ((C.forcePickedCandidate ht h m i).inside_subset_box hi)
  · have H := C.inside_subset_box (C.forcedStripBox_subset_inside ht h j hxbox)
    change siteRadius (x-0) ≤ l at H
    change siteRadius x ≤ l
    simpa only [sub_zero] using H

theorem forceStripMode_stable (henv : ∀ j : Fin (reservoirStripCount l t),
    ExteriorEnvelope (C.forcedStripCenter ht h j) t) {ω ω' : Config}
    (ha : EqOn ω ω' ((C.forceStripLayout ht h (C.forceStripModeOf ht h ω)).visibleBox l)) :
    C.forceStripModeOf ht h ω' = C.forceStripModeOf ht h ω := by
  funext j
  apply select_stable_of_exteriorEnvelope (henv j)
  intro x hx
  let m := C.forceStripModeOf ht h ω
  have hv := C.exposed_forceStrip_subset_visible ht h m j hx
  have hin : x ∈ C.inside := by
    have H : x ∈ C.forcedStripBox ht h j := by
      change x ∈ exposed (C.forcedStripCenter ht h j) t (m j) at hx
      cases he : m j with
      | none => simpa [exposed,he,forcedStripBox] using hx
      | some a =>
        have h' : x ∈ C.forcedStripBox ht h j \ a.inside := by
          simpa [exposed,he,forcedStripBox] using hx
        exact h'.1
    exact C.forcedStripBox_subset_inside ht h j H
  exact ((C.forceCircuit_agrees_inside ω) hin).trans
    ((ha hv).trans ((C.forceCircuit_agrees_inside ω') hin).symm)

#print axioms forceStripMode_stable
end AnnularCandidate
end KiwiLean.R404.Triangular
