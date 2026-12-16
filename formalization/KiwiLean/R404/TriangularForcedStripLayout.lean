import KiwiLean.R404.TriangularForcedCircuit
import KiwiLean.R404.TriangularContourGeometry

/-! Disjoint actual strip boxes and the selected reservoir layout. The
boundary seed is not hidden; the origin is also outside every strip
box because its outer-circuit peak is at least half the outer radius. -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l t : ℕ} (C : AnnularCandidate 0 l) (ht : 0 < t) (h : 1200*t ≤ l)

abbrev StripIndex := Fin (reservoirStripCount l t)

abbrev forcedStripCenter (j : Fin (reservoirStripCount l t)) : Site :=
  (C.chosenReservoirStrip ht h j).center

def forcedStripBox (j : Fin (reservoirStripCount l t)) : Set Site :=
  boxAround (C.forcedStripCenter ht h j) t

theorem forcedStripBox_pairwise :
    Pairwise (fun i j => Disjoint (C.forcedStripBox ht h i) (C.forcedStripBox ht h j)) := by
  intro i j hij
  exact (C.chosenStripSites_pairwise ht hij).mono
    (C.chosenReservoirStrip ht h i).boxFresh (C.chosenReservoirStrip ht h j).boxFresh

theorem origin_notMem_forcedStripBox (j : Fin (reservoirStripCount l t)) :
    0 ∉ C.forcedStripBox ht h j := by
  intro hz
  let d := C.chosenReservoirStrip ht h j
  have ha : latticeDist d.center 0 ≤ t := hz
  have hb := latticeDist_triangle 0 d.center d.peak
  rw [latticeDist_comm 0 d.center] at hb
  have hc := C.boundary_lower d.onBoundary
  have hd := d.centerClose
  rw [latticeDist_comm d.peak d.center] at hd
  omega

abbrev ForcedStripMode :=
  (j : Fin (reservoirStripCount l t)) → Option (AnnularCandidate (C.forcedStripCenter ht h j) t)

def forceStripModeOf (ω : Config) : C.ForcedStripMode ht h :=
  fun j => select (C.forcedStripCenter ht h j) t (C.forceCircuit ω)

abbrev ForcedPicked (m : C.ForcedStripMode ht h) :=
  {j : Fin (reservoirStripCount l t) // (m j).isSome}

def forceStripSize (m : C.ForcedStripMode ht h) := Fintype.card (C.ForcedPicked ht h m)

def forcePickedByIndex (m : C.ForcedStripMode ht h) (i : Fin (C.forceStripSize ht h m)) :
    C.ForcedPicked ht h m := (Fintype.equivFin (C.ForcedPicked ht h m)).symm i

def forcePickedCandidate (m : C.ForcedStripMode ht h) (i : Fin (C.forceStripSize ht h m)) :
    AnnularCandidate (C.forcedStripCenter ht h (C.forcePickedByIndex ht h m i).val) t :=
  (m (C.forcePickedByIndex ht h m i).val).get (C.forcePickedByIndex ht h m i).property

def forceStripLayout (m : C.ForcedStripMode ht h) : ReservoirGeometry (Fin (C.forceStripSize ht h m)) :=
  contourReservoirGeometry
    (fun i => (C.forcePickedCandidate ht h m i).val)
    (fun i => C.forcedStripCenter ht h (C.forcePickedByIndex ht h m i).val)
    (fun i => C.forcedStripBox ht h (C.forcePickedByIndex ht h m i).val)
    (fun _i _j hij => C.forcedStripBox_pairwise ht h
      (fun he => hij ((Fintype.equivFin (C.ForcedPicked ht h m)).symm.injective (Subtype.ext he))))
    (fun i => (C.forcePickedCandidate ht h m i).inside_subset_box)
    (fun i => (C.forcePickedCandidate ht h m i).boundary_subset_box)
    (fun i => C.origin_notMem_forcedStripBox ht h (C.forcePickedByIndex ht h m i).val)

#print axioms forceStripLayout
end AnnularCandidate
end KiwiLean.R404.Triangular
