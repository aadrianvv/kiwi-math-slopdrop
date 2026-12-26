import KiwiLean.R404.RingRoughPaintChoose

/-! An exterior query requires only a geometric overlap check
once the old cuts and the paint squares share one reference system. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {k : ℕ} {f : ℕ → Fin k → Site} {r : ℕ → ℕ}
  {D P Q : Banks} {L : Lines}

def Meets (H : Probe) (K n : ℕ) :=
  ∃ x ∈ sites H.D n ∩ sites H.P n, ∃ y ∈ sites H.D n ∩ sites H.Q n,
    latticeDist x y ≤ K

def Rich (H : Probe) :=
  ∀ K, (∀ᶠ n in atTop, Meets H K n) → Common H

theorem Rich.sufficient {H : Probe} (h : Rich H) (zero : H.z = fun _ => 0)
    (dom : Stamped L H.D) (left : AlignedSet L H.P) (right : AlignedSet L H.Q) :
    Ready H := by
  refine ⟨zero,dom.canonical,⟨L,dom.aligned,left,right⟩,?_⟩
  rintro p hp q hq ⟨K,small⟩
  apply h K
  filter_upwards [small] with n hit
  obtain ⟨x,hx,y,hy,le⟩ := hit
  exact ⟨x,(cropped hp n hx).symm,y,(cropped hq n hy).symm,le⟩

theorem exterior_stamped (u : ∀ i, Stamped L (box (fun n => f n i) r))
    (d : Stamped L D) : Stamped L (remove D (holes f r)) := by
  apply d.remove
  intro t ht
  obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp ht
  exact u i t mem

theorem exterior_ready (u : ∀ i, Stamped L (box (fun n => f n i) r))
    (d : Stamped L D) (p : AlignedSet L P) (q : AlignedSet L Q)
    {b : Bool} {v : Bank k × Bank k}
    (h : Rich (outsideProbe f r D P Q b v)) :
    Ready (outsideProbe f r D P Q b v) := by
  have yes (i : Bank k) : AlignedSet L (target f r D P Q i) := by
    rcases i with ⟨_ | _⟩ | j
    · exact p
    · exact q
    exact (d.aligned.clip (u j).aligned).near
  exact h.sufficient rfl (exterior_stamped u d) (yes _) (yes _)

#print axioms exterior_ready
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
