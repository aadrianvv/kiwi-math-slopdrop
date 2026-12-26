import KiwiLean.R404.RingRoughRailSwap

/-! Terminal observations are increasing events in one unpainted
field. There is at most one old cut in either direction and cuts
with the same limiting location eventually agree exactly. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {A : Banks} {w : Seam.Window} {p q : Tile}

def Canonical (A : Banks) :=
  ∀ f ∈ catalog A, ∀ g ∈ catalog A, grade f = grade g → f =ᶠ[atTop] g

theorem Canonical.swap (h : Canonical A) : Canonical (exchange A) := by
  rw [Canonical,exchange_catalog]
  exact h

def votePass (A : Banks) (w : Seam.Window) (p q : Tile) (b : Bool) : Signal :=
  if b then passage A w p q b else fun n => (passage A w p q b n)ᶜ

def Leaf (E : Signal) :=
  ∃ A w p q b, Canonical A ∧ Regular A w ∧ Simple A w ∧
    Tip A w p ∧ Tip A w q ∧ Remote p q ∧ E = votePass A w p q b

def switched (E : Signal) : Signal := fun n => swapField ⁻¹' E n

variable {E : Signal}

theorem Leaf.swap (h : Leaf E) : Leaf (switched E) := by
  obtain ⟨A,w,p,q,b,a,r,s,x,y,g,rfl⟩ := h
  refine ⟨exchange A,reversed w,flipped p,flipped q,b,a.swap,r.swap,?_,x.swap,y.swap,g.swap,?_⟩
  · simp only [Simple,grades,exchange_catalog,reversed]
    exact s.symm
  ext n u
  have eq := congrArg (fun t : Set Config => swapField u ∈ t) (swap_read A w p q b n)
  simp only [mem_preimage,swap_twice] at eq
  cases b <;> simp [votePass,switched,eq]

theorem Leaf.measurable (h : Leaf E) (n : ℕ) : MeasurableSet (E n) := by
  obtain ⟨A,w,p,q,b,_,_,_,_,_,_,rfl⟩ := h
  unfold votePass
  split
  · exact passage_measurable ..
  exact (passage_measurable ..).compl

theorem Leaf.increasing (h : Leaf E) (n : ℕ) : Monotone (fun u => u ∈ E n) := by
  obtain ⟨A,w,p,q,b,_,_,_,_,_,_,rfl⟩ := h
  intro u v le
  unfold votePass
  split <;> simp only [passage,sameColour_sites]
  next col =>
    rintro ⟨x,hx,y,hy,t⟩
    refine ⟨x,hx,y,hy,t.mono ?_⟩
    rintro z ⟨hz,c⟩
    exact ⟨hz,le_antisymm (by rw [col]; exact Bool.le_true _) (c.symm.le.trans (le z))⟩
  next col =>
    have off := Bool.eq_false_iff.mpr col
    rintro no ⟨x,hx,y,hy,t⟩
    apply no
    refine ⟨x,hx,y,hy,t.mono ?_⟩
    rintro z ⟨hz,c⟩
    exact ⟨hz,le_antisymm ((le z).trans c.le) (by rw [off];exact Bool.false_le _)⟩

#print axioms Leaf.swap
#print axioms Leaf.increasing
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
