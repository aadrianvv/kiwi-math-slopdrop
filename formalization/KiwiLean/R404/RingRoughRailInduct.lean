import KiwiLean.R404.RingRoughRailAccess

/-! Induction on the number of old levels inside the window. Plan
selection, choice of a generic row origin and every exceptional
probability bound are internal to this reduction. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {A : Banks} {w : Seam.Window} {p q : Tile}

theorem Plan.vertical (D : Plan A w p q)
    (charts : DomainCharts) (reg : Regular A w) (left : Tip A w p) (right : Tip A w q)
    (far : Remote p q) (b : Bool)
    (step : ∀ {w' p' q'}, rank A w' < rank A w → Regular A w' →
      Tip A w' p' → Tip A w' q' → Remote p' q' → Accessible (passage A w' p' q' b)) :
    Accessible (passage A w p q b) := by
  let J := {x : Σ m, Slot (D.Label m) // D.Fresh x.1 ∧ D.Geometry x.1 ∧ D.passes x.1 x.2 ∧
    Remote (D.source x.1 x.2) (D.sink x.1 x.2)}
  let f (i : J) := passage A (D.child i.val.1 i.val.2)
    (D.source i.val.1 i.val.2) (D.sink i.val.1 i.val.2) b
  have work (i : J) : Accessible (f i) := by
    obtain ⟨⟨m,j⟩,free,size,used,gap⟩ := i
    have tips := D.child_tips size free left right j used
    exact step (D.descend j) (D.regular reg _) tips.1 tips.2 gap
  apply Accessible.assemble work
  intro G law haveAll
  apply D.remote_children charts reg.rated left.rated right.rated far law b
  filter_upwards [D.fresh] with m free geom j used gap
  exact haveAll ⟨⟨m,j⟩,free,geom,used,gap⟩

theorem accessible_passage (charts : DomainCharts) (canon : Canonical A)
    (reg : Regular A w) (left : Tip A w p) (right : Tip A w q) (far : Remote p q)
    (b : Bool) : Accessible (passage A w p q b) := by
  generalize eq : rank A w = n
  induction n using Nat.strong_induction_on generalizing A w p q with
  | h n ih =>
    rcases plan_or_simple A w p q with simple|D|D
    · have h := Accessible.leaf (E:=votePass A w p q b)
        ⟨A,w,p,q,b,canon,reg,simple,left,right,far,rfl⟩
      cases b
      · simpa only [votePass,Bool.false_eq_true,ite_false,compl_compl] using h.neg
      exact h
    · apply (Classical.choice D).vertical charts reg left right far b
      intro _ _ _ drop r l t g
      exact ih _ (drop.trans_eq eq) canon r l t g rfl
    rw [show passage A w p q b = switched (passage (exchange A) (reversed w)
      (flipped p) (flipped q) b) from funext (swap_read A w p q b)]
    apply Accessible.swap
    apply (Classical.choice D).vertical charts reg.swap left.swap right.swap far.swap b
    intro _ _ _ drop r l t g
    rw [exchange_rank] at drop
    exact ih _ (drop.trans_eq eq) canon.swap r l t g rfl

#print axioms accessible_passage
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
