import KiwiLean.R404.RingRoughLiteralThin

/-! An admissible observation now has only three rectangles. The
two terminals lie inside the large rectangle, are both long, and
are macroscopically separated. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def testBox (d : Tile) (b : Bool) : Probe :=
  ⟨fun _ => 0,single d,b,∅,∅⟩

def Literal (E : Signal) :=
  ∃ (d p q : Tile) (b : Bool), Rated d ∧ Wide d ∧
    Rated p ∧ Live p ∧ Long p ∧ Rated q ∧ Live q ∧ Long q ∧
    (∀ n, (p n).sites ⊆ (d n).sites ∧ (q n).sites ⊆ (d n).sites) ∧ Remote p q ∧
    E = (testBox d b).vote p q

theorem Literal.increasing {E : Signal} (h : Literal E) (n : ℕ) :
    Monotone (fun u => u ∈ E n) := by
  obtain ⟨d,p,q,b,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  exact (testBox d b).increasing p q n

theorem Adjoin.congr {S : Set Signal} {E F : Signal} (h : Adjoin S E)
    (eq : E =ᶠ[atTop] F) (ms : ∀ n, MeasurableSet (F n)) : Adjoin S F := by
  refine ⟨ms,?_⟩
  intro W ok T sub
  obtain ⟨v,pay⟩ := h.2 W ok T sub
  refine ⟨v,pay.congr' ?_⟩
  filter_upwards [eq] with n he
  rw [he]

theorem empty_tiny {p : Tile} (H : Probe) (q : Tile)
    (nil : ∀ᶠ n in atTop, ¬ (p n).sites.Nonempty) : Tiny H p q := by
  intro K
  filter_upwards [nil] with n no
  refine ⟨((q n).xhi+1+↑(K*20),0),20,le_rfl,fun x h => (no ⟨x,h⟩).elim,?_⟩
  rintro x ⟨_,hx,_,_⟩ _ near
  rw [boxAround_eq_prod] at near
  have eq : (q n).xhi + 1 + ↑(K*20) - ↑(K*20) ≤ x.1 := near.1.1
  omega

theorem live_of_lock {p q : Tile} {H : Probe}
    (stable : Locked fun n => (p n).sites.Nonempty) (no : ¬Tiny H p q) : Live p := by
  obtain ⟨P,eq⟩ := stable
  by_cases h : P
  · exact eq.mono fun _ t => t.mpr h
  exact (no (empty_tiny H q (eq.mono fun _ t => mt t.mp h))).elim

theorem add_literal {p q d : Tile} (b : Bool) (a : Rated d) (wide : Wide d)
    (x : Rated p) (y : Rated q)
    (lx : Locked fun n => (p n).sites.Nonempty) (ly : Locked fun n => (q n).sites.Nonempty)
    (sub : ∀ n, (p n).sites ⊆ (d n).sites ∧ (q n).sites ⊆ (d n).sites) (far : Remote p q) :
    Adjoin {E | Literal E} ((testBox d b).vote p q) := by
  by_cases h : Tiny (testBox d b) p q ∨ Tiny (testBox d b) q p
  · exact tiny_adjoin h
  obtain ⟨u,v⟩ := not_or.mp h
  have lp := live_of_lock lx u
  have lq := live_of_lock ly v
  exact basic ⟨d,p,q,b,a,wide,x,lp,x.long lp far u,y,lq,y.long lq far.symm v,sub,far,rfl⟩
    (vote_measurable _ _ _)

#print axioms add_literal
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
