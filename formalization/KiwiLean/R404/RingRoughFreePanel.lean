import KiwiLean.R404.RingRoughFreeLimit

/-! An indexed family of observations in general position.
The levels of every terminal avoid all domain walls and all other
terminal levels, including the other terminal in the same query. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

structure Query where
  D : Rect
  P : Rect
  Q : Rect
  color : Bool
  geometry : Geometry D P Q

namespace Query
def vote (T : Query) := event T.D T.P T.Q T.color
def terminal (T : Query) (b : Bool) := if b then T.P else T.Q

def panel {ι : Type} (F : ι → Query) : Signal :=
  fun n => {ω | ∀ i, ω ∈ (F i).vote n}

structure Free {ι : Type} (F : ι → Query) : Prop where
  inside : ∀ i c, interiorMark ((F i).terminal c) (F i).D
  clear : ∀ i c j, Disjoint (levels ((F i).terminal c)) (levels (F j).D)
  apart : ∀ i c j d, (i,c) ≠ (j,d) →
    Disjoint (levels ((F i).terminal c)) (levels ((F j).terminal d))

def GenericAverages := ∀ {ι : Type} [Fintype ι] (F : ι → Query), Free F →
    ∃ v, Mean (fun n => mass (panel F n)) v

theorem member (T : Query) : T.vote ∈ segments :=
  ⟨_,_,_,_,T.geometry.size,T.geometry.first,T.geometry.last,T.geometry.src,T.geometry.dst,
    T.geometry.off,rfl⟩

theorem resolve {E : Signal} (mem : E ∈ segments) : ∃ T : Query, T.vote = E := by
  obtain ⟨D,P,Q,b,d,p,q,u,v,off,rfl⟩ := mem
  exact ⟨⟨D,P,Q,b,d,p,q,u,v,off⟩,rfl⟩

variable {ι : Type} {F : ι → Query}

theorem Free.restrict {α : Type} {f : α → ι} (h : Free F) (inj : Function.Injective f) :
    Free (F ∘ f) := by
  refine ⟨fun _ => h.inside _,fun _ _ _ => h.clear _ _ _,?_⟩
  intro i c j d ne
  exact h.apart _ _ _ _ fun eq => ne (Prod.ext (inj (Prod.mk.inj eq).1) (Prod.mk.inj eq).2)

def adjust (T : Query) {K j k : ℕ} (sm : 2*(j+k) < K) (jp : 0 < j) (kp : 0 < k) : Query :=
  ⟨_,_,_,T.color,T.geometry.moved sm jp kp⟩


end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
