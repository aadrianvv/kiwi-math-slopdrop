import KiwiLean.R404.QuadWall

/-! Move the beginning of a marked arc to zero while
preserving exactly the selected outer edge labels. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Arc
variable {V A : Set Site} {x y : Site} {D : Pointed V} {a b : ℝ}

theorem Wall.shift (w : Wall V A)
    (ends : Ends D (unionTiles A) (unionTiles (Vᶜ \ A)) a b) (e : Exposed V x y) :
    y ∈ A ↔ (D.repoint a).offset (middle x y) < b-a := by
  rw [w.read ends e]
  have low := ends.start
  have high := ends.finish
  constructor
  · intro mid
    let s := D.offset (middle x y)-a
    have r : s ∈ Ioc 0 (2*π) := by
      unfold s
      constructor <;> linarith only [mid.1,mid.2,low,high]
    have eq : (D.repoint a).edge s = middle x y := by
      rw [D.repoint_edge,show a+s = D.offset (middle x y) by unfold s;ring,D.edge_offset e.mem]
    rw [← eq,(D.repoint a).offset_edge r]
    exact sub_lt_sub_right mid.2 _
  let t := (D.repoint a).offset (middle x y)
  have p : 0 < t := (D.repoint a).offset_pos _
  intro small
  change t < _ at small
  have s : a+t ∈ Ioc 0 (2*π) := ⟨by linarith,by linarith⟩
  have eq : D.edge (a+t) = middle x y := by
    rw [← D.repoint_edge]
    exact (D.repoint a).edge_offset e.mem
  rw [← eq,D.offset_edge s]
  constructor <;> linarith

theorem tip
    (ends : Ends D (unionTiles A) (unionTiles (Vᶜ \ A)) a b) :
    ∀ t ∈ Icc 0 (b-a), (D.repoint a).edge t ∈ unionTiles A := by
  rintro t ⟨l,r⟩
  rw [D.repoint_edge]
  rcases l.eq_or_lt with e|e
  · rw [← e,add_zero]
    exact ends.first.1
  rcases r.eq_or_lt with u|u
  · rw [u,add_sub_cancel]
    exact ends.last.1
  exact (ends.between _ ⟨by linarith,by linarith⟩).1

#print axioms Wall.shift
end Arc

end
end KiwiLean.R404.Triangular.QuadLimit
