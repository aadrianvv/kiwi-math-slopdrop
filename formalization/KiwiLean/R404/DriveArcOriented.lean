import KiwiLean.R404.DriveArcAxis

/-! Orientation propagates from the whole west run to any subrun.
First fix the upper endpoint and move the lower one, then keep
the lower endpoint and move the upper one. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

namespace EndsAt
variable {n : ℕ} {E : Pointed (sites n)} {l h L H : ℤ} {a b s t : ℝ}

theorem left_range (e : EndsAt E l h a b) : a ∈ Ioc 0 (2*π) :=
  ⟨e.start,(e.order.trans e.finish).le⟩

theorem right_range (e : EndsAt E l h a b) : b ∈ Ioc 0 (2*π) :=
  ⟨e.start.trans e.order,e.finish.le⟩

theorem nested (e : EndsAt E l h a b) (f : EndsAt E L H s t)
    (low : L ≤ l) (high : h ≤ H) : s ≤ a ∧ b ≤ t := by
  have sub : unionTiles (column true n l h) ⊆ unionTiles (column true n L H) := by
    intro z hz
    obtain ⟨x,⟨eq,u,v⟩,m⟩ := mem_union.mp hz
    exact mem_union.mpr ⟨x,⟨eq,low.trans u,v.trans high⟩,m⟩
  exact ⟨(f.outer _ (Ioc_subset_Icc_self e.left_range) (sub e.first.1)).1,
    (f.outer _ (Ioc_subset_Icc_self e.right_range) (sub e.last.1)).2⟩

theorem pair (e : EndsAt E l h a b) (run : Run true n l h) :
    (E.edge a ∈ triangle true n h ∧ E.edge b ∈ triangle true n (l-1)) ∨
    (E.edge b ∈ triangle true n h ∧ E.edge a ∈ triangle true n (l-1)) := by
  have diff : E.edge a ≠ E.edge b := fun eq => e.order.ne
    ((E.offset_edge e.left_range).symm.trans
      ((congrArg E.offset eq).trans (E.offset_edge e.right_range)))
  have one := run.junction ⟨E.edge_mem _,e.first⟩
  have two := run.junction ⟨E.edge_mem _,e.last⟩
  rcases one with x|x
  · exact Or.inr ⟨two.resolve_left (fun y => diff (unique _ _ _ x y)),x⟩
  exact Or.inl ⟨x,two.resolve_right (fun y => diff (unique _ _ _ x y))⟩

theorem oriented (e : EndsAt E l h a b) (run : Run true n l h)
    (eq : E.toDiskMap = charts n)
    (base : dist ((charts n).project (E.edge 0)) (Square.image n false true) ≤ 1/100)
    (tiny : meshAt n ≤ 1/100)
    (off : E.edge 0 ∉ unionTiles (column true n (-(n:ℤ)+1) n)) :
    E.edge a ∈ triangle true n h := by
  let L := -(n:ℤ)+1
  have low : L ≤ l := by simpa [L,Square.rise] using run.low
  have high : h ≤ n := by simpa [Square.rise] using run.high
  have kl : Run true n L n := ⟨by simp [L,Square.rise],by simp [Square.rise],low.trans (run.whole.trans high)⟩
  have kr : Run true n l n := ⟨run.low,by simp [Square.rise],run.whole.trans high⟩
  obtain ⟨u,v,whole⟩ := kl.wall.labels.interval off
  have full : EndsAt E L n u v := whole
  have top : E.edge u ∈ triangle true n n := by
    rcases full.pair kl with yes|⟨left,right⟩
    · exact yes.1
    rw [show L-1 = -(n:ℤ) by unfold L;omega] at right
    have q := axis_top eq base tiny (Ioc_subset_Icc_self full.right_range) left
    have r := axis_bottom eq base tiny (Ioc_subset_Icc_self full.left_range) right
    exact ((q.trans r).not_ge full.order.le).elim
  have cut : E.edge 0 ∉ unionTiles (column true n l n) := by
    intro m
    obtain ⟨x,⟨q,r,z⟩,tile⟩ := mem_union.mp m
    exact off (mem_union.mpr ⟨x,⟨q,low.trans r,z⟩,tile⟩)
  obtain ⟨p,q,data⟩ := kr.wall.labels.interval cut
  have part : EndsAt E l n p q := data
  have bottom : E.edge q ∈ triangle true n (l-1) := by
    rcases part.pair kr with yes|⟨bad,_⟩
    · exact yes.2
    have same := congrArg E.offset (unique _ _ _ top bad)
    rw [E.offset_edge full.left_range,E.offset_edge part.right_range] at same
    exact (part.order.not_ge (same ▸ (part.nested full low le_rfl).1)).elim
  rcases e.pair run with yes|⟨_,bad⟩
  · exact yes.1
  have same := congrArg E.offset (unique _ _ _ bottom bad)
  rw [E.offset_edge part.right_range,E.offset_edge e.left_range] at same
  exact (e.order.not_ge ((e.nested part le_rfl high).2.trans_eq same)).elim

#print axioms oriented
end EndsAt

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
