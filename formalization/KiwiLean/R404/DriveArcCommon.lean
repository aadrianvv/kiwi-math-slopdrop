import KiwiLean.R404.DriveArcOriented

/-! Simultaneous paint of any family of moving western subsegments
with a shared upper endpoint. The starting chart and the auxiliary
width limits are chosen on the same sequence of boards. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

theorem ordered_labels :
    ∃ (E : ∀ n, Pointed (sites n)) (v : ℂ), (∀ n, (E n).toDiskMap = charts n) ∧
      Tendsto (fun n => (E n).d) atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, ∀ l h, Run true n l h →
        ∃ a b, (EndsAt (E n) l h a b ∧ 1/2 ≤ a ∧ b+1/2 ≤ 2*π) ∧
          (E n).edge a ∈ triangle true n h := by
  obtain ⟨E,v,eq,dir,cut⟩ := east_cut
  refine ⟨E,v,eq,dir,?_⟩
  filter_upwards [cut,mesh_small.eventually_lt_const (by norm_num : (0:ℝ) < 1/100)]
    with n good small l h run
  have off : (E n).edge 0 ∉ unionTiles (column true n (-(n:ℤ)+1) n) := by
    have two : ⌊(2:ℝ)*n⌋ = 2*(n:ℤ) := by
      rw [show (2:ℝ)*n = ((2*(n:ℤ):ℤ):ℝ) by push_cast;rfl,Int.floor_intCast]
    simpa [westSite,floorStart,floorStop,Square.rise,two,show 2*(n:ℤ)-(n:ℤ)=n by omega] using good.1
  obtain ⟨a,b,ends⟩ := run.wall.labels.interval
    (show (E n).edge 0 ∉ unionTiles (column true n l h) from fun m => good.1 (in_west run m))
  have e : EndsAt (E n) l h a b := ends
  have low : (-(n:ℤ)+1) ≤ l := by simpa [Square.rise] using run.low
  have high : h ≤ n := by simpa [Square.rise] using run.high
  have full : Run true n (-(n:ℤ)+1) n :=
    ⟨by simp [Square.rise],by simp [Square.rise],low.trans (run.whole.trans high)⟩
  obtain ⟨s,t,both⟩ := full.wall.labels.interval off
  have wide : EndsAt (E n) (-(n:ℤ)+1) n s t := both
  have top := wide.oriented full (eq n) good.2 small.le off
  have bottom : (E n).edge t ∈ triangle true n (-(n:ℤ)) := by
    rcases wide.pair full with yes|⟨bad,_⟩
    · simpa only [add_sub_cancel_right] using yes.2
    have same := congrArg (E n).offset (unique _ _ _ top bad)
    rw [(E n).offset_edge wide.left_range,(E n).offset_edge wide.right_range] at same
    exact (both.order.ne same).elim
  have first : dist ((charts n).project ((E n).edge s)) (Square.image n true true) ≤ meshAt n :=
    (charts n).power_mesh _ (vertex_mem n true true) _ top.1 _ (center_tile _)
  have last : dist ((charts n).project ((E n).edge t)) (Square.image n true false) ≤ meshAt n :=
    (charts n).power_mesh _ (vertex_mem n true false) _
      (by simpa [vertex,Square.rise,innerX] using bottom.1) _ (center_tile _)
  have left := away (eq n) good.2 small.le both.start.le (both.order.trans both.finish).le
    (first.trans_lt small)
  have right := away (eq n) good.2 small.le (both.start.trans both.order).le both.finish.le
    (last.trans_lt small)
  have gap := e.nested wide low high
  exact ⟨a,b,⟨e,left.1.trans gap.1,(add_le_add_left gap.2 _).trans right.2⟩,
    e.oriented run (eq n) good.2 small.le off⟩

#print axioms ordered_labels

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
