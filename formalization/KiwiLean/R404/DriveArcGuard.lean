import KiwiLean.R404.DriveArcEastern

/-! Uniform angular room around the east cut for every west
subsegment. This uses separation of the two whole corners only,
independently of the size of the selected subsegment. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

theorem in_west {n : ℕ} {l h : ℤ} (run : Run true n l h) :
    unionTiles (column true n l h) ⊆ unionTiles (westSite n) := by
  intro z hz
  obtain ⟨x,⟨a,b,c⟩,m⟩ := mem_union.mp hz
  have two : ⌊(2:ℝ)*n⌋ = 2*(n:ℤ) := by
    rw [show (2:ℝ)*n = ((2*(n:ℤ):ℤ):ℝ) by push_cast;rfl,Int.floor_intCast]
  have low := run.low
  have high := run.high
  refine mem_union.mpr ⟨x,⟨a,?_,?_⟩,m⟩
  · unfold floorStart;omega
  unfold floorStop
  rw [two]
  omega

theorem away {n : ℕ} {E : Pointed (sites n)} (chart : E.toDiskMap = charts n)
    (base : dist ((charts n).project (E.edge 0)) (Square.image n false true) ≤ 1/100)
    (tiny : meshAt n ≤ 1/100) {s : ℝ} (pos : 0 ≤ s) (high : s ≤ 2*π)
    {t : Bool} (close : dist ((charts n).project (E.edge s)) (Square.image n true t) < 1/100) :
    1/2 ≤ s ∧ s + 1/2 ≤ 2*π := by
  have low := corner_lower tiny (w:=false) (t:=true) (u:=true) (v:=t) (by simp)
  have room : 1 ≤ dist (E.project (E.edge 0)) (E.project (E.edge s)) := by
    rw [chart]
    rw [dist_comm] at base
    linarith only [base,close,low,dist_triangle (Square.image n false true)
      ((charts n).project (E.edge 0)) ((charts n).project (E.edge s)),
      dist_triangle (Square.image n false true) ((charts n).project (E.edge s))
        (Square.image n true t)]
  have cut : E.edge (2*π) = E.edge 0 := by simpa using E.edge_periodic 0
  have first := room
  rw [← E.relative_dist,E.relative_edge,E.relative_edge,dist_comm] at first
  rw [← cut,← E.relative_dist,E.relative_edge,E.relative_edge] at room
  have l := first.trans (Boundary.upper _ _)
  have r := room.trans (Boundary.upper _ _)
  rw [sub_zero,abs_of_nonneg pos] at l
  rw [abs_of_nonneg (sub_nonneg.mpr high)] at r
  constructor <;> linarith

theorem west_guard :
    ∃ (E : ∀ n, Pointed (sites n)) (v : ℂ), (∀ n, (E n).toDiskMap = charts n) ∧
      Tendsto (fun n => (E n).d) atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (2*π), (E n).edge t ∈ unionTiles (westSite n) →
        1/2 ≤ t ∧ t+1/2 ≤ 2*π := by
  obtain ⟨E,v,eq,lim,ok⟩ := east_cut
  obtain ⟨δ,p,est⟩ := close_runs
  have near := floor_near true (x:=2) (by norm_num) (by linarith only [p] : 2-δ < 2) le_rfl
  refine ⟨E,v,eq,lim,?_⟩
  filter_upwards [ok,est,near,mesh_small.eventually_lt_const (by norm_num : (0:ℝ) < 1/100)]
    with n good fine run small t ht mem
  obtain ⟨a,b,h⟩ := run.1.wall.labels.interval (D:=E n) good.1
  have range := h.outer t ht mem
  have ne : (E n).edge a ≠ (E n).edge b :=
    fun e => h.order.ne ((E n).edge_inj (a:=a) (b:=b) (by linarith only [h.finish,h.start])
      (left_mem_Icc.mpr h.order.le) (right_mem_Icc.mpr h.order.le) e)
  obtain ⟨z,l,r⟩ := fine _ _ _ run.1 run.2.1 run.2.2 _ ⟨(E n).edge_mem _,h.first⟩
    _ ⟨(E n).edge_mem _,h.last⟩ ne
  have lo := away (eq n) good.2 small.le h.start.le (h.order.trans h.finish).le l
  have hi := away (eq n) good.2 small.le (h.start.trans h.order).le h.finish.le r
  exact ⟨lo.1.trans range.1,(add_le_add_left range.2 _).trans hi.2⟩

#print axioms west_guard

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
