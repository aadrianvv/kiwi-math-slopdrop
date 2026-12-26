import KiwiLean.R404.DriveArcSorted

/-! Build physical paint for any moving west subsegment with
convergent endpoint heights. No lower bound is required on its
angular width or on its length in lattice units beyond a nonempty run. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

theorem west_any {l h : ℕ → ℤ} (heights : Height true l h)
    (run : ∀ᶠ n in atTop, Run true n (l n) (h n)) :
    ∃ (D : ∀ n, Pointed (sites n)) (x : ℕ → ℝ) (u : ℂ) (w : ℝ),
      (∀ n, (D n).toDiskMap = charts n) ∧ Tendsto (fun n => (D n).d) atTop (𝓝 u) ∧
      Tendsto x atTop (𝓝 w) ∧ ∀ᶠ n in atTop, Painting (D n) (col l h n) (x n) := by
  obtain ⟨E,v,eq,dir,guard⟩ := west_guard
  let R (n : ℕ) (a b : ℝ) := EndsAt (E n) (l n) (h n) a b ∧ 1/2 ≤ a ∧ b+1/2 ≤ 2*π
  have large : ∀ᶠ n in atTop, ∃ a b, R n a b := by
    filter_upwards [run,guard] with n ok safe
    have low (t : ℝ) (ht : t ∈ Icc 0 (2*π))
        (m : (E n).edge t ∈ unionTiles (column true n (l n) (h n))) :=
      safe t ht (in_west ok m)
    have off : (E n).edge 0 ∉ unionTiles (column true n (l n) (h n)) := by
      intro m
      exact (by norm_num : ¬(1:ℝ)/2 ≤ 0) (low 0 (left_mem_Icc.mpr two_pi_pos.le) m).1
    obtain ⟨a,b,t⟩ := ok.wall.labels.interval off
    have pa := t.start
    have ord := t.order
    have endpt := t.finish
    exact ⟨a,b,t,(low a ⟨pa.le,(ord.trans endpt).le⟩ t.first.1).1,
      (low b ⟨(pa.trans ord).le,endpt.le⟩ t.last.1).2⟩
  have pick (n) : ∃ a b, (∃ i j, R n i j) → R n a b := by
    by_cases ok : ∃ i j, R n i j
    · obtain ⟨a,b,m⟩ := ok
      exact ⟨a,b,fun _ => m⟩
    exact ⟨0,0,fun h => (ok h).elim⟩
  choose a b good using pick
  have data := large.mono fun n hn => good n hn
  obtain ⟨r,t,ta,tb⟩ := ordered heights run eq dir data
  have turn := (continuous_circleMap 0 1).continuousAt.tendsto.comp ta
  refine ⟨fun n => (E n).repoint (a n),fun n => b n - a n,v*direction r,t-r,
    eq,dir.mul turn,tb.sub ta,?_⟩
  filter_upwards [run,data] with n ok hn
  have ends := hn.1
  have w := ok.wall
  refine ⟨⟨sub_pos.mpr ends.order,by linarith only [hn.2.1,hn.2.2]⟩,?_,?_,
    disjoint_left.mpr fun _ m e => w.out e m,fun _ _ => w.shift ends⟩
  · rw [Pointed.repoint_edge,add_zero]
    exact junction w ⟨(E n).edge_mem _,ends.first⟩
  rw [Pointed.repoint_edge,add_sub_cancel]
  exact junction w ⟨(E n).edge_mem _,ends.last⟩

#print axioms west_any

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
