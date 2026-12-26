import KiwiLean.R404.DriveArcCommon

/-! One pointed chart for all western subsegments with a shared upper
endpoint. Every angular width converges, including widths tending to
zero. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

theorem common_west {ι : Type} [Nonempty ι] {l : ι → ℕ → ℤ} {h : ℕ → ℤ}
    (heights : ∀ i, Height true (l i) h)
    (run : ∀ i, ∀ᶠ n in atTop, Run true n (l i n) (h n)) :
    ∃ (D : ∀ n, Pointed (sites n)) (u : ℂ), (∀ n, (D n).toDiskMap = charts n) ∧
      Tendsto (fun n => (D n).d) atTop (𝓝 u) ∧
      ∀ i, ∃ (s : ℕ → ℝ) (t : ℝ), Tendsto s atTop (𝓝 t) ∧
        ∀ᶠ n in atTop, Painting (D n) (col (l i) h n) (s n) := by
  obtain ⟨E,v,eq,dir,labels⟩ := ordered_labels
  let R (i : ι) (n : ℕ) (a b : ℝ) :=
    (EndsAt (E n) (l i n) (h n) a b ∧ 1/2 ≤ a ∧ b+1/2 ≤ 2*π) ∧
      (E n).edge a ∈ triangle true n (h n)
  have pick (i n) : ∃ a b, (∃ x y, R i n x y) → R i n a b := by
    by_cases ok : ∃ x y, R i n x y
    · obtain ⟨a,b,m⟩ := ok
      exact ⟨a,b,fun _ => m⟩
    exact ⟨0,0,fun h => (ok h).elim⟩
  choose a b good using pick
  have data (i) : ∀ᶠ n in atTop, R i n (a i n) (b i n) := by
    filter_upwards [labels,run i] with n ok r
    exact good i n (ok _ _ r)
  choose r t ta tb using fun i => ordered (heights i) (run i) eq dir
    ((data i).mono fun _ d => d.1)
  let j := Classical.arbitrary ι
  have turn := (continuous_circleMap 0 1).continuousAt.tendsto.comp (ta j)
  refine ⟨fun n => (E n).repoint (a j n),v*direction (r j),eq,dir.mul turn,?_⟩
  intro i
  refine ⟨fun n => b i n - a i n,t i-r i,(tb i).sub (ta i),?_⟩
  filter_upwards [run i,data i,data j] with n ok x y
  have same := congrArg (E n).offset (unique _ _ _ y.2 x.2)
  rw [(E n).offset_edge (EndsAt.left_range y.1.1),(E n).offset_edge (EndsAt.left_range x.1.1)] at same
  rw [same]
  obtain ⟨⟨ends,low,high⟩,_⟩ := x
  have w := ok.wall
  refine ⟨⟨sub_pos.mpr ends.order,by linarith only [low,high]⟩,?_,?_,
    disjoint_left.mpr fun _ m e => w.out e m,fun _ _ => w.shift ends⟩
  · rw [Pointed.repoint_edge,add_zero]
    exact junction w ⟨(E n).edge_mem _,ends.first⟩
  rw [Pointed.repoint_edge,add_sub_cancel]
  exact junction w ⟨(E n).edge_mem _,ends.last⟩

#print axioms common_west

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
