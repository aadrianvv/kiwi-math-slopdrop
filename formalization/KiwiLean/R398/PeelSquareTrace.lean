import KiwiLean.R398.PeelSquarePaths
import KiwiLean.R398.PeelSquareCoordinates

/-!
# Chart traces of the colored walks

Apply the actual inverse disk map on the closed domain. The mesh
hypothesis controls every point on a tile, not just its neighbors.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed
open Banks

variable {V : Set Site} (D : Pointed V)

theorem relative_size (z : ℂ) : ‖D.relative z‖ = ‖D.project z‖ := by
  rw [relative,norm_mul,norm_inv,D.unit,inv_one,one_mul]

theorem relative_inj : InjOn D.relative (closure (tileRegion V)) := by
  intro z hz w hw eq
  have cmp := D.relative_dist z w
  rw [eq,dist_self] at cmp
  exact D.right.injOn hz hw (dist_eq_zero.mp cmp.symm)

theorem chord_eq (z : ℂ) : chord (D.relative z) = dist (D.project z) D.d := by
  rw [← D.rotate_dist,inv_mul_cancel₀ D.nz,dist_comm,dist_eq_norm];rfl

theorem relative_cont : ContinuousOn D.relative (closure (tileRegion V)) :=
  D.back.2.const_mul _

theorem chord_trace {T : Set Site} {h lo hi : ℝ} (mesh : D.Mesh h)
    (bounds : ∀ s ∈ T, s ∈ V ∧ D.coord s ∈ Icc lo hi)
    {z : ℂ} (hit : z ∈ tileRegion T) :
    z ∈ tileRegion V ∧ chord (D.relative z) ∈ Icc (lo-h) (hi+h) := by
  obtain ⟨s,hs,sz⟩ := mem_union.mp (interior_subset hit)
  obtain ⟨inside,a,b⟩ := bounds s hs
  have near := mesh s inside z sz (center s) (center_tile s)
  have both := abs_le.mp ((abs_dist_sub_le (D.project z) (D.project (center s)) D.d).trans near)
  rw [D.chord_eq]
  unfold coord at a b
  exact ⟨tileRegion_mono (fun x hx => (bounds x hx).1) hit,
    by linarith only [a,both.1],by linarith only [b,both.2]⟩

theorem white_trace {A : Set Site} {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100)
    (mesh : D.Mesh (h/100)) {z : ℂ} (hit : z ∈ tileRegion (A ∩ band V D.coord h)) :
    z ∈ tileRegion V ∧ chord (D.relative z) ∈ Ioo (0:ℝ) 2 := by
  have cmp := D.chord_trace mesh (lo := h/2) (hi := 9*h) (fun _ hx => hx.2) hit
  exact ⟨cmp.1,by linarith only [cmp.2.1,hp],by linarith only [cmp.2.2,hs]⟩

theorem black_trace {B : Set Site} {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100)
    (mesh : D.Mesh (h/100)) {x₀ y₀ x₁ y₁ : Site}
    (e₀ : Exposed V x₀ y₀) (e₁ : Exposed V x₁ y₁)
    (n₀ : dist (D.project (middle x₀ y₀)) (D.bank h false) < h/4)
    (n₁ : dist (D.project (middle x₁ y₁)) (D.bank h true) < h/4)
    {z : ℂ} (hit : z ∈ capped (B ∩ D.belt h) (middle x₀ y₀) (middle x₁ y₁)) :
    z ∈ closure (tileRegion V) ∧ chord (D.relative z) ∈ Ioo h (8*h) := by
  rcases hit with mid|ends
  · have cmp := D.chord_trace mesh (lo := 5*h/4) (hi := 6*h) (fun _ hx => hx.2) mid
    exact ⟨subset_closure cmp.1,by linarith only [cmp.2.1,hp],by linarith only [cmp.2.2,hp]⟩
  rw [D.chord_eq]
  rcases ends with rfl|e
  · have cmp := D.near_bank hp hs n₀
    exact ⟨frontier_subset_closure e₀.mem,by linarith only [cmp.1,hp],
      by linarith only [cmp.2.1,hp]⟩
  rw [mem_singleton_iff.mp e]
  have cmp := D.near_bank hp hs n₁
  exact ⟨frontier_subset_closure e₁.mem,by linarith only [cmp.1,hp],
    by linarith only [cmp.2.1,hp]⟩

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
