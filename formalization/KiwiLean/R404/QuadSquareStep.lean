import KiwiLean.R404.QuadSquare

/-! A uniformly bounded number of steps takes every site
into the interior. Both distance and image distance are controlled
along the same steps. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
variable {n : ℕ} {x y : Site} (D : DiskMap (sites n))

def meshAt (n : ℕ) := tileConstant * radius (sites n) ^ (-holder)

theorem hop (hx : x ∈ sites n) (hy : y ∈ sites n) (edge : x = y ∨ adjacent x y) :
    dist (center x) (center y) ≤ 1 ∧ dist (D.project (center x)) (D.project (center y)) ≤
      2*meshAt n := by
  rcases edge with rfl|e
  · have tp := tileConstant_pos
    simp only [dist_self,zero_le_one,true_and]
    unfold meshAt
    have := D.pos
    positivity
  have a := D.power_mesh x hx _ (center_tile _) _ (middle_tile e)
  have b := D.power_mesh y hy _ (middle_tile (adjacent_symm e)) _ (center_tile _)
  rw [middle_swap y] at b
  exact ⟨(unit_distance e).le,(dist_triangle _ (D.project (middle x y)) _).trans
    ((add_le_add a b).trans_eq (two_mul _).symm)⟩

theorem shrink (hx : x ∈ sites n) {k : ℕ} (size : k+1 ≤ n) (old : x ∈ sites (k+1)) :
    ∃ y ∈ sites k, dist (center x) (center y) ≤ 2 ∧
      dist (D.project (center x)) (D.project (center y)) ≤ 4*meshAt n := by
  let c := fun j : ℤ => min (max j (-(k:ℤ))) (k:ℤ)
  let a := (c x.1,x.2)
  let b := (c x.1,c x.2)
  have fit (j) : |c j| ≤ k := by unfold c;rw [abs_le];omega
  have ax : a ∈ sites n := member.mpr ⟨(fit _).trans (by omega),(member.mp hx).2⟩
  have bx : b ∈ sites n := member.mpr ⟨(fit _).trans (by omega),(fit _).trans (by omega)⟩
  have step (i : ℤ) (hi : |i| ≤ ((k+1:ℕ):ℤ)) : i = c i ∨ |c i-i| = 1 := by
    unfold c
    rw [abs_le] at hi
    rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)]
    omega
  have e : x = a ∨ adjacent x a :=
    (step x.1 (member.mp old).1).imp (fun h => Prod.ext h rfl) (fun h => Or.inl ⟨h,rfl⟩)
  have f : a = b ∨ adjacent a b :=
    (step x.2 (member.mp old).2).imp (fun h => Prod.ext rfl h) (fun h => Or.inr (Or.inl ⟨rfl,h⟩))
  obtain ⟨u,v⟩ := hop D hx ax e
  obtain ⟨i,j⟩ := hop D ax bx f
  refine ⟨b,member.mpr ⟨fit _,fit _⟩,?_,?_⟩
  · exact (dist_triangle _ (center a) _).trans ((add_le_add u i).trans (by norm_num))
  exact (dist_triangle _ (D.project (center a)) _).trans ((add_le_add v j).trans (by linarith))

#print axioms shrink
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
