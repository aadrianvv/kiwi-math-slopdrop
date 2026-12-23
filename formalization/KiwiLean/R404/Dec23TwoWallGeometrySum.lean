import KiwiLean.R404.Dec23AnnularSitePlacement
import KiwiLean.R404.Dec23CornerPowerSummation
/-! One count handles both radial walls, with the original four exceptional
inner-wall portal sites included. No perimeter regularity estimate is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Finset Real ArmScaleCost
open scoped BigOperators Classical

def axialWallDepth (c x:Site) (r:ℕ):ℝ:=1+((((latticeDist c x:ℕ):ℤ)-(r:ℤ)).natAbs:ℝ)
def axialCornerDepth (c x:Site) (r:ℕ):ℝ:=1+(cornerGap c x r:ℝ)

theorem twoDepth_geometry (c u:ℤ) (r:ℕ):twoDepth (c+(r:ℤ)) (c-(r:ℤ)) u=1+(poleGap c u r:ℝ):=by
  unfold twoDepth poleDepth poleGap
  rw [Nat.cast_min,min_add_add_left]

theorem true_two_wall_sum (A:Finset Site) (c:Site) (r:ℕ) (inBox:∀x∈A,latticeDist c x≤2*r)
    {a b C:ℝ}(a0:0≤a) (a1:a<1) (b0:0≤b) (b1:b<1) (C0:0≤C) (f:Site→ℝ)
    (point:∀x∈A,f x≤C*(axialWallDepth c x r^(-a)*axialCornerDepth c x r^(-b))):
    (∑x∈A,f x)≤C*cornerBudget a b*(1+(r:ℝ))^(2-a-b):=by
  let X:=A.image Prod.fst
  let Y:=A.image Prod.snd
  have axes(x:Site) (hx:x∈A):poleGap c.1 x.1 r≤r ∧ poleGap c.2 x.2 r≤r:=by
    exact max_le_iff.mp (cornerGap_at_most_inner_radius (inBox x hx))
  apply square_corner_weight_sum X Y A (fun x hx=>Finset.mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩)
       (c.1+(r:ℤ)) (c.1-(r:ℤ)) (c.2+(r:ℤ)) (c.2-(r:ℤ)) a0 a1 b0 b1 (le_add_of_nonneg_right (Nat.cast_nonneg r)) C0
  · intro i hi
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
    rw [twoDepth_geometry]
    exact add_le_add_right (by exact_mod_cast (axes x hx).1) _
  · intro i hi
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
    rw [twoDepth_geometry]
    exact add_le_add_right (by exact_mod_cast (axes x hx).2) _
  · intro x hx
    rw [twoDepth_geometry,twoDepth_geometry]
    apply (point x hx).trans (mul_le_mul_of_nonneg_left ?_ C0)
    let Xd:ℝ:=1+(poleGap c.1 x.1 r:ℝ)
    let Yd:ℝ:=1+(poleGap c.2 x.2 r:ℝ)
    have Xp:0<Xd:=by dsimp only [Xd];positivity
    have Yp:0<Yd:=by dsimp only [Yd];positivity
    have xh:Xd≤axialCornerDepth c x r:=by
      unfold Xd axialCornerDepth cornerGap
      exact add_le_add_right (by exact_mod_cast (le_max_left (poleGap c.1 x.1 r) (poleGap c.2 x.2 r))) _
    have yh:Yd≤axialCornerDepth c x r:=by
      unfold Yd axialCornerDepth cornerGap
      exact add_le_add_right (by exact_mod_cast (le_max_right (poleGap c.1 x.1 r) (poleGap c.2 x.2 r))) _
    rcases symmetric_depth_is_coordinate c x r with h|h
    · have eq:axialWallDepth c x r=Xd:=by simp only [axialWallDepth,Xd,h]
      rw [eq]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos Yp yh (neg_nonpos.mpr b0)) (Real.rpow_nonneg Xp.le _)).trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg Xp.le _) (Real.rpow_nonneg Yp.le _)))
    · have eq:axialWallDepth c x r=Yd:=by simp only [axialWallDepth,Yd,h]
      rw [eq,mul_comm (Yd^(-a))]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos Xp xh (neg_nonpos.mpr b0)) (Real.rpow_nonneg Yp.le _)).trans (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg Xp.le _) (Real.rpow_nonneg Yp.le _)))

#print axioms true_two_wall_sum
end KiwiLean.R404.Triangular.ArmMenger