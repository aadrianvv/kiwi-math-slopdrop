module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerTangentCut
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def tangentConvexCone (S : Set V) (hS : Convex ℝ S) (p : V) : ConvexCone ℝ V where
  carrier := tangentAt S p
  smul_mem' := by
    rintro a ha v ⟨hp,t,ht,hv⟩
    exact ⟨hp,t/a,div_pos ht ha,by rw [smul_smul,div_mul_cancel₀ _ ha.ne']; exact hv⟩
  add_mem' := by
    rintro u ⟨hp,t,ht,hu⟩ v ⟨_,s,hs,hv⟩
    refine ⟨hp,t*s/(t+s),div_pos (mul_pos ht hs) (add_pos ht hs),?_⟩
    have H := hS hu hv (a:=s/(t+s)) (b:=t/(t+s))
      (div_nonneg hs.le (add_pos ht hs).le) (div_nonneg ht.le (add_pos ht hs).le)
      (by field_simp [show t+s ≠ 0 from (add_pos ht hs).ne']; ring)
    rw [smul_add,smul_add,smul_smul,smul_smul,
       show s/(t+s)*t = t*s/(t+s) by ring,
       show t/(t+s)*s = t*s/(t+s) by ring] at H
    rw [show ((s/(t+s)) • p + (t*s/(t+s)) • u) +
        ((t/(t+s)) • p + (t*s/(t+s)) • v) =
       (s/(t+s)+t/(t+s)) • p + (t*s/(t+s)) • (u+v) by
           rw [add_smul,smul_add]; abel,
      show s/(t+s)+t/(t+s) = 1 by field_simp [show t+s ≠ 0 from (add_pos ht hs).ne']; ring,
      one_smul] at H
    exact H

theorem tangent_at_convexHull_generates (U : Set V) {p : V} (hp : p ∈ U) :
    tangentConvexCone (convexHull ℝ U) (convex_convexHull ℝ U) p =
      ConvexCone.hull ℝ ((fun u => u-p) '' U) := by
  apply le_antisymm
  · intro v hv
    let C := ConvexCone.hull ℝ ((fun u : V => u-p) '' U)
    rcases hv with ⟨_,t,ht,hu⟩
    have hC : ∀ x ∈ convexHull ℝ U, x-p ∈ C := by
      have hh : Convex ℝ {x : V | x-p ∈ C} := by
        intro x hx y hy a b ha hb hab
        have hxy := C.convex hx hy ha hb hab
        change a • (x-p) + b • (y-p) ∈ C at hxy
        have he : a • (x-p) + b • (y-p) = a • x + b • y-p := by
          rw [smul_sub,smul_sub]
          have he' : a • p + b • p = p := by rw [← add_smul,hab,one_smul]
          rw [show a • x-a • p+(b • y-b • p) = (a • x+b • y)-(a • p+b • p) by abel,he']
        change a • x + b • y-p ∈ C
        rw [← he]
        exact hxy
      exact convexHull_min (fun x hx => ConvexCone.subset_hull (R:=ℝ) ⟨x,hx,rfl⟩) hh
    have H := hC _ hu
    have H' : t • v ∈ C := by
      simpa only [add_sub_cancel_left] using H
    have H'' := C.smul_mem (inv_pos.mpr ht) H'
    simpa only [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] using H''
  · apply ConvexCone.hull_min
    rintro v ⟨x,hx,rfl⟩
    exact ⟨subset_convexHull ℝ U hp,1,zero_lt_one,by
      change p+(1 : ℝ) • (x-p) ∈ convexHull ℝ U
      rw [one_smul,show p+(x-p)=x by abel]
      exact subset_convexHull ℝ U hx⟩

#print axioms tangent_at_convexHull_generates
end KiwiLean.Speyer.Structure
