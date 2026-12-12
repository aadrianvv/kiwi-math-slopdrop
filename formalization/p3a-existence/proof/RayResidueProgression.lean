import RayAffineEndpoints
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq

namespace KiwiLean.P3a
open scoped BigOperators

theorem affine_residue_interval_iff (m r l u j : ℤ) (hm : 0<m) :
    (l≤r+m*j ∧ r+m*j≤u) ↔ -( (r-l)/m)≤j ∧ j≤(u-r)/m := by
  constructor
  · intro ⟨hl,hu⟩
    exact ⟨(affine_constraint_up m (r-l) j hm).mp (by linarith only [hl]),
      (affine_constraint_down (-m) (u-r) j (by omega)).mp
        (by rw [neg_mul]; linarith only [hu]) |>.trans_eq (by rw [neg_neg])⟩
  · intro ⟨hl,hu⟩
    have H := (affine_constraint_up m (r-l) j hm).mpr hl
    have J := (affine_constraint_down (-m) (u-r) j (by omega)).mpr (by simpa using hu)
    rw [neg_mul] at J
    exact ⟨by linarith only [H],by linarith only [J]⟩

theorem ray_residue_progression_sum {R : Type*} [AddCommMonoid R]
    (m r l u : ℤ) (hm : 0<m) (G : ℤ→R) :
    (∑ k∈(Finset.Icc l u).filter (fun k => k ≡ r [ZMOD m]),G k) =
    ∑ j∈Finset.Icc (-( (r-l)/m)) ((u-r)/m),G (r+m*j) := by
  classical
  symm
  refine Finset.sum_bij (fun j _ => r+m*j) ?_ ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ((affine_residue_interval_iff m r l u j hm).mpr (Finset.mem_Icc.mp hj)),?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-j,by ring⟩
  · intro a _ b _ he
    exact mul_left_cancel₀ (Int.ne_of_gt hm) (add_left_cancel he)
  · intro k hk
    obtain ⟨hi,hres⟩ := Finset.mem_filter.mp hk
    obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp hres.symm
    have he : r+m*j=k := by linarith only [hj]
    refine ⟨j,Finset.mem_Icc.mpr ((affine_residue_interval_iff m r l u j hm).mp ?_),he⟩
    rw [he]
    exact Finset.mem_Icc.mp hi
  · intro j _
    rfl

#print axioms ray_residue_progression_sum
end KiwiLean.P3a
