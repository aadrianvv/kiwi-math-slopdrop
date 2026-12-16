import KiwiLean.R412.RationalBuckets
import KiwiLean.R412.DyadicCharge

/-!
# R412: the ball-density guard is finite

At a fixed center, testing the base radius and the actual distances
above it suffices for every real radius. This is quadratic in test
radii and centers, with a linear scan for each ball.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Perturbation.Exact
open Tuples

variable {X : Type*} [Fintype X]

def verifyBalls (d : X → X → ℚ) (w : X → ℚ) (r B : ℚ) := decide
  (∀ c y, let t := max r (d y c)
          r * (∑ x with d x c ≤ t, w x) ≤ t*B)

theorem verifyBalls_iff {d : X → X → ℚ} {w : X → ℚ} {r B : ℚ}
    {D : X → X → ℝ} {W : X → ℝ}
    (hd : ∀ x y, (d x y : ℝ) = D x y) (hw : ∀ x, (w x:ℝ) = W x)
    (hz : ∀ x, D x x = 0) (hr : 0 ≤ r) (hB : 0 ≤ B) :
    verifyBalls d w r B = true ↔ BallBound W D r B := by
  classical
  have he (c : X) (t : ℚ) :
      r * (∑ x with d x c ≤ t, w x) ≤ t*B ↔
      (r:ℝ) * (∑ x with D x c ≤ (t:ℝ), W x) ≤ (t:ℝ)*B := by
    have h : (univ.filter fun x => d x c ≤ t) = univ.filter (fun x => D x c ≤ (t:ℝ)) := by
      ext x
      simp only [mem_filter,← hd]
      exact_mod_cast Iff.rfl
    rw [← h]
    simp only [← hw]
    exact_mod_cast Iff.rfl
  rw [verifyBalls,decide_eq_true_iff]
  constructor
  · intro h c t ht
    let A := univ.filter fun x => D x c ≤ t
    have hn : A.Nonempty :=
      ⟨c,mem_filter.mpr ⟨mem_univ _,(hz c).trans_le ((Rat.cast_nonneg.mpr hr).trans ht)⟩⟩
    obtain ⟨y,hy,hmax⟩ := exists_max_image A (fun x => D x c) hn
    have hle : ((max r (d y c):ℚ):ℝ) ≤ t := by
      rw [Rat.cast_max,hd]
      exact max_le ht (mem_filter.mp hy).2
    have hA : (univ.filter fun x => D x c ≤ ((max r (d y c):ℚ):ℝ)) = A := by
      ext x
      constructor
      · intro hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans hle⟩
      intro hx
      rw [Rat.cast_max,hd]
      exact mem_filter.mpr ⟨mem_univ _,(hmax x hx).trans (le_max_right ..)⟩
    have hc := (he c _).mp (h c y)
    rw [hA] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hle (Rat.cast_nonneg.mpr hB))
  intro h c y
  exact (he _ _).mpr (h c _ (Rat.cast_le.mpr (le_max_left ..)))

#print axioms verifyBalls_iff
end KiwiLean.R412.Perturbation.Exact
