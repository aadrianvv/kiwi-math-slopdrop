import DirectionProjectionFiber
import FiniteGradeOrthantSum

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem zero_projection_weighted_moment {σ : Type*}
    (u : σ→₀ℕ) (r : σ) (P : MvPolynomial σ ℤ)
    (hP : directionProjectionRing u r P=0) (f : (σ→ℤ)→ℤ) :
    ∑ a∈P.support,P.coeff a*f (directionProjection u r a)=0 := by
  classical
  let π := directionProjection u r
  let I := P.support.image π
  have H := Finset.sum_fiberwise_eq_sum_filter P.support I π
    (fun a => P.coeff a*f (π a))
  rw [Finset.filter_eq_self.mpr (fun a ha => Finset.mem_image_of_mem π ha)] at H
  rw [←H]
  apply Finset.sum_eq_zero
  intro z hz
  have he : (∑ a∈P.support.filter (fun a => π a=z),P.coeff a*f (π a)) =
      (∑ a∈P.support.filter (fun a => π a=z),P.coeff a)*f z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2])
  rw [he,sum_direction_fiber_zero u r P hP z,zero_mul]

theorem zero_projection_grade_moment {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (r : σ) (P : MvPolynomial σ ℤ)
    (hP : directionProjectionRing u r P=0) :
    (u r:ℤ)*(∑ a∈P.support,P.coeff a*(latticeGrade (⇑a):ℤ)) =
      (latticeGrade (⇑u):ℤ)*(∑ a∈P.support,P.coeff a*(a r:ℤ)) := by
  have H := zero_projection_weighted_moment u r P hP (fun y => ∑ i,y i)
  have he (a : σ→₀ℕ) : (∑ i,directionProjection u r a i)=
      (u r:ℤ)*(latticeGrade (⇑a):ℤ)-(latticeGrade (⇑u):ℤ)*(a r:ℤ) := by
    simp only [directionProjection_apply,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,
      latticeGrade,Nat.cast_sum]
  simp_rw [he,mul_sub,Finset.sum_sub_distrib] at H
  apply sub_eq_zero.mp
  rw [Finset.mul_sum,Finset.mul_sum]
  convert H using 2 <;> apply Finset.sum_congr rfl <;> intro a ha <;> ring

#print axioms zero_projection_grade_moment
end KiwiLean.P3a
