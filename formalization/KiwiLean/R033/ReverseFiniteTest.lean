import KiwiLean.R033.ReverseTests

/-! A finite radial shave and a height bound imply the truncated suffix
test. The auxiliary wall below the window is unrestricted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real

theorem reverseTests_of_shave {Y : Type*} (y : Y → ℝ → ℝ) (z : Y)
    {D δ J s hi : ℝ} (dp : 0 ≤ D) (jp : 0 ≤ J) (n : ℕ)
    (margin : (D+1)*exp (-(1/4:ℝ)*J) ≤ δ) (f x : ℝ → ℝ)
    (low : ∀ t, s ≤ t → |y z t| ≤ D*exp (-(t-s)/2))
    (high : ∀ t, t ≤ s → |x t| ≤ D*exp (-2*(s-t)))
    (shave : ∀ t ∈ Icc (s-J-n) s, y z t + x t ≤ radialShave s (1/4) δ f t) :
    z ∈ reverseTests s hi J D f y n := by
  let g := fun t => if s-J-n ≤ t then f t else
    y z t + x t + δ*exp (-(1/4:ℝ)*|t-s|)
  have ok (t : ℝ) (ht : t ≤ s) : y z t + x t ≤ radialShave s (1/4) δ g t := by
    by_cases h : s-J-n ≤ t
    · simpa only [radialShave,g,ite_eq_left h] using shave t ⟨h,ht⟩
    · simp only [radialShave,g,ite_eq_right h,add_sub_cancel_right,le_refl]
  have w := reverse_suffix_of_shave (hi := hi) dp jp margin g (y z) x low high ok
  refine ⟨w.1,fun t ht => ?_,fun t ht => ?_⟩
  · have l : s-J-n ≤ t := (sub_le_self _ (Nat.cast_nonneg n)).trans ht.1
    simpa only [g,ite_eq_left l] using w.2.1 t ht
  · simpa only [g,ite_eq_left ht.1] using w.2.2 t ht.2

#print axioms reverseTests_of_shave
end KiwiLean.R033
