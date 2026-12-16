import KiwiLean.R552.LocalTestBounds
import KiwiLean.R552.Occupancy

/-! # The uniform low-activity test has no external supplier -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

private def natBoundary (d : ℕ) (x : ℝ) (h : ℕ → ℝ) (r : ℕ) : ℝ :=
  leftTest d h r-x*rightTest h r

private theorem natBoundary_step (D : ℕ) (x : ℝ) (h : ℕ → ℝ) (r : ℕ) :
    natBoundary (D+1) x h r - natBoundary (D+1) x h (r+1) = occupancyTestOp D x h r := by
  cases r with
  | zero =>
    simp [natBoundary,leftTest,rightTest,occupancyTestOp]
    ring
  | succ r =>
    simp only [natBoundary,leftTest,rightTest,occupancyTestOp,Nat.add_sub_cancel,Nat.cast_succ]
    ring

/-- At every small positive activity, the exact test also has the
quantitative barriers required by CUBIC (3). -/
theorem exists_lowActivityTest (D : ℕ) {x : ℝ} (hx : 0 < x)
    (hxd : x*((D:ℝ)+1) ≤ 1/6) :
    ∃ h : ℕ → ℝ, Antitone h ∧
      (∀ i ≤ D, 3/4 ≤ h i ∧ h i ≤ 1) ∧ (∀ i < D, x/2 ≤ h i-h (i+1)) ∧
      ∀ r ≤ D+1, leftTest (D+1) h r - x*rightTest h r = ((D+1:ℕ):ℝ)*h 0-r := by
  obtain ⟨h,hh,_,_,he⟩ := exists_occupancyTest D hx
  have he' (r : ℕ) (hr : r ≤ D+1) :
      natBoundary (D+1) x h r = ((D+1:ℕ):ℝ)*h 0-r := by
    unfold natBoundary leftTest rightTest
    convert he r hr using 1
    ring
  have H (r : ℕ) (hr : r ≤ D) : occupancyTestOp D x h r = 1 := by
    rw [← natBoundary_step,he' r (by omega),he' (r+1) (by omega)]
    push_cast
    ring
  exact ⟨h,hh,(localTest_bounds D hx.le hxd H).1,(localTest_bounds D hx.le hxd H).2,he'⟩

#print axioms exists_lowActivityTest
end KiwiLean.R552
