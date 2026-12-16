import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Schwarz reflection across a real seam

The rectangle form of Morera's theorem permits a direct proof: split a
crossing rectangle at height zero; the two common horizontal boundary
integrals cancel. No assumption of differentiability on the seam is used.
-/

set_option autoImplicit false

open Complex Filter Set MeasureTheory
open scoped Interval Topology ComplexConjugate

namespace KiwiLean.R400.RealSeamReflection

private theorem zeroBoundaryOnOneSide {f : ℂ → ℂ} {U : Set ℂ}
    (cont : ContinuousOn f U) (holo : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z)
    (z w : ℂ) (rect : Rectangle z w ⊆ U)
    (side : 0 ≤ min z.im w.im ∨ max z.im w.im ≤ 0) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) -
      (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) = 0 := by
  apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
    (cont.mono rect)
  intro u hu
  have inside : u ∈ Rectangle z w := ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
  have away : u.im ≠ 0 := by
    rcases side with positive | negative
    · exact (positive.trans_lt hu.2.1).ne'
    · exact (hu.2.2.trans_le negative).ne
  exact (holo u (rect inside) away).differentiableWithinAt

/-- A continuous function holomorphic off a real seam is holomorphic across it. -/
theorem differentiableOn_off_real_seam {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (cont : ContinuousOn f U) (holo : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_, cont⟩
  intro z w rect
  rw [← add_eq_zero_iff_eq_neg]
  wlog ordered : z.im ≤ w.im generalizing z w with swapped
  · have hswap : Rectangle w z ⊆ U := by
      simpa only [Rectangle, uIcc_comm w.re z.re, uIcc_comm w.im z.im] using rect
    rw [add_comm]
    exact swapped w z hswap (le_of_not_ge ordered)
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
  by_cases above : 0 ≤ z.im
  · exact zeroBoundaryOnOneSide cont holo z w rect (Or.inl (by rwa [min_eq_left ordered]))
  by_cases below : w.im ≤ 0
  · exact zeroBoundaryOnOneSide cont holo z w rect (Or.inr (by rwa [max_eq_right ordered]))
  have zLow : z.im ≤ 0 := (lt_of_not_ge above).le
  have wHigh : 0 ≤ w.im := (lt_of_not_ge below).le
  let z₀ : ℂ := ⟨z.re, 0⟩
  let w₀ : ℂ := ⟨w.re, 0⟩
  have belowRect : Rectangle z w₀ ⊆ U := by
    apply (show Rectangle z w₀ ⊆ Rectangle z w from ?_).trans rect
    intro u hu
    refine ⟨hu.1, ?_⟩
    change u.im ∈ [[z.im, w.im]]
    have hv : u.im ∈ [[z.im, (0 : ℝ)]] := hu.2
    rw [uIcc_of_le zLow] at hv
    exact mem_uIcc_of_le hv.1 (hv.2.trans wHigh)
  have aboveRect : Rectangle z₀ w ⊆ U := by
    apply (show Rectangle z₀ w ⊆ Rectangle z w from ?_).trans rect
    intro u hu
    refine ⟨hu.1, ?_⟩
    change u.im ∈ [[z.im, w.im]]
    have hv : u.im ∈ [[(0 : ℝ), w.im]] := hu.2
    rw [uIcc_of_le wHigh] at hv
    exact mem_uIcc_of_le (zLow.trans hv.1) hv.2
  have integralLow := zeroBoundaryOnOneSide cont holo z w₀ belowRect
    (Or.inr (show max z.im (0 : ℝ) ≤ 0 from max_le zLow le_rfl))
  have integralHigh := zeroBoundaryOnOneSide cont holo z₀ w aboveRect
    (Or.inl (show 0 ≤ min (0 : ℝ) w.im from le_min le_rfl wHigh))
  have verticalSplit (x : ℝ) (hx : x ∈ [[z.re, w.re]]) :
      (∫ y : ℝ in z.im..0, f (x + y * I)) + (∫ y : ℝ in 0..w.im, f (x + y * I)) =
        (∫ y : ℝ in z.im..w.im, f (x + y * I)) := by
    have cv : ContinuousOn (fun y : ℝ => f (x + y * I)) (Icc z.im w.im) := by
      apply cont.comp (by fun_prop)
      intro y hy
      apply rect
      exact ⟨by simpa using hx, by simpa [uIcc_of_le ordered] using hy⟩
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact (cv.mono (by rw [uIcc_of_le zLow]; exact Icc_subset_Icc_right wHigh)).intervalIntegrable
    · exact (cv.mono (by rw [uIcc_of_le wHigh]; exact Icc_subset_Icc_left zLow)).intervalIntegrable
  have vz := congrArg ((I : ℂ) • ·) (verticalSplit z.re left_mem_uIcc)
  have vw := congrArg ((I : ℂ) • ·) (verticalSplit w.re right_mem_uIcc)
  simp only [smul_add] at vz vw
  change (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) -
      (∫ x : ℝ in z.re..w.re, f (x + (0 : ℝ) * I)) +
      I • (∫ y : ℝ in z.im..0, f (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..0, f (z.re + y * I)) = 0 at integralLow
  change (∫ x : ℝ in z.re..w.re, f (x + (0 : ℝ) * I)) -
      (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
      I • (∫ y : ℝ in 0..w.im, f (w.re + y * I)) -
      I • (∫ y : ℝ in 0..w.im, f (z.re + y * I)) = 0 at integralHigh
  linear_combination integralLow + integralHigh - vw + vz

/-- The reflected function uses the original branch on the closed upper side. -/
noncomputable def reflectReal (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then f z else conj (f (conj z))

theorem reflectReal_eq_of_nonneg {f : ℂ → ℂ} {z : ℂ} (hz : 0 ≤ z.im) :
    reflectReal f z = f z := ite_eq_left hz

theorem reflectReal_eq_of_neg {f : ℂ → ℂ} {z : ℂ} (hz : z.im < 0) :
    reflectReal f z = conj (f (conj z)) := ite_eq_right (not_le.mpr hz)

/-- Schwarz reflection on an arbitrary conjugation-stable open complex set:
holomorphic on the upper part, continuous and real along the seam. -/
theorem analyticOnNhd_reflectReal {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (symmetric : MapsTo conj U U)
    (cont : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (holo : ∀ z ∈ U, 0 < z.im → DifferentiableAt ℂ f z)
    (real : ∀ z ∈ U, z.im = 0 → (f z).im = 0) :
    AnalyticOnNhd ℂ (reflectReal f) U := by
  have upClosed : IsClosed {z : ℂ | 0 ≤ z.im} :=
    isClosed_le continuous_const Complex.continuous_im
  have downClosure : closure {z : ℂ | ¬ 0 ≤ z.im} ⊆ {z | z.im ≤ 0} :=
    closure_minimal (fun _ hz => (lt_of_not_ge hz).le)
      (isClosed_le Complex.continuous_im continuous_const)
  have fcont : ContinuousOn (reflectReal f) U := by
    change ContinuousOn (fun z => if 0 ≤ z.im then f z else conj (f (conj z))) U
    apply ContinuousOn.if
    · intro z hz
      have him : z.im = 0 := (frontier_le_subset_eq continuous_const Complex.continuous_im hz.2).symm
      rw [Complex.conj_eq_iff_im.mpr him, Complex.conj_eq_iff_im.mpr (real z hz.1 him)]
    · simpa only [upClosed.closure_eq] using cont
    · apply Complex.continuous_conj.comp_continuousOn
      apply cont.comp Complex.continuous_conj.continuousOn
      intro z hz
      refine ⟨symmetric hz.1, ?_⟩
      change 0 ≤ (conj z).im
      simpa only [Complex.conj_im, neg_nonneg] using (show z.im ≤ 0 from downClosure hz.2)
  refine (differentiableOn_off_real_seam hU fcont ?_).analyticOnNhd hU
  intro z hz hne
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hIm : 0 < (conj z).im := by simpa using hn
    have near : ∀ᶠ w in 𝓝 z, w.im < 0 :=
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hn
    have hlocal : reflectReal f =ᶠ[𝓝 z] conj ∘ f ∘ conj :=
      near.mono fun _ hw => reflectReal_eq_of_neg hw
    exact (differentiableAt_conj_conj_iff.mpr (holo _ (symmetric hz) hIm)).congr_of_eventuallyEq hlocal
  · have near : ∀ᶠ w in 𝓝 z, 0 < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp
    have hlocal : reflectReal f =ᶠ[𝓝 z] f := near.mono fun _ hw => reflectReal_eq_of_nonneg hw.le
    exact (holo z hz hp).congr_of_eventuallyEq hlocal

end KiwiLean.R400.RealSeamReflection
