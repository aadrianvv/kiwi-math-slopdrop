import KiwiLean.R400.LambdaCuspHomotopy
import KiwiLean.R400.ThetaSlitBridge

/-!
# The actual Goldberg marking stems are in the real target interval

The exact theta reflection makes the λ-image of the imaginary axis
real. Its projected stem starts at 1/2 and avoids both real
punctures, so continuity keeps the whole stem in (0,1).
Consequently the positive circular lollipop of the cusp homotopy is
based in the standard real interval, and its reflection gives the
corresponding marking around 1.
-/

set_option autoImplicit false

namespace KiwiLean.R400.LambdaRealStem

open Set Function unitInterval
open scoped Topology ComplexConjugate
open ThetaLambdaLaw ThetaLambdaCovering LambdaCompactReduction ThetaSlitBridge
open LambdaMarkedLoops LambdaCuspHomotopy
noncomputable section

theorem thetaLambda_im_zero_of_re_zero {z : ℂ} (hz : z.re = 0) :
    (thetaLambda z).im = 0 := by
  have reflection : -conj z = z := by
    apply Complex.ext
    · simp [hz]
    · simp
  have value := thetaLambda_reflection z
  rw [reflection] at value
  have im := congrArg Complex.im value
  rw [Complex.conj_im] at im
  linarith

theorem projectedStem_im_zero (y : ℝ) (hy : 1 ≤ y) (s : I) :
    (projectedStem y hy s : ℂ).im = 0 := by
  change (thetaLambda ((cuspStem y hy s : UpperHalfPlane) : ℂ)).im = 0
  apply thetaLambda_im_zero_of_re_zero
  simp [cuspStem, Complex.mul_re]

theorem projectedStem_realInterval (y : ℝ) (hy : 1 ≤ y) (s : I) :
    (projectedStem y hy s : ℂ).im = 0 ∧
      0 < (projectedStem y hy s : ℂ).re ∧ (projectedStem y hy s : ℂ).re < 1 := by
  let γ : I → ℝ := fun u => (projectedStem y hy u : ℂ).re
  have cont : Continuous γ :=
    Complex.continuous_re.comp (continuous_subtype_val.comp (projectedStem y hy).continuous)
  have conn : IsPreconnected (range γ) := by
    rw [← image_univ]
    exact isPreconnected_univ.image γ cont.continuousOn
  have start : γ 0 = 1 / 2 := by
    change (projectedStem y hy 0 : ℂ).re = 1 / 2
    rw [(projectedStem y hy).source]
    change (thetaLambda Complex.I).re = 1 / 2
    rw [thetaLambda_I]
    norm_num [Complex.div_re]
  have mid : (1 / 2 : ℝ) ∈ range γ := ⟨0, start⟩
  have avoid (u : I) : γ u ≠ 0 ∧ γ u ≠ 1 := by
    have im := projectedStem_im_zero y hy u
    refine ⟨fun h => (projectedStem y hy u).2.1 ?_, fun h => (projectedStem y hy u).2.2 ?_⟩
    · exact Complex.ext (h.trans Complex.zero_re.symm) (im.trans Complex.zero_im.symm)
    · exact Complex.ext (h.trans Complex.one_re.symm) (im.trans Complex.one_im.symm)
  refine ⟨projectedStem_im_zero y hy s, ?_, ?_⟩
  · change 0 < γ s
    by_contra! nonpositive
    have zero : (0 : ℝ) ∈ range γ :=
      conn.Icc_subset (mem_range_self s) mid ⟨nonpositive, by norm_num⟩
    obtain ⟨u, hu⟩ := zero
    exact (avoid u).1 hu
  · change γ s < 1
    by_contra! atLeastOne
    have one : (1 : ℝ) ∈ range γ :=
      conn.Icc_subset mid (mem_range_self s) ⟨by norm_num, atLeastOne⟩
    obtain ⟨u, hu⟩ := one
    exact (avoid u).2 hu

/-- The chosen high cusp anchor is strictly between the two
punctures on the real axis. -/
theorem cuspAnchor_realInterval (y : ℝ) (hy : 1 ≤ y) :
    let c := (lambdaMap (heightPoint y (zero_lt_one.trans_le hy)) : ℂ)
    c.im = 0 ∧ 0 < c.re ∧ c.re < 1 := by
  simpa only [(projectedStem y hy).target] using projectedStem_realInterval y hy (1 : I)

end
end KiwiLean.R400.LambdaRealStem
