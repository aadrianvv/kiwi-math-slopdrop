import KiwiLean.R400.RealSeamReflection
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The upper-side orientation of a flat real seam

On a real boundary arc, Schwarz reflection gives an analytic function
near each point. Its real derivative along the seam is nonnegative:
take the derivative of the image height along a vertical inward ray.
Boundary injectivity upgrades this to strict increase on each interval.
No Jordan theorem or boundary correspondence is used by this local step.
-/

namespace KiwiLean.R400.BEFlatOrientation

open Complex Set Filter
open scoped ComplexConjugate Topology
open RealSeamReflection

/-- The real part of the complex derivative is the increase of image
height in the inward vertical direction. -/
theorem re_nonneg_of_upper_ray {F : ℂ → ℂ} {x : ℝ} {d : ℂ}
    (hF : HasDerivAt F d (x : ℂ)) (real : (F (x : ℂ)).im = 0)
    (above : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (F ((x : ℂ) + (t : ℂ) * I)).im) : 0 ≤ d.re := by
  let G (u : ℂ) : ℂ := -I * F ((x : ℂ) + u * I)
  have line : HasDerivAt (fun u : ℂ => (x : ℂ) + u * I) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const I).const_add (x : ℂ)
  have atLine : HasDerivAt F d ((x : ℂ) + 0 * I) := by simpa using hF
  have prod : -I * (d * I) = d := by rw [mul_comm d I, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have dG : HasDerivAt G d 0 := by
    rw [← prod]
    exact (atLine.comp (0 : ℂ) line).const_mul (-I)
  have reG (t : ℝ) : (G (t : ℂ)).re = (F ((x : ℂ) + (t : ℂ) * I)).im := by
    simp [G, Complex.mul_re]
  have heightD : HasDerivAt (fun t : ℝ => (F ((x : ℂ) + (t : ℂ) * I)).im) d.re 0 := by
    simpa only [reG] using dG.real_of_complex (z := (0 : ℝ))
  have limit := (hasDerivAt_iff_tendsto_slope_left_right.mp heightD).2
  apply ge_of_tendsto limit
  have tpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  filter_upwards [above, tpos] with t ht ts
  rw [slope_fun_def_field]
  simpa [real] using div_nonneg ht ts.le

/-- A chart mapping the upper side of a real seam to the upper half-plane
maps every injective real boundary interval in increasing order. -/
theorem strictMonoOn_real_edge {f : ℂ → ℂ} {U : Set ℂ} {l r : ℝ}
    (hU : IsOpen U) (symmetric : MapsTo conj U U)
    (hcont : ContinuousOn f (U ∩ {z : ℂ | 0 ≤ z.im}))
    (holo : ∀ z ∈ U, 0 < z.im → DifferentiableAt ℂ f z)
    (real : ∀ z ∈ U, z.im = 0 → (f z).im = 0)
    (upper : ∀ z ∈ U, 0 < z.im → 0 ≤ (f z).im)
    (intervalInU : ∀ t ∈ Ioo l r, (t : ℂ) ∈ U)
    (injective : InjOn (fun t : ℝ => f (t : ℂ)) (Ioo l r)) :
    StrictMonoOn (fun t : ℝ => (f (t : ℂ)).re) (Ioo l r) := by
  let F := reflectReal f
  have refl := analyticOnNhd_reflectReal hU symmetric hcont holo real
  have eqat (x : ℝ) : F (x : ℂ) = f (x : ℂ) :=
    reflectReal_eq_of_nonneg (by simp)
  have onReal (x : ℝ) (hx : x ∈ Ioo l r) : (F (x : ℂ)).im = 0 := by
    rw [eqat x]
    exact real _ (intervalInU x hx) (by simp)
  have derivOn (x : ℝ) (hx : x ∈ Ioo l r) :
      HasDerivAt (fun t : ℝ => (f (t : ℂ)).re) (deriv F (x : ℂ)).re x := by
    have hd : HasDerivAt F (deriv F (x : ℂ)) (x : ℂ) :=
      (refl _ (intervalInU x hx)).differentiableAt.hasDerivAt
    simpa only [eqat] using hd.real_of_complex
  have derivSign (x : ℝ) (hx : x ∈ Ioo l r) : 0 ≤ (deriv F (x : ℂ)).re := by
    apply re_nonneg_of_upper_ray (refl _ (intervalInU x hx)).differentiableAt.hasDerivAt (onReal x hx)
    let ray (t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I
    have raycont : Continuous ray := by fun_prop
    have ray0 : ray 0 = (x : ℂ) := by simp [ray]
    have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), ray t ∈ U :=
      nhdsWithin_le_nhds (raycont.continuousAt (x := (0 : ℝ))
        (ray0.symm ▸ hU.mem_nhds (intervalInU x hx)))
    have gt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
    filter_upwards [near, gt] with t ht tp
    have him : (ray t).im = t := by simp [ray, Complex.mul_im]
    have pos : 0 < (ray t).im := by rwa [him]
    change 0 ≤ (F (ray t)).im
    rw [show F (ray t) = f (ray t) from reflectReal_eq_of_nonneg pos.le]
    exact upper _ ht pos
  apply MonotoneOn.strictMonoOn_of_injOn
  · apply monotoneOn_of_deriv_nonneg (convex_Ioo l r)
    · exact fun x hx => (derivOn x hx).continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun x hx => (derivOn x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro x hx
      rw [(derivOn x hx).deriv]
      exact derivSign x hx
  · intro x hx y hy eq
    apply injective hx hy
    apply Complex.ext eq
    rw [real _ (intervalInU x hx) (by simp), real _ (intervalInU y hy) (by simp)]

end KiwiLean.R400.BEFlatOrientation
