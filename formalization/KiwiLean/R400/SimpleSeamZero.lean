import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simple zeros of reflected half-plane charts

A holomorphic germ taking real values on the seam and positive imaginary
values just above it cannot have a multiple seam zero. Vector rays in
the upper half-plane detect the sign of its first nonzero coefficient.
No inverse map or higher-dimensional uniformization is needed.
-/

set_option autoImplicit false

open Complex Filter Set
open scoped Topology

namespace KiwiLean.R400.SimpleSeamZero

private def ray (c w : ℂ) (t : ℝ) : ℂ := c + (t : ℂ)*w

private theorem rayApproaches (c w : ℂ) :
    Tendsto (ray c w) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have hc : ContinuousAt (ray c w) (0 : ℝ) := by unfold ray; fun_prop
  simpa only [ray, Complex.ofReal_zero, zero_mul, add_zero] using
    hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem eventually_t_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t :=
  self_mem_nhdsWithin

private theorem rayAbove {c w : ℂ} (hc : c.im = 0) (hw : 0 < w.im) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (ray c w t).im := by
  apply eventually_t_pos.mono
  intro t ht
  simp only [ray, Complex.add_im, Complex.im_ofReal_mul, hc, zero_add]
  exact mul_pos ht hw

private noncomputable def direction (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ)*I)

private theorem direction_positive {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < Real.pi) :
    0 < (direction θ).im := by
  rw [direction, Complex.exp_im]
  apply mul_pos (Real.exp_pos _)
  simpa using Real.sin_pos_of_pos_of_lt_pi h₀ h₁

private theorem direction_pow (θ : ℝ) (m : ℕ) :
    direction θ ^ m = direction ((m : ℝ) * θ) := by
  rw [direction, direction, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring_nf

private theorem direction_pi_half : direction (Real.pi/2) = I := by
  exact_mod_cast Complex.exp_pi_div_two_mul_I

private theorem direction_three_halves : direction (Real.pi + Real.pi/2) = -I := by
  rw [direction, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have h : Complex.exp (((Real.pi/2 : ℝ) : ℂ)*I) = I := direction_pi_half
  rw [h, neg_one_mul]

/-- Directional sign of a first nonzero coefficient, read from the
positive-imaginary values along an upper ray. -/
private theorem leading_im_nonneg {f g : ℂ → ℂ} {c : ℂ} {m : ℕ}
    (hc : c.im = 0) (hg : ContinuousAt g c)
    (factor : ∀ᶠ z in 𝓝 c, f z = (z-c)^m * g z)
    (above : ∀ᶠ z in 𝓝 c, 0 < z.im → 0 < (f z).im)
    {w : ℂ} (hw : 0 < w.im) : 0 ≤ (w^m * g c).im := by
  have approach := rayApproaches c w
  have hT : Tendsto (fun t => (w^m * g (ray c w t)).im) (𝓝[>] (0 : ℝ))
      (𝓝 (w^m * g c).im) := by
    have hG := hg.tendsto.comp approach
    exact (Complex.continuous_im.tendsto _).comp (tendsto_const_nhds.mul hG)
  apply ge_of_tendsto hT
  filter_upwards [approach.eventually factor, approach.eventually above,
    rayAbove hc hw, eventually_t_pos] with t hf hpos hv ht
  have imagePos := hpos hv
  have subs : ray c w t - c = (t : ℂ)*w := by simp [ray]
  rw [hf, subs, mul_pow, mul_assoc, ← Complex.ofReal_pow, Complex.im_ofReal_mul] at imagePos
  exact (pos_of_mul_pos_right imagePos (pow_nonneg ht.le _)).le

private theorem leading_im_zero {f g : ℂ → ℂ} {c : ℂ} {m : ℕ}
    (hc : c.im = 0) (hg : ContinuousAt g c)
    (factor : ∀ᶠ z in 𝓝 c, f z = (z-c)^m * g z)
    (real : ∀ᶠ z in 𝓝 c, z.im = 0 → (f z).im = 0) : (g c).im = 0 := by
  have approach := rayApproaches c 1
  have hT : Tendsto (fun t => (g (ray c 1 t)).im) (𝓝[>] (0 : ℝ)) (𝓝 (g c).im) :=
    (Complex.continuous_im.tendsto _).comp (hg.tendsto.comp approach)
  apply tendsto_nhds_unique_of_eventuallyEq hT tendsto_const_nhds
  filter_upwards [approach.eventually factor, approach.eventually real,
    eventually_t_pos] with t hf hr ht
  have fReal := hr (by simp [ray, hc])
  have subs : ray c 1 t - c = (t : ℂ) := by simp [ray]
  rw [hf, subs, ← Complex.ofReal_pow, Complex.im_ofReal_mul] at fReal
  exact (mul_eq_zero.mp fReal).resolve_left (pow_ne_zero _ ht.ne')

/-- A zero on a real seam of a reflected chart into the upper half-plane
is necessarily simple. The hypotheses are local and the conclusion is the
actual nonzero complex derivative. -/
theorem deriv_ne_zero_of_upper_chart {f : ℂ → ℂ} {c : ℂ} (hc : c.im = 0)
    (ha : AnalyticAt ℂ f c) (hzero : f c = 0)
    (above : ∀ᶠ z in 𝓝 c, 0 < z.im → 0 < (f z).im)
    (real : ∀ᶠ z in 𝓝 c, z.im = 0 → (f z).im = 0) :
    deriv f c ≠ 0 := by
  have notTop : analyticOrderAt f c ≠ ⊤ := by
    intro top
    have flatzero := (rayApproaches c I).eventually (analyticOrderAt_eq_top.mp top)
    have pos := (rayApproaches c I).eventually above
    have impossible : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [flatzero, pos, rayAbove hc (show 0 < I.im by simp)] with t hf hp ht
      simpa [hf] using hp ht
    obtain ⟨_, contradiction⟩ := impossible.exists
    exact contradiction
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp notTop
  have order : analyticOrderAt f c = (m : ℕ∞) := hm.symm
  have mpos : 0 < m := by
    by_contra! h
    have mzero : m = 0 := by omega
    exact (ha.analyticOrderAt_eq_zero.mp (by simpa [mzero] using order)) hzero
  have mone : m = 1 := by
    by_contra hnot
    have mLarge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have mRpos : (0 : ℝ) < (m : ℝ) := by linarith
    obtain ⟨g, hg, gnz, fact⟩ := ha.analyticOrderAt_eq_natCast.mp order
    have fact' : ∀ᶠ z in 𝓝 c, f z = (z-c)^m * g z :=
      fact.mono fun _ hz => by simpa only [smul_eq_mul] using hz
    have coeffReal := leading_im_zero hc hg.continuousAt fact' real
    have θ₁pos : 0 < (Real.pi/2)/(m : ℝ) := by positivity
    have θ₂pos : 0 < (Real.pi + Real.pi/2)/(m : ℝ) := by positivity
    have hUpper : Real.pi * 2 ≤ Real.pi * (m : ℝ) :=
      mul_le_mul_of_nonneg_left mLarge Real.pi_pos.le
    have θ₁lt : (Real.pi/2)/(m : ℝ) < Real.pi :=
      (div_lt_iff₀ mRpos).mpr ((show Real.pi/2 < Real.pi*2 by linarith [Real.pi_pos]).trans_le hUpper)
    have θ₂lt : (Real.pi+Real.pi/2)/(m : ℝ) < Real.pi :=
      (div_lt_iff₀ mRpos).mpr ((show Real.pi+Real.pi/2 < Real.pi*2 by linarith [Real.pi_pos]).trans_le hUpper)
    have hp₁ := leading_im_nonneg hc hg.continuousAt fact' above (direction_positive θ₁pos θ₁lt)
    have hp₂ := leading_im_nonneg hc hg.continuousAt fact' above (direction_positive θ₂pos θ₂lt)
    rw [direction_pow, mul_comm (m : ℝ), div_mul_cancel₀ _ mRpos.ne', direction_pi_half] at hp₁
    rw [direction_pow, mul_comm (m : ℝ), div_mul_cancel₀ _ mRpos.ne', direction_three_halves] at hp₂
    have reNonneg : 0 ≤ (g c).re := by simpa [Complex.mul_im] using hp₁
    have reNonpos : (g c).re ≤ 0 := by simpa [neg_mul, Complex.mul_im] using hp₂
    exact gnz (Complex.ext (le_antisymm reNonpos reNonneg) coeffReal)
  have ordOne : analyticOrderAt f c = (1 : ℕ) := by simpa only [mone] using order
  have derivNonzero := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp ordOne).2
  simpa only [iteratedDeriv_one] using derivNonzero

/-- The corresponding nonzero first-order rate on the entire punctured
complex neighborhood, not merely on a real or a normal ray. -/
theorem first_rate_of_upper_chart {f : ℂ → ℂ} {c : ℂ} (hc : c.im = 0)
    (ha : AnalyticAt ℂ f c) (hzero : f c = 0)
    (above : ∀ᶠ z in 𝓝 c, 0 < z.im → 0 < (f z).im)
    (real : ∀ᶠ z in 𝓝 c, z.im = 0 → (f z).im = 0) :
    deriv f c ≠ 0 ∧ Tendsto (fun z => f z / (z-c)) (𝓝[≠] c) (𝓝 (deriv f c)) := by
  refine ⟨deriv_ne_zero_of_upper_chart hc ha hzero above real, ?_⟩
  simpa only [slope_fun_def_field, hzero, sub_zero] using ha.differentiableAt.hasDerivAt.tendsto_slope

end KiwiLean.R400.SimpleSeamZero
