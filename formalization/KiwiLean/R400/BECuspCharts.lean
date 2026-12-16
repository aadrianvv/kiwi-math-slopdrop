import KiwiLean.R400.RealSeamReflection
import KiwiLean.R400.ReflectedSlit
import KiwiLean.R400.SimpleSeamZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact exponential corner charts for BE §7

The only new conformal inputs are the precise boundary-side assignments
and qualitative height limits of the normalized quadrilateral chart.
The filled reflected exponential charts then have simple zeros:
no differentiation assumption is made at the two ends.
-/

set_option autoImplicit false

open Complex Filter Function Set
open scoped ComplexConjugate Topology

namespace KiwiLean.R400.BECuspCharts

open UpperExtremal (doubleSlit coveringParameter positiveMark positiveMark_coveringParameter)
open ReflectedSlit RealSeamReflection SimpleSeamZero

def closedUpper : Set ℂ := {z | 0 ≤ z.im}

def upperPuncture (c : ℂ) : Set ℂ := closedUpper \ {c}

noncomputable def finiteMark (a : ℝ) : ℂ := ((1/a : ℝ) : ℂ)

private theorem finiteMark_re_exists {a : ℝ} (ha : 1 < a) :
    0 < (finiteMark a).re ∧ (finiteMark a).re < 1 := by
  simp only [finiteMark, Complex.ofReal_re]
  exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one₀ (by linarith)).2 ha⟩

theorem finiteMark_im (a : ℝ) : (finiteMark a).im = 0 := Complex.ofReal_im _

/-- The old quadrilateral coordinate evaluated in the regular slit variable. -/
noncomputable def oldImage {a : ℝ} (φ : NormalizedQuadrilateral a) : ℂ → ℂ :=
  φ.chart ∘ halfTurn

/-- Source-side information at the normalized conformal ends. The heights
only tend to infinity; this data contains no lambda asymptotic or rate. -/
structure NormalizedEndData {a : ℝ} (φ : NormalizedQuadrilateral a) : Prop where
  leftSide : ∀ x : ℝ, x < -a → (φ.chart (x : ℂ)).re = 0
  rightSide : ∀ x : ℝ, 1 < x → (φ.chart (x : ℂ)).re = 2
  roundSide : ∀ x : ℝ, -a < x → x < -1 →
    Complex.normSq (φ.chart (x : ℂ) - 1/2) = 1/4
  infinityHeight : Tendsto (fun u => (oldImage φ u).im) (𝓝[upperPuncture 0] 0) atTop
  finiteHeight : Tendsto (fun u => (halfTurn (oldImage φ u)).im)
    (𝓝[upperPuncture (finiteMark a)] (finiteMark a)) atTop

private theorem continuousOn_fill {f : ℂ → ℂ} {U : Set ℂ} {c v : ℂ}
    (cont : ContinuousOn f (U \ {c})) (lim : Tendsto f (𝓝[U \ {c}] c) (𝓝 v)) :
    ContinuousOn (Function.update f c v) U := by
  intro z hz
  by_cases e : z = c
  · subst z
    exact continuousWithinAt_update_same.mpr lim
  have hc := cont z ⟨hz, e⟩
  change Tendsto f (𝓝[U \ {c}] z) (𝓝 (f z)) at hc
  rw [Ne.nhdsWithin_sdiff_singleton e U] at hc
  change Tendsto (Function.update f c v) (𝓝[U] z) (𝓝 (Function.update f c v z))
  rw [Function.update_of_ne e]
  exact hc.congr' (((eventually_ne_nhds e).filter_mono nhdsWithin_le_nhds).mono
    fun _ h => (Function.update_of_ne h _ _).symm)

/-- A continuous upper corner chart with positive imaginary part off its real
edge. The point value at the cusp is filled by its qualitative zero limit. -/
structure UpperCorner (U : Set ℂ) (c : ℂ) where
  raw : ℂ → ℂ
  interior : ∀ u ∈ U, 0 < u.im → DifferentiableAt ℂ raw u
  cont : ContinuousOn raw ((U ∩ closedUpper) \ {c})
  seam : ∀ u ∈ U, u.im = 0 → u ≠ c → (raw u).im = 0
  above : ∀ u ∈ U, 0 < u.im → 0 < (raw u).im
  limit : Tendsto raw (𝓝[upperPuncture c] c) (𝓝 0)

noncomputable def UpperCorner.filled {U : Set ℂ} {c : ℂ} (D : UpperCorner U c) : ℂ → ℂ :=
  Function.update D.raw c 0

noncomputable def UpperCorner.reflected {U : Set ℂ} {c : ℂ} (D : UpperCorner U c) : ℂ → ℂ :=
  reflectReal D.filled

private theorem UpperCorner.filled_real {U : Set ℂ} {c : ℂ} (D : UpperCorner U c)
    {u : ℂ} (hu : u ∈ U) (hreal : u.im = 0) : (D.filled u).im = 0 := by
  by_cases e : u = c
  · subst u
    simp [UpperCorner.filled]
  · rw [UpperCorner.filled, Function.update_of_ne e]
    exact D.seam u hu hreal e

theorem UpperCorner.analytic {U : Set ℂ} {c : ℂ} (D : UpperCorner U c)
    (hU : IsOpen U) (symmetry : MapsTo conj U U) (hc : c.im = 0) :
    AnalyticOnNhd ℂ D.reflected U := by
  apply analyticOnNhd_reflectReal hU symmetry
  · apply continuousOn_fill D.cont
    exact D.limit.mono_left (nhdsWithin_mono _ (fun _ hz => ⟨hz.1.2, hz.2⟩))
  · intro u hu hpos
    have ne : u ≠ c := fun e => by simp [e, hc] at hpos
    exact (D.interior u hu hpos).congr_of_eventuallyEq <| (eventually_ne_nhds ne).mono
      fun _ hw => Function.update_of_ne hw _ _
  · intro u hu hreal
    exact D.filled_real hu hreal

theorem UpperCorner.zero {U : Set ℂ} {c : ℂ} (D : UpperCorner U c) (hc : c.im = 0) :
    D.reflected c = 0 := by
  rw [UpperCorner.reflected, reflectReal_eq_of_nonneg (by simp [hc]), UpperCorner.filled,
    Function.update_self]

theorem UpperCorner.firstRate {U : Set ℂ} {c : ℂ} (D : UpperCorner U c)
    (hU : IsOpen U) (symmetry : MapsTo conj U U) (hc : c.im = 0) (hin : c ∈ U) :
    deriv D.reflected c ≠ 0 ∧
      Tendsto (fun u => D.reflected u / (u-c)) (𝓝[≠] c) (𝓝 (deriv D.reflected c)) := by
  apply first_rate_of_upper_chart hc (D.analytic hU symmetry hc c hin) (D.zero hc)
  · filter_upwards [(hU.eventually_mem hin)] with u hu hpos
    have ne : u ≠ c := fun e => by simp [e, hc] at hpos
    rw [UpperCorner.reflected, reflectReal_eq_of_nonneg hpos.le,
      UpperCorner.filled, Function.update_of_ne ne]
    exact D.above u hu hpos
  · filter_upwards [(hU.eventually_mem hin)] with u hu hreal
    rw [UpperCorner.reflected, reflectReal_eq_of_nonneg (by simp [hreal])]
    exact D.filled_real hu hreal

noncomputable def expChart (k : ℝ) (z : ℂ) : ℂ := Complex.exp ((k : ℂ) * I * z)

theorem expChart_im (k : ℝ) (z : ℂ) :
    (expChart k z).im = Real.exp (-(k*z.im)) * Real.sin (k*z.re) := by
  simp [expChart, Complex.exp_im, Complex.mul_re, Complex.mul_im]

theorem expChart_norm (k : ℝ) (z : ℂ) : ‖expChart k z‖ = Real.exp (-(k*z.im)) := by
  simp [expChart, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem expChart_tendsto_zero {X : Type*} {l : Filter X} {f : X → ℂ} {k : ℝ}
    (hk : 0 < k) (high : Tendsto (fun x => (f x).im) l atTop) :
    Tendsto (fun x => expChart k (f x)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [expChart_norm, Function.comp_def] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (high.const_mul_atTop hk)

private theorem halfTurn_re (z : ℂ) : (halfTurn z).re = -z.re / Complex.normSq z := by
  rw [halfTurn, Complex.neg_re, Complex.inv_re, neg_div]

private theorem halfTurn_onReal {z : ℂ} (h : z.im = 0) :
    (halfTurn z).re = -(z.re)⁻¹ := by
  have eq : z = (z.re : ℂ) := Complex.ext rfl h
  have e : halfTurn (z.re : ℂ) = ((-(z.re)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  calc
    _ = (halfTurn (z.re : ℂ)).re := congrArg (Complex.re ∘ halfTurn) eq
    _ = _ := by rw [e, Complex.ofReal_re]

private theorem halfTurn_onSeam {z : ℂ} (h : z.im = 0) :
    halfTurn z = ((-(z.re)⁻¹ : ℝ) : ℂ) :=
  Complex.ext (halfTurn_onReal h) (by simp [halfTurn_im, h])

private theorem arc_inversion_re {z : ℂ} (hz : z.im > 0)
    (h : Complex.normSq (z-1/2) = 1/4) : (halfTurn z).re = -1 := by
  have hr : (1/2 : ℂ).re = 1/2 := by norm_num
  have hi : (1/2 : ℂ).im = 0 := by norm_num
  have hEq : Complex.normSq z = z.re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr, hi, sub_zero] at h ⊢
    nlinarith
  have normNZ : Complex.normSq z ≠ 0 :=
    (Complex.normSq_pos.mpr (fun e => by simp [e] at hz)).ne'
  rw [halfTurn_re, ← hEq, neg_div, div_self normNZ]

private theorem corner_strip {z : ℂ} (hz : z ∈ quadrilateral) :
    -1 < (halfTurn z).re ∧ (halfTurn z).re < 0 := by
  rcases hz with ⟨hIm, hRe, _, hOut⟩
  have hr : (1/2 : ℂ).re = 1/2 := by norm_num
  have hi : (1/2 : ℂ).im = 0 := by norm_num
  have hStrict : z.re < Complex.normSq z := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr, hi, sub_zero] at hOut ⊢
    nlinarith
  have hN := hRe.trans hStrict
  rw [halfTurn_re]
  exact ⟨(lt_div_iff₀ hN).2 (by linarith), div_neg_of_neg_of_pos (neg_neg_of_pos hRe) hN⟩

private theorem halfTurn_neZeroAtUpper {z : ℂ} (hz : 0 < z.im) : z ≠ 0 :=
  fun e => by simp [e] at hz

private theorem chart_analytic_above {a : ℝ} (φ : NormalizedQuadrilateral a)
    {u : ℂ} (hu : 0 < u.im) : AnalyticAt ℂ (oldImage φ) u :=
  (φ.analytic _ (halfTurn_upper hu)).comp ((analyticAt_id.inv (halfTurn_neZeroAtUpper hu)).neg)

private theorem chart_maps_closed {a : ℝ} (φ : NormalizedQuadrilateral a)
    {z : ℂ} (h : z ∈ exteriorAway a) (upper : 0 ≤ z.im) : φ.chart z ∈ upperHalf := by
  rcases upper.eq_or_lt with zero | pos
  · exact (φ.mapsSides z h zero.symm).1
  · exact (φ.mapsQuadrilateral pos).1

private theorem chartContinuous {a : ℝ} (φ : NormalizedQuadrilateral a) {U : Set ℂ}
    (hu : U ⊆ doubleSlit) (hZero : ∀ u ∈ U, u ≠ 0) (hOne : ∀ u ∈ U, u ≠ finiteMark a) :
    ContinuousOn (oldImage φ) (U ∩ closedUpper) := by
  apply φ.continuousAtSides.comp
  · intro u hu
    exact ((continuousAt_inv₀ (hZero u hu.1)).neg).continuousWithinAt
  · intro u hu'
    exact ⟨halfTurn_mem_exteriorAway (hu hu'.1) (hZero u hu'.1) (hOne u hu'.1), by
      change 0 ≤ (halfTurn u).im
      rw [halfTurn_im]
      exact div_nonneg hu'.2 (Complex.normSq_nonneg _)⟩

theorem upper_chart_image {a : ℝ} (φ : NormalizedQuadrilateral a)
    {u : ℂ} (hu : u ∈ doubleSlit) (zero : u ≠ 0) (one : u ≠ finiteMark a) (upper : 0 ≤ u.im) :
    oldImage φ u ∈ upperHalf :=
  chart_maps_closed φ (halfTurn_mem_exteriorAway hu zero one)
    (by rw [halfTurn_im]; exact div_nonneg upper (Complex.normSq_nonneg _))

def zeroNeighborhood (a : ℝ) : Set ℂ :=
  {u | -(finiteMark a).re < u.re ∧ u.re < (finiteMark a).re}

def finiteNeighborhood : Set ℂ := {u | 0 < u.re ∧ u.re < 1}

theorem isOpen_zeroNeighborhood (a : ℝ) : IsOpen (zeroNeighborhood a) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem isOpen_finiteNeighborhood : IsOpen finiteNeighborhood :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem zeroNeighborhood_conj (a : ℝ) : MapsTo conj (zeroNeighborhood a) (zeroNeighborhood a) := by
  intro u hu
  exact hu

theorem finiteNeighborhood_conj : MapsTo conj finiteNeighborhood finiteNeighborhood := by
  intro u hu
  exact hu

theorem zeroNeighborhood_contains {a : ℝ} (ha : 1 < a) :
    (0 : ℂ) ∈ zeroNeighborhood a := by
  have pp := (finiteMark_re_exists ha).1
  exact ⟨neg_lt_zero.mpr pp, pp⟩

theorem finiteNeighborhood_contains {a : ℝ} (ha : 1 < a) :
    finiteMark a ∈ finiteNeighborhood := finiteMark_re_exists ha

theorem zeroNeighborhood_in_doubleSlit {a : ℝ} (ha : 1 < a) : zeroNeighborhood a ⊆ doubleSlit := by
  intro u hu
  have hp := (finiteMark_re_exists ha).2
  exact Or.inr ⟨(neg_lt_neg hp).trans hu.1, hu.2.trans hp⟩

theorem finiteNeighborhood_in_doubleSlit : finiteNeighborhood ⊆ doubleSlit := by
  intro u hu
  exact Or.inr ⟨(by norm_num : (-1 : ℝ) < 0).trans hu.1, hu.2⟩

theorem zeroNeighborhood_ne_finite {a : ℝ} {u : ℂ} (hu : u ∈ zeroNeighborhood a) :
    u ≠ finiteMark a := by
  intro e
  subst u
  exact lt_irrefl _ hu.2

theorem finiteNeighborhood_ne_zero {u : ℂ} (hu : u ∈ finiteNeighborhood) :
    u ≠ 0 := by
  intro e
  subst u
  exact lt_irrefl _ hu.1

private theorem finiteMark_inv (a : ℝ) : (finiteMark a).re⁻¹ = a := by
  simp [finiteMark, one_div]

private theorem zeroSide {a : ℝ} (ha : 1 < a) {φ : NormalizedQuadrilateral a}
    (D : NormalizedEndData φ) {u : ℂ} (hu : u ∈ zeroNeighborhood a)
    (real : u.im = 0) (ne : u ≠ 0) :
    (oldImage φ u).re = 0 ∨ (oldImage φ u).re = 2 := by
  have xne : u.re ≠ 0 := fun e => ne (Complex.ext e real)
  rcases lt_or_gt_of_ne xne with neg | pos
  · right
    have n1 : -u.re < 1 := by linarith [hu.1, (finiteMark_re_exists ha).2]
    have gt : (1 : ℝ) < -(u.re)⁻¹ := by
      rw [← inv_neg]
      exact (one_lt_inv₀ (neg_pos.mpr neg)).2 n1
    unfold oldImage
    rw [Function.comp_apply, halfTurn_onSeam real]
    exact D.rightSide _ gt
  · left
    have inv : (finiteMark a).re⁻¹ < u.re⁻¹ :=
      (inv_lt_inv₀ (finiteMark_re_exists ha).1 pos).2 hu.2
    rw [finiteMark_inv] at inv
    unfold oldImage
    rw [Function.comp_apply, halfTurn_onSeam real]
    exact D.leftSide _ (neg_lt_neg inv)

private theorem finiteSide {a : ℝ} (ha : 1 < a) {φ : NormalizedQuadrilateral a}
    (D : NormalizedEndData φ) {u : ℂ} (hu : u ∈ finiteNeighborhood)
    (real : u.im = 0) (ne : u ≠ finiteMark a) :
    (halfTurn (oldImage φ u)).re = 0 ∨ (halfTurn (oldImage φ u)).re = -1 := by
  have xne : u.re ≠ (finiteMark a).re := fun e =>
    ne (Complex.ext e (real.trans (finiteMark_im a).symm))
  have hpos := hu.1
  rcases lt_or_gt_of_ne xne with small | large
  · left
    have inv : (finiteMark a).re⁻¹ < u.re⁻¹ :=
      (inv_lt_inv₀ (finiteMark_re_exists ha).1 hpos).2 small
    rw [finiteMark_inv] at inv
    have zre : (oldImage φ u).re = 0 := by
      unfold oldImage
      rw [Function.comp_apply, halfTurn_onSeam real]
      exact D.leftSide _ (neg_lt_neg inv)
    rw [halfTurn_re, zre, neg_zero, zero_div]
  · right
    have inv : u.re⁻¹ < (finiteMark a).re⁻¹ :=
      (inv_lt_inv₀ hpos (finiteMark_re_exists ha).1).2 large
    rw [finiteMark_inv] at inv
    have hlt : (-(u.re)⁻¹ : ℝ) < -1 :=
      neg_lt_neg ((one_lt_inv₀ hpos).2 hu.2)
    have cir : Complex.normSq (oldImage φ u - 1/2) = 1/4 := by
      unfold oldImage
      rw [Function.comp_apply, halfTurn_onSeam real]
      exact D.roundSide _ (neg_lt_neg inv) hlt
    exact arc_inversion_re
      (upper_chart_image φ (finiteNeighborhood_in_doubleSlit hu)
        (finiteNeighborhood_ne_zero hu) ne (by simp [real])) cir

private theorem expChart_differentiable (k : ℝ) :
    Differentiable ℂ (expChart k) := by unfold expChart; fun_prop

/-- Unreflected exponential at infinity, of the strip of width two. -/
noncomputable def infinityExponential {a : ℝ} (φ : NormalizedQuadrilateral a) (u : ℂ) : ℂ :=
  expChart (Real.pi/2) (oldImage φ u)

/-- Unreflected exponential at the finite cusp, with the sign making its
upper imaginary part positive in the strip `-1 < Re(Sφ) < 0`. -/
noncomputable def finiteExponential {a : ℝ} (φ : NormalizedQuadrilateral a) (u : ℂ) : ℂ :=
  -expChart Real.pi (halfTurn (oldImage φ u))

noncomputable def infinityCorner {a : ℝ} (ha : 1 < a) (φ : NormalizedQuadrilateral a)
    (D : NormalizedEndData φ) : UpperCorner (zeroNeighborhood a) 0 where
  raw := infinityExponential φ
  interior := fun u _ hu =>
    ((expChart_differentiable (Real.pi/2)).differentiableAt).comp u
      (chart_analytic_above φ hu).differentiableAt
  cont := by
    apply (expChart_differentiable (Real.pi/2)).continuous.comp_continuousOn
    have h := chartContinuous φ
      (U := zeroNeighborhood a \ {0}) (fun _ h => zeroNeighborhood_in_doubleSlit ha h.1)
      (fun _ h => h.2) (fun _ h => zeroNeighborhood_ne_finite h.1)
    exact h.mono (fun _ hU => ⟨⟨hU.1.1, hU.2⟩, hU.1.2⟩)
  seam := by
    intro u hu hreal hne
    rcases zeroSide ha D hu hreal hne with h | h
    · simp [infinityExponential, expChart_im, h]
    · have arg : Real.pi / 2 * 2 = Real.pi := by ring
      simp [infinityExponential, expChart_im, h, arg]
  above := by
    intro u _ h
    have G : oldImage φ u ∈ quadrilateral := φ.mapsQuadrilateral (halfTurn_upper h)
    have hp : 0 < (Real.pi / 2) * (oldImage φ u).re :=
      mul_pos (half_pos Real.pi_pos) G.2.1
    have hlt : (Real.pi / 2) * (oldImage φ u).re < Real.pi := by
      have M := mul_lt_mul_of_pos_left G.2.2.1 (half_pos Real.pi_pos)
      linarith
    rw [infinityExponential, expChart_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hp hlt)
  limit := expChart_tendsto_zero (half_pos Real.pi_pos) D.infinityHeight

noncomputable def finiteCorner {a : ℝ} (ha : 1 < a) (φ : NormalizedQuadrilateral a)
    (D : NormalizedEndData φ) : UpperCorner finiteNeighborhood (finiteMark a) where
  raw := finiteExponential φ
  interior := by
    intro u _ hu
    have G : oldImage φ u ∈ quadrilateral := φ.mapsQuadrilateral (halfTurn_upper hu)
    have zne := halfTurn_neZeroAtUpper G.1
    have din := ((analyticAt_id.inv zne).neg).comp (chart_analytic_above φ hu)
    exact ((expChart_differentiable Real.pi).differentiableAt.comp u din.differentiableAt).neg
  cont := by
    apply ContinuousOn.neg
    apply (expChart_differentiable Real.pi).continuous.comp_continuousOn
    have c := chartContinuous φ (U := finiteNeighborhood \ {finiteMark a})
      (fun _ h => finiteNeighborhood_in_doubleSlit h.1) (fun _ h => finiteNeighborhood_ne_zero h.1)
      (fun _ h => h.2)
    have hc1 : ContinuousOn (oldImage φ) ((finiteNeighborhood ∩ closedUpper) \ {finiteMark a}) :=
      c.mono (fun _ hU => ⟨⟨hU.1.1, hU.2⟩, hU.1.2⟩)
    have hc2 : ContinuousOn halfTurn upperHalf := fun z hz =>
      ((continuousAt_inv₀ (halfTurn_neZeroAtUpper hz)).neg).continuousWithinAt
    exact hc2.comp hc1 fun u hu => upper_chart_image φ (finiteNeighborhood_in_doubleSlit hu.1.1)
      (finiteNeighborhood_ne_zero hu.1.1) hu.2 hu.1.2
  seam := by
    intro u hu real ne
    rcases finiteSide ha D hu real ne with h | h
    · simp [finiteExponential, expChart_im, h]
    · simp [finiteExponential, expChart_im, h, Real.sin_neg]
  above := by
    intro u _ pos
    have s : -1 < (halfTurn (oldImage φ u)).re ∧ (halfTurn (oldImage φ u)).re < 0 :=
      corner_strip (φ.mapsQuadrilateral (halfTurn_upper pos))
    have ht : 0 < -(Real.pi * (halfTurn (oldImage φ u)).re) :=
      neg_pos.mpr (mul_neg_of_pos_of_neg Real.pi_pos s.2)
    have hlt : -(Real.pi * (halfTurn (oldImage φ u)).re) < Real.pi := by
      have h := mul_lt_mul_of_pos_left s.1 Real.pi_pos
      linarith
    have hs := Real.sin_pos_of_pos_of_lt_pi ht hlt
    rw [Real.sin_neg] at hs
    rw [finiteExponential, Complex.neg_im, expChart_im, ← mul_neg]
    exact mul_pos (Real.exp_pos _) hs
  limit := by
    change Tendsto (fun u => -expChart Real.pi (halfTurn (oldImage φ u)))
      (𝓝[upperPuncture (finiteMark a)] (finiteMark a)) (𝓝 0)
    simpa only [neg_zero] using (expChart_tendsto_zero Real.pi_pos D.finiteHeight).neg

theorem infinityCorner_rate {a : ℝ} (ha : 1 < a) (φ : NormalizedQuadrilateral a)
    (D : NormalizedEndData φ) :
    deriv (infinityCorner ha φ D).reflected 0 ≠ 0 ∧
      Tendsto (fun u => (infinityCorner ha φ D).reflected u / u)
        (𝓝[≠] (0 : ℂ)) (𝓝 (deriv (infinityCorner ha φ D).reflected 0)) := by
  simpa only [sub_zero] using (infinityCorner ha φ D).firstRate (isOpen_zeroNeighborhood a)
    (zeroNeighborhood_conj a) Complex.zero_im (zeroNeighborhood_contains ha)

theorem finiteCorner_rate {a : ℝ} (ha : 1 < a) (φ : NormalizedQuadrilateral a)
    (D : NormalizedEndData φ) :
    deriv (finiteCorner ha φ D).reflected (finiteMark a) ≠ 0 ∧
      Tendsto (fun u => (finiteCorner ha φ D).reflected u / (u - finiteMark a))
        (𝓝[≠] (finiteMark a)) (𝓝 (deriv (finiteCorner ha φ D).reflected (finiteMark a))) :=
  (finiteCorner ha φ D).firstRate isOpen_finiteNeighborhood finiteNeighborhood_conj
    (finiteMark_im a) (finiteNeighborhood_contains ha)

end KiwiLean.R400.BECuspCharts
