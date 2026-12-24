import KiwiLean.R400.BECuspCharts
import KiwiLean.R400.LambdaCuspNome
import KiwiLean.R400.ThetaSlitBridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two exact BE upper cusp rates

At the infinite cusp the nome is the square of the width-two chart.
At the finite cusp the modular inversion maps it to the zero cusp;
the sign of the reflected width-one chart cancels the inversion sign.
The actual nome unit is analytic at zero and equals 16 there.
-/

set_option autoImplicit false

open Complex Filter Function Set
open scoped ComplexConjugate Topology

namespace KiwiLean.R400.BECuspRates

open BECuspCharts ReflectedSlit RealSeamReflection
open ThetaSlitBridge ThetaLambdaLaw LambdaCuspNome IntervalReplay

private theorem corner_upper {U : Set ℂ} {c u : ℂ} (D : UpperCorner U c)
    (hup : 0 ≤ u.im) (hne : u ≠ c) : D.reflected u = D.raw u := by
  rw [UpperCorner.reflected, reflectReal_eq_of_nonneg hup, UpperCorner.filled, update_of_ne hne]

private theorem corner_lower {U : Set ℂ} {c u : ℂ} (D : UpperCorner U c)
    (hdown : u.im < 0) : D.reflected u = conj (D.reflected (conj u)) := by
  have pos : 0 ≤ (conj u).im := by simpa only [Complex.conj_im, neg_nonneg] using hdown.le
  change reflectReal D.filled u = conj (reflectReal D.filled (conj u))
  rw [reflectReal_eq_of_neg hdown, reflectReal_eq_of_nonneg pos]

private theorem reciprocal_upper {a : ℝ} (φ : NormalizedQuadrilateral a)
    {u : ℂ} (hu : 0 ≤ u.im) :
    reciprocalMap thetaUpperModularData φ u = thetaLambda (oldImage φ u) := by
  rw [reciprocalMap, Function.comp_apply, exteriorMap,
    reflectReal_eq_of_nonneg (by rw [halfTurn_im]; exact div_nonneg hu (Complex.normSq_nonneg _))]
  rfl

private theorem halfTurn_conj (u : ℂ) : halfTurn (conj u) = conj (halfTurn u) := by
  simp [halfTurn, map_inv₀]

private theorem reciprocal_lower {a : ℝ} (φ : NormalizedQuadrilateral a)
    {u : ℂ} (hu : u.im < 0) :
    reciprocalMap thetaUpperModularData φ u = conj (reciprocalMap thetaUpperModularData φ (conj u)) := by
  have un : u ≠ 0 := fun e => by simp [e] at hu
  have neg : (halfTurn u).im < 0 := by
    rw [halfTurn_im]
    exact div_neg_of_neg_of_pos hu (Complex.normSq_pos.mpr un)
  change reflectReal (unreflected thetaUpperModularData φ) (halfTurn u) =
    conj (reflectReal (unreflected thetaUpperModularData φ) (halfTurn (conj u)))
  rw [reflectReal_eq_of_neg neg, halfTurn_conj,
    reflectReal_eq_of_nonneg (by simpa only [Complex.conj_im, neg_nonneg] using neg.le)]

theorem infinity_nome_eq_square {a : ℝ} (φ : NormalizedQuadrilateral a) (u : ℂ) :
    exactNome (oldImage φ u) = infinityExponential φ u ^ 2 := by
  rw [exactNome, infinityExponential, expChart, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem finite_nome_eq_neg_chart {a : ℝ} (φ : NormalizedQuadrilateral a) (u : ℂ) :
    exactNome (halfTurn (oldImage φ u)) = -finiteExponential φ u := by
  simp only [exactNome, finiteExponential, expChart, neg_neg]
  congr 1
  ring

/-- The same analytic nome unit on the upper side and its conjugate on
the lower side, matching the reflected chart. Since its limit 16 is
real, both local versions converge to the same coefficient. -/
noncomputable def gluedUnit (q : ℂ → ℂ) (u : ℂ) : ℂ :=
  if 0 ≤ u.im then nomeUnit (q u) else conj (nomeUnit (conj (q u)))

private theorem gluedUnit_tendsto {q : ℂ → ℂ} {l : Filter ℂ}
    (hq : Tendsto q l (𝓝 0)) : Tendsto (gluedUnit q) l (𝓝 16) := by
  have hn := nomeUnit_analyticAt_zero.continuousAt.tendsto
  rw [nomeUnit_zero] at hn
  have hconj : Tendsto (fun u => conj (q u)) l (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using (Complex.continuous_conj.tendsto 0).comp hq
  have hneg : Tendsto (fun u => conj (nomeUnit (conj (q u)))) l (𝓝 16) := by
    simpa only [map_ofNat, Function.comp_def] using (Complex.continuous_conj.tendsto 16).comp (hn.comp hconj)
  exact (hn.comp hq).if' hneg

private theorem rate_from_factor {f v q : ℂ → ℂ} {c y d : ℂ} {m : ℕ}
    (hRate : Tendsto (fun u => v u / (u-c)) (𝓝[≠] c) (𝓝 d))
    (hQ : Tendsto q (𝓝[≠] c) (𝓝 0))
    (factor : ∀ᶠ u in 𝓝[≠] c, f u-y = v u^m * gluedUnit q u) :
    Tendsto (fun u => (f u-y)/(u-c)^m) (𝓝[≠] c) (𝓝 (d^m*16)) := by
  have h := (hRate.pow m).mul (gluedUnit_tendsto hQ)
  apply h.congr'
  filter_upwards [factor] with u hu
  rw [div_pow, hu]
  ring

private theorem infinity_factor {a : ℝ} (ha : 1 < a) {φ : NormalizedQuadrilateral a}
    (D : NormalizedEndData φ) {u : ℂ} (hne : u ≠ 0) :
    let V := (infinityCorner ha φ D).reflected
    reciprocalMap thetaUpperModularData φ u =
      V u ^ 2 * gluedUnit (fun w => V w ^ 2) u := by
  let E := infinityCorner ha φ D
  let V := E.reflected
  change reciprocalMap thetaUpperModularData φ u = V u ^ 2 * gluedUnit (fun w => V w ^ 2) u
  have upper (w : ℂ) (hp : 0 ≤ w.im) (hn : w ≠ 0) :
      reciprocalMap thetaUpperModularData φ w = V w^2 * nomeUnit (V w^2) := by
    have he : V w = infinityExponential φ w := corner_upper E hp hn
    rw [reciprocal_upper φ hp, thetaLambda_eq_lambdaInNome, infinity_nome_eq_square,
      lambdaInNome, he]
  by_cases hp : 0 ≤ u.im
  · simpa [gluedUnit, hp] using upper u hp hne
  · have hn : u.im < 0 := lt_of_not_ge hp
    have hConj : 0 ≤ (conj u).im := by simpa only [Complex.conj_im, neg_nonneg] using hn.le
    have hCne : conj u ≠ 0 := fun e => hne (by simpa using congrArg conj e)
    have hv : V u = conj (V (conj u)) := corner_lower E hn
    have hv' : conj (V u) = V (conj u) := by rw [hv, Complex.conj_conj]
    rw [reciprocal_lower φ hn, upper _ hConj hCne]
    simp only [gluedUnit, ite_eq_right hp, map_mul, map_pow, hv', ← hv]

private theorem finite_factor {a : ℝ} (ha : 1 < a) {φ : NormalizedQuadrilateral a}
    (D : NormalizedEndData φ) {u : ℂ} (hU : u ∈ finiteNeighborhood) (hne : u ≠ finiteMark a) :
    let V := (finiteCorner ha φ D).reflected
    reciprocalMap thetaUpperModularData φ u - 1 = V u * gluedUnit (fun w => -V w) u := by
  let E := finiteCorner ha φ D
  let V := E.reflected
  change reciprocalMap thetaUpperModularData φ u - 1 = V u * gluedUnit (fun w => -V w) u
  have upper (w : ℂ) (hw : w ∈ finiteNeighborhood) (hp : 0 ≤ w.im) (hn : w ≠ finiteMark a) :
      reciprocalMap thetaUpperModularData φ w - 1 = V w * nomeUnit (-V w) := by
    have he : V w = finiteExponential φ w := corner_upper E hp hn
    have H := upper_chart_image φ (finiteNeighborhood_in_doubleSlit hw) (finiteNeighborhood_ne_zero hw) hn hp
    have inversion := thetaUpperModularData.inversion _ H
    change thetaLambda (halfTurn (oldImage φ w)) = 1 - thetaLambda (oldImage φ w) at inversion
    have diff : thetaLambda (oldImage φ w) - 1 = -thetaLambda (halfTurn (oldImage φ w)) := by
      rw [inversion]
      ring
    rw [reciprocal_upper φ hp, diff, thetaLambda_eq_lambdaInNome, finite_nome_eq_neg_chart,
      lambdaInNome, he, neg_mul, neg_neg]
  by_cases hp : 0 ≤ u.im
  · simpa [gluedUnit, hp] using upper u hU hp hne
  · have hn : u.im < 0 := lt_of_not_ge hp
    have hConj : 0 ≤ (conj u).im := by simpa only [Complex.conj_im, neg_nonneg] using hn.le
    have hCne : conj u ≠ finiteMark a := by
      intro e
      have H : (conj u).im = 0 := by rw [e, finiteMark_im]
      simp only [Complex.conj_im, neg_eq_zero] at H
      exact hn.ne H
    have hv : V u = conj (V (conj u)) := corner_lower E hn
    have hv' : conj (V u) = V (conj u) := by rw [hv, Complex.conj_conj]
    calc
      _ = conj (reciprocalMap thetaUpperModularData φ (conj u) - 1) := by
        rw [reciprocal_lower φ hn, map_sub, map_one]
      _ = _ := by
        rw [upper _ (finiteNeighborhood_conj hU) hConj hCne]
        simp only [gluedUnit, ite_eq_right hp, map_mul, map_neg, hv', ← hv]

/-- Exact nonzero quadratic cusp coefficient at the regular origin. -/
theorem infinity_lambda_rate {a : ℝ} (ha : 1 < a) {φ : NormalizedQuadrilateral a}
    (D : NormalizedEndData φ) :
    let d := deriv (infinityCorner ha φ D).reflected 0
    d^2 * 16 ≠ 0 ∧ Tendsto (fun u => reciprocalMap thetaUpperModularData φ u / u^2)
      (𝓝[≠] (0 : ℂ)) (𝓝 (d^2*16)) := by
  let E := infinityCorner ha φ D
  let V := E.reflected
  have hR := infinityCorner_rate ha φ D
  have analytic := E.analytic (isOpen_zeroNeighborhood a) (zeroNeighborhood_conj a)
    Complex.zero_im 0 (zeroNeighborhood_contains ha)
  have hV : Tendsto V (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [E.zero Complex.zero_im] using analytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hQ : Tendsto (fun u => (V u)^2) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hV.pow 2
  have f : ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      reciprocalMap thetaUpperModularData φ u - 0 = V u ^ 2 * gluedUnit (fun w => V w^2) u := by
    have near : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ 0 := self_mem_nhdsWithin
    exact near.mono fun u hu => by simpa only [sub_zero] using infinity_factor ha D (u := u) hu
  refine ⟨mul_ne_zero (pow_ne_zero _ hR.1) (by norm_num), ?_⟩
  simpa only [sub_zero] using rate_from_factor
    (by simpa only [sub_zero] using hR.2) hQ f

/-- Exact nonzero first-order cusp coefficient at 1/a. -/
theorem finite_lambda_rate {a : ℝ} (ha : 1 < a) {φ : NormalizedQuadrilateral a}
    (D : NormalizedEndData φ) :
    let d := deriv (finiteCorner ha φ D).reflected (finiteMark a)
    d * 16 ≠ 0 ∧
      Tendsto (fun u => (reciprocalMap thetaUpperModularData φ u - 1) / (u - finiteMark a))
        (𝓝[≠] (finiteMark a)) (𝓝 (d*16)) := by
  let E := finiteCorner ha φ D
  let V := E.reflected
  have hR := finiteCorner_rate ha φ D
  have analytic := E.analytic isOpen_finiteNeighborhood finiteNeighborhood_conj (finiteMark_im a)
    (finiteMark a) (finiteNeighborhood_contains ha)
  have hV : Tendsto V (𝓝[≠] (finiteMark a)) (𝓝 0) := by
    simpa only [E.zero (finiteMark_im a)] using
      analytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hQ : Tendsto (fun u => -V u) (𝓝[≠] (finiteMark a)) (𝓝 0) := by simpa only [neg_zero] using hV.neg
  have f : ∀ᶠ u in 𝓝[≠] (finiteMark a),
      reciprocalMap thetaUpperModularData φ u - 1 =
        V u ^ 1 * gluedUnit (fun w => -V w) u := by
    have near := (isOpen_finiteNeighborhood.eventually_mem (finiteNeighborhood_contains ha)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (finiteMark a) ≤ 𝓝 (finiteMark a))
    filter_upwards [near, (self_mem_nhdsWithin :
      ∀ᶠ u in 𝓝[≠] (finiteMark a), u ∈ ({finiteMark a} : Set ℂ)ᶜ)] with u hu hne
    simpa only [pow_one] using finite_factor ha D hu hne
  refine ⟨mul_ne_zero hR.1 (by norm_num), ?_⟩
  simpa only [pow_one] using rate_from_factor hR.2 hQ f

/-- Both genuine cusp limits supplied by the reflected corner construction,
to the earlier endpoint at the exact normalized BE parameter. -/
noncomputable def cuspLimits_of_normalized_ends {a : ℝ} (ha : 1 < a)
    (φ : NormalizedQuadrilateral a) (D : NormalizedEndData φ) :
    CuspLimits thetaUpperModularData φ where
  zeroCoeff := deriv (infinityCorner ha φ D).reflected 0 ^ 2 * 16
  oneCoeff := deriv (finiteCorner ha φ D).reflected (finiteMark a) * 16
  zeroCoeff_ne := (infinity_lambda_rate ha D).1
  oneCoeff_ne := (finite_lambda_rate ha D).1
  zeroLimit := (infinity_lambda_rate ha D).2
  oneLimit := by
    rw [UpperExtremal.positiveMark_coveringParameter ha]
    exact (finite_lambda_rate ha D).2

/-- No lambda or cusp-asymptotic hypothesis remains. Existence of the
normalized quadrilateral and its qualitative end data are still inputs. -/
theorem exists_BE_witness_of_normalized_ends {a : ℝ} (ha : 1 < a)
    (φ : NormalizedQuadrilateral a) (D : NormalizedEndData φ) :
    let μ := UpperExtremal.coveringParameter a
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h UpperExtremal.unitDisk ∧
      (∀ z ∈ UpperExtremal.unitDisk, h z = 0 ↔ z = -(μ : ℂ)) ∧
      (∀ z ∈ UpperExtremal.unitDisk, h z = 1 ↔ z = (μ : ℂ)) ∧
      analyticOrderAt h (-(μ : ℂ)) = 2 ∧
      analyticOrderAt (fun z => h z - 1) (μ : ℂ) = 1 ∧ UpperExtremal.markedRadius h = μ :=
  exists_BE_holomorphic_witness ha φ (cuspLimits_of_normalized_ends ha φ D)

end KiwiLean.R400.BECuspRates
