module

public import KiwiLean.R400.LambdaMarkedLoops

@[expose] public section

/-!
# Compare actual cusp horocycles with standard positive circles

For a high horocycle q=q₀ exp(2πit), the actual theta quotient is
q U(q) with U close to 16. Straight interpolation between U(q)
and U(q₀) stays in the right half-plane, and the image stays in
the unit disk. It yields a fixed-endpoint homotopy to the actual
positively oriented circular generator, not just a winding count.
-/

namespace KiwiLean.R400.LambdaCuspHomotopy

open Set Filter Function unitInterval UpperHalfPlane
open scoped Topology
open JacobiProduct IntervalReplay LambdaFiniteSymmetries LambdaCompactReduction
open ThetaLambdaLaw ThetaLambdaCovering LambdaMarkedLoops LambdaCuspNome
noncomputable section

def projectedStem (y : ℝ) (hy : 1 ≤ y) :
    Path baseTarget (lambdaMap (heightPoint y (zero_lt_one.trans_le hy))) :=
  (cuspStem y hy).map lambdaMap_isCoveringMap.continuous

def projectedHorocycle (y : ℝ) (hy : 0 < y) :
    Path (lambdaMap (heightPoint y hy)) (lambdaMap (heightPoint y hy)) :=
  ((cuspHorizontal y hy).map lambdaMap_isCoveringMap.continuous).cast rfl
    (lambda_moveA (heightPoint y hy)).symm

set_option backward.isDefEq.respectTransparency false in
theorem loopA_eq_lollipop (y : ℝ) (hy : 1 ≤ y) :
    loopA y hy = (projectedStem y hy).trans
      ((projectedHorocycle y (zero_lt_one.trans_le hy)).trans (projectedStem y hy).symm) := by
  unfold loopA liftLoopA projectedStem projectedHorocycle
  rw [Path.map_trans, Path.map_trans]
  rw [Path.cast_trans _ _ (show baseTarget = lambdaMap baseTau from rfl)
    (show lambdaMap (heightPoint y (zero_lt_one.trans_le hy)) = _ from rfl)
    (lambda_moveA baseTau).symm,
    Path.cast_trans _ _ (show lambdaMap (heightPoint y (zero_lt_one.trans_le hy)) = _ from rfl)
      (lambda_moveA _).symm (lambda_moveA baseTau).symm]
  rw [Path.cast_rfl_rfl]
  congr 2
  ext u
  exact congrArg Subtype.val (lambda_moveA ((cuspStem y hy).symm u))

theorem circlePunctures (z : PuncturedPlane) (small : ‖(z : ℂ)‖ < 1) (u : I) :
    (z : ℂ) * positiveTurn u ≠ 0 ∧ (z : ℂ) * positiveTurn u ≠ 1 := by
  apply And.intro (mul_ne_zero z.2.1 (Complex.exp_ne_zero _))
  intro h
  have n := congrArg norm h
  rw [norm_mul, positiveTurn_norm, norm_one, mul_one] at n
  exact (ne_of_lt small) n

def standardCircle (z : PuncturedPlane) (small : ‖(z : ℂ)‖ < 1) : Path z z where
  toFun u := ⟨(z : ℂ) * positiveTurn u, circlePunctures z small u⟩
  continuous_toFun := (continuous_const.mul positiveTurn_continuous).subtype_mk _
  source' := by apply Subtype.ext; simp [positiveTurn_zero]
  target' := by apply Subtype.ext; simp [positiveTurn_one]

def highControl (y : ℝ) (hy : 0 < y) : Prop :=
  ‖exactNome (heightPoint y hy)‖ < 1 / 17 ∧
  ∀ q : ℂ, ‖q‖ = ‖exactNome (heightPoint y hy)‖ → ‖nomeUnit q - 16‖ < 1

theorem exists_controlled_height : ∃ y : ℝ, ∃ hy : 1 ≤ y,
    highControl y (zero_lt_one.trans_le hy) := by
  have lim : Tendsto (fun y : ℝ => Real.exp (-Real.pi * y)) atTop (𝓝 0) := by
    have grow := tendsto_id.const_mul_atTop Real.pi_pos
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  have hf := nomeUnit_analyticAt_zero.continuousAt
  rw [ContinuousAt, nomeUnit_zero] at hf
  have eventual : {q : ℂ | ‖nomeUnit q - 16‖ < 1} ∈ 𝓝 (0 : ℂ) := by
    have ev := hf.eventually (Metric.ball_mem_nhds (16 : ℂ) (by norm_num : (0 : ℝ) < 1))
    change ∀ᶠ q : ℂ in 𝓝 0, ‖nomeUnit q - 16‖ < 1
    simpa only [Metric.mem_ball, dist_eq_norm] using ev
  obtain ⟨δ, hp, hδ⟩ := Metric.mem_nhds_iff.mp eventual
  have bound := (tendsto_order.mp lim).2 (min (1 / 17) δ) (lt_min (by norm_num) hp)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp bound
  let y := max Y 1
  have hy : 1 ≤ y := le_max_right _ _
  have r : ‖exactNome (heightPoint y (zero_lt_one.trans_le hy))‖ = Real.exp (-Real.pi * y) := by
    rw [norm_nome, radius]
    simp [heightPoint, Complex.mul_im]
  refine ⟨y, hy, ?_, fun q qr => ?_⟩
  · rw [r]
    exact (hY y (le_max_left _ _)).trans_le (min_le_left _ _)
  · apply hδ
    rw [Metric.mem_ball, dist_zero_right, qr, r]
    exact (hY y (le_max_left _ _)).trans_le (min_le_right _ _)

private theorem norm_unit_le {a : ℂ} (h : ‖a - 16‖ < 1) : ‖a‖ ≤ 17 := by
  have b := norm_sub_norm_le a (16 : ℂ)
  norm_num at b
  linarith

private theorem unit_re_gt {a : ℂ} (h : ‖a - 16‖ < 1) : 15 < a.re := by
  have b := (Complex.abs_re_le_norm (a - 16)).trans_lt h
  norm_num [Complex.sub_re] at b
  linarith [(abs_lt.mp b).1]

private theorem blend_bound {a b : ℂ} (ha : ‖a - 16‖ < 1) (hb : ‖b - 16‖ < 1) (s : I) :
    ‖((1 - (s : ℝ) : ℝ) : ℂ) * a + ((s : ℝ) : ℂ) * b‖ ≤ 17 := by
  have hs := s.2.1
  have hs' := sub_nonneg.mpr s.2.2
  calc
    _ ≤ ‖((1 - (s : ℝ) : ℝ) : ℂ) * a‖ + ‖((s : ℝ) : ℂ) * b‖ := norm_add_le _ _
    _ = (1 - (s : ℝ)) * ‖a‖ + (s : ℝ) * ‖b‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg hs']
    _ ≤ (1 - (s : ℝ)) * 17 + (s : ℝ) * 17 :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_unit_le ha) hs')
        (mul_le_mul_of_nonneg_left (norm_unit_le hb) hs)
    _ = _ := by ring

private theorem blend_nonzero {a b : ℂ} (ha : ‖a - 16‖ < 1) (hb : ‖b - 16‖ < 1) (s : I) :
    ((1 - (s : ℝ) : ℝ) : ℂ) * a + ((s : ℝ) : ℂ) * b ≠ 0 := by
  have h : (1 - (s : ℝ)) * 15 + (s : ℝ) * 15 ≤
      (1 - (s : ℝ)) * a.re + (s : ℝ) * b.re :=
    add_le_add (mul_le_mul_of_nonneg_left (unit_re_gt ha).le (sub_nonneg.mpr s.2.2))
      (mul_le_mul_of_nonneg_left (unit_re_gt hb).le s.2.1)
  intro eq
  have z := congrArg Complex.re eq
  simp [Complex.add_re, Complex.mul_re] at z
  linarith

theorem high_anchor_small (y : ℝ) (hy : 0 < y) (ctl : highControl y hy) :
    ‖(lambdaMap (heightPoint y hy) : ℂ)‖ < 1 := by
  let q := exactNome (heightPoint y hy)
  change ‖thetaLambda (heightPoint y hy : ℂ)‖ < 1
  rw [thetaLambda_eq_lambdaInNome, lambdaInNome, norm_mul]
  have e := norm_unit_le (ctl.2 q rfl)
  exact (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans_lt (by
    change ‖q‖ * 17 < 1
    linarith [ctl.1])

def circleInterpolation (y : ℝ) (hy : 0 < y) (p : I × I) : ℂ :=
  ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (projectedHorocycle y hy p.2 : ℂ) +
    ((p.1 : ℝ) : ℂ) * ((lambdaMap (heightPoint y hy) : ℂ) * positiveTurn p.2)

theorem circleInterpolation_avoids (y : ℝ) (hy : 0 < y) (ctl : highControl y hy) (p : I × I) :
    circleInterpolation y hy p ≠ 0 ∧ circleInterpolation y hy p ≠ 1 := by
  let q₀ := exactNome (heightPoint y hy)
  let q := exactNome (cuspHorizontal y hy p.2)
  have turn : q = q₀ * positiveTurn p.2 := nome_cuspHorizontal y hy p.2
  have sameNorm : ‖q‖ = ‖q₀‖ := by rw [turn, norm_mul, positiveTurn_norm, mul_one]
  have ua := ctl.2 q sameNorm
  have ub := ctl.2 q₀ rfl
  have factored : circleInterpolation y hy p = q₀ * positiveTurn p.2 *
      (((1 - (p.1 : ℝ) : ℝ) : ℂ) * nomeUnit q + ((p.1 : ℝ) : ℂ) * nomeUnit q₀) := by
    change ((1 - (p.1 : ℝ) : ℝ) : ℂ) * thetaLambda (cuspHorizontal y hy p.2 : ℂ) +
      ((p.1 : ℝ) : ℂ) * (thetaLambda (heightPoint y hy : ℂ) * positiveTurn p.2) = _
    rw [thetaLambda_eq_lambdaInNome, thetaLambda_eq_lambdaInNome, lambdaInNome, lambdaInNome]
    change ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (q * nomeUnit q) +
      ((p.1 : ℝ) : ℂ) * (q₀ * nomeUnit q₀ * positiveTurn p.2) = _
    have secondTerm : q₀ * nomeUnit q₀ * positiveTurn p.2 = q * nomeUnit q₀ := by
      rw [turn]
      ring
    rw [secondTerm, ← turn]
    ring
  rw [factored]
  refine ⟨mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (blend_nonzero ua ub p.1), ?_⟩
  intro one
  have normEq := congrArg norm one
  rw [norm_mul, norm_mul, positiveTurn_norm, mul_one, norm_one] at normEq
  have upper := blend_bound ua ub p.1
  have tight := (mul_le_mul_of_nonneg_left upper (norm_nonneg q₀)).trans_lt
    (show ‖q₀‖ * 17 < 1 by linarith [ctl.1])
  exact (ne_of_lt tight) normEq

theorem horocycle_homotopic_standardCircle (y : ℝ) (hy : 0 < y) (ctl : highControl y hy) :
    (projectedHorocycle y hy).Homotopic
      (standardCircle (lambdaMap (heightPoint y hy)) (high_anchor_small y hy ctl)) := by
  refine ⟨{ toFun := fun p => ⟨circleInterpolation y hy p, circleInterpolation_avoids y hy ctl p⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · apply Continuous.subtype_mk
    have hp : Continuous (fun p : I × I => (projectedHorocycle y hy p.2 : ℂ)) :=
      continuous_subtype_val.comp ((projectedHorocycle y hy).continuous.comp continuous_snd)
    have hturn : Continuous (fun p : I × I => positiveTurn p.2) :=
      positiveTurn_continuous.comp continuous_snd
    unfold circleInterpolation
    fun_prop
  · intro u
    apply Subtype.ext
    simp [circleInterpolation]
  · intro u
    apply Subtype.ext
    change circleInterpolation y hy (1, u) = (lambdaMap (heightPoint y hy) : ℂ) * positiveTurn u
    simp [circleInterpolation]
  · intro s u hu
    apply Subtype.ext
    rcases hu with eq | eq
    · have hu0 : u = 0 := eq
      subst u
      have z : (projectedHorocycle y hy 0 : ℂ) = (lambdaMap (heightPoint y hy) : ℂ) :=
        congrArg Subtype.val (projectedHorocycle y hy).source
      change circleInterpolation y hy (s, 0) = (projectedHorocycle y hy 0 : ℂ)
      simp only [circleInterpolation, z, positiveTurn_zero, mul_one, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    · have hu1 : u = 1 := eq
      subst u
      have z : (projectedHorocycle y hy 1 : ℂ) = (lambdaMap (heightPoint y hy) : ℂ) :=
        congrArg Subtype.val (projectedHorocycle y hy).target
      change circleInterpolation y hy (s, 1) = (projectedHorocycle y hy 1 : ℂ)
      simp only [circleInterpolation, z, positiveTurn_one, mul_one, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring

theorem loopA_homotopic_standardLollipop (y : ℝ) (hy : 1 ≤ y)
    (ctl : highControl y (zero_lt_one.trans_le hy)) :
    (loopA y hy).Homotopic ((projectedStem y hy).trans
      ((standardCircle (lambdaMap (heightPoint y (zero_lt_one.trans_le hy)))
        (high_anchor_small y (zero_lt_one.trans_le hy) ctl)).trans (projectedStem y hy).symm)) := by
  rw [loopA_eq_lollipop]
  exact (Path.Homotopic.refl _).hcomp
    ((horocycle_homotopic_standardCircle y (zero_lt_one.trans_le hy) ctl).hcomp (Path.Homotopic.refl _))

end
end KiwiLean.R400.LambdaCuspHomotopy
