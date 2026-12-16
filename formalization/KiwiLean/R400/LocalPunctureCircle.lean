import KiwiLean.R400.MarkedWordWinding
import Mathlib.Analysis.Analytic.Order

/-!
# R400: local analytic order gives a genuine puncture loop

Near a zero of order m, freeze the analytic nonzero factor at the
center by straight interpolation. On every sufficiently small
positive circle the whole homotopy stays strictly inside the
unit disk and never meets zero. The final loop is exactly a
nonzero constant times the m-th power of the positive unit turn.
-/

namespace KiwiLean.R400.LocalPunctureCircle

open Complex Set Filter Metric unitInterval
open LambdaMarkedLoops LambdaCompactReduction LoopLogIncrement MarkedWordWinding
open scoped Topology

noncomputable section

/-- One positive circuit around the actual marked point. -/
def sourceCircle (a : ℂ) (r : ℝ) (u : I) : ℂ :=
  a + (r : ℂ) * positiveTurn u

theorem sourceCircle_continuous (a : ℂ) (r : ℝ) : Continuous (sourceCircle a r) :=
  continuous_const.add (continuous_const.mul positiveTurn_continuous)

theorem sourceCircle_closed (a : ℂ) (r : ℝ) : sourceCircle a r 0 = sourceCircle a r 1 := by
  rw [sourceCircle, sourceCircle, positiveTurn_zero, positiveTurn_one]

theorem sourceCircle_dist {a : ℂ} {r : ℝ} (nonnegative : 0 ≤ r) (u : I) :
    dist (sourceCircle a r u) a = r := by
  rw [dist_eq_norm, sourceCircle, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg nonnegative, positiveTurn_norm, mul_one]

/-- Evaluate a continuous family of closed loops with its actual moving basepoint. -/
def squareLoop {X : Type*} [TopologicalSpace X] (H : C(I × I, X))
    (closed : ∀ s, H (s, 0) = H (s, 1)) (s : I) : Path (H (s, 0)) (H (s, 0)) where
  toFun t := H (s, t)
  continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := (closed s).symm

/-- Both the exact order and the entire local free homotopy are recorded.
Nothing is asserted about the image outside the small source circle. -/
structure LocalZeroCircle (f : ℂ → ℂ) (a : ℂ) (m : ℕ) (r : ℝ) where
  sourceBase : PuncturedPlane
  modelBase : PuncturedPlane
  actual : Path sourceBase sourceBase
  model : Path modelBase modelBase
  coefficient : ℂ
  coefficient_ne_zero : coefficient ≠ 0
  homotopy : ClosedLoopHomotopy actual model
  reads_actual : ∀ u, (actual u : ℂ) = f (sourceCircle a r u)
  reads_model : ∀ u, (model u : ℂ) = coefficient * positiveTurn u ^ m
  small_square : ∀ s u, ‖(homotopy (s, u) : ℂ)‖ < 1

theorem LocalZeroCircle.small_actual {f : ℂ → ℂ} {a : ℂ} {m : ℕ} {r : ℝ}
    (D : LocalZeroCircle f a m r) (u : I) : ‖(D.actual u : ℂ)‖ < 1 := by
  have h := D.small_square 0 u
  rwa [D.homotopy.apply_zero] at h

theorem LocalZeroCircle.small_model {f : ℂ → ℂ} {a : ℂ} {m : ℕ} {r : ℝ}
    (D : LocalZeroCircle f a m r) (u : I) : ‖(D.model u : ℂ)‖ < 1 := by
  have h := D.small_square 1 u
  rwa [D.homotopy.apply_one] at h

theorem LocalZeroCircle.model_zero_turns {f : ℂ → ℂ} {a : ℂ} {m : ℕ} {r : ℝ}
    (D : LocalZeroCircle f a m r) :
    HasLogIncrement (fun u => (D.model u : ℂ)) (m : ℤ) := by
  have power : HasLogIncrement (fun u => positiveTurn u ^ m) (m : ℤ) := by
    simpa only [zpow_natCast, mul_one] using logIncrement_zpow positiveTurn_logIncrement (m : ℤ)
  have scaled : HasLogIncrement (fun u => D.coefficient * positiveTurn u ^ m) (m : ℤ) := by
    simpa only [zero_add] using logIncrement_mul (logIncrement_constant D.coefficient_ne_zero) power
  exact hasLogIncrement_congr scaled fun u => (D.reads_model u).symm

theorem LocalZeroCircle.exact_turns {f : ℂ → ℂ} {a : ℂ} {m : ℕ} {r : ℝ}
    (D : LocalZeroCircle f a m r) : PuncturedLogCounts D.actual (m : ℤ) 0 := by
  let opposite : C(I, ℂ) := ⟨fun u => 1 - (D.model u : ℂ),
    continuous_const.sub (continuous_subtype_val.comp D.model.continuous)⟩
  have closed : opposite 1 = opposite 0 :=
    congrArg (fun z : PuncturedPlane => 1 - (z : ℂ)) (D.model.target.trans D.model.source.symm)
  have right (u : I) : 0 < (opposite u).re := by
    change 0 < (1 - (D.model u : ℂ)).re
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (D.small_model u))
  exact puncturedLogCounts_of_free_homotopy D.homotopy.symm
    ⟨D.model_zero_turns, logIncrement_zero_of_re_pos opposite closed right⟩

private def blend (s : I) (z c : ℂ) : ℂ :=
  ((1 - (s : ℝ) : ℝ) : ℂ) * z + ((s : ℝ) : ℂ) * c

private theorem blend_ne_and_small {z c : ℂ}
    (close : ‖z-c‖ < ‖c‖) (s : I) :
    blend s z c ≠ 0 ∧ ‖blend s z c‖ ≤ 2 * ‖c‖ := by
  have diff : blend s z c - c = ((1 - (s : ℝ) : ℝ) : ℂ) * (z-c) := by
    simp only [blend, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have normDiff : ‖blend s z c - c‖ < ‖c‖ := by
    rw [diff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [s.2.1])).trans_lt close
  refine ⟨?_, ?_⟩
  · intro zero
    rw [zero, zero_sub, norm_neg] at normDiff
    exact (lt_irrefl _) normDiff
  · linarith only [norm_sub_norm_le (blend s z c) c, normDiff]

/-- The deformation exists at every sufficiently small radius, so two
different marks may subsequently use prescribed disjoint little circles. -/
theorem analytic_order_local_zero_circle {f : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (analytic : AnalyticAt ℂ f a) (positive : 0 < m)
    (order : analyticOrderAt f a = (m : ℕ∞)) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ r : ℝ, 0 < r → r < eps → Nonempty (LocalZeroCircle f a m r) := by
  obtain ⟨g, gAnalytic, gNe, factors⟩ := analytic.analyticOrderAt_eq_natCast.mp order
  let center := g a
  have capPos : 0 < 1 + 2 * ‖center‖ := by positivity
  have nearby : ∀ᶠ z in 𝓝 a, ‖g z - center‖ < ‖center‖ := by
    have ball := gAnalytic.continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds center (norm_pos_iff.mpr gNe))
    simpa only [Metric.mem_ball, dist_eq_norm] using ball
  have allNear := factors.and (nearby.and gAnalytic.eventually_analyticAt)
  obtain ⟨δ, δpos, onBall⟩ := Metric.mem_nhds_iff.mp allNear
  let eps := min δ (min 1 (1 / (1 + 2 * ‖center‖)))
  refine ⟨eps, lt_min δpos (lt_min zero_lt_one (one_div_pos.mpr capPos)), ?_⟩
  intro r rPos rSmall
  have rδ := rSmall.trans_le (min_le_left _ _ : eps ≤ δ)
  have rOne : r < 1 := rSmall.trans_le ((min_le_right _ _ : eps ≤ _).trans (min_le_left _ _))
  have rCap : r < 1 / (1+2*‖center‖) :=
    rSmall.trans_le ((min_le_right _ _ : eps ≤ _).trans (min_le_right _ _))
  have tight : r * (2 * ‖center‖) < 1 := by
    have bound := (lt_div_iff₀ capPos).mp rCap
    linarith only [bound, rPos]
  let c := sourceCircle a r
  have inBall (u : I) : c u ∈ ball a δ := by
    rwa [Metric.mem_ball, sourceCircle_dist rPos.le]
  have nearFactor (u : I) : f (c u) = ((r : ℂ) * positiveTurn u) ^ m * g (c u) := by
    have h := (onBall (inBall u)).1
    change f (c u) = (c u - a) ^ m * g (c u) at h
    simpa only [c, sourceCircle, add_sub_cancel_left] using h
  have close (u : I) : ‖g (c u) - center‖ < ‖center‖ := (onBall (inBall u)).2.1
  have contG : Continuous (fun u => g (c u)) := continuous_iff_continuousAt.mpr fun u =>
    ((onBall (inBall u)).2.2.continuousAt).comp (sourceCircle_continuous a r).continuousAt
  let V := fun p : I × I =>
    ((r : ℂ) * positiveTurn p.2) ^ m * blend p.1 (g (c p.2)) center
  have bounds (p : I × I) : V p ≠ 0 ∧ ‖V p‖ < 1 := by
    obtain ⟨nz, bounded⟩ := blend_ne_and_small (close p.2) p.1
    refine ⟨mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr rPos.ne')
      (Complex.exp_ne_zero _))) nz, ?_⟩
    change ‖((r : ℂ) * positiveTurn p.2) ^ m * blend p.1 (g (c p.2)) center‖ < 1
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rPos,
      positiveTurn_norm, mul_one]
    calc
      _ ≤ r ^ m * (2 * ‖center‖) := mul_le_mul_of_nonneg_left bounded (pow_nonneg rPos.le m)
      _ ≤ r * (2 * ‖center‖) := mul_le_mul_of_nonneg_right
        (pow_le_of_le_one rPos.le rOne.le positive.ne') (by positivity)
      _ < 1 := tight
  have avoids (p : I × I) : V p ≠ 0 ∧ V p ≠ 1 :=
    ⟨(bounds p).1, fun one => (lt_irrefl (1 : ℝ)) (by simpa only [one, norm_one] using (bounds p).2)⟩
  let H : C(I × I, PuncturedPlane) := ⟨fun p => ⟨V p, avoids p⟩, ?_⟩
  · have atOne : ∀ u, (H (1, u) : ℂ) = ((r : ℂ)^m * center) * positiveTurn u ^ m := by
      intro u
      change ((r : ℂ) * positiveTurn u)^m * blend 1 (g (c u)) center = _
      rw [show blend (1 : I) (g (c u)) center = center by simp [blend], mul_pow]
      ring
    have atZero : ∀ u, (H (0, u) : ℂ) = f (c u) := by
      intro u
      change ((r : ℂ) * positiveTurn u)^m * blend 0 (g (c u)) center = _
      rw [show blend (0 : I) (g (c u)) center = g (c u) by simp [blend]]
      exact (nearFactor u).symm
    have closed : ∀ s, H (s, 0) = H (s, 1) := by
      intro s
      apply Subtype.ext
      change ((r : ℂ) * positiveTurn 0)^m * blend s (g (c 0)) center =
        ((r : ℂ) * positiveTurn 1)^m * blend s (g (c 1)) center
      rw [positiveTurn_zero, positiveTurn_one, show c 0 = c 1 from sourceCircle_closed a r]
    let p := squareLoop H closed 0
    let q := squareLoop H closed 1
    let norming : ClosedLoopHomotopy p q :=
      closedLoopHomotopyFromSquare H (fun _ => rfl) (fun _ => rfl) closed
    exact ⟨⟨_, _, p, q, (r : ℂ)^m * center,
      mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr rPos.ne')) gNe,
      norming, atZero, atOne, fun s u => (bounds (s,u)).2⟩⟩
  · apply Continuous.subtype_mk
    have ht : Continuous (fun p : I × I => positiveTurn p.2) :=
      positiveTurn_continuous.comp continuous_snd
    have hG : Continuous (fun p : I × I => g (c p.2)) := contG.comp continuous_snd
    have hs : Continuous (fun p : I × I => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have left : Continuous (fun p : I × I => ((1 - (p.1 : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub hs)
    have right : Continuous (fun p : I × I => ((p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp hs
    exact ((continuous_const.mul ht).pow m).mul
      ((left.mul hG).add (right.mul continuous_const))

end
end KiwiLean.R400.LocalPunctureCircle
