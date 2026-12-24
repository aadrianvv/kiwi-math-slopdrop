import KiwiLean.R552.CubicLocalSlack
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Explicit integration of the low-activity derivative bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Set

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem low_activity_interval_gap_at {q D : ℕ}
    (hn : Fintype.card V = 2*q*(D+1)) (hr : G.IsRegularOfDegree (D+1))
    {W T a x : ℝ} (hW : 0 ≤ W) (hT : 0 ≤ T) (ha : 0 < a)
    (habd : (2*a)*((D:ℝ)+1) ≤ 1/6) (hx : 2*a ≤ x)
    (henergy : ∀ t : ℝ, a ≤ t → t ≤ 2*a →
      t*W/16 + T/2 ≤ gibbsMean G t (fun M => freeDegreeSquare G M + orderedFreeTriangles G M)) :
    a^4*W/80 + a^3*T/10 ≤ logDiscrepancy G q (D+1) x := by
  let d : ℝ := (D:ℝ)+1
  let b : ℝ := 2*a
  have hd : 0 < d := by dsimp [d]; positivity
  have hab : a < b := by dsimp [b]; linarith
  let F := logDiscrepancy G q (D+1)
  have hcont : ContinuousOn F (Icc a b) := fun t ht =>
    (logDiscrepancy_hasDerivAt G q (D+1) (ha.le.trans ht.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (Ioo a b) := fun t ht =>
    (logDiscrepancy_hasDerivAt G q (D+1) (ha.le.trans ht.1.le)).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hM⟩ := exists_deriv_eq_slope F hab hcont hdiff
  have htpos : 0 < t := ha.trans ht.1
  have htd : t*d ≤ 1/6 := by
    have hh := mul_le_mul_of_nonneg_right ht.2.le hd.le
    exact hh.trans habd
  obtain ⟨c,hc,hcd,hder⟩ := low_activity_discrepancy_derivative G hn hr htpos htd
  have hbase := henergy t ht.1.le ht.2.le
  have hcoeff : t^3/5 ≤ t^3/(4*(1+t*c)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have htc := mul_le_mul_of_nonneg_left hcd htpos.le
    dsimp [d] at htd
    linarith
  have hE : 0 ≤ t*W/16 + T/2 := by positivity
  have hD₁ := (mul_le_mul_of_nonneg_right hcoeff hE).trans
    ((mul_le_mul_of_nonneg_left hbase (by positivity)).trans hder)
  have hD₂ : t^2/5*(t*W/16+T/2) ≤ deriv F t := by
    apply (mul_le_mul_iff_right₀ htpos).mp
    convert hD₁ using 1
    ring
  have hta : a ≤ t := ht.1.le
  have hp : a^2 ≤ t^2 := by nlinarith
  have h₀ : a^2/5*(a*W/16+T/2) ≤ deriv F t := by
    refine (mul_le_mul (by linarith) ?_ (by positivity) (by positivity)).trans hD₂
    have hh := mul_le_mul_of_nonneg_right hta hW
    linarith
  have hline := (le_div_iff₀ (sub_pos.mpr hab)).mp (hM ▸ h₀)
  have hd₀ := logDiscrepancy_nonneg G (by omega : 0 < D+1) hn hr ha.le
  have hmon := logDiscrepancy_mono G (by omega : 0 < D+1) hn hr
    (show b ∈ Ici (0:ℝ) from ha.le.trans hab.le) (show x ∈ Ici (0:ℝ) from
      ha.le.trans (hab.le.trans hx)) hx
  have he : a^2/5*(a*W/16+T/2)*(b-a) = a^4*W/80+a^3*T/10 := by
    dsimp [b]
    ring
  rw [he] at hline
  change _ ≤ F x at hmon
  change 0 ≤ F a at hd₀
  change _ ≤ F x
  linarith

theorem low_activity_interval_gap {q D : ℕ}
    (hn : Fintype.card V = 2*q*(D+1)) (hr : G.IsRegularOfDegree (D+1))
    {W T : ℝ} (hW : 0 ≤ W) (hT : 0 ≤ T)
    (henergy : ∀ t : ℝ, 1/(12*((D:ℝ)+1)) ≤ t → t ≤ 1/(6*((D:ℝ)+1)) →
      t*W/16 + T/2 ≤ gibbsMean G t (fun M => freeDegreeSquare G M + orderedFreeTriangles G M))
    {x : ℝ} (hx : 1/(6*((D:ℝ)+1)) ≤ x) :
    (W+((D:ℝ)+1)*T)/(2400000*((D:ℝ)+1)^4) ≤ logDiscrepancy G q (D+1) x := by
  let d : ℝ := (D:ℝ)+1
  let a : ℝ := 1/(12*d)
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 2*a = 1/(6*d) := by dsimp [a]; field_simp; norm_num
  have habd : (2*a)*d ≤ 1/6 := by rw [hb]; field_simp; norm_num
  have H := low_activity_interval_gap_at G hn hr hW hT ha habd (hb.symm ▸ hx)
    (fun t ht₀ ht₁ => henergy t ht₀ (hb ▸ ht₁))
  have he : a^4*W/80 + a^3*T/10 = W/(1658880*d^4)+T/(17280*d^3) := by
    dsimp [a]
    field_simp
    ring
  have hw : W/(2400000*d^4) ≤ W/(1658880*d^4) := by
    apply div_le_div_of_nonneg_left hW (by positivity)
    nlinarith [show 0 ≤ d^4 by positivity]
  have htr : d*T/(2400000*d^4) ≤ T/(17280*d^3) := by
    have heq : d*T/(2400000*d^4) = T/(2400000*d^3) := by field_simp
    rw [heq]
    apply div_le_div_of_nonneg_left hT (by positivity)
    nlinarith [show 0 ≤ d^3 by positivity]
  rw [he] at H
  change (W+d*T)/(2400000*d^4) ≤ _
  rw [add_div]
  linarith

#print axioms low_activity_interval_gap
end KiwiLean.R552
