module

public import KiwiLean.R400.FixedUnivalentResidues
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The exact C² divided-difference bound in FIXED-COUNTS.md §5

Write each first divided difference as the average of L′ along
its segment from the common endpoint c. The corresponding points
on the two segments are t(a−b) apart. Integrating t yields exactly
the factor 1/2; no assertion about the sign of G is used here.
-/

namespace KiwiLean.R400.FixedDividedDifference

open Set Filter Metric MeasureTheory
open FixedUnivalentResidues
open scoped Topology
noncomputable section

def pointOnChord (c x : ℂ) (t : ℝ) : ℂ := c + (t:ℂ)*(x-c)

private theorem chord_unit {c x : ℂ} (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖pointOnChord c x t‖ ≤ 1 := by
  have affine : pointOnChord c x t = ((1-t:ℝ):ℂ)*c + (t:ℂ)*x := by
    rw [pointOnChord, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [affine]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  have aa := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)
  have bb := mul_le_mul_of_nonneg_left hx ht.1
  linarith

private theorem deriv_chord_continuous {L : ℂ → ℂ} (second : ∀ z : ℂ, ‖z‖ ≤ 1 →
    DifferentiableAt ℂ (deriv L) z) {c x : ℂ} (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ContinuousOn (fun t => deriv L (pointOnChord c x t)) (uIcc (0:ℝ) 1) := by
  have derivCont : ContinuousOn (deriv L) (closedBall (0:ℂ) 1) :=
    fun z hz => (second z (by simpa only [mem_closedBall, dist_zero_right] using hz)).continuousAt.continuousWithinAt
  have pointCont : Continuous (pointOnChord c x) := by unfold pointOnChord; fun_prop
  apply derivCont.comp pointCont.continuousOn
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  rw [mem_closedBall, dist_zero_right]
  exact chord_unit hc hx ht

/-- First divided difference is the average derivative along the
straight segment, valid for complex-valued L via the real FTC. -/
theorem first_divided_difference_integral {L : ℂ → ℂ}
    (holo : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ L z)
    (second : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ (deriv L) z)
    {c x : ℂ} (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) (ne : x ≠ c) :
    (L x-L c)/(x-c) = ∫ t in (0:ℝ)..1, deriv L (pointOnChord c x t) := by
  have averaged : IntervalIntegrable (fun t => deriv L (pointOnChord c x t)) volume (0:ℝ) 1 :=
    (deriv_chord_continuous second hc hx).intervalIntegrable
  have along (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v => L (pointOnChord c x v))
        ((x-c)*deriv L (pointOnChord c x t)) t := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    have line : HasDerivAt (fun z : ℂ => c + z*(x-c)) (x-c) (t:ℂ) := by
      simpa only [one_mul, id_eq] using ((hasDerivAt_id (t:ℂ)).mul_const (x-c)).const_add c
    have d := (holo _ (chord_unit hc hx ht)).hasDerivAt
    have comp := (d.comp (t:ℂ) line).comp_ofReal
    simpa only [pointOnChord, Function.comp_apply, mul_comm] using comp
  have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt along (averaged.const_mul (x-c))
  have p0 : pointOnChord c x 0 = c := by simp [pointOnChord]
  have p1 : pointOnChord c x 1 = x := by simp [pointOnChord]
  rw [p0, p1, intervalIntegral.integral_const_mul] at FTC
  apply (div_eq_iff (sub_ne_zero.mpr ne)).2
  rw [mul_comm]
  exact FTC.symm

/-- Sharp factor 1/2 in the uniform C² second divided difference
estimate on the closed unit disk. -/
theorem norm_second_divided_difference_le {L : ℂ → ℂ}
    (holo : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ L z)
    (second : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ (deriv L) z)
    {K : ℝ} (K0 : 0 ≤ K) (cap : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv (deriv L) z‖ ≤ K)
    {a b c : ℂ} (aUnit : ‖a‖ ≤ 1) (bUnit : ‖b‖ ≤ 1) (cUnit : ‖c‖ ≤ 1)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ‖secondDividedDifference L a b c‖ ≤ K/2 := by
  let k : NNReal := ⟨K,K0⟩
  have lip : LipschitzOnWith k (deriv L) (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => second z (by simpa only [mem_closedBall, dist_zero_right] using hz))
      (fun z hz => show ‖deriv (deriv L) z‖ ≤ K from cap z
        (by simpa only [mem_closedBall, dist_zero_right] using hz))
  let A := fun t : ℝ => deriv L (pointOnChord c a t)
  let B := fun t : ℝ => deriv L (pointOnChord c b t)
  have intA : IntervalIntegrable A volume 0 1 := (deriv_chord_continuous second cUnit aUnit).intervalIntegrable
  have intB : IntervalIntegrable B volume 0 1 := (deriv_chord_continuous second cUnit bUnit).intervalIntegrable
  have pointwise (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : ‖A t-B t‖ ≤ K*‖a-b‖*t := by
    have hi : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have pa : pointOnChord c a t ∈ closedBall (0:ℂ) 1 :=
      (mem_closedBall.trans (by rw [dist_zero_right])).2 (chord_unit cUnit aUnit hi)
    have pb : pointOnChord c b t ∈ closedBall (0:ℂ) 1 :=
      (mem_closedBall.trans (by rw [dist_zero_right])).2 (chord_unit cUnit bUnit hi)
    have comp := lip.dist_le_mul _ pa _ pb
    change dist (A t) (B t) ≤ K * dist (pointOnChord c a t) (pointOnChord c b t) at comp
    rw [dist_eq_norm, dist_eq_norm] at comp
    have shift : pointOnChord c a t-pointOnChord c b t = (t:ℂ)*(a-b) := by
      unfold pointOnChord
      ring
    rw [shift, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at comp
    calc
      _ ≤ K*(t*‖a-b‖) := comp
      _ = _ := by ring
  have bound : ‖∫ t in (0:ℝ)..1, A t-B t‖ ≤ (K*‖a-b‖)/2 := by
    have integr : IntervalIntegrable (fun t : ℝ => (K*‖a-b‖)*t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have v := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0:ℝ) ≤ 1)
      (Filter.Eventually.of_forall pointwise) integr
    rw [intervalIntegral.integral_const_mul, integral_id] at v
    exact v.trans_eq (by ring)
  unfold secondDividedDifference
  rw [first_divided_difference_integral holo second cUnit aUnit ac,
    first_divided_difference_integral holo second cUnit bUnit bc]
  change ‖((∫ t in (0:ℝ)..1, A t)-(∫ t in (0:ℝ)..1, B t))/(a-b)‖ ≤ K/2
  rw [← intervalIntegral.integral_sub intA intB, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ab))).2
  exact bound.trans_eq (by ring)

private theorem chord_bound_from_deriv {L : ℂ → ℂ}
    (holo : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ L z)
    (cap : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv L z‖ ≤ 13/10)
    {a b : ℂ} (aUnit : ‖a‖ ≤ 1) (bUnit : ‖b‖ ≤ 1) :
    ‖L a-L b‖ ≤ (13/10)*‖a-b‖ := by
  have lip : LipschitzOnWith (13/10) L (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => holo z (by simpa only [mem_closedBall, dist_zero_right] using hz))
      (fun z hz => show ‖deriv L z‖ ≤ (13/10:ℝ) from cap z
        (by simpa only [mem_closedBall, dist_zero_right] using hz))
  have ha : a ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using aUnit
  have hb : b ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using bUnit
  have v := lip.dist_le_mul a ha b hb
  change dist (L a) (L b) ≤ (13/10:ℝ)*dist a b at v
  simpa only [dist_eq_norm] using v

/-- The source's exact upper bound ≤0.07 on G at the actual residue
argument, from the full analytic bounds (6). A strictly larger
real-part lower bound for G on the 1.30 disk would contradict it. -/
theorem G_norm_le_of_residues_and_case6 {L : ℂ → ℂ} {a b c : ℂ} (res : Residues L a b c)
    (aUnit : ‖a‖ ≤ 1) (bUnit : ‖b‖ ≤ 1) (cUnit : ‖c‖ ≤ 1)
    (holo : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ L z)
    (second : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ (deriv L) z)
    (firstCap : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv L z‖ ≤ 13/10)
    (secondCap : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv (deriv L) z‖/2 ≤ 7/100) :
    ‖comparisonG (-(halfLogDifference L b c)*Complex.I)‖ ≤ 7/100 := by
  obtain ⟨ab, ac, bc⟩ := residues_distinct res
  have exactIdentity := normalized_divided_difference_eq_G_of_case6 res aUnit bUnit cUnit
    (chord_bound_from_deriv holo firstCap aUnit bUnit)
    (chord_bound_from_deriv holo firstCap aUnit cUnit)
    (chord_bound_from_deriv holo firstCap bUnit cUnit)
  have cap (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖deriv (deriv L) z‖ ≤ 7/50 := by
    linarith [secondCap z hz]
  have divided := norm_second_divided_difference_le holo second (by norm_num) cap
    aUnit bUnit cUnit ab ac bc
  have hsmall : ‖halfChord b c‖ ≤ 1 := by
    have diameter := norm_sub_le b c
    rw [halfChord, norm_div]
    norm_num
    linarith
  rw [← exactIdentity, norm_mul, norm_pow]
  calc
    _ ≤ (1:ℝ)^2 * ((7/50)/2) := by gcongr
    _ = _ := by norm_num

end
end KiwiLean.R400.FixedDividedDifference
