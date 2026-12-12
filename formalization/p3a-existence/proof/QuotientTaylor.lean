import FormalQuotientRadius
import Mathlib.Analysis.Complex.CauchyIntegral
namespace KiwiLean.P3a
open PowerSeries Filter
open scoped BigOperators NNReal ENNReal

noncomputable def scalarSeries (B : PowerSeries ℤ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => ((PowerSeries.coeff n B : ℤ) : ℂ))

theorem scalarSeries_sum (B : PowerSeries ℤ) : (scalarSeries B).sum = evalAbsSeries B := by
  funext z
  change FormalMultilinearSeries.ofScalarsSum (fun n => ((PowerSeries.coeff n B : ℤ) : ℂ)) z = _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  exact tsum_congr fun n => by simp [evalTerm,smul_eq_mul]

/-- The integral formal quotient gives the actual Taylor series of the
zero-free analytic quotient on every strictly smaller disk. -/
theorem analytic_quotient_has_integral_series (A : Set ℕ) (U : Polynomial ℤ) (B : PowerSeries ℤ)
    (H : ℂ → ℂ) (hU : U.coeff 0 = 1) (hB : PowerSeries.constantCoeff B = 1)
    (hBprod : characteristicSeries A = (U : PowerSeries ℤ)*B)
    (hH : ∀ z, ‖z‖<1 → AnalyticAt ℂ H z ∧
      evalAbsSeries (characteristicSeries A) z = U.eval₂ (algebraMap ℤ ℂ) z * H z) :
    ∀ r : ℝ≥0, 0 < r → (r : ℝ) < 1 → HasFPowerSeriesOnBall H (scalarSeries B) 0 r := by
  obtain ⟨M,hM,hbound⟩ := characteristic_quotient_coeff_bound A U B hU hB hBprod
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let rr : ℝ≥0 := ⟨1/M, by positivity⟩
  have rr0 : 0 < rr := by exact div_pos zero_lt_one hM0
  have radius : (rr : ENNReal) ≤ (scalarSeries B).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound (scalarSeries B) 1 ?_
    intro n
    rw [scalarSeries, FormalMultilinearSeries.ofScalars_norm]
    have H := mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg rr.2 n)
    have he : M*(rr:ℝ)=1 := by change M*(1/M)=1; field_simp
    apply H.trans_eq
    rw [← mul_pow]
    exact (congrArg (fun x : ℝ => x ^ n) he).trans (one_pow n)
  have han := (scalarSeries B).hasFPowerSeriesOnBall (show 0 < (scalarSeries B).radius from
    (ENNReal.coe_pos.mpr rr0).trans_le radius)
  rw [scalarSeries_sum] at han
  have heq : evalAbsSeries B =ᶠ[nhds 0] H := by
    let V := U.map (algebraMap ℤ ℂ)
    have hV0 : V.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hU,map_one]
      exact one_ne_zero
    have hVnz : ∀ᶠ z in nhds (0:ℂ), V.eval z ≠ 0 := V.continuous.continuousAt.eventually_ne hV0
    have hball : Metric.ball (0:ℂ) (min 1 (1/M)) ∈ nhds (0:ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min zero_lt_one (div_pos zero_lt_one hM0)))
    filter_upwards [hVnz,hball] with z hVz hz
    rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at hz
    have hsum : Summable (fun n => ‖evalTerm B z n‖) := by
      have hh := summable_geometric_of_lt_one (mul_nonneg hM0.le (norm_nonneg z))
        ((lt_div_iff₀' hM0).mp hz.2)
      refine hh.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [evalTerm,norm_mul,norm_pow,mul_pow]
      exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)
    have hep := (evalAbsSeries_mul (U : PowerSeries ℤ) B z (evalAbsSeries_poly U z).1 hsum).2
    rw [← hBprod, (evalAbsSeries_poly U z).2] at hep
    have H := hep.symm.trans (hH z hz.1).2
    change (U.map (algebraMap ℤ ℂ)).eval z ≠ 0 at hVz
    rw [Polynomial.eval_map, show algebraMap ℤ ℂ = Int.castRingHom ℂ from Subsingleton.elim _ _] at hVz
    exact mul_left_cancel₀ hVz H
  obtain ⟨ρ,hρ⟩ := han.hasFPowerSeriesAt.congr heq
  intro r hr hr1
  have hd : DifferentiableOn ℂ H (Metric.closedBall 0 (r : ℝ)) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact ((hH z (hz.trans_lt hr1)).1.differentiableAt.differentiableWithinAt)
  exact hρ.exchange_radius (hd.hasFPowerSeriesOnBall hr)

theorem analytic_quotient_eval_integral_series (A : Set ℕ) (U : Polynomial ℤ)
    (B : PowerSeries ℤ) (H : ℂ → ℂ) (hU : U.coeff 0 = 1) (hB : PowerSeries.constantCoeff B = 1)
    (hBprod : characteristicSeries A = (U : PowerSeries ℤ)*B)
    (hH : ∀ z, ‖z‖<1 → AnalyticAt ℂ H z ∧
      evalAbsSeries (characteristicSeries A) z = U.eval₂ (algebraMap ℤ ℂ) z * H z) :
    ∀ z, ‖z‖ < 1 → Summable (fun n => ‖evalTerm B z n‖) ∧ H z = evalAbsSeries B z := by
  intro z hz
  let r : ℝ≥0 := ⟨(1+‖z‖)/2, by positivity⟩
  have hr0 : 0 < r := by
    change 0 < (1+‖z‖)/2
    positivity
  have hr1 : (r:ℝ)<1 := by change (1+‖z‖)/2 < 1; linarith
  have hzr : ‖z‖ < (r:ℝ) := by change ‖z‖ < (1+‖z‖)/2; linarith
  have hb := analytic_quotient_has_integral_series A U B H hU hB hBprod hH r hr0 hr1
  have hmem : z ∈ Metric.eball (0:ℂ) (r : ENNReal) := by
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
    exact hzr
  have hsum := hb.hasSum hmem
  simp only [zero_add] at hsum
  have heval (n : ℕ) : (scalarSeries B) n (fun _ => z) = evalTerm B z n := by
    rw [scalarSeries, FormalMultilinearSeries.ofScalars_apply_eq,evalTerm,smul_eq_mul]
  have hs : Summable (fun n => ‖(scalarSeries B) n‖ * ‖z‖^n) := by
    apply (scalarSeries B).summable_norm_mul_pow (r:=‖z‖₊)
    exact (by exact_mod_cast hzr : (‖z‖₊ : ENNReal) < r).trans_le hb.r_le
  refine ⟨?_,?_⟩
  · have hh (n : ℕ) : ‖evalTerm B z n‖ = ‖(scalarSeries B) n‖ * ‖z‖^n := by
      rw [evalTerm,norm_mul,norm_pow,scalarSeries, FormalMultilinearSeries.ofScalars_norm]
    simpa only [hh] using hs
  · simp_rw [heval] at hsum
    exact hsum.tsum_eq.symm

#print axioms analytic_quotient_eval_integral_series
end KiwiLean.P3a
