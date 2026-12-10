import KiwiLean.Wave5_6GenericIdentity
import KiwiLean.Wave5_6Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace KiwiLean.Wave5_6.Criterion

open KiwiLean.Wave5_6 KiwiLean.Wave5_6.General KiwiLean.Wave5_6Analytic

/-- Uniform nonentireness certificate: verified shift class and verified periodic
cluster growth force a divergent evaluation of the actual reciprocal EGF. -/
theorem reciprocal_diverges {kLen : ℕ} [NeZero kLen] (σ : Perm kLen)
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<kLen → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (period : ℕ) (hper : 0<period)
    (growth : ∀ l > 0, (period*l+1).factorial ≤
      period^(period*l+1)*Fintype.card (PrefixWord (σ:=σ) (period*l+1))) :
    ¬ Summable (fun n =>
      PowerSeries.coeff n ((avoidanceEGF (σ:=σ))⁻¹) * (period:ℝ)^n) := by
  let a (n : ℕ) := PowerSeries.coeff n ((avoidanceEGF (σ:=σ))⁻¹)
  have hp : (0:ℝ) < period := by exact_mod_cast hper
  apply not_summable_of_geometric_subsequence a period period hp le_rfl period 1 hper
  intro l hl
  let N := period*l+1
  have n1 : 1 < N := by
    have H := Nat.mul_pos hper hl
    dsimp [N]
    omega
  have hn : (0:ℝ) < (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hp' : (0:ℝ) < (period:ℝ)^N := by positivity
  change (1/(period:ℝ))^N ≤ |a N|
  rw [absolute_reciprocal_coeff d hd rule n1,div_pow,one_pow,div_le_div_iff₀ hp' hn,one_mul]
  have F : (N.factorial:ℝ) ≤ (period:ℝ)^N*(Fintype.card (PrefixWord (σ:=σ) N):ℝ) := by
    exact_mod_cast growth l hl
  simpa [mul_comm] using F

/-- Because these are the actual reciprocal coefficients, no entire function
can realize the germ they define. -/
theorem reciprocal_germ_not_entire {kLen : ℕ} [NeZero kLen] (σ : Perm kLen)
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<kLen → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (period : ℕ) (hper : 0<period)
    (growth : ∀ l > 0, (period*l+1).factorial ≤
      period^(period*l+1)*Fintype.card (PrefixWord (σ:=σ) (period*l+1)))
    (f : ℂ → ℂ) (series : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ (fun n =>
        ((PowerSeries.coeff n ((avoidanceEGF (σ:=σ))⁻¹):ℝ):ℂ))) 0) :
    ¬ Differentiable ℂ f :=
  not_entire_of_divergent_coefficients _ _ _ series (reciprocal_diverges σ d hd rule period hper growth)

#print axioms reciprocal_germ_not_entire

open scoped NNReal ENNReal
open Filter Topology

noncomputable def complexSeries (A : PowerSeries ℝ) :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => ((PowerSeries.coeff n A:ℝ):ℂ))

theorem radius_half_of_coeff_bound (A : PowerSeries ℝ)
    (bound : ∀ n, |PowerSeries.coeff n A| ≤ (2:ℝ)^n) :
    (((1/2:ℝ≥0):ℝ≥0∞)) ≤ (complexSeries A).radius := by
  apply (complexSeries A).le_radius_of_bound 1
  intro n
  unfold complexSeries
  rw [FormalMultilinearSeries.ofScalars_norm,Complex.norm_real,Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_right (bound n)
    (by positivity : 0 ≤ (((1/2:ℝ≥0):ℝ))^n)
  refine h.trans_eq ?_
  rw [← mul_pow]
  norm_num

theorem formal_sum_is_analytic_germ (A : PowerSeries ℝ)
    (bound : ∀ n, |PowerSeries.coeff n A| ≤ (2:ℝ)^n) :
    HasFPowerSeriesAt (complexSeries A).sum (complexSeries A) 0 :=
  ((complexSeries A).hasFPowerSeriesOnBall ((by norm_num : (0:ℝ≥0∞)<((1/2:ℝ≥0):ℝ≥0∞)).trans_le
    (radius_half_of_coeff_bound A bound))).hasFPowerSeriesAt

theorem reciprocal_germ_exists {kLen : ℕ} [NeZero kLen] (σ : Perm kLen) :
    HasFPowerSeriesAt (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).sum
      (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)) 0 :=
  formal_sum_is_analytic_germ _ (reciprocal_coeff_abs_upper (σ:=σ))

#print axioms reciprocal_germ_exists

theorem avoidCoeff_abs_upper {kLen : ℕ} [NeZero kLen] (σ : Perm kLen) (n : ℕ) :
    |PowerSeries.coeff n (avoidanceEGF (σ:=σ))| ≤ (2:ℝ)^n := by
  simp only [avoidanceEGF,PowerSeries.coeff_mk,avoidCoeff]
  have hp : (0:ℝ) < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [abs_of_nonneg (by positivity)]
  have C : (avoidanceCount (σ:=σ) n:ℝ) ≤ n.factorial := by
    exact_mod_cast (show avoidanceCount (σ:=σ) n ≤ n.factorial by
      unfold avoidanceCount
      simpa [Fintype.card_perm] using (Finset.card_filter_le (s:=(Finset.univ:Finset (Perm n))) _))
  exact ((div_le_iff₀ hp).mpr (by simpa using C)).trans (one_le_pow₀ (by norm_num))

theorem summable_norm_series_eval (A : PowerSeries ℝ)
    (bound : ∀ n, |PowerSeries.coeff n A| ≤ (2:ℝ)^n)
    (z : ℂ) (hz : ‖z‖ < 1/2) :
    Summable fun n => ‖((PowerSeries.coeff n A:ℝ):ℂ)*z^n‖ := by
  have H := summable_geometric_of_lt_one (show 0 ≤ 2*‖z‖ by positivity)
    (show 2*‖z‖ < 1 by linarith)
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ H
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (bound n) (by positivity)

theorem local_series_product (A B : PowerSeries ℝ) (prod : A*B=1)
    (hA : ∀ n, |PowerSeries.coeff n A| ≤ (2:ℝ)^n)
    (hB : ∀ n, |PowerSeries.coeff n B| ≤ (2:ℝ)^n)
    (z : ℂ) (hz : ‖z‖ < 1/2) :
    (complexSeries A).sum z * (complexSeries B).sum z = 1 := by
  change FormalMultilinearSeries.ofScalarsSum (fun n => ((PowerSeries.coeff n A:ℝ):ℂ)) z *
    FormalMultilinearSeries.ofScalarsSum (fun n => ((PowerSeries.coeff n B:ℝ):ℂ)) z = 1
  simp only [FormalMultilinearSeries.ofScalars_sum_eq,smul_eq_mul]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_series_eval A hA z hz) (summable_norm_series_eval B hB z hz)]
  have H (n : ℕ) :
      (∑ k ∈ Finset.antidiagonal n,
        (((PowerSeries.coeff k.1 A:ℝ):ℂ)*z^k.1) * (((PowerSeries.coeff k.2 B:ℝ):ℂ)*z^k.2)) =
      if n=0 then (1:ℂ) else 0 := by
    calc
      _ = ∑ k ∈ Finset.antidiagonal n,
        ((((PowerSeries.coeff k.1 A:ℝ):ℂ))*((PowerSeries.coeff k.2 B:ℝ):ℂ))*z^n := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← Finset.mem_antidiagonal.mp hk,pow_add]
        ring
      _ = _ := by
        rw [← Finset.sum_mul]
        simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
        rw [← PowerSeries.coeff_mul,prod,PowerSeries.coeff_one]
        by_cases e : n=0 <;> simp [e]
  simp_rw [H]
  simp

/-- The locally convergent series built from the formal inverse is genuinely
the reciprocal of the avoidance EGF, not an unrelated germ. -/
theorem inverse_germ_matches {kLen : ℕ} [NeZero kLen] (σ : Perm kLen)
    (z : ℂ) (hz : ‖z‖ < 1/2) :
    (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).sum z =
      ((complexSeries (avoidanceEGF (σ:=σ))).sum z)⁻¹ := by
  have hc : PowerSeries.constantCoeff (avoidanceEGF (σ:=σ)) ≠ 0 := by
    simp [avoidanceEGF,avoidCoeff_zero]
  have H := local_series_product ((avoidanceEGF (σ:=σ))⁻¹) (avoidanceEGF (σ:=σ))
    ((PowerSeries.inv_eq_iff_mul_eq_one hc).mp rfl)
    (reciprocal_coeff_abs_upper (σ:=σ)) (avoidCoeff_abs_upper σ) z hz
  exact eq_inv_of_mul_eq_one_left H

#print axioms inverse_germ_matches

/-- The locally defined reciprocal of the avoidance EGF has no entire
continuation, under the finite combinatorial overlap and growth hypotheses. -/
theorem reciprocal_has_no_entire_extension {kLen : ℕ} [NeZero kLen] (σ : Perm kLen)
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<kLen → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (period : ℕ) (hper : 0<period)
    (growth : ∀ l > 0, (period*l+1).factorial ≤
      period^(period*l+1)*Fintype.card (PrefixWord (σ:=σ) (period*l+1)))
    (f : ℂ → ℂ) (agree : f =ᶠ[nhds 0] fun z => ((complexSeries (avoidanceEGF (σ:=σ))).sum z)⁻¹) :
    ¬ Differentiable ℂ f := by
  have E : (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).sum =ᶠ[nhds 0] f := by
    have H : ∀ᶠ z : ℂ in nhds 0, ‖z‖<1/2 := by
      have h := Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2)
      change {z : ℂ | ‖z‖<1/2} ∈ nhds 0
      simpa only [Metric.ball,dist_zero_right] using h
    filter_upwards [H,agree] with z hz ha
    exact (inverse_germ_matches σ z hz).trans ha.symm
  have B := (reciprocal_germ_exists σ).congr E
  exact reciprocal_germ_not_entire σ d hd rule period hper growth f B

#print axioms reciprocal_has_no_entire_extension

theorem reciprocal_radius_le_period {kLen : ℕ} [NeZero kLen] (σ : Perm kLen)
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<kLen → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (period : ℕ) (hper : 0<period)
    (growth : ∀ l > 0, (period*l+1).factorial ≤
      period^(period*l+1)*Fintype.card (PrefixWord (σ:=σ) (period*l+1))) :
    (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius ≤ (period:ℝ≥0∞) := by
  by_contra! h
  have H := reciprocal_diverges σ d hd rule period hper growth
  apply H
  let p := complexSeries ((avoidanceEGF (σ:=σ))⁻¹)
  have hz : ((period:ℕ):ℂ) ∈ Metric.eball (0:ℂ) p.radius := by
    rw [Metric.mem_eball,edist_eq_enorm_sub,sub_zero]
    rw [← Complex.ofReal_natCast,enorm_eq_nnnorm,Complex.nnnorm_real,← enorm_eq_nnnorm,Real.enorm_natCast]
    exact h
  have hs := (p.hasSum hz).summable
  unfold p complexSeries at hs
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] at hs
  have e := hs.map Complex.reCLM Complex.reCLM.continuous
  simpa only [Function.comp_def, Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re] using e

#print axioms reciprocal_radius_le_period
end KiwiLean.Wave5_6.Criterion
