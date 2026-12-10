module

public import KiwiLean.Wave5_6PoleSupport.NonnegativeBinomial
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

open scoped ENNReal NNReal Topology
open FormalMultilinearSeries
namespace KiwiLean.Wave5_6

theorem scalar_change_origin_term (a : ℕ → ℝ) (u : ℝ) (k l : ℕ)
    (s : Finset (Fin (k+l))) (hs : s.card=l) :
    (ofScalars ℝ a).changeOriginSeriesTerm k l s hs (fun _ => u) (fun _ => 1) =
      a (k+l)*u^l := by
  rw [changeOriginSeriesTerm_apply]
  simp [ofScalars,List.prod_ofFn,Finset.prod_piecewise,Finset.prod_const,hs]

theorem real_shift_hasSum (a : ℕ → ℝ) (u : ℝ) (k : ℕ)
    (h : (‖u‖₊:ℝ≥0∞) < (ofScalars ℝ a).radius) :
    HasSum (fun l : ℕ => ∑ _s : {s : Finset (Fin (k+l)) // s.card=l}, a (k+l)*u^l)
      (((ofScalars ℝ a).changeOrigin u).coeff k) := by
  let p := ofScalars ℝ a
  have H := (p.hasFPowerSeriesOnBall_changeOrigin k (lt_of_le_of_lt (by positivity) h)).hasSum
    (mem_eball_zero_iff.mpr h)
  rw [zero_add] at H
  have H' := ContinuousMultilinearMap.hasSum_eval H (fun _:Fin k => (1:ℝ))
  change HasSum (fun l => p.changeOriginSeries k l (fun _=>u) (fun _=>1)) _ at H'
  convert H' using 2
  · simp [p,changeOriginSeries,scalar_change_origin_term]
  · rfl

theorem coe_binomialShift_eq_coeff (a : ℕ → ℝ≥0) (u : ℝ≥0) (k : ℕ)
    (h : (u:ℝ≥0∞) < (ofScalars ℝ (fun n => (a n:ℝ))).radius) :
    binomialShift (fun n => (a n:ℝ≥0∞)) (u:ℝ≥0∞) k =
      ENNReal.ofReal (((ofScalars ℝ (fun n => (a n:ℝ))).changeOrigin (u:ℝ)).coeff k) := by
  let f (l : ℕ) : ℝ≥0 :=
    ∑ _s : {s : Finset (Fin (k+l)) // s.card=l}, a (k+l)*u^l
  have H := real_shift_hasSum (fun n => (a n:ℝ)) (u:ℝ) k
    (by simpa using h)
  have E : HasSum (fun l => (f l:ℝ)) (((ofScalars ℝ (fun n => (a n:ℝ))).changeOrigin (u:ℝ)).coeff k) := by
    simpa only [f,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_pow] using H
  have hP : 0 ≤ (((ofScalars ℝ (fun n => (a n:ℝ))).changeOrigin (u:ℝ)).coeff k) := by
    rw [← E.tsum_eq]
    exact tsum_nonneg (fun _ => NNReal.coe_nonneg _)
  have Hnn : HasSum f (Real.toNNReal (((ofScalars ℝ (fun n => (a n:ℝ))).changeOrigin (u:ℝ)).coeff k)) := by
    apply NNReal.hasSum_coe.mp
    simpa only [Real.coe_toNNReal _ hP] using E
  unfold binomialShift
  change _ = (↑(Real.toNNReal (((ofScalars ℝ (fun n => (a n:ℝ))).changeOrigin (u:ℝ)).coeff k)):ℝ≥0∞)
  rw [← ENNReal.tsum_coe_eq Hnn]
  apply tsum_congr
  intro l
  rw [tsum_fintype]
  simp [f]

#print axioms coe_binomialShift_eq_coeff
end KiwiLean.Wave5_6
