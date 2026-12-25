import KiwiLean.Wave42_6

namespace KiwiLean.Wave42_6

open Filter
open scoped Matrix.Norms.L2Operator

theorem matrixWorst_no_uniform_sqrt_ratio_bound (C : ℝ) :
    ∃ d p : ℕ, 2 ≤ d ∧ 0 < p ∧ p ≤ d-1 ∧
      C * Real.sqrt ((p:ℝ)/d) < matrixWorst (Fin d) p := by
  obtain ⟨d, p, hd, hp, hpd, h⟩ := no_uniform_sqrt_ratio_bound C
  refine ⟨d, p, hd, hp, hpd, ?_⟩
  simpa only [matrixWorst_eq_worstMean] using h

theorem matrixWorst_tendsto_one (d p : ℕ → ℕ)
    (hd : ∀ n, 2 ≤ d n) (hp : ∀ n, p n ≤ d n-1)
    (h : Tendsto (fun n => (p n : ℝ)/Real.sqrt (d n)) atTop atTop) :
    Tendsto (fun n => matrixWorst (Fin (d n)) (p n)) atTop (nhds 1) := by
  simpa only [matrixWorst_eq_worstMean] using worstMean_tendsto_one d p hd hp h

theorem wave42_6_ranked_closure :
    (∀ (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ),
      2 ≤ Fintype.card α → 0 < p → p ≤ Fintype.card α-1 →
      (1:ℝ)/4096 * min 1 ((p:ℝ)/Real.sqrt (Fintype.card α)) ≤ matrixWorst α p ∧
      matrixWorst α p ≤ 2 * min 1 ((p:ℝ)/Real.sqrt (Fintype.card α))) ∧
    (∀ C : ℝ, ∃ d p : ℕ, 2 ≤ d ∧ 0 < p ∧ p ≤ d-1 ∧
      C * Real.sqrt ((p:ℝ)/d) < matrixWorst (Fin d) p) ∧
    (∀ d p : ℕ → ℕ, (∀ n, 2 ≤ d n) → (∀ n, p n ≤ d n-1) →
      Tendsto (fun n => (p n : ℝ)/Real.sqrt (d n)) atTop atTop →
      Tendsto (fun n => matrixWorst (Fin (d n)) (p n)) atTop (nhds 1)) ∧
    (∀ (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ),
      matrixWorst α p = worstMean α p) := by
  refine ⟨?_, matrixWorst_no_uniform_sqrt_ratio_bound, matrixWorst_tendsto_one, ?_⟩
  · intro α _ _ p hd hp hpd
    exact matrixWorst_order hd hp hpd
  · intro α _ _ p
    exact matrixWorst_eq_worstMean p

#print axioms matrixWorst_no_uniform_sqrt_ratio_bound
#print axioms matrixWorst_tendsto_one
#print axioms wave42_6_ranked_closure

end KiwiLean.Wave42_6
