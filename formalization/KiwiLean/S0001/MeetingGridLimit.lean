import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Set MeasureTheory

namespace KiwiLean.S0001

/-- An elementary uniform-grid quadrature bound, using compact uniform
    continuity and additivity of interval integrals. The mesh criterion is
    explicit and no Riemann-sum limit theorem is assumed. -/
theorem right_grid_integral_upper (C : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hC : Continuous C) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ n : ℕ, 0 < n → T/(n:ℝ) < η →
      (T/(n:ℝ)) * (∑ j ∈ Finset.range n, C ((j+1:ℕ) * (T/(n:ℝ)))) ≤
        (∫ t in (0:ℝ)..T, C t) + ε*T := by
  have hu : UniformContinuousOn C (Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hC.continuousOn
  obtain ⟨η,hη,huc⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨η,hη,?_⟩
  intro n hn hmesh
  let d : ℝ := T/(n:ℝ)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < d := div_pos hT hnR
  have hdn : (n:ℝ)*d=T := by dsimp [d]; field_simp [ne_of_gt hnR]
  let a : ℕ → ℝ := fun k => (k:ℝ)*d
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = T := hdn
  have hmono : Monotone a := by
    intro j k hjk
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hd.le
  have hstep : ∀ j, a (j+1) - a j = d := by
    intro j
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  have hpart : ∀ j ∈ Finset.range n,
      d * (C (a (j+1)) - ε) ≤ ∫ t in a j..a (j+1), C t := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hends : a j ≤ a (j+1) := hmono (Nat.le_succ j)
    have hright : a (j+1) ∈ Icc 0 T := ⟨ha0 ▸ hmono (Nat.zero_le _), han ▸ hmono (Nat.succ_le_of_lt hjn)⟩
    have hpoint : ∀ t ∈ Icc (a j) (a (j+1)), C (a (j+1))-ε ≤ C t := by
      intro t ht
      have ht' : t ∈ Icc 0 T := ⟨(ha0 ▸ hmono (Nat.zero_le j)).trans ht.1, ht.2.trans hright.2⟩
      have hdist : dist (a (j+1)) t < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        have hle : a (j+1)-t ≤ d := by linarith [hstep j, ht.1]
        exact hle.trans_lt hmesh
      have hv := huc _ hright _ ht' hdist
      rw [Real.dist_eq] at hv
      have hh := (abs_lt.mp hv).2
      linarith
    have hi0 : IntervalIntegrable (fun _ : ℝ => C (a (j+1))-ε) volume (a j) (a (j+1)) := intervalIntegrable_const
    have hiC : IntervalIntegrable C volume (a j) (a (j+1)) := hC.intervalIntegrable _ _
    have hi := intervalIntegral.integral_mono_on hends hi0 hiC hpoint
    rw [intervalIntegral.integral_const, hstep, smul_eq_mul] at hi
    exact hi
  have hsum : (∑ j ∈ Finset.range n, d*(C (a (j+1))-ε)) ≤
      ∑ j ∈ Finset.range n, ∫ t in a j..a (j+1), C t := Finset.sum_le_sum hpart
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hC.intervalIntegrable _ _), ha0,han] at hsum
  have he : (∑ j ∈ Finset.range n, d*(C (a (j+1))-ε)) =
      d * (∑ j ∈ Finset.range n, C (a (j+1))) - ε*T := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc d (n:ℝ) ε, mul_comm d (n:ℝ), hdn]
    ring
  rw [he] at hsum
  change d * (∑ j ∈ Finset.range n, C (a (j+1))) ≤ _
  linarith

/-- Explicit limit closure for the finite-grid second-moment inequality. Here
    `surv` is the stationary killed-semigroup survival probability at the
    physical block time T, and C is the collision correlation excess. -/
theorem stationary_survival_of_grid_bound (C : ℝ → ℝ) (T surv : ℝ)
    (hT : 0 < T) (hC : Continuous C) (_hC0 : 0 ≤ C 0)
    (hint : (∫ t in (0:ℝ)..T, C t) ≤ T/2)
    (hgrid : ∀ n : ℕ, 0 < n → 4*(n:ℝ)^2*surv ≤
      (n:ℝ)^2 + (n:ℝ)*C 0 + 2*(n:ℝ)*(∑ j ∈ Finset.range n, C ((j+1:ℕ)*(T/(n:ℝ))))) :
    surv ≤ 1/2 := by
  by_contra hn
  have hs : 1/2 < surv := lt_of_not_ge hn
  let ε : ℝ := (4*surv-2)/4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨η,hη,hmesh⟩ := right_grid_integral_upper C T hT hC ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max (T/η) (max (C 0/ε) 1))
  have hnR : 0 < (n:ℝ) := lt_trans (by norm_num : (0:ℝ)<1) (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn)
  have hnpos : 0 < n := by exact_mod_cast hnR
  have hsmall : T/(n:ℝ) < η := by
    apply (div_lt_iff₀ hnR).2
    have hh := (div_lt_iff₀ hη).1 (lt_of_le_of_lt (le_max_left _ _) hn)
    nlinarith
  have hdiag : C 0/(n:ℝ) < ε := by
    apply (div_lt_iff₀ hnR).2
    have hh := (div_lt_iff₀ hε).1 (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn)
    nlinarith
  let A : ℝ := ∑ j ∈ Finset.range n, C ((j+1:ℕ)*(T/(n:ℝ)))
  have hA := hmesh n hnpos hsmall
  change T/(n:ℝ)*A ≤ _ at hA
  have hAs : A/(n:ℝ) ≤ 1/2+ε := by
    have he : T / (n:ℝ) * A = T * (A/(n:ℝ)) := by ring
    rw [he] at hA
    apply (le_of_mul_le_mul_left ?_ hT)
    nlinarith [hint]
  have hg := hgrid n hnpos
  change 4*(n:ℝ)^2*surv ≤ (n:ℝ)^2+(n:ℝ)*C 0+2*(n:ℝ)*A at hg
  have hg' : 4*surv ≤ 1 + C 0/(n:ℝ) + 2*(A/(n:ℝ)) := by
    apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hnR))
    have h1 : (1+C 0/(n:ℝ)+2*(A/(n:ℝ)))*(n:ℝ)^2 =
        (n:ℝ)^2+(n:ℝ)*C 0+2*(n:ℝ)*A := by field_simp [ne_of_gt hnR]
    rw [h1]
    nlinarith only [hg]
  dsimp [ε] at hAs hdiag
  linarith

end KiwiLean.S0001
