import KiwiLean.P4b.GridDomination
import KiwiLean.P4b.SlowKernel

/-! The covariance comparison cost is uniform on every finite grid and
every allowed speed-up; in particular, it does not depend on the horizon. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

theorem R_lower {h t : ℝ} (hh : 0 < h) (hh' : h < 1) (ht : 0 ≤ t) :
    exp (-h*t)/2 ≤ R h t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [R_zero hh, mul_zero, exp_zero]
    norm_num
  exact (R_estimate hh hh' (min_le_left _ _) (min_le_right _ _) ht).1

theorem R_pos {h t : ℝ} (hh : 0 < h) (hh' : h < 1) (ht : 0 ≤ t) :
    0 < R h t := (half_pos (exp_pos _)).trans_le (R_lower hh hh' ht)

theorem covariance_cost {κ : ℝ} (hk : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (t : ι → ℝ)
      (h : ℝ), 0 < h → h < 1 → ∀ u ∈ Icc (1:ℝ) 2,
      ∀ ν : ι → ℝ, (∀ i, 0 ≤ ν i) →
      (∑ i, ∑ j, ν i * ν j * slow κ |t i - t j|) ≤
        C * ∑ i, ∑ j, ν i * ν j * R h (u * |t i - t j|) := by
  obtain ⟨C,hC,h⟩ := Gauss.grid_domination (show 0 < exp (-2)/2 by positivity)
    (show (0:ℝ) < 2 by norm_num) hk
  refine ⟨C,hC,?_⟩
  intro ι inst t a ha ha' u hu
  have hp : 0 < u := by linarith [hu.1]
  refine h t (fun i j ↦ R a (u * |t i - t j|)) (fun i j ↦ slow κ |t i - t j|)
    (fun i j ↦ (R_pos ha ha' (by positivity)).le) ?_
    (fun i j ↦ (slow_bounds hk.le (abs_nonneg _)).2.1)
  intro i j hij
  refine le_trans ?_ (R_lower ha ha' (show 0 ≤ u*|t i-t j| by positivity))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_le_neg_iff]
  exact (mul_le_of_le_one_left (by positivity) ha'.le).trans
    ((mul_le_of_le_one_right hp.le hij).trans hu.2)

#print axioms covariance_cost
end
end KiwiLean.P4b
