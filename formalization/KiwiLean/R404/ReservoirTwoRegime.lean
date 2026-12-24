import KiwiLean.R404.ReservoirCoupling

/-! Numerical combination of the two §7(15) frequency ranges. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404

theorem exp_neg_mul_le_one_sub {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hm₁ : m ≤ 1) :
    Real.exp (-a*m) ≤ 1-(a/(1+a))*m := by
  have hp : 0 < 1+a*m := by positivity
  have h : Real.exp (-a*m) ≤ 1/(1+a*m) := by
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ hp (by linarith [Real.add_one_le_exp (a*m)])
  refine h.trans ((div_le_iff₀ hp).mpr ?_)
  have ha' : 1+a ≠ 0 := by positivity
  field_simp [ha']
  nlinarith [mul_nonneg (mul_nonneg ha.le ha.le) (mul_nonneg hm (sub_nonneg.mpr hm₁))]

theorem exists_twoRegime_bound {a B u₀ d : ℝ} (ha : 0 < a) (hB : 0 < B) (h₀ : 0 < u₀)
    (hd : 0 < d) :
    ∃ c > 0, ∃ D ≥ 1, ∀ {R : ℝ} (φ : ℝ → ℂ),
      (∀ u, |u| ≤ u₀ → ‖φ u‖ ≤ Real.exp (-a*u^2)) →
      (∀ u, u₀ ≤ |u| → |u| ≤ R → ‖φ u‖ ≤ Real.exp (-B*|u|^(1/d))) →
      ∀ u, |u| ≤ R →
        ‖φ u‖ ≤ 1-c*min (u^2) 1 ∧ ‖φ u‖ ≤ D*Real.exp (-c*|u|^(1/d)) := by
  let V := u₀^(1/d)
  let c := min B (min (a/(1+a)) (1-Real.exp (-B*V)))
  let D := Real.exp (c*V)
  have hV : 0 < V := Real.rpow_pos_of_pos h₀ _
  have hg : 0 < 1-Real.exp (-B*V) := by
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hB) hV)
  have hc : 0 < c := lt_min hB (lt_min (by positivity) hg)
  have hcB : c ≤ B := min_le_left _ _
  have hcA : c ≤ a/(1+a) := (min_le_right _ _).trans (min_le_left _ _)
  have hcG : c ≤ 1-Real.exp (-B*V) := (min_le_right _ _).trans (min_le_right _ _)
  have hD : 1 ≤ D := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨c,hc,D,hD,?_⟩
  intro R φ hsmall hlarge u hu
  let m := min (u^2) 1
  let w := |u|^(1/d)
  have hm : 0 ≤ m := le_min (sq_nonneg _) zero_le_one
  have hm₁ : m ≤ 1 := min_le_right _ _
  have hdm : 0 ≤ 1/d := one_div_nonneg.mpr hd.le
  have hw : 0 ≤ w := Real.rpow_nonneg (abs_nonneg _) _
  by_cases hs : |u| ≤ u₀
  · have H := hsmall u hs
    have H₁ : ‖φ u‖ ≤ 1 := H.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)))
    have Hw : w ≤ V := Real.rpow_le_rpow (abs_nonneg _) hs hdm
    refine ⟨?_,H₁.trans ?_⟩
    · refine H.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (min_le_left (u^2) 1) (neg_nonpos.mpr ha.le))).trans ?_)
      exact (exp_neg_mul_le_one_sub ha hm hm₁).trans
        (sub_le_sub_left (mul_le_mul_of_nonneg_right hcA hm) _)
    · change 1 ≤ Real.exp (c*V)*Real.exp (-c*w)
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left Hw hc.le]
  · have H := hlarge u (le_of_not_ge hs) hu
    have Hw : V ≤ w := Real.rpow_le_rpow h₀.le (le_of_not_ge hs) hdm
    refine ⟨H.trans ?_,H.trans ?_⟩
    · have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left Hw (neg_nonpos.mpr hB.le))
      have hcM := mul_le_mul_of_nonneg_left hm₁ hc.le
      linarith only [hE,hcM,hcG]
    · refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcB) hw)).trans ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD (Real.exp_pos (-c*w)).le

#print axioms exists_twoRegime_bound
end KiwiLean.R404
