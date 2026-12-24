import Mathlib

/-! Cubic truncation for a one-third survival exponent. The clipping
bound is obtained by integrating a sum of cubic layer increments; the
uncapped duration is never assumed to have finite expectation. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory Finset
noncomputable section

def durationCut (m : ℕ) (x : ℝ) := min (max x 0) ((m:ℝ)^3)

theorem cut_nonneg (m : ℕ) (x : ℝ) : 0 ≤ durationCut m x :=
  le_min (le_max_right _ _) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {Y : Ω → ℝ} {C : ℝ}

theorem cut_int (hy : Measurable Y) (m : ℕ) :
    Integrable (fun ω ↦ durationCut m (Y ω)) μ := by
  apply (integrable_const ((m:ℝ)^3)).mono'
  · exact ((hy.max measurable_const).min measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (cut_nonneg _ _)]
      exact min_le_right _ _

theorem cube_tail (hc : 1 ≤ C)
    (ht : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < Y ω} ≤ C / x^(1/3:ℝ))
    (j : ℕ) : μ.real {ω | (j:ℝ)^3 < Y ω} ≤ 2*C / ((j:ℝ)+1) := by
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero,zero_add,div_one]
    exact measureReal_le_one.trans (by linarith)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hh := ht ((j:ℝ)^3) (one_le_pow₀ hj')
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg j)] at hh
  norm_num at hh
  refine hh.trans ?_
  have hp : (0:ℝ) < j := by linarith
  rw [div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ C) (sub_nonneg.mpr hj')]

theorem cut_mean (hy : Measurable Y) (hc : 1 ≤ C)
    (ht : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < Y ω} ≤ C / x^(1/3:ℝ))
    (m : ℕ) : (∫ ω, durationCut m (Y ω) ∂μ) ≤ 6*C*(m:ℝ)^2 := by
  induction m with
  | zero =>
    have hz (x : ℝ) : durationCut 0 x = 0 := by
      simp only [durationCut,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0),
        min_eq_right (le_max_right _ _)]
    simp [hz]
  | succ m ih =>
    let E := {ω | (m:ℝ)^3 < Y ω}
    let b := 3*((m:ℝ)+1)^2
    have he : MeasurableSet E := measurableSet_lt measurable_const hy
    have hb : 0 ≤ b := by unfold b; positivity
    have hf := (integrable_const (μ := μ) b).indicator he
    have hd (ω : Ω) : durationCut (m+1) (Y ω) ≤
        durationCut m (Y ω) + E.indicator (fun _ ↦ b) ω := by
      by_cases hw : ω ∈ E
      · rw [Set.indicator_of_mem hw]
        have hl : (m:ℝ)^3 ≤ max (Y ω) 0 :=
          (show (m:ℝ)^3 < Y ω from hw).le.trans (le_max_left _ _)
        unfold durationCut b
        rw [min_eq_right hl,Nat.cast_succ]
        refine (min_le_right _ _).trans ?_
        linarith only [Nat.cast_nonneg (α := ℝ) m]
      · rw [Set.indicator_of_notMem hw,add_zero]
        have hl : max (Y ω) 0 ≤ (m:ℝ)^3 := max_le (le_of_not_gt hw) (by positivity)
        unfold durationCut
        rw [min_eq_left hl]
        exact min_le_left _ _
    have hi := integral_mono (cut_int hy (m+1)) ((cut_int hy m).add hf) hd
    simp only [Pi.add_apply] at hi
    rw [integral_add (cut_int hy m) hf,integral_indicator_const _ he,smul_eq_mul] at hi
    refine hi.trans ((add_le_add ih (mul_le_mul_of_nonneg_right (cube_tail hc ht m) hb)).trans ?_)
    unfold b
    rw [Nat.cast_succ,show 2*C / ((m:ℝ)+1) * (3*((m:ℝ)+1)^2) =
      6*C*((m:ℝ)+1) by field_simp; ring]
    linarith only [mul_nonneg (by linarith : 0 ≤ C) (Nat.cast_nonneg (α := ℝ) m)]

#print axioms cut_mean
end
end KiwiLean.P5e.Bonus
