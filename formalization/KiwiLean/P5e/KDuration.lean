import KiwiLean.P5e.DurationTail

/-! Dyadic truncation works for all survival exponents up to one half.
There is no independence assumption on the variables being summed. -/
namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Finset Filter Real
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {a C L : ℝ}

theorem truncated_int (hy : Measurable Y) (hz : ∀ x, 0 ≤ Y x) (hL : 0 ≤ L) :
    Integrable (fun x => min (Y x) L) P := by
  refine (integrable_const L).mono' (hy.min measurable_const).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (le_min (hz x) hL)]
    exact min_le_right _ _

theorem dyadic_mean (hy : Measurable Y) (hz : ∀ x, 0 ≤ Y x)
    (ha : a ≤ 1/2) (hc : 1 ≤ C)
    (ht : ∀ u : ℝ, 1 ≤ u → u^a * P.real {x | u < Y x} ≤ C)
    (hL : 1 ≤ L) : (∫ x, min (Y x) L ∂P) ≤ 4*C*L^(1-a) := by
  have hc' := zero_lt_one.trans_le hc
  have small (u : ℝ) (hu : 1 ≤ u) (hu' : u ≤ 2) :
      (∫ x, min (Y x) u ∂P) ≤ 4*C*u^(1-a) := by
    have hh := integral_mono (truncated_int (P := P) hy hz (zero_le_one.trans hu))
      (integrable_const u) (fun x => min_le_right _ _)
    rw [integral_const,probReal_univ,one_smul] at hh
    exact hh.trans (hu'.trans ((show 2 ≤ 4*C by linarith).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hu (by linarith)))))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ) < 2)
  induction n generalizing L with
  | zero => exact small L hL (by rw [pow_zero] at hn; linarith)
  | succ n ih =>
    rcases le_total L 2 with hl|hl
    · exact small L hL hl
    have hl' : 1 ≤ L/2 := by linarith
    have hpos := zero_lt_one.trans_le hl'
    have h₂ := ih hl' (by rw [pow_succ] at hn; linarith)
    let E := {x | L/2 < Y x}
    have he : MeasurableSet E := measurableSet_lt measurable_const hy
    have hi := (integrable_const (μ := P) (L/2)).indicator he
    have hd (x : Ω) : min (Y x) L ≤ min (Y x) (L/2) + E.indicator (fun _ => L/2) x := by
      by_cases hw : x ∈ E
      · rw [Set.indicator_of_mem hw,min_eq_right (show L/2 ≤ Y x from le_of_lt hw)]
        exact (min_le_right _ _).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hw,min_eq_left (show Y x ≤ L/2 from le_of_not_gt hw),add_zero]
        exact min_le_left _ _
    have hh := integral_mono (truncated_int hy hz (zero_le_one.trans hL))
      ((truncated_int hy hz hpos.le).add hi) hd
    simp only [Pi.add_apply] at hh
    rw [integral_add (truncated_int hy hz hpos.le) hi,
      integral_indicator_const _ he,smul_eq_mul] at hh
    have hb : P.real E * (L/2) ≤ C*(L/2)^(1-a) := by
      have hu := mul_le_mul_of_nonneg_right (ht _ hl')
        (show 0 ≤ (L/2)^(1-a) by positivity)
      rw [mul_comm ((L/2)^a),mul_assoc,← Real.rpow_add hpos,show a+(1-a)=1 by ring,
        Real.rpow_one] at hu
      exact hu
    have hpow : (5:ℝ)/4 ≤ (2:ℝ)^(1-a) := by
      have hs : (5:ℝ)/4 ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      rw [Real.sqrt_eq_rpow] at hs
      exact hs.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    refine hh.trans ((add_le_add h₂ hb).trans ?_)
    conv_rhs => rw [show L = 2*(L/2) by ring,Real.mul_rpow (by norm_num) hpos.le]
    linarith only [mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ C*(L/2)^(1-a) by positivity)]

#print axioms dyadic_mean

end
end KiwiLean.P5e.KBonus
