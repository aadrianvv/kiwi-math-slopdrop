import KiwiLean.P5e.KDuration

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Finset Filter Real
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → ℝ} {p C A : ℝ} {k : ℕ}

theorem duration_tail (ht : ∀ i, Measurable (τ i)) (hz : ∀ i x, 0 ≤ τ i x)
    (hp : 0 < p) (hp' : p ≤ 1) (hc : 1 ≤ C)
    (hs : ∀ i, ∀ u : ℝ, 1 ≤ u → u^(p/2) * P.real {x | u < τ i x} ≤ C)
    (hA : 1 ≤ A) (hk : 0 < k) :
    P.real {x | A*(k:ℝ)^(2/p) < ∑ i ∈ range k, τ i x} ≤ 4*C/A^(p/2) := by
  let L := A*(k:ℝ)^(2/p)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hk' (by positivity))
  have hl := zero_lt_one.trans_le hL
  let F (i : ℕ) (x : Ω) := min (τ i x) L
  have hi (i : ℕ) (_ : i ∈ range k) : Integrable (F i) P :=
    truncated_int (ht i) (hz i) hl.le
  have hn (i : ℕ) (x : Ω) : 0 ≤ F i x := le_min (hz i x) hl.le
  have hd : {x | L < ∑ i ∈ range k, τ i x} ⊆ {x | L ≤ ∑ i ∈ range k, F i x} := by
    intro x hx
    by_cases hw : ∃ i ∈ range k, L ≤ τ i x
    · obtain ⟨i,hi,hx⟩ := hw
      have hh : L ≤ F i x := le_min hx le_rfl
      exact hh.trans (single_le_sum (f := fun j => F j x) (fun _ _ => hn _ _) hi)
    · push Not at hw
      exact (show L < ∑ i ∈ range k, τ i x from hx).le.trans
        (sum_le_sum fun i hi => le_min le_rfl (hw i hi).le)
  have hi' := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => sum_nonneg (s := range k)
      (f := fun i => F i x) (fun _ _ => hn _ _)) (integrable_finsetSum _ hi) L
  rw [integral_finsetSum _ hi] at hi'
  have hu := hi'.trans (sum_le_sum (s := range k) fun i _ =>
    dyadic_mean (ht i) (hz i) (by linarith : p/2 ≤ 1/2) hc (hs i) hL)
  rw [sum_const,card_range,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ hl
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hd) hl.le).trans (hu.trans_eq ?_)
  have ha := zero_lt_one.trans_le hA
  have he : L^(p/2) = A^(p/2)*(k:ℝ) := by
    unfold L
    rw [Real.mul_rpow ha.le (by positivity),
      ← Real.rpow_mul (by positivity : 0 ≤ (k:ℝ)),show 2/p*(p/2) = 1 by field_simp,Real.rpow_one]
  rw [Real.rpow_sub hl,Real.rpow_one,he]
  field_simp

#print axioms duration_tail

end
end KiwiLean.P5e.KBonus
