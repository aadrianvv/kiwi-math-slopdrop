import KiwiLean.P5d.RestartTail

/-! A direct reverse Markov inequality from the same prefix stopping
estimate. No second-moment inequality or integrability beyond the
finite bound is needed. -/
namespace KiwiLean.P5d
open MeasureTheory Finset
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Z R : ℕ → Ω → ℕ}

theorem Restart.mean_layers (h : Restart μ n Z R) {N : ℕ} (hN : n ≤ N) :
    countMean μ (Z n) = ∑ i ∈ range N, μ.real (reaches Z (i+1) n) := by
  have he := integral_layers (φ := fun k ↦ (k:ℝ)) μ
    (fun ω ↦ (h.bound n le_rfl ω).trans hN) (h.measurable n le_rfl) (by simp)
  simpa only [countMean,reaches,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one] using he

theorem Restart.reverse_markov (h : Restart μ n Z R) (u : ℕ) :
    countMean μ (Z n) ≤ u + μ.real (reaches Z (u+1) n) * (1+countMean μ (Z n)) := by
  have h₀ : (∑ i ∈ range n, μ.real (reaches Z i n)) ≤ 1 + countMean μ (Z n) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
      (fun _ _ _ ↦ measureReal_nonneg)) ?_
    rw [sum_range_succ',← h.mean_layers le_rfl,add_comm]
    exact add_le_add measureReal_le_one le_rfl
  calc
    _ = _ := h.mean_layers (Nat.le_add_left n u)
    _ = (∑ i ∈ range u, μ.real (reaches Z (i+1) n)) +
        ∑ i ∈ range n, μ.real (reaches Z (u+i+1) n) := sum_range_add _ _ _
    _ ≤ (∑ _i ∈ range u, (1:ℝ)) +
        ∑ i ∈ range n, μ.real (reaches Z (u+1) n) * μ.real (reaches Z i n) := by
      apply add_le_add (sum_le_sum (fun _ _ ↦ measureReal_le_one))
      refine sum_le_sum (fun i _ ↦ ?_)
      rw [show u+i+1 = u+1+i by omega]
      exact h.reach_add _ _
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ measureReal_nonneg)

theorem Restart.half_mean (h : Restart μ n Z R) (hm : 1 ≤ countMean μ (Z n)) :
    1/4 ≤ μ.real {ω | countMean μ (Z n)/2 ≤ (Z n ω:ℝ)} := by
  let m := countMean μ (Z n)
  let u := ⌊m/2⌋₊
  have hu : (u:ℝ) ≤ m/2 := Nat.floor_le (by unfold m; linarith)
  have hu' : m/2 < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : reaches Z (u+1) n ⊆ {ω | countMean μ (Z n)/2 ≤ (Z n ω:ℝ)} := by
    intro ω hω
    have hh : u+1 ≤ Z n ω := hω
    exact hu'.le.trans (by exact_mod_cast hh)
  have hb : m ≤ (u:ℝ) + μ.real (reaches Z (u+1) n) * (1+m) := h.reverse_markov u
  refine le_trans ?_ (measureReal_mono hs (measure_ne_top μ _))
  have hm' : 1 ≤ m := hm
  apply (mul_le_mul_iff_left₀ (by linarith : 0 < 1+m)).mp
  linarith only [hm',hb,hu]

#print axioms Restart.half_mean
end
end KiwiLean.P5d
