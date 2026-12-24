import KiwiLean.P5e.DurationClip

/-! A sum of k durations exceeds (m k)^3 with probability at most 6 C/m.
Only the marginal tail bound is used, not independence. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {τ : ℕ → Ω → ℝ} {C η : ℝ}

theorem duration_tail (ht : ∀ i, Measurable (τ i)) (hc : 1 ≤ C)
    (hs : ∀ i, ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < τ i ω} ≤ C / x^(1/3:ℝ))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    μ.real {ω | ((m:ℝ)*k)^3 < ∑ i ∈ range k, τ i ω} ≤ 6*C/m := by
  let L := m*k
  let F (i : ℕ) (ω : Ω) := durationCut L (τ i ω)
  have hi (i : ℕ) (_ : i ∈ range k) : Integrable (F i) μ := cut_int (ht i) L
  have hd : {ω | (L:ℝ)^3 < ∑ i ∈ range k, τ i ω} ⊆
      {ω | (L:ℝ)^3 ≤ ∑ i ∈ range k, F i ω} := by
    intro ω hω
    by_cases hw : ∃ i ∈ range k, (L:ℝ)^3 ≤ τ i ω
    · obtain ⟨i,hi,hx⟩ := hw
      have hh : (L:ℝ)^3 ≤ F i ω := le_min (hx.trans (le_max_left _ _)) le_rfl
      exact hh.trans (single_le_sum (f := fun j ↦ F j ω) (fun _ _ ↦ cut_nonneg _ _) hi)
    · push Not at hw
      exact (show (L:ℝ)^3 < ∑ i ∈ range k, τ i ω from hω).le.trans
        (sum_le_sum fun i hi ↦ le_min (le_max_left _ _) (hw i hi).le)
  have ht' := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ sum_nonneg (s := range k)
      (f := fun i ↦ F i ω) (fun _ _ ↦ cut_nonneg _ _))
    (integrable_finsetSum _ hi) ((L:ℝ)^3)
  rw [integral_finsetSum _ hi] at ht'
  have hu := ht'.trans (sum_le_sum (s := range k) fun i _ ↦ cut_mean (ht i) hc (hs i) L)
  rw [sum_const,card_range,nsmul_eq_mul] at hu
  rw [← Nat.cast_mul]
  have hL : 0 < (L:ℝ)^3 := by unfold L; positivity
  apply le_of_mul_le_mul_left _ hL
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hd) hL.le).trans (hu.trans_eq ?_)
  unfold L
  rw [Nat.cast_mul]
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  ring

/-- Uniform deterministic horizon for all iid stopping-block sums.
A single choice of A works for every positive k. -/
theorem duration_horizon (hi : ∀ i, IdentDistrib (τ 0) (τ i) μ μ)
    (ht : ∀ i, Measurable (τ i))
    (hs : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < τ 0 ω} ≤ C / x^(1/3:ℝ))
    (hη : 0 < η) :
    ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      μ.real {ω | (A:ℝ)*k^3 < ∑ i ∈ range k, τ i ω} ≤ η := by
  let D := max 1 C
  have hc : 1 ≤ D := le_max_left _ _
  have hx (i : ℕ) (x : ℝ) (hp : 1 ≤ x) :
      μ.real {ω | x < τ i ω} ≤ D / x^(1/3:ℝ) := by
    have he := (hi i).measure_mem_eq
      (show MeasurableSet {y : ℝ | x < y} from measurableSet_lt measurable_const measurable_id)
    have he' : μ.real {ω | x < τ 0 ω} = μ.real {ω | x < τ i ω} :=
      congrArg ENNReal.toReal he
    rw [← he']
    exact (hs x hp).trans (div_le_div_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (by linarith) _))
  obtain ⟨m,hm⟩ := exists_nat_gt (6*D/η)
  have hm' : 0 < m := Nat.cast_pos.mp ((div_pos (by linarith) hη).trans hm)
  refine ⟨m^3,by positivity,fun k hk ↦ ?_⟩
  have hb : 6*D/m ≤ η := by
    rw [div_le_iff₀ (by positivity),mul_comm η]
    exact (div_lt_iff₀ hη).mp hm |>.le
  simpa only [Nat.cast_pow,mul_pow] using (duration_tail ht hc hx hm' hk).trans hb

#print axioms duration_horizon
end
end KiwiLean.P5e.Bonus
