module

public import KiwiLean.P5a.BernsteinClock
public import KiwiLean.P5a.UpperReduction

/-!
# Uniform clock comparisons on deterministic intervals

Shift the walk filtration to the start of each interval. This keeps only the
variance on the chosen interval and avoids charging the rest of the walk.
-/

@[expose] public section
namespace KiwiLean.P5a
open Filter MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

noncomputable def clockIntervalConstant (μ : Measure Ω) (X : ℕ → Ω → ℝ) : ℝ :=
  2 * √(16 * (4 * (1 + ∫ ω, X 0 ω ^ 2 ∂μ))) + 260

theorem clockIntervalConstant_pos (h : ClockLaw X μ) : 0 < clockIntervalConstant μ X := by
  have := h.variance
  unfold clockIntervalConstant
  positivity

private theorem comparison_threshold {b l V m K : ℝ} (hb : 0 ≤ b) (hl : 1 / 2 ≤ l)
    (hK : 0 ≤ K) (hv : V ≤ K * m) :
    2 * √(V * (16 * l)) + 4 * (4 * b) * (16 * l) + 2 * b ≤
      (2 * √(16 * K) + 260) * (√(m * l) + b * l) := by
  have hl' : 0 ≤ l := by linarith
  have hh : √(V * (16 * l)) ≤ √(16 * K) * √(m * l) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 16*l)).trans_eq (by ring)
  linarith only [hh, mul_le_mul_of_nonneg_left hl hb, sqrt_nonneg (m*l),
    mul_nonneg (sqrt_nonneg (16*K)) (mul_nonneg hb hl')]

theorem ClockLaw.interval_tail (h : ClockLaw X μ) {n i j : ℕ} (hn : 2 ≤ n)
    (hij : i ≤ j) (hj : j ≤ n) {u v : ℤ} (huv : u ≤ v) :
    μ.real {ω | clockIntervalConstant μ X *
      (√((∑ t ∈ Ico i j, ∑ x ∈ Icc u v, clock μ (X 0) (walk (sample X ω) t - x)) * log n) +
        ((v : ℝ) - u + 1) * log n) <
      |∑ t ∈ Ico i j, (clock μ (X 0) (walk (sample X ω) t - u) -
        clock μ (X 0) (walk (sample X ω) t - v))|} ≤
      ((n : ℝ) + 1) * (2 * exp (-(16 * log n))) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hl : 1 / 2 ≤ log n := by
    have hh := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
    rw [log_inv] at hh
    linarith [log_le_log (by norm_num) (show (2 : ℝ) ≤ n by exact_mod_cast hn)]
  have hc (t : ℕ) (x : ℝ) : clock μ (X t) x = clock μ (X 0) x := by
    unfold clock
    exact congrArg (· - |x|) ((h.law t 0).comp
      (show Measurable (fun y : ℝ => |x + y|) by fun_prop)).integral_eq
  have hv (t : ℕ) : (∫ ω, X t ω ^ 2 ∂μ) = ∫ ω, X 0 ω ^ 2 ∂μ :=
    ((h.law t 0).comp (show Measurable (fun y : ℝ => y ^ 2) by fun_prop)).integral_eq
  let b := (v : ℝ) - u + 1
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hb : 0 < b := by unfold b; linarith
  let ℱ : Filtration ℕ M := {
    seq := fun t => walkPast h.meas (i + t)
    mono' := fun _ _ ht => (walkPast h.meas).mono (Nat.add_le_add_left ht i)
    le' := fun _ => (walkPast h.meas).le _ }
  let Y := fun t => X (i + t)
  let S := fun t ω => walk (sample X ω) (i + t)
  let D := clockComparison μ Y S (fun _ _ => u) (fun _ _ => v)
  obtain ⟨hD,hV⟩ := clockComparison_boundedDifferences (ℱ := ℱ) (X := Y) (S := S)
    (n := j - i) (b := b) (A := fun _ _ => u) (B := fun _ _ => v)
    (fun t _ => measurable_walkPast h.meas (Nat.lt_succ_self (i+t)))
    (fun t _ => walkPast_indep h.meas h.indep (i+t))
    (fun t _ => (h.law (i+t) 0).memLp_iff.mpr h.square)
    (fun t _ => (h.law (i+t) 0).integral_eq.trans h.centered)
    (fun t _ z hz => (h.near z hz).trans_eq (hc (i+t) z).symm)
    (fun t _ => measurable_position h.meas (i+t))
    (fun _ _ => measurable_const) (fun _ _ => measurable_const)
    (fun _ _ _ => huv) (fun _ _ _ => le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ ((hD.variance_tail (by positivity) (u := 16 * log n) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left
      (Nat.cast_le.mpr (show j - i ≤ n by omega)) _) (by positivity)))
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [hV] with ω hω
  intro hbad
  let K := 4 * (1 + ∫ x, X 0 x ^ 2 ∂μ)
  let m := ∑ t ∈ Ico i j, ∑ x ∈ Icc u v, clock μ (X 0) (walk (sample X ω) t - x)
  have hK : 0 ≤ K := by have := h.variance; unfold K; positivity
  have hvar : predictableVariance μ ℱ D (j-i) ω ≤ K * m := by
    unfold m K
    rw [sum_Ico_eq_sum_range, mul_sum]
    simpa only [D, Y, S, hv, hc] using hω
  have hth := comparison_threshold hb.le hl hK hvar
  let C := ∑ t ∈ Ico i j, (clock μ (X 0) (walk (sample X ω) t - u) -
    clock μ (X 0) (walk (sample X ω) t - v))
  have hsub : |C - ∑ t ∈ range (j-i), D t ω| ≤ 2 * b := by
    have he (t : ℕ) : walk (sample X ω) (t+1) - walk (sample X ω) t = X t ω := by
      simp [walk, sum_range_succ, sample]
    have hh := clock_interval_comparison μ (X 0) (walk (sample X ω)) u v hij
    rw [abs_of_nonpos (sub_nonpos.mpr huv')] at hh
    refine le_trans (b := 2 * -((u : ℝ) - v)) ?_ (by unfold b; linarith)
    simpa only [C, D, clockComparison, S, Y, clockNoise, hc, he, sum_Ico_eq_sum_range] using hh
  change (2 * √(16 * K) + 260) * (√(m * log n) + b * log n) < |C| at hbad
  change 2 * √(predictableVariance μ ℱ D (j-i) ω * (16 * log n)) +
    4 * (4 * b) * (16 * log n) ≤ |∑ t ∈ range (j-i), D t ω|
  linarith only [hth, hbad, (abs_sub_abs_le_abs_sub C _).trans hsub]

private theorem comparison_cost {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 1)^4 * ((n + 1 : ℝ) * (2 * exp (-(16 * log n)))) ≤ 1 / (n : ℝ)^3 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hpow : exp (16 * log n) = (n : ℝ)^16 := by
    rw [show (16 : ℝ) = ↑(16 : ℕ) by norm_num, exp_nat_mul, exp_log hn₀]
  have h₅ := pow_le_pow_left₀ (by positivity) (show (n : ℝ) + 1 ≤ (n : ℝ)^2 by nlinarith) 5
  have h₃ : (2 : ℝ) ≤ (n : ℝ)^3 :=
    hn'.trans (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0))
  rw [exp_neg, hpow]
  calc
    _ = ((n : ℝ) + 1)^5 * 2 * ((n : ℝ)^16)⁻¹ := by ring
    _ ≤ ((n : ℝ)^2)^5 * (n : ℝ)^3 * ((n : ℝ)^16)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₅ h₃ (by norm_num) (by positivity)) (by positivity)
    _ = _ := by field_simp

/-- A common exceptional event for all deterministic time intervals and all
pairs of integer targets inside a root with at most n unit intervals. -/
theorem ClockLaw.uniform_interval (h : ClockLaw X μ) (r : ℤ) {H n : ℕ} (hH : H ≤ n) (hn : 2 ≤ n) :
    ∃ A : Set Ω, μ.real A ≤ 1 / (n : ℝ)^3 ∧
      ∀ ω ∉ A, ∀ u v : ℤ, r ≤ u → u ≤ v → v ≤ r + H →
        ∀ i j : ℕ, i ≤ j → j ≤ n →
        |∑ t ∈ Ico i j, (clock μ (X 0) (walk (sample X ω) t - u) -
          clock μ (X 0) (walk (sample X ω) t - v))| ≤
        clockIntervalConstant μ X *
          (√((∑ t ∈ Ico i j, ∑ x ∈ Icc u v,
            clock μ (X 0) (walk (sample X ω) t - x)) * log n) +
            ((v : ℝ) - u + 1) * log n) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let R := Icc r (r + H)
  let T := range (n+1)
  let s := ((R ×ˢ R) ×ˢ (T ×ˢ T)).filter (fun p => p.1.1 ≤ p.1.2 ∧ p.2.1 ≤ p.2.2)
  let bad (p : (ℤ × ℤ) × (ℕ × ℕ)) :=
    let (u,v) := p.1
    let (i,j) := p.2
    {ω | clockIntervalConstant μ X *
      (√((∑ t ∈ Ico i j, ∑ x ∈ Icc u v, clock μ (X 0) (walk (sample X ω) t - x)) * log n) +
        ((v : ℝ) - u + 1) * log n) <
      |∑ t ∈ Ico i j, (clock μ (X 0) (walk (sample X ω) t - u) -
        clock μ (X 0) (walk (sample X ω) t - v))|}
  refine ⟨⋃ p ∈ s, bad p, ?_, ?_⟩
  · have hcard : s.card ≤ (n+1)^4 := by
      have hr : R.card ≤ n+1 := by unfold R; rw [Int.card_Icc]; omega
      refine (card_filter_le _ _).trans ?_
      simp only [card_product, T, card_range]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hr)).trans_eq (by ring)
    refine (measureReal_biUnion_finset_le s bad).trans ?_
    let c := ((n : ℝ) + 1) * (2 * exp (-(16 * log n)))
    calc
      _ ≤ ∑ _ ∈ s, c := by
        refine sum_le_sum ?_
        rintro ⟨⟨u,v⟩,i,j⟩ hp
        simp only [s, mem_filter, mem_product, T, mem_range] at hp
        exact h.interval_tail hn hp.2.2 (show j ≤ n by omega) hp.2.1
      _ = (s.card : ℝ) * c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1)^4 * c := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hcard) (by unfold c; positivity)
      _ ≤ _ := comparison_cost hn
  · intro ω hω u v hu huv hv i j hij hj
    by_contra! hbad
    apply hω
    refine Set.mem_iUnion₂.mpr ⟨((u,v),i,j), ?_, hbad⟩
    simp only [s, R, T, mem_filter, mem_product, mem_Icc, mem_range]
    omega

end KiwiLean.P5a
