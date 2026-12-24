module

public import KiwiLean.P5a.FineOccupation
public import KiwiLean.P5a.LogCube

/-! Isolate the estimates that remain for the fine levels. The interval
bound and all comparisons at early levels are supplied by the walk. -/
@[expose] public section
namespace KiwiLean.P5a
open ClockGrid MeasureTheory Real Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

noncomputable def clockMass (μ : Measure Ω) (X : ℕ → Ω → ℝ) :=
  4 * (∫ ω, X 0 ω ^ 2 ∂μ) + 2 * ∫ ω, |X 0 ω| ∂μ

def FineEvent (X : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
    let n := (2^N : ℕ)^2
    let d := N+k+1
    let r := -(2^(N+k) : ℤ)
    ∃ E : Set Ω, μ.real E ≤ 1/16 ∧ ∀ ω ∉ E,
      let K := clock μ (X 0)
      let S := walk (sample X ω)
      IntervalComparison K S n r (2^d) (clockIntervalConstant μ X) (log n) →
      FineEstimates K S n r d (log n) (clockMass μ X) (clockIntervalConstant μ X) B

theorem dyadic_start {N k : ℕ} (hN : 2 ≤ N) :
    start (log (↑((2^N)^2 : ℕ) : ℝ)) ≤ N+k+1 := by
  refine le_trans (b := N) (Nat.ceil_le.mpr ?_) (by omega)
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (1:ℝ) ≤ N := by linarith
  have h : log (↑((2^N)^2 : ℕ) : ℝ) ≤ (N:ℝ)^4 := by
    push_cast
    rw [log_pow, log_pow]
    push_cast
    apply le_trans _ (pow_le_pow_right₀ hp (by decide : 2 ≤ 4))
    nlinarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2)) (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) N)]
  refine (rpow_le_rpow ((Nat.cast_nonneg N).trans (log_dyadic_lower N)) h
    (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [← rpow_natCast_mul (by positivity)]
  norm_num

theorem ClockLaw.fixed_of_fine (h : ClockLaw X μ) (hf : FineEvent X μ) :
    FixedRootEstimate X μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  intro k
  obtain ⟨B,hB,hfine⟩ := hf k
  let C := clockIntervalConstant μ X
  let M := clockMass μ X
  have hc : 0 < C := clockIntervalConstant_pos h
  have hu : 0 < upperConstant M (4*C) B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨upperConstant M (4*C) B * (2:ℝ)^(k+1) * (2:ℝ)^(3/2:ℝ),by positivity,?_⟩
  filter_upwards [hfine, eventually_ge_atTop (k+1), eventually_ge_atTop 2] with N hfN hk hN
  let n := (2^N : ℕ)^2
  obtain ⟨hn,hh,hh',hl,hd⟩ := dyadic_root_geometry hk
  obtain ⟨A,ha,ha'⟩ := h.uniform_interval (-(2^(N+k) : ℤ)) hh hn
  obtain ⟨E,he,he'⟩ := hfN
  refine ⟨A ∪ E, (measureReal_union_le _ _).trans ((add_le_add ha he).trans ?_),?_⟩
  · have hn' : 4 ≤ n := (by decide : 4 ≤ ((2:ℕ)^2)^2).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hN) 2)
    have h₄ : (4:ℝ) ≤ n := by exact_mod_cast hn'
    have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4^3)
      (pow_le_pow_left₀ (by norm_num) h₄ 3)
    exact (add_le_add_left h₁ _).trans (by norm_num)
  intro ω hω
  have hi : IntervalComparison (clock μ (X 0)) (walk (sample X ω)) n (-(2^(N+k) : ℤ))
      (2^(N+k+1)) C (log n) := ha' ω (fun h => hω (Or.inl h))
  have hs := hi.sharp (clock_nonneg (h.square.integrable (by norm_num)) h.centered)
    (sum_clock_le h.square h.centered) hc.le hB hl hd (dyadic_start hN) hh'
    (he' ω (fun h => hω (Or.inr h)) hi)
  refine ((div_le_iff₀ (by positivity)).mp hs).trans_eq ?_
  change upperConstant M (4*C) B * (log (↑((2^N)^2 : ℕ) : ℝ)) ^ (3/2:ℝ) * _ = _
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_ofNat,
    Real.mul_rpow (by norm_num) (log_nonneg (one_le_pow₀ (by norm_num))),
    Nat.add_assoc N k 1, pow_add]
  ring

theorem CenteredWalk.upper_of_fine (h : CenteredWalk X μ)
    (hf : ∀ Y : ℕ → Ω → ℝ, ClockLaw Y μ → FineEvent Y μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, meanLis X μ n ≤ C * target n :=
  h.upper_of_occupation fun Y hy => hy.fixed_of_fine (hf Y hy)

end KiwiLean.P5a
