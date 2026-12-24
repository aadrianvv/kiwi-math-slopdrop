module

public import KiwiLean.P5a.MovingLevels

/-! # A single variance event on all fine levels and all requisite densities

The number of exponents for the dyadic density is eventually at most
the starting depth plus one. No union bound over realized occupations
or over the competing schedules is needed. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real Filter ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d n : ℕ} {C : ℝ}

private theorem finite_exceptions [IsProbabilityMeasure μ] {a : ℝ}
    (hd : d+1 ≤ n) (ha : 0 ≤ a) (P : ℕ → Ω → Prop)
    (h : ∀ i, ∃ E : Set Ω, μ.real E ≤ a ∧ ∀ ω ∉ E, P i ω) :
    ∃ E : Set Ω, μ.real E ≤ n*a ∧ ∀ ω ∉ E, ∀ i ≤ d, P i ω := by
  choose E hE he using h
  refine ⟨⋃ i ∈ range (d+1), E i, ?_, ?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun i _ => hE i).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) ha
  intro ω hω i hi
  exact he i ω (fun hw => hω (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr (by omega),hw⟩))

/-- The levels can be chosen after observing the path, as can the
dyadic upper bound on the realized density. -/
theorem ClockLaw.moving_uniform (h : ClockLaw X μ) (hn : 2 ≤ n) (hd : 2^d ≤ n)
    (hs : log n ≤ (2:ℝ)^start (log n))
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^7 ∧ ∀ ω ∉ E, ∀ j ≤ d,
      occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤ (2:ℝ)^d * (2:ℝ)^j →
      ∀ m, start (log n) ≤ m → m ≤ d →
        LevelVariance μ (X 0) (walk (sample X ω)) n r d m ((2:ℝ)^j)
          (movingConstant μ X C) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hd' : d+1 ≤ n := d.lt_two_pow_self.trans_le hd
  let a := (n:ℝ) * (1/(n:ℝ)^10)
  let P (j m : ℕ) (ω : Ω) :=
    start (log n) ≤ m → m ≤ d →
    occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤ (2:ℝ)^d * (2:ℝ)^j →
      LevelVariance μ (X 0) (walk (sample X ω)) n r d m ((2:ℝ)^j)
        (movingConstant μ X C)
  have ha : 0 ≤ a := by unfold a; positivity
  have hsingle (j m : ℕ) : ∃ E : Set Ω, μ.real E ≤ a ∧ ∀ ω ∉ E, P j m ω := by
    by_cases hm : start (log n) ≤ m ∧ m ≤ d
    · obtain ⟨E,hE,he⟩ := h.moving_level (ρ := (2:ℝ)^j) hn hm.2
        (hs.trans (pow_le_pow_right₀ (by norm_num) hm.1)) (one_le_pow₀ (by norm_num)) hC hc r
      exact ⟨E, hE.trans (mul_le_mul_of_nonneg_right (show (d:ℝ)+1 ≤ n by exact_mod_cast hd')
          (by positivity)),
        fun ω hω _ _ => he ω hω⟩
    exact ⟨∅, by simpa using ha, fun _ _ h₁ h₂ => False.elim (hm ⟨h₁,h₂⟩)⟩
  obtain ⟨E,hE,he⟩ := finite_exceptions (μ := μ) hd' (mul_nonneg (Nat.cast_nonneg n) ha)
    (fun j ω => ∀ m ≤ d, P j m ω) (fun j => finite_exceptions hd' ha (P j) (hsingle j))
  refine ⟨E,hE.trans_eq ?_,fun ω hω j hj hocc m hm hmd =>
    he ω hω j hj m hmd hm hmd hocc⟩
  unfold a
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp

/-- All dyadic densities in the precise range of `FineEstimates`. -/
def ClockGrid.FineVariance (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ) (n : ℕ)
    (r : ℤ) (d : ℕ) (M C B : ℝ) : Prop :=
  ∀ j : ℕ, (2:ℝ)^j ≤ 2 * (2*M + 256*C^2 + 32*C) * (log n)^3 →
    occupation (clock μ Y) S n r (2^d) / (2:ℝ)^d ≤ (2:ℝ)^j →
    ∀ m, start (log n) ≤ m → m ≤ d → LevelVariance μ Y S n r d m ((2:ℝ)^j) B

theorem ClockLaw.fine_variance (h : ClockLaw X μ) (k : ℕ)
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2) :
    ∀ᶠ N : ℕ in atTop,
      let n := (2^N : ℕ)^2
      let d := N+k+1
      let r := -(2^(N+k) : ℤ)
      ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^7 ∧ ∀ ω ∉ E,
        FineVariance μ (X 0) (walk (sample X ω)) n r d (clockMass μ X)
          (clockIntervalConstant μ X) (movingConstant μ X C) := by
  let A := 2 * (2*clockMass μ X + 256*(clockIntervalConstant μ X)^2 +
    32*clockIntervalConstant μ X)
  have ht : Tendsto (fun N : ℕ => log (↑((2^N)^2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono log_dyadic_lower tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (k+1), eventually_ge_atTop 2,
    ht.eventually_ge_atTop A, ht.eventually (start_large 4 (by norm_num))] with N hk hN ha hs
  let n := (2^N : ℕ)^2
  obtain ⟨hn,hd,_,h₁,_⟩ := dyadic_root_geometry hk
  have h₄ : (log n)^4 ≤ (2:ℝ)^start (log n) := by
    simpa only [Real.rpow_ofNat] using hs
  have hL : log n ≤ (2:ℝ)^start (log n) :=
    (le_self_pow₀ h₁ (by decide : (4:ℕ) ≠ 0)).trans h₄
  obtain ⟨E,hE,he⟩ := h.moving_uniform hn hd hL hC hc (-(2^(N+k) : ℤ))
  refine ⟨E,hE,?_⟩
  intro ω hω j hj hocc
  have hj' : j ≤ N+k+1 := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    calc
      (2:ℝ)^j ≤ A * (log n)^3 := hj
      _ ≤ log n * (log n)^3 := mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans h₁) _)
      _ = (log n)^4 := by ring
      _ ≤ (2:ℝ)^start (log n) := h₄
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (dyadic_start hN)
  apply he ω hω j hj'
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hocc

end KiwiLean.P5a
