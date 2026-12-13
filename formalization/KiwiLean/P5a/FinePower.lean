module

public import KiwiLean.P5a.FineInterpolation
public import KiwiLean.P5a.FineMean
public import KiwiLean.P5a.FineWidth
public import KiwiLean.P5a.FineCube
public import KiwiLean.P5a.FineTail

/-!
# Logarithmic powers for increments with a density

A fixed-root occupation estimate with logarithmic power 2p suffices for
a mean LIS estimate with power p. Localize at the next dyadic horizon so
that the terminal observation is covered, then pad by one spatial level.
-/

@[expose] public section
namespace KiwiLean.P5a
open Filter MeasureTheory Real
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

def OccupationPower (X : ℕ → Ω → ℝ) (μ : Measure Ω) (p : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ B : Set Ω, μ.real B ≤ 1 / 8 ∧
    ∀ ω ∉ B, occupation (clock μ (X 0)) (walk (sample X ω)) ((2^N)^2)
      (-(2^(N+k) : ℤ)) (2^(N+k+1)) ≤ C * (2:ℝ)^N * (N:ℝ)^(2*p)

theorem FixedRootEstimate.power (h : FixedRootEstimate X μ) :
    OccupationPower X μ (3/4) := by
  intro k
  obtain ⟨C,hC,hb⟩ := h k
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with N hN
  obtain ⟨B,hB,hu⟩ := hN
  refine ⟨B,hB,fun ω hω => (hu ω hω).trans ?_⟩
  rw [show (2:ℝ)*(3/4) = 3/2 by norm_num, log_pow]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow
    (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))
    (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
    (by norm_num)) (by positivity)

theorem ClockLaw.padded_root (h : ClockLaw X μ) :
    ∃ k : ℕ, ∀ N : ℕ, ∃ A : Set Ω, μ.real A ≤ 1/8 ∧
      ∀ ω ∉ A, ∀ t ≤ (2^N)^2, ((-(2^(N+k) : ℤ)):ℝ)+1 ≤ walk (sample X ω) t ∧
        walk (sample X ω) t ≤ ((-(2^(N+k) : ℤ)):ℝ)+((2^(N+k+1):ℕ):ℝ)-1 := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨j,hj⟩ := h.toIID.dyadic_localization h.square h.centered
  refine ⟨j+2,fun N => ?_⟩
  obtain ⟨A,hA,hS⟩ := hj (N+1)
  refine ⟨A,hA,fun ω hω t ht => ?_⟩
  have ht' : t < (2^(N+1))^2 := ht.trans_lt (Nat.pow_lt_pow_left
    (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (Nat.lt_succ_self _)) (by decide))
  obtain ⟨hl,hu⟩ := abs_le.mp (hS ω hω t ht')
  have hp := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := N+1+j)
  push_cast
  rw [show N+(j+2) = N+1+j+1 by omega, pow_succ _ (N+1+j+1), pow_succ _ (N+1+j)]
  constructor <;> linarith

theorem ClockLaw.fine_power (h : ClockLaw X μ) {a : ℤ → ℝ}
    (he : FineBins.Envelope (X 0) μ a) (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    {p : ℝ} (hp : 0 ≤ p) (hu : OccupationPower X μ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ K * √n * (log n)^p := by
  obtain ⟨k,hk⟩ := h.padded_root
  obtain ⟨C,hC,hb⟩ := hu k
  have ha' : 0 ≤ ∑' j, a j := tsum_nonneg ha
  obtain ⟨K,hK,hm⟩ := FineBins.exists_width ha' hC hp (k+1)
  apply h.toIID.upper_of_dyadic_rpow hp hK
  filter_upwards [hb, eventually_ge_atTop 1] with N hN hn
  obtain ⟨A,hA,hS⟩ := hk N
  obtain ⟨B,hB,hb'⟩ := hN
  obtain ⟨M,hM,h₁,h₂⟩ := hm N hn
  rw [← Nat.add_assoc] at h₁ h₂
  refine le_trans (h.fine_mean_bound (z := -(2^(N+k) : ℤ)) he ha hs (by positivity : 0 < (2:ℕ)^(N+k+1))
    hM (by positivity) hA hB (by simpa only [Int.cast_neg] using hS) ?_) ?_
  · intro ω hω
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb' ω hω)
      (by positivity : 0 ≤ 2*(∑' j, a j))) (by positivity)).trans h₂
  · push_cast
    exact h₁

variable {g : ℝ → ℝ≥0∞}

/-- Summability of the essential suprema of the increment density
converts the occupation bound with exponent 2p to an LIS bound with p. -/
theorem CenteredWalk.density_of_occupation (h : CenteredWalk X μ)
    (hlaw : μ.map (X 0) = volume.withDensity g)
    (hs : (∑' j : ℤ, essSup g (volume.restrict (Set.Icc (j : ℝ) (j+1)))) < ∞)
    {p : ℝ} (hp : 0 ≤ p) (hu : ∀ Y : ℕ → Ω → ℝ, ClockLaw Y μ → OccupationPower Y μ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ K * √n * (log n)^p := by
  obtain ⟨c,hc,hY⟩ := h.normalize
  obtain ⟨a,ha,hs',he⟩ := FineBins.exists_envelope_of_density_scale
    (h.meas 0).aemeasurable hlaw hs hc
  simpa only [meanLis_scale_pos hc] using hY.fine_power he ha hs' hp (hu _ hY)

/-- Unconditional upper bound for increments with a summable density envelope. -/
theorem CenteredWalk.density_upper (h : CenteredWalk X μ)
    (hlaw : μ.map (X 0) = volume.withDensity g)
    (hs : (∑' j : ℤ, essSup g (volume.restrict (Set.Icc (j : ℝ) (j+1)))) < ∞) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ K * √n * (log n)^(3/2:ℝ) :=
  h.density_of_occupation hlaw hs (by norm_num) fun _ hy => hy.cube_dyadic_root

/-- The same fine-level estimates as for the universal power 3/2 give
the sharp power 3/4 for increments with a density. -/
theorem CenteredWalk.density_of_fine (h : CenteredWalk X μ)
    (hlaw : μ.map (X 0) = volume.withDensity g)
    (hs : (∑' j : ℤ, essSup g (volume.restrict (Set.Icc (j : ℝ) (j+1)))) < ∞)
    (hf : ∀ Y : ℕ → Ω → ℝ, ClockLaw Y μ → FineEvent Y μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ K * √n * (log n)^(3/4:ℝ) :=
  h.density_of_occupation hlaw hs (by norm_num) fun _ hy => (hy.fixed_of_fine (hf _ hy)).power

end KiwiLean.P5a
