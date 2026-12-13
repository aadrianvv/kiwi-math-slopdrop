module

public import KiwiLean.P5a.MovingComparison

/-! The moving-target variance bound on one fixed spatial grid, uniformly
over the realized time intervals, separations and moving targets. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real MovingPieces MovingVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
  {m N H n : ℕ} {r : ℤ} {C ρ : ℝ} {A : ℕ → ℤ}

def MovingPieces.GridVariance (μ : Measure Ω) (X : Ω → ℝ) (S : ℕ → ℝ)
    (A : ℕ → ℤ) (m N H n : ℕ) (ρ B : ℝ) : Prop :=
  ∀ (I J : ℕ → ℕ) (D : ℕ → ℝ) (U V : ℕ → ℕ → ℝ),
    (∀ p < N, I p ≤ J p ∧ J p ≤ n) →
    (∀ p k, p < k → k < N → J p ≤ I k) →
    (∀ p < N, D p ∈ Set.Icc (0:ℝ) 1) →
    (∀ p < N, MonotoneOn (U p) (Set.Ico (I p) (J p))) →
    (∀ p < N, ∀ t ∈ Ico (I p) (J p), U p t ∈ Set.Icc (A p : ℝ) (A p + (2:ℝ)^m)) →
    (∀ p < N, ∀ t ∈ Ico (I p) (J p), V p t ∈ Set.Icc (A p : ℝ) (A p + (2:ℝ)^m)) →
    (∀ p < N, ∀ t ∈ Ico (I p) (J p), |U p t - V p t| ≤ (2:ℝ)^m * D p) →
    ∑ p ∈ range N, varianceSum μ X S (U p) (V p) (I p) (J p) ≤
      24 * (1 + ∫ ω, X ω ^ 2 ∂μ) * (2:ℝ)^m *
      (2 * ∑ p ∈ range N, D p * parentMass (clock μ X) S (A p) m (I p) (J p) +
        (32 + 24 * B) * H * (√ρ * log (2 * ρ)^4))

theorem ClockLaw.moving_grid_variance (h : ClockLaw X μ) (hn : 2 ≤ n) (hN : 1 ≤ N)
    (hρ : 1 ≤ ρ) (hH : H = N*2^m) (hL : log n ≤ N)
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2)
    (hA : ∀ p < N, Ico (A p) (A p + ((2^m:ℕ):ℤ)) ⊆ Ico r (r+H))
    (hord : ∀ p k, p < k → k < N → A p + ((2^m:ℕ):ℤ) ≤ A k) :
    ∃ E : Set Ω, μ.real E ≤ ((m:ℝ)+1) * (1/(n:ℝ)^10) ∧ ∀ ω ∉ E,
      occupation (clock μ (X 0)) (walk (sample X ω)) n r H ≤ H*ρ →
      GridVariance μ (X 0) (walk (sample X ω)) A m N H n ρ (movingConstant μ X C) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have hH0 : 0 < H := by rw [hH]; positivity
  have hB : 0 ≤ movingConstant μ X C := by unfold movingConstant; dsimp; positivity
  choose E hE he using fun j : ℕ =>
    h.moving_comparison hn hN (min_le_right j m) hρ hH hL hC hc hA hord
  refine ⟨⋃ j ∈ range (m+1), E j, ?_, ?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun j _ => hE j).trans ?_)
    simp
  intro ω hω hD I J D U V hij ho hd hmono hu hv hsep
  let S := walk (sample X ω)
  let K := clock μ (X 0)
  apply grouped_variance (s := range N) h.square h.centered h.near S hρ
    (Nat.cast_nonneg H) hB A I J D U V (fun _ hp => (hij _ (mem_range.mp hp)).1)
    (fun _ hp => hd _ (mem_range.mp hp)) (fun _ hp => hmono _ (mem_range.mp hp))
    (fun _ hp => hu _ (mem_range.mp hp)) (fun _ hp => hv _ (mem_range.mp hp))
    (fun _ hp => hsep _ (mem_range.mp hp))
  · have hb := parentLabel_orderedBound_of_le hK S 0 hH0 hA hord hD
    simp only [pow_zero, mul_one] at hb
    simpa only [parentMass, parentLabel, pow_zero, Nat.div_one, Nat.cast_pow, Nat.cast_ofNat]
      using hb I J hij ho
  · intro j hj _
    have hj' : j ∈ range (m+1) := mem_range.mpr (by omega)
    have hcomp := he j ω (fun hw => hω (Set.mem_iUnion₂.mpr ⟨j,hj',hw⟩)) hD
    rw [min_eq_left hj] at hcomp
    refine le_trans ?_ (hcomp I J U hij ho (fun p hp t ht => (hu p hp t ht).1))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => level m ρ (D p) = j) (range N))
      (fun _ _ _ => abs_nonneg _))
    apply sum_le_sum
    intro p hp
    simp only [(mem_filter.mp hp).2, S, le_refl]

end KiwiLean.P5a
