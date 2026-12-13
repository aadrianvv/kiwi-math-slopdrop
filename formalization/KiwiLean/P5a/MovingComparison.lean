module

public import KiwiLean.P5a.DenseComparison
public import KiwiLean.P5a.MovingLabels
public import KiwiLean.P5a.MovingTimes
public import KiwiLean.P5a.MovingReindex

/-! Compare the clock of each moving target's enlarged subblock with its
parent clock. All positions, time intervals and targets can be chosen
after observing the walk, with only the spatial grid fixed. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real MovingPieces

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
  {j m N H n : ℕ} {r : ℤ} {C ρ : ℝ} {A : ℕ → ℤ}

noncomputable def movingConstant (μ : Measure Ω) (X : ℕ → Ω → ℝ) (C : ℝ) :=
  let D := 100*(C+12)
  20*C + 56*(√(8 * (1 + ∫ x, X 0 x ^ 2 ∂μ) * D)+4*D)

def MovingPieces.Comparison (K : ℝ → ℝ) (S : ℕ → ℝ) (A : ℕ → ℤ)
    (m j N H n : ℕ) (ρ B : ℝ) : Prop :=
  ∀ (I J : ℕ → ℕ) (U : ℕ → ℕ → ℝ),
    (∀ p < N, I p ≤ J p ∧ J p ≤ n) →
    (∀ p k, p < k → k < N → J p ≤ I k) →
    (∀ p < N, ∀ t ∈ Ico (I p) (J p), (A p : ℝ) ≤ U p t) →
    ∑ p ∈ range N, |enlargedMass K S (A p) (2^(m-j)) (2^j) (I p) (J p) (U p) -
        parentMass K S (A p) m (I p) (J p)| ≤
      B * H * (√((2:ℝ)^j*ρ*log (2*ρ)) + (2:ℝ)^j*log (2*ρ))

theorem ClockLaw.moving_comparison (h : ClockLaw X μ) (hn : 2 ≤ n) (hN : 1 ≤ N)
    (hj : j ≤ m) (hρ : 1 ≤ ρ) (hH : H = N*2^m) (hL : log n ≤ N)
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2)
    (hA : ∀ p < N, Ico (A p) (A p + ((2^m:ℕ):ℤ)) ⊆ Ico r (r+H))
    (hord : ∀ p k, p < k → k < N → A p + ((2^m:ℕ):ℤ) ≤ A k) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E,
      occupation (clock μ (X 0)) (walk (sample X ω)) n r H ≤ H*ρ →
      Comparison (clock μ (X 0)) (walk (sample X ω)) A m j N H n ρ (movingConstant μ X C) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  let s := C * (2:ℝ)^(m-j)
  have hs : ((2^j:ℕ):ℝ)*s = C*((2^m:ℕ):ℝ) := by
    unfold s
    push_cast
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hj]
  have hs' := (le_mul_of_one_le_left (Nat.cast_nonneg _) hC).trans hs.ge
  have hH' : (H:ℝ) = N*((2^m:ℕ):ℝ) := by rw [hH, Nat.cast_mul]
  have hH0 : 0 < H := by rw [hH]; positivity
  obtain ⟨E,hE,he⟩ := h.dense_comparison hn (by positivity : 0 < (2:ℕ)^m) hN
    (by exact one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ (2:ℕ)^j) hρ hH' hC hL hs' hs.le
    (fun _ : Unit => []) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => parentLabel A m j) (fun _ => enlargedLabel A m j) (fun _ => parentLabel A m j)
  refine ⟨E,hE,?_⟩
  intro ω hω hD I J U hIJ horder hU
  let S := walk (sample X ω)
  let K := clock μ (X 0)
  have hs0 : 0 < s := by unfold s; positivity
  have hclock (i : ℕ) (_hi : i < N*2^j) :
      ClockCut.Valid (DensePolicy.P μ X (parentLabel A m j) ω i) s := by
    refine ⟨hs0, fun _ => blockClock_nonneg hK _ _, ?_⟩
    intro t
    unfold DensePolicy.P blockClock
    apply expect_le (parentLabel_nonempty _ _ _ _)
    intro a _
    unfold cellClock
    have hh : C ≤ s := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    linarith only [hc (walk (sample X ω) t - a), hc (walk (sample X ω) t - (a+1 : ℤ)), hh]
  have hv := labelCut_valid A m j U hIJ horder hclock hs0
  have ho := parentLabel_orderedBound_of_le hK S j hH0 hA hord hD
  have hl := log_nonneg (by linarith : 1 ≤ 2*ρ)
  have hb := he ω hω () _ _ (by simp only [List.length_nil, Nat.cast_zero]; positivity)
    hv ho (fun i _ => parentLabel_eq _ _ _ _) (fun i _ => enlargedLabel_nonempty _ _ _ _)
    (fun i _ => parentLabel_nonempty _ _ _ _) (fun i _ => enlargedLabel_subset A hj i)
    (fun _ _ => Subset.rfl) (fun i _ => enlargedLabel_card_le A hj i)
    (fun i _ => parentLabel_card_le A m j i)
  let f := fun p r => |∑ t ∈ piece (A p) (2^(m-j)) (2^j) (I p) (J p) (U p) r,
    (blockClock K (enlarged (A p) (2^(m-j)) (2^j) r) (S t) -
      blockClock K (Ico (A p) (A p+2^m)) (S t))|
  refine le_trans (b := ∑ p ∈ range N, ∑ u ∈ range (2^j), f p u)
    (sum_le_sum fun p hp => enlarged_abs_le K S (A p) hj (hIJ p (mem_range.mp hp)).1
      (U p) (hU p (mem_range.mp hp))) ?_
  rw [← sum_range_div_mod (by positivity : 0 < (2:ℕ)^j) f]
  simpa only [f, K, S, piece, labelCut, enlargedLabel, parentLabel, Nat.cast_pow,
    Nat.cast_ofNat, movingConstant, Nat.add_zero] using hb

end KiwiLean.P5a
