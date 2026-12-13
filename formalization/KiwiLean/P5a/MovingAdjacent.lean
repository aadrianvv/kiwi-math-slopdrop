module

public import KiwiLean.P5a.MovingSparse
public import KiwiLean.P5a.MovingMask

/-! # Frozen variance for weighted adjacent-level comparisons

This gives the first variance estimate of (5), retaining the actual
subinterval error sum. No predictability of the optimizing schedule is
needed: all data here are frozen after the walk has been observed. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset MeasureTheory Real

set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {S : ℕ → ℝ} {z : ℕ → ℤ} {n m d : ℕ} {r : ℤ} {ρ B c : ℝ}

/-- The unnormalized comparison increment, with a variable input y
for the fresh step. -/
noncomputable def comparisonIncrement (μ : Measure Ω) (Y : Ω → ℝ)
    (S : ℕ → ℝ) (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ)
    (p : ClockNode m) (t : ℕ) (y : ℝ) : ℝ :=
  let J := canonicalCuts (clock μ Y) S z n r d c
  let U := canonicalTarget (clock μ Y) S z n r d c
  let F := maskedNoise μ Y S (block r d p)
  F (J (m+1) (clockChild p false)) (U (m+1) (clockChild p false)) t y +
  F (J (m+1) (clockChild p true)) (U (m+1) (clockChild p true)) t y -
  F (J m p) (U m p) t y

theorem comparisonIncrement_sum (hK : ∀ x, 0 ≤ clock μ Y x)
    (hc : 0 < c) (hC : ∀ x, clock μ Y x ≤ c/2)
    (hz : Monotone z) (hm : m+1 < d) (p : ClockNode (m+1)) :
    ∑ t ∈ range n, comparisonIncrement μ Y S z n r d c p t (S (t+1) - S t) =
      width d (m+1) * canonicalComparison μ Y S z n r d c
        (canonicalNoise μ Y S z n r d c) (m+1) p := by
  have hj := canonicalCuts_control hK hc hC hz S n r d
  have hr {l : ℕ} (hl : l < d) (q : ClockNode (l+1)) :
      canonicalCuts (clock μ Y) S z n r d c (l+1) q ⊆ range n :=
    (hj.inside _ hl q).trans (times_subset _ _ _)
  have hw : 0 < (width d (m+1) : ℝ) := Nat.cast_pos.mpr (width_pos _ _)
  dsimp only [canonicalComparison, cutComparison]
  rw [mul_div_cancel₀ _ hw.ne']
  simp only [comparisonIncrement, maskedNoise, sum_sub_distrib, sum_add_distrib, sum_ite_mem,
    inter_eq_right.mpr (hr (show m < d by omega) p),
    inter_eq_right.mpr (hr hm (clockChild p false)),
    inter_eq_right.mpr (hr hm (clockChild p true)), cutNoise, canonicalNoise, blockNoise_eq_at]

theorem comparisonIncrement_support (hK : ∀ x, 0 ≤ clock μ Y x)
    (hc : 0 < c) (hC : ∀ x, clock μ Y x ≤ c/2) (hz : Monotone z) (hm : m+1 < d)
    (p : ClockNode (m+1)) (t : ℕ) (ht : t ∉ times z n (block r d p)) (y : ℝ) :
    comparisonIncrement μ Y S z n r d c p t y = 0 := by
  have hj := canonicalCuts_control hK hc hC hz S n r d
  have h₀ (b : Bool) : t ∉ canonicalCuts (clock μ Y) S z n r d c (m+2) (clockChild p b) := by
    intro ht'
    apply ht
    rw [times_split z n hm p]
    have h := hj.inside _ hm _ ht'
    cases b
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have h₁ : t ∉ canonicalCuts (clock μ Y) S z n r d c (m+1) p :=
    fun ht' => ht (hj.inside _ (by omega) _ ht')
  simp [comparisonIncrement, maskedNoise, h₀, h₁]

private theorem comparison_one [IsProbabilityMeasure μ] (hY : MemLp Y 2 μ)
    (hμ : ∫ ω, Y ω ∂μ = 0) (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u)
    (hc : 0 < c) (hC : ∀ x, clock μ Y x ≤ c/2)
    (hz : Monotone z) (hm : m+1 < d) (p : ClockNode (m+1)) :
    let J := canonicalCuts (clock μ Y) S z n r d c
    let U := canonicalTarget (clock μ Y) S z n r d c
    let w := (width d (m+1) : ℝ)
    let T := fun b => targetVariance μ Y S (J (m+1) p ∩ J (m+2) (clockChild p b))
      (U (m+1) p) (U (m+2) (clockChild p b))
    frozenVariance μ Y n (comparisonIncrement μ Y S z n r d c p) ≤
      T false + T true + 8 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * w * (12 * c * w) := by
  intro J U w T
  let I := J (m+1) p
  let R := fun b => J (m+2) (clockChild p b)
  let W := fun b => U (m+2) (clockChild p b)
  let V := fun t => if t ∈ R false then W false t else W true t
  let F := maskedNoise μ Y S (block r d p)
  have hK := clock_nonneg (hY.integrable (by norm_num)) hμ
  have hj := canonicalCuts_control hK hc hC hz S n r d
  have hi : I ⊆ range n := (hj.inside m (by omega) p).trans (times_subset _ _ _)
  have hr (b : Bool) : R b ⊆ range n := (hj.inside _ hm _).trans (times_subset _ _ _)
  have hd : Disjoint (R false) (R true) :=
    (times_children_disjoint z n r d p).mono (hj.inside _ hm _) (hj.inside _ hm _)
  have hv (t) : V t ∈ Set.Icc (left r d p : ℝ) (left r d p + w) := by
    unfold V
    split
    · exact child_target_bounds hm p false t
    · exact child_target_bounds hm p true t
  have he : comparisonIncrement μ Y S z n r d c p =
      fun t y => F (R false ∪ R true) V t y - F I (U (m+1) p) t y := by
    funext t y
    change F (R false) (W false) t y + F (R true) (W true) t y -
      F I (U (m+1) p) t y = _
    by_cases h₁ : t ∈ R false
    · have h₂ : t ∉ R true := disjoint_left.mp hd h₁
      simp [F, maskedNoise, V, h₁, h₂]
    · simp [F, maskedNoise, V, h₁]
  have hT : targetVariance μ Y S (I ∩ (R false ∪ R true)) (U (m+1) p) V =
      T false + T true := by
    rw [targetVariance, inter_union_distrib_left, sum_union
      (hd.mono inter_subset_right inter_subset_right)]
    congr 1
    · apply sum_congr rfl
      intro t ht
      simp only [V, ite_eq_left (mem_inter.mp ht).2]
      rfl
    · apply sum_congr rfl
      intro t ht
      have ht' : t ∉ R false := disjoint_left.mp hd.symm (mem_inter.mp ht).2
      simp only [V, ite_eq_right ht']
      rfl
  have hl := hj.adjacent_loss hK hm p
  have hnn : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [he, ← hT]
  refine (frozen_masked (S := S) hY hμ hpos p hi (union_subset (hr false) (hr true))
    (U (m+1) p) V (fun t => canonicalTarget_bounds p t) hv).trans ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hl.trans_eq (by unfold w; ring)

/-- First line of (5) with the actual comparison errors retained.
The estimate is uniform over the chosen parent set and its weights. -/
theorem LevelVariance.weighted_adjacent [IsProbabilityMeasure μ]
    (h : LevelVariance μ Y S n r d (m+1) ρ B) (hY : MemLp Y 2 μ)
    (hμ : ∫ ω, Y ω ∂μ = 0) (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u)
    (hc : 0 < c) (hC : ∀ x, clock μ Y x ≤ c/2)
    (hz : Monotone z) (hm : m+1 < d) (Q : Finset (ClockNode (m+1)))
    (e a : ClockNode (m+1) → ℝ) (he : ∀ p ∈ Q, SplitErrors (clock μ Y) S z n r d p (e p))
    (ha : ∀ p ∈ Q, |a p| ≤ 2) :
    let D := density (clock μ Y) S z n r d
    let w := (width d (m+1) : ℝ)
    let A := (1 + ∫ ω, Y ω ^ 2 ∂μ) * w
    frozenVariance μ Y n (fun t y => ∑ p ∈ Q,
      a p * comparisonIncrement μ Y S z n r d c p t y) ≤
      4 * (2 * (24 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * w *
        (2 * ∑ p ∈ Q, (6 * c * w + w / 2 * splitImbalance D p + 3 * e p) +
          (32 + 24 * B) * (2:ℝ)^d * (√ρ * log (2 * ρ)^4))) +
        Q.card * (8 * A * (12 * c * w))) := by
  intro D w A
  have hK := clock_nonneg (hY.integrable (by norm_num)) hμ
  have h₁ := h.sparse_adjacent hK hc hC hz hm false Q e he
  have h₂ := h.sparse_adjacent hK hc hC hz hm true Q e he
  refine (frozen_disjoint μ Y n Q (fun p => times z n (block r d p))
    (comparisonIncrement μ Y S z n r d c) a
    (fun _ _ _ _ hpq => times_disjoint z n (by omega) hpq)
    (fun p _ => comparisonIncrement_support hK hc hC hz hm p) ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  refine (sum_le_sum (s := Q) fun p _ =>
    comparison_one (S := S) (n := n) (r := r) hY hμ hpos hc hC hz hm p).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)
    (le_of_eq (by unfold A; ring))

end KiwiLean.P5a.ClockGrid
