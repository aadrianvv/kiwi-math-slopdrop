module

public import KiwiLean.P5a.MovingCanonical
public import KiwiLean.P5a.BlockVariance

/-! # Exact variance decomposition for retained target increments

The common part cancels the reference block noise. On each of the
other two pieces the target is compared to the same fixed block. The
variance here integrates a fresh increment with all path data frozen. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {S : ℕ → ℝ} {n m d : ℕ} {r : ℤ}

noncomputable def maskedNoise (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ)
    (P : Finset ℤ) (I : Finset ℕ) (U : ℕ → ℝ) (t : ℕ) (y : ℝ) : ℝ :=
  if t ∈ I then interpolatedNoise μ Y (S t) (U t) y - blockNoiseAt μ Y (S t) P y else 0

noncomputable def frozenVariance (μ : Measure Ω) (Y : Ω → ℝ) (n : ℕ) (F : ℕ → ℝ → ℝ) :=
  ∑ t ∈ range n, ∫ ω, (F t (Y ω))^2 ∂μ

theorem frozen_masked [IsProbabilityMeasure μ] (hY : MemLp Y 2 μ)
    (hμ : ∫ ω, Y ω ∂μ = 0) (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u)
    (p : ClockNode m) {I J : Finset ℕ} (hi : I ⊆ range n) (hj : J ⊆ range n)
    (U V : ℕ → ℝ)
    (hu : ∀ t, U t ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)))
    (hv : ∀ t, V t ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ))) :
    let F := maskedNoise μ Y S (block r d p)
    let L := nodeClock (clock μ Y) S r d p
    frozenVariance μ Y n (fun t y => F J V t y - F I U t y) ≤
      targetVariance μ Y S (I ∩ J) U V + 8 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * width d m *
        ((∑ t ∈ I \ J, L t) + ∑ t ∈ J \ I, L t) := by
  intro F L
  let A := 8 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * width d m
  let W := fun t => ∫ ω, (interpolatedNoise μ Y (S t) (U t) (Y ω) -
    interpolatedNoise μ Y (S t) (V t) (Y ω)) ^ 2 ∂μ
  have h₀ (t : ℕ) (x : ℝ)
      (hx : x ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ))) :
      (∫ ω, (interpolatedNoise μ Y (S t) x (Y ω) -
        blockNoiseAt μ Y (S t) (block r d p) (Y ω))^2 ∂μ) ≤ A * L t :=
    integral_interpolatedNoise_sub_block_sq_le hY hμ hpos (S t) hx
      (block_nonempty _ _ _) (subset_refl _)
  have he (t : ℕ) :
      (∫ ω, (F J V t (Y ω) - F I U t (Y ω))^2 ∂μ) ≤
        (if t ∈ I ∩ J then W t else 0) +
        A * ((if t ∈ I \ J then L t else 0) + if t ∈ J \ I then L t else 0) := by
    by_cases hI : t ∈ I
    · by_cases hJ : t ∈ J
      · simp [F, maskedNoise, hI, hJ, W, sub_sub_sub_cancel_right,
          sub_sq_comm (interpolatedNoise μ Y (S t) (V t) _)]
      · simpa [F, maskedNoise, hI, hJ, sub_sq_comm (blockNoiseAt μ Y (S t) (block r d p) _)]
          using h₀ t (U t) (hu t)
    · by_cases hJ : t ∈ J
      · simpa [F, maskedNoise, hI, hJ] using h₀ t (V t) (hv t)
      · simp [F, maskedNoise, hI, hJ]
  unfold frozenVariance
  refine (sum_le_sum (s := range n) fun t _ => he t).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_ite_mem, sum_ite_mem, sum_ite_mem,
    inter_eq_right.mpr (inter_subset_left.trans hi),
    inter_eq_right.mpr (sdiff_subset.trans hi), inter_eq_right.mpr (sdiff_subset.trans hj)]
  rfl

/-- Weighted aggregation on disjoint time supports costs only the
largest squared weight, regardless of the number of selected labels. -/
theorem frozen_disjoint {ι : Type*} (μ : Measure Ω) (Y : Ω → ℝ) (n : ℕ)
    (Q : Finset ι) (I : ι → Finset ℕ) (F : ι → ℕ → ℝ → ℝ) (a : ι → ℝ)
    (hd : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → Disjoint (I i) (I j))
    (hf : ∀ i ∈ Q, ∀ t ∉ I i, ∀ y, F i t y = 0) (ha : ∀ i ∈ Q, |a i| ≤ 2) :
    frozenVariance μ Y n (fun t y => ∑ i ∈ Q, a i * F i t y) ≤
      4 * ∑ i ∈ Q, frozenVariance μ Y n (F i) := by
  classical
  unfold frozenVariance
  rw [sum_comm (s := Q), mul_sum]
  refine sum_le_sum fun t _ => ?_
  by_cases hh : ∃ i ∈ Q, t ∈ I i
  · obtain ⟨i,hi,ht⟩ := hh
    have he (y) : (∑ j ∈ Q, a j * F j t y) = a i * F i t y := by
      apply sum_eq_single_of_mem i hi
      intro j hj hji
      rw [hf j hj t (fun h => disjoint_left.mp (hd j hj i hi hji) h ht) y, mul_zero]
    simp_rw [he, mul_pow]
    rw [integral_const_mul]
    have hsq : (a i)^2 ≤ 4 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (ha i hi) 2
      norm_num [sq_abs] at hh
      exact hh
    exact mul_le_mul hsq
      (single_le_sum (f := fun j => ∫ ω, (F j t (Y ω))^2 ∂μ)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hi)
      (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  · have he (y) : (∑ j ∈ Q, a j * F j t y) = 0 := by
      exact sum_eq_zero fun j hj => by rw [hf j hj t (fun h => hh ⟨j,hj,h⟩) y, mul_zero]
    have hnn : 0 ≤ 4 * ∑ i ∈ Q, ∫ ω, (F i t (Y ω))^2 ∂μ :=
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    simpa only [he, sq, zero_mul, integral_zero] using hnn

end KiwiLean.P5a.ClockGrid
