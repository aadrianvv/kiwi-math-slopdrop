module

public import KiwiLean.P5a.BlockNoise
public import KiwiLean.P5a.MovingPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Single-step comparisons of trapezoidal and interpolated targets

Both types of targets are convex averages of the integer endpoints of
the enclosing cells. The estimates below are for a fixed starting
position and a single random increment, without a filtration.
-/

@[expose] public section

namespace KiwiLean.P5a

open MeasureTheory Finset
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {A B G : Finset ℤ} {l : ℤ} {b : ℕ} {S x : ℝ}

/-- The block noise at a given position and increment. -/
noncomputable def blockNoiseAt (μ : Measure Ω) (X : Ω → ℝ) (S : ℝ)
    (A : Finset ℤ) (y : ℝ) : ℝ :=
  𝔼 a ∈ A, (clockNoise μ X (S - a) y + clockNoise μ X (S - (a+1 : ℤ)) y) / 2

theorem blockNoise_eq_at (μ : Measure Ω) (X : Ω → ℝ) (R : ℕ → ℝ)
    (A : Finset ℤ) (t : ℕ) :
    blockNoise μ X R A t = blockNoiseAt μ X (R t) A (R (t+1) - R t) := rfl

/-- Convex representation supported on the closed block of integer endpoints. -/
def HasNoiseWeights (μ : Measure Ω) (X : Ω → ℝ) (S : ℝ) (l : ℤ) (b : ℕ)
    (F : ℝ → ℝ) : Prop :=
  ∃ p : ℤ → ℝ, (∀ i ∈ Icc l (l+b), 0 ≤ p i) ∧ (∑ i ∈ Icc l (l+b), p i) = 1 ∧
    ∀ y, F y = ∑ i ∈ Icc l (l+b), p i * clockNoise μ X (S - i) y

theorem interpolatedNoise_weights (μ : Measure Ω) (X : Ω → ℝ) (S : ℝ)
    (hx : x ∈ Set.Icc (l : ℝ) (l + (b : ℝ))) :
    HasNoiseWeights μ X S l b (interpolatedNoise μ X S x) := by
  have hx' : x ∈ Set.Icc (l : ℝ) (↑(l+b : ℤ)) := by simpa using hx
  obtain ⟨p, hp, hp', he⟩ := interpolate_weights hx'
  exact ⟨p, hp, hp', fun y => he (fun i => clockNoise μ X (S - i) y)⟩

theorem blockNoiseAt_weights (μ : Measure Ω) (X : Ω → ℝ) (S : ℝ)
    (hA : A.Nonempty) (ha : A ⊆ Ico l (l+b)) :
    HasNoiseWeights μ X S l b (blockNoiseAt μ X S A) := by
  let p (u i : ℤ) := ((if u = i then (1 : ℝ) else 0) + (if u+1 = i then 1 else 0)) / 2
  have hmem (u) (hu : u ∈ A) : u ∈ Icc l (l+b) ∧ u+1 ∈ Icc l (l+b) := by
    have h := mem_Ico.mp (ha hu)
    simp only [mem_Icc]
    omega
  have he (u) (hu : u ∈ A) (F : ℤ → ℝ) :
      (∑ i ∈ Icc l (l+b), p u i * F i) = (F u + F (u+1)) / 2 := by
    obtain ⟨h₀, h₁⟩ := hmem u hu
    simp only [p, div_mul_eq_mul_div, add_mul, ite_mul, one_mul, zero_mul,
      ← sum_div, sum_add_distrib, sum_ite_eq, ite_eq_left h₀, ite_eq_left h₁]
  refine ⟨fun i => 𝔼 u ∈ A, p u i, ?_, ?_, ?_⟩
  · intro i _
    apply expect_nonneg
    intro u _
    unfold p
    split_ifs <;> norm_num
  · rw [← expect_sum_comm]
    refine (expect_congr rfl (g := fun _ => (1 : ℝ)) fun u hu => ?_).trans (expect_const hA _)
    simpa using he u hu (fun _ => 1)
  · intro y
    simp only [expect_mul, ← expect_sum_comm]
    exact expect_congr rfl fun u hu => (he u hu (fun i => clockNoise μ X (S - i) y)).symm

namespace HasNoiseWeights

variable {F G : ℝ → ℝ} [IsProbabilityMeasure μ]

theorem memLp (hF : HasNoiseWeights μ X S l b F) (hX : MemLp X 2 μ) :
    MemLp (fun ω => F (X ω)) 2 μ := by
  obtain ⟨p, _, _, he⟩ := hF
  simp_rw [he]
  exact memLp_finsetSum _ (f := fun i ω => p i * clockNoise μ X (S - i) (X ω))
    fun i _ => (memLp_clockNoise hX _).const_mul _

theorem centered (hF : HasNoiseWeights μ X S l b F) (hX : MemLp X 2 μ) :
    (∫ ω, F (X ω) ∂μ) = 0 := by
  obtain ⟨p, _, _, he⟩ := hF
  simp_rw [he]
  rw [integral_finsetSum (Icc l (l+b)) (fun i _ =>
    ((memLp_clockNoise hX (S - i)).integrable (by norm_num)).const_mul (p i))]
  simp only [integral_const_mul, integral_clockNoise (hX.integrable (by norm_num)),
    mul_zero, sum_const_zero]

theorem jump (hF : HasNoiseWeights μ X S l b F) (hG : HasNoiseWeights μ X S l b G)
    (hX : Integrable X μ) (y : ℝ) : |F y - G y| ≤ 4 * b := by
  obtain ⟨p, hp, hp', he⟩ := hF
  obtain ⟨q, hq, hq', he'⟩ := hG
  let H := fun i : ℤ => clockNoise μ X (S - i) y
  let T := Icc l (l+b)
  have hj (i) (hi : i ∈ T) (j) (hj : j ∈ T) : |H i - H j| ≤ 4 * b := by
    apply (abs_clockNoise_sub_le hX _ _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [show S - i - (S - j) = (j : ℝ) - i by ring]
    have h₁ := mem_Icc.mp hi
    have h₂ := mem_Icc.mp hj
    exact_mod_cast (show |j - i| ≤ (b : ℤ) from abs_le.mpr ⟨by omega, by omega⟩)
  have hc : F y - G y =
      ∑ i ∈ T, p i * ∑ j ∈ T, q j * (H i - H j) := by
    unfold T H
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq', hp', one_mul, he, he']
  rw [hc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ T, p i * (4 * b) := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_of_nonneg (hp i hi)]
      apply mul_le_mul_of_nonneg_left _ (hp i hi)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ T, q j * (4 * b) := by
          refine sum_le_sum fun j hj' => ?_
          rw [abs_mul, abs_of_nonneg (hq j hj')]
          exact mul_le_mul_of_nonneg_left (hj i hi j hj') (hq j hj')
        _ = _ := by rw [← sum_mul, show ∑ j ∈ T, q j = 1 from hq', one_mul]
    _ = _ := by rw [← sum_mul, show ∑ i ∈ T, p i = 1 from hp', one_mul]

theorem variance (hF : HasNoiseWeights μ X S l b F) (hG : HasNoiseWeights μ X S l b G)
    (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ X u) (hb : 0 < b) :
    (∫ ω, (F (X ω) - G (X ω)) ^ 2 ∂μ) ≤
      8 * (1 + ∫ ω, X ω ^ 2 ∂μ) * b * blockClock (clock μ X) (Ico l (l+b)) S := by
  obtain ⟨p, hp, hp', he⟩ := hF
  obtain ⟨q, hq, hq', he'⟩ := hG
  simp_rw [he, he']
  apply (integral_weighted_clockNoise_sub_sq_le hX hμ hpos S hp hp' hq hq').trans
  have hc := MovingPieces.clock_sum_le (clock_nonneg (hX.integrable (by norm_num)) hμ) S
    (show l < l + (b : ℤ) by omega)
  rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] at hc
  have hnn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
  ring

end HasNoiseWeights

section
variable [IsProbabilityMeasure μ]

theorem abs_blockNoiseAt_sub_le (hX : Integrable X μ) (S y : ℝ)
    (hA : A.Nonempty) (hB : B.Nonempty) (ha : A ⊆ Ico l (l+b)) (hb : B ⊆ Ico l (l+b)) :
    |blockNoiseAt μ X S A y - blockNoiseAt μ X S B y| ≤ 4*b :=
  (blockNoiseAt_weights μ X S hA ha).jump (blockNoiseAt_weights μ X S hB hb) hX y

theorem integral_blockNoiseAt_sub_sq_le (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ X u) (S : ℝ)
    (hA : A.Nonempty) (hB : B.Nonempty) (ha : A ⊆ Ico l (l+b)) (hb : B ⊆ Ico l (l+b)) :
    (∫ ω, (blockNoiseAt μ X S A (X ω) - blockNoiseAt μ X S B (X ω)) ^ 2 ∂μ) ≤
      8 * (1 + ∫ ω, X ω ^ 2 ∂μ) * b * blockClock (clock μ X) (Ico l (l+b)) S := by
  apply (blockNoiseAt_weights μ X S hA ha).variance (blockNoiseAt_weights μ X S hB hb)
    hX hμ hpos
  obtain ⟨i, hi⟩ := hA
  have := mem_Ico.mp (ha hi)
  omega

theorem abs_interpolatedNoise_sub_block_le (hX : Integrable X μ) (S y : ℝ)
    (hx : x ∈ Set.Icc (l : ℝ) (l + (b : ℝ))) (hA : A.Nonempty) (ha : A ⊆ Ico l (l+b)) :
    |interpolatedNoise μ X S x y - blockNoiseAt μ X S A y| ≤ 4*b :=
  (interpolatedNoise_weights μ X S hx).jump (blockNoiseAt_weights μ X S hA ha) hX y

theorem integral_interpolatedNoise_sub_block_sq_le (hX : MemLp X 2 μ)
    (hμ : ∫ ω, X ω ∂μ = 0) (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ X u) (S : ℝ)
    (hx : x ∈ Set.Icc (l : ℝ) (l + (b : ℝ))) (hA : A.Nonempty) (ha : A ⊆ Ico l (l+b)) :
    (∫ ω, (interpolatedNoise μ X S x (X ω) - blockNoiseAt μ X S A (X ω)) ^ 2 ∂μ) ≤
      8 * (1 + ∫ ω, X ω ^ 2 ∂μ) * b * blockClock (clock μ X) (Ico l (l+b)) S := by
  apply (interpolatedNoise_weights μ X S hx).variance (blockNoiseAt_weights μ X S hA ha)
    hX hμ hpos
  obtain ⟨i, hi⟩ := hA
  have := mem_Ico.mp (ha hi)
  omega

end

variable {K : ℝ → ℝ}

theorem subblock_clock_le (hK : ∀ x, 0 ≤ K x) (hA : A.Nonempty) (ha : A ⊆ G) (S : ℝ) :
    blockClock K A S ≤ (G.card : ℝ) / A.card * blockClock K G S := by
  have hgp : 0 < (G.card : ℝ) := by exact_mod_cast card_pos.mpr (hA.mono ha)
  have hap : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  unfold blockClock
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
  have h : ∑ a ∈ A, cellClock K a S ≤ ∑ a ∈ G, cellClock K a S :=
    sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => cellClock_nonneg hK _ _)
  refine (div_le_div_of_nonneg_right h hap.le).trans_eq ?_
  field_simp

/-- The clock discrepancy over any set of times is bounded in terms of
the larger block's clock over the same times and the ratio of sizes. -/
theorem abs_subblock_clock_sum_le (hK : ∀ x, 0 ≤ K x) (hA : A.Nonempty) (ha : A ⊆ G)
    (R : ℕ → ℝ) (T : Finset ℕ) :
    |(∑ t ∈ T, blockClock K A (R t)) - (∑ t ∈ T, blockClock K G (R t))| ≤
      (G.card : ℝ) / A.card * ∑ t ∈ T, blockClock K G (R t) := by
  have hap : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have h1 : 1 ≤ (G.card : ℝ) / A.card :=
    (one_le_div hap).mpr (Nat.cast_le.mpr (card_le_card ha))
  have hg : 0 ≤ ∑ t ∈ T, blockClock K G (R t) := sum_nonneg fun _ _ => blockClock_nonneg hK _ _
  rw [abs_sub_le_iff]
  constructor
  · apply (sub_le_self _ hg).trans
    rw [mul_sum]
    exact sum_le_sum fun _ _ => subblock_clock_le hK hA ha _
  · exact (sub_le_self _ (sum_nonneg fun _ _ => blockClock_nonneg hK _ _)).trans
      (le_mul_of_one_le_left hg h1)

theorem abs_subblock_clock_sum_Ico_le (hK : ∀ x, 0 ≤ K x) (hA : A.Nonempty)
    (ha : A ⊆ Ico l (l+b)) (R : ℕ → ℝ) (T : Finset ℕ) :
    |∑ t ∈ T, (blockClock K A (R t) - blockClock K (Ico l (l+b)) (R t))| ≤
      (b : ℝ) / A.card * ∑ t ∈ T, blockClock K (Ico l (l+b)) (R t) := by
  rw [sum_sub_distrib]
  simpa only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] using
    abs_subblock_clock_sum_le hK hA ha R T

end KiwiLean.P5a
