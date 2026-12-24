module

public import KiwiLean.P5a.MovingPolicy
public import KiwiLean.P5a.DenseDecode
public import KiwiLean.P5a.BlockVariance

/-!
# Predictable comparisons on decoded intervals

A cell average is interpolated noise at the midpoint. Consequently a single
uniform average over pairs of cells suffices for each block comparison.
The decoder decides the activity of each label from the walk prefix.
-/

@[expose] public section
namespace KiwiLean.P5a.DensePolicy

open MeasureTheory Finset
open scoped BigOperators Classical

variable {Ω : Type*} [m : MeasurableSpace Ω]

noncomputable def P (μ : Measure Ω) (X : ℕ → Ω → ℝ) (G : ℕ → Finset ℤ)
    (ω : Ω) (i t : ℕ) : ℝ :=
  blockClock (clock μ (X 0)) (G i) (walk (sample X ω) t)

noncomputable def policy (μ : Measure Ω) (X : ℕ → Ω → ℝ) (M : ℕ)
    (G B F : ℕ → Finset ℤ) (σ : ℕ → ℝ) (s : ℝ) (l : List (ℕ × ℕ)) :
    MovingPolicy Ω ((_ : ℕ) × (ℤ × ℤ)) where
  terms _ := (range M).sigma (fun i => B i ×ˢ F i)
  A k _ _ := (k.2.1 : ℝ) + 1/2
  B k _ _ := (k.2.2 : ℝ) + 1/2
  W k t ω := if DenseDecode.active (P μ X G ω) (fun _ => s) l k.1 t then
    σ k.1 / (B k.1 ×ˢ F k.1).card else 0

theorem measurable_P {μ : Measure Ω} {X : ℕ → Ω → ℝ} (h : ClockLaw X μ)
    (G : ℕ → Finset ℤ) {t : ℕ} (i r : ℕ) (hr : r < t) :
    Measurable[walkPast h.meas t] (fun ω => P μ X G ω i r) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hk := (lipschitzWith_clock (h.square.integrable (by norm_num))).continuous
  have hc : Continuous (blockClock (clock μ (X 0)) (G i)) := by
    unfold blockClock cellClock
    simp only [expect_eq_sum_div_card]
    fun_prop
  exact hc.measurable.comp ((measurable_position h.meas r).mono
    ((walkPast h.meas).mono hr.le) le_rfl)

theorem predictable {μ : Measure Ω} {X : ℕ → Ω → ℝ} (h : ClockLaw X μ) (M : ℕ)
    (G B F : ℕ → Finset ℤ) (σ : ℕ → ℝ) (s : ℝ) (l : List (ℕ × ℕ)) (n : ℕ) :
    (policy μ X M G B F σ s l).Predictable (walkPast h.meas) n := by
  refine ⟨fun _ _ _ _ => measurable_const, fun _ _ _ _ => measurable_const, ?_⟩
  intro t _ k _
  exact Measurable.ite (@DenseDecode.measurable_active t (fun _ => s) l Ω
    (walkPast h.meas t) (P μ X G) (measurable_P h G) k.1) measurable_const measurable_const

private theorem midpoint (μ : Measure Ω) (Y : Ω → ℝ) (S : ℝ) (a : ℤ) (y : ℝ) :
    interpolatedNoise μ Y S ((a : ℝ) + 1/2) y =
      (clockNoise μ Y (S - a) y + clockNoise μ Y (S - (a+1 : ℤ)) y) / 2 := by
  have ha : (a : ℝ) + 1/2 ∈ Set.Icc (a : ℝ) (a+1) := ⟨by linarith, by linarith⟩
  rw [interpolatedNoise, interpolate_on_cell _ ha]
  ring

private theorem average {B F : Finset ℤ} (hB : B.Nonempty) (hF : F.Nonempty)
    (σ : ℝ) (f : ℤ → ℝ) :
    ∑ k ∈ B ×ˢ F, σ / (B ×ˢ F).card * (f k.1 - f k.2) =
      σ * ((𝔼 i ∈ B, f i) - (𝔼 i ∈ F, f i)) := by
  rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc, ← expect_eq_sum_div_card,
    expect_product]
  simp only [expect_sub_distrib, expect_const hB, expect_const hF]

variable (μ : Measure Ω) (X : ℕ → Ω → ℝ) (M : ℕ) (G B F : ℕ → Finset ℤ)
    (σ : ℕ → ℝ) (s : ℝ) (l : List (ℕ × ℕ))

theorem eval (hB : ∀ i < M, (B i).Nonempty) (hF : ∀ i < M, (F i).Nonempty)
    (t : ℕ) (ω : Ω) (y : ℝ) :
    (policy μ X M G B F σ s l).eval μ X t ω y =
      ∑ i ∈ range M, if DenseDecode.active (P μ X G ω) (fun _ => s) l i t then
        σ i * (blockNoiseAt μ (X 0) (walk (sample X ω) t) (B i) y -
          blockNoiseAt μ (X 0) (walk (sample X ω) t) (F i) y) else 0 := by
  simp only [MovingPolicy.eval, policy, sum_sigma, movingDifference, midpoint]
  refine sum_congr rfl fun i hi => ?_
  by_cases ha : DenseDecode.active (P μ X G ω) (fun _ => s) l i t
  · simp only [ite_eq_left ha]
    exact average (hB i (mem_range.mp hi)) (hF i (mem_range.mp hi)) (σ i)
      (fun a => (clockNoise μ (X 0) (walk (sample X ω) t - a) y +
        clockNoise μ (X 0) (walk (sample X ω) t - (a+1 : ℤ)) y) / 2)
  · simp only [ite_eq_right ha, zero_mul, sum_const_zero]

theorem obs (hB : ∀ i < M, (B i).Nonempty) (hF : ∀ i < M, (F i).Nonempty)
    (t : ℕ) (ω : Ω) :
    (policy μ X M G B F σ s l).obs μ X t ω =
      ∑ i ∈ range M, if DenseDecode.active (P μ X G ω) (fun _ => s) l i t then
        σ i * (blockNoise μ (X 0) (walk (sample X ω)) (B i) t -
          blockNoise μ (X 0) (walk (sample X ω)) (F i) t) else 0 := by
  have he : walk (sample X ω) (t+1) - walk (sample X ω) t = X t ω := by
    simp [walk, sum_range_succ, sample]
  simp only [MovingPolicy.obs, eval μ X M G B F σ s l hB hF, blockNoise_eq_at, he]

private theorem pair_width {b : ℕ} {a : ℤ} {B F : Finset ℤ}
    {σ : ℝ} (hσ : |σ| ≤ 1) (hB : B ⊆ Ico a (a+b)) (hF : F ⊆ Ico a (a+b)) :
    (∑ k ∈ B ×ˢ F, |σ / (B ×ˢ F).card| *
      |((k.1 : ℝ) + 1/2) - ((k.2 : ℝ) + 1/2)|) ≤ b := by
  rcases (B ×ˢ F).eq_empty_or_nonempty with he | he
  · rw [he, sum_empty]
    positivity
  rw [← mul_sum, abs_div, Nat.abs_cast, div_mul_eq_mul_div, mul_div_assoc,
    ← expect_eq_sum_div_card]
  refine (mul_le_of_le_one_left (expect_nonneg fun _ _ => abs_nonneg _) hσ).trans ?_
  refine expect_le he fun k hk => ?_
  rw [add_sub_add_right_eq_sub]
  have hi := mem_Ico.mp (hB (mem_product.mp hk).1)
  have hj := mem_Ico.mp (hF (mem_product.mp hk).2)
  exact_mod_cast (show |k.1 - k.2| ≤ (b : ℤ) from abs_le.mpr ⟨by omega, by omega⟩)

theorem width_le (t : ℕ) (ω : Ω) {b : ℕ} (hσ : ∀ i < M, |σ i| ≤ 1)
    (hG : ∀ i < M, ∃ a : ℤ, G i ⊆ Ico a (a+b))
    (hB : ∀ i < M, B i ⊆ G i) (hF : ∀ i < M, F i ⊆ G i)
    (hexcl : ∀ i < M, ∀ j < M,
      DenseDecode.active (P μ X G ω) (fun _ => s) l i t →
      DenseDecode.active (P μ X G ω) (fun _ => s) l j t → i = j) :
    (policy μ X M G B F σ s l).width t ω ≤ b := by
  simp only [MovingPolicy.width, policy, sum_sigma]
  by_cases he : ∃ i < M, DenseDecode.active (P μ X G ω) (fun _ => s) l i t
  · obtain ⟨i,hi,ha⟩ := he
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp only [ite_eq_left ha]
      obtain ⟨a,hg⟩ := hG i hi
      exact pair_width (hσ i hi) ((hB i hi).trans hg) ((hF i hi).trans hg)
    · intro j hj hji
      have hn : ¬DenseDecode.active (P μ X G ω) (fun _ => s) l j t :=
        fun hj' => hji (hexcl j (mem_range.mp hj) i hi hj' ha)
      simp only [ite_eq_right hn, abs_zero, zero_mul, sum_const_zero]
  · rw [sum_eq_zero]
    · positivity
    intro i hi
    have hn : ¬DenseDecode.active (P μ X G ω) (fun _ => s) l i t :=
      fun ha => he ⟨i,mem_range.mp hi,ha⟩
    simp only [ite_eq_right hn, abs_zero, zero_mul, sum_const_zero]

end KiwiLean.P5a.DensePolicy
