module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Moving-target variance at a dyadic width

This is the deterministic summation from (1) to (2) in
`supporting/sharpwalk/upper.md`. The block width is `b = 2^w`, and
`d` denotes separation divided by the block width.
-/

@[expose] public section

namespace KiwiLean.P5a.MovingVariance

open Finset Real

noncomputable section

/-- Exponent of the largest permissible dyadic subdivision count. Writing
the separation constraint as a product covers zero separation as well. -/
def level (w : ℕ) (ρ d : ℝ) : ℕ :=
  Nat.findGreatest (fun j => (2 : ℝ)^j ≤ ρ ∧ (2 : ℝ)^j * d ≤ 1) w

/-- At unit scale the interpolation bound gains the square of the separation. -/
def coefficient (w j : ℕ) (d : ℝ) : ℝ :=
  (if j = w then min 1 (((2 : ℝ)^w * d)^2) else 1) / (2 : ℝ)^j

variable {ρ d : ℝ} {w j : ℕ}

theorem level_le (w : ℕ) (ρ d : ℝ) : level w ρ d ≤ w := Nat.findGreatest_le _

theorem level_spec (w : ℕ) (hρ : 1 ≤ ρ) (hd : d ≤ 1) :
    (2 : ℝ)^(level w ρ d) ≤ ρ ∧ (2 : ℝ)^(level w ρ d) * d ≤ 1 :=
  Nat.findGreatest_spec (P := fun j => (2 : ℝ)^j ≤ ρ ∧ (2 : ℝ)^j * d ≤ 1)
    (Nat.zero_le w) (by simpa using And.intro hρ hd)

theorem level_maximal (hj : j ≤ w) (hr : (2 : ℝ)^j ≤ ρ) (hd : (2 : ℝ)^j * d ≤ 1) :
    j ≤ level w ρ d := Nat.le_findGreatest hj ⟨hr, hd⟩

theorem coefficient_nonneg (w j : ℕ) (d : ℝ) : 0 ≤ coefficient w j d := by
  unfold coefficient
  split <;> positivity

theorem coefficient_le_inv (w j : ℕ) (d : ℝ) :
    coefficient w j d ≤ 1 / (2 : ℝ)^j := by
  unfold coefficient
  apply div_le_div_of_nonneg_right _ (by positivity)
  split
  · exact min_le_left _ _
  · exact le_rfl

/-- Main coefficient estimate, including the case when the available
number of unit cells limits the subdivision. -/
theorem coefficient_le (w : ℕ) (hρ : 1 ≤ ρ) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    coefficient w (level w ρ d) d ≤ 2 * (d + 1 / ρ) := by
  have hr : 0 < ρ := zero_lt_one.trans_le hρ
  have hinv : 0 ≤ 1 / ρ := by positivity
  let j := level w ρ d
  have hs : (2 : ℝ)^j * d ≤ 1 := (level_spec w hρ hd').2
  change coefficient w j d ≤ _
  rcases (show j ≤ w from level_le _ _ _).eq_or_lt with he | hj
  · have hsq : ((2 : ℝ)^j * d)^2 ≤ (2 : ℝ)^j * d := by
      rw [sq]
      exact mul_le_of_le_one_right (by positivity) hs
    rw [coefficient, ite_eq_left he, ← he]
    refine (div_le_div_of_nonneg_right ((min_le_right _ _).trans hsq)
      (by positivity : 0 ≤ (2 : ℝ)^j)).trans ?_
    rw [mul_div_cancel_left₀ _ (by positivity)]
    linarith
  · have hmax : ¬ ((2 : ℝ)^(j+1) ≤ ρ ∧ (2 : ℝ)^(j+1) * d ≤ 1) :=
      fun h => Nat.not_succ_le_self j (level_maximal hj h.1 h.2)
    rw [pow_succ] at hmax
    apply (coefficient_le_inv w j d).trans
    by_cases h : (2 : ℝ)^j * 2 ≤ ρ
    · have hd'' := lt_of_not_ge (fun h' => hmax ⟨h, h'⟩)
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_nonneg hinv (show 0 ≤ (2 : ℝ)^j by positivity)]
    · have hi : 1 / (2 : ℝ)^j ≤ 2 / ρ := by
        rw [div_le_div_iff₀ (by positivity) hr]
        linarith
      rw [show 2 / ρ = 2 * (1 / ρ) by ring] at hi
      linarith

private theorem log_two_half : 1 / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem half_le_log (hρ : 1 ≤ ρ) : 1 / 2 ≤ log (2 * ρ) :=
  log_two_half.trans (log_le_log (by norm_num) (by linarith))

/-- Count the distinct subdivision scales using only the density cap. -/
theorem scales_card_le (hρ : 1 ≤ ρ) {s : Finset ℕ}
    (hs : ∀ j ∈ s, (2 : ℝ)^j ≤ ρ) : (s.card : ℝ) ≤ 2 * log (2 * ρ) := by
  have hsub : s ⊆ range ⌊2 * log (2 * ρ)⌋₊ := by
    intro j hj
    have h := log_le_log (show 0 < (2 : ℝ)^j by positivity) (hs j hj)
    rw [log_pow] at h
    apply mem_range.mpr
    apply Nat.le_floor
    rw [Nat.cast_succ, log_mul (by norm_num) (by linarith : ρ ≠ 0)]
    linarith [log_two_half, mul_le_mul_of_nonneg_left log_two_half (Nat.cast_nonneg (α := ℝ) j)]
  have hc := (card_le_card hsub).trans_eq (card_range _)
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith [half_le_log hρ]))

/-- Error in (1), after division by the subdivision count. -/
theorem scale_error_le {q ℓ : ℝ} (hq : 1 ≤ q) (hρ : 1 ≤ ρ) (hl : 1 / 2 ≤ ℓ) :
    1 / q * (√(q * ρ * ℓ) + q * ℓ) ≤ 3 * √ρ * ℓ := by
  have hq' : 0 < q := by linarith
  have hℓ : 0 ≤ ℓ := by linarith
  have h₁ : √q ≤ q := sqrt_le_iff.mpr ⟨hq'.le, by nlinarith⟩
  have h₂ : √ℓ ≤ 2 * ℓ := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [sqrt_mul (by positivity), sqrt_mul hq'.le, div_mul_eq_mul_div,
    one_mul, div_le_iff₀ hq']
  have h₃ := mul_le_mul h₁ h₂ (sqrt_nonneg _) hq'.le
  linarith only [mul_le_mul_of_nonneg_left h₃ (sqrt_nonneg ρ),
    mul_le_mul_of_nonneg_left (one_le_sqrt.mpr hρ) (mul_nonneg hq'.le hℓ)]

variable {ι : Type*} {s : Finset ι} {D E P V : ι → ℝ} {C H K : ℝ}

/-- Comparison (1) grouped by the chosen dyadic subdivision count. Here
`P i` is the clock mass of the original block and `E i` sums the enlarged
subblock clock masses over its time pieces. -/
def GroupedComparison (s : Finset ι) (w : ℕ) (ρ H C : ℝ) (D E P : ι → ℝ) : Prop :=
  ∀ j ≤ w, (2 : ℝ)^j ≤ ρ →
    ∑ i ∈ s with level w ρ (D i) = j, |E i - P i| ≤
      C * H * (√((2 : ℝ)^j * ρ * log (2 * ρ)) + (2 : ℝ)^j * log (2 * ρ))

/-- Summing the comparison errors over all occupied subdivision scales
costs at most a constant times `H √ρ log²(2ρ)`. -/
theorem grouped_error (hρ : 1 ≤ ρ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hd : ∀ i ∈ s, D i ≤ 1) (hc : GroupedComparison s w ρ H C D E P) :
    ∑ i ∈ s, coefficient w (level w ρ (D i)) (D i) * |E i - P i| ≤
      6 * C * H * √ρ * log (2 * ρ)^2 := by
  let J := fun i => level w ρ (D i)
  let T := s.image J
  let r := fun i => coefficient w (J i) (D i) * |E i - P i|
  have hl : 0 ≤ log (2 * ρ) := by linarith [half_le_log hρ]
  have hm : ∀ i ∈ s, J i ∈ T := fun i hi => mem_image_of_mem _ hi
  have hv (j) (hj : j ∈ T) : j ≤ w ∧ (2 : ℝ)^j ≤ ρ := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact ⟨level_le _ _ _, (level_spec w hρ (hd i hi)).1⟩
  have hsum (j) (hj : j ∈ T) :
      ∑ i ∈ s with J i = j, r i ≤ C * H * (3 * √ρ * log (2 * ρ)) := by
    obtain ⟨hjw, hjρ⟩ := hv j hj
    calc
      _ ≤ 1 / (2 : ℝ)^j * ∑ i ∈ s with J i = j, |E i - P i| := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        unfold r
        rw [(mem_filter.mp hi).2]
        exact mul_le_mul_of_nonneg_right (coefficient_le_inv _ _ _) (abs_nonneg _)
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (hc j hjw hjρ) (by positivity)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (scale_error_le (one_le_pow₀ (by norm_num)) hρ (half_le_log hρ)) (by positivity)
  change ∑ i ∈ s, r i ≤ _
  rw [← sum_fiberwise_of_maps_to hm r]
  refine (sum_le_card_nsmul _ _ _ hsum).trans ?_
  rw [nsmul_eq_mul]
  have ht := scales_card_le hρ (s := T) (fun j hj => (hv j hj).2)
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
  ring

/-- Main term after replacing the enlarged clocks by the original ones. -/
theorem main_cost (hρ : 1 ≤ ρ) (hd : ∀ i ∈ s, D i ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i ∈ s, 0 ≤ P i) (hm : ∑ i ∈ s, P i ≤ H * ρ) :
    ∑ i ∈ s, coefficient w (level w ρ (D i)) (D i) * P i ≤
      2 * ∑ i ∈ s, D i * P i + 2 * H := by
  have hr : 0 < ρ := by linarith
  calc
    _ ≤ ∑ i ∈ s, 2 * (D i + 1 / ρ) * P i := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (coefficient_le w hρ (hd i hi).1 (hd i hi).2) (hp i hi)
    _ = 2 * ∑ i ∈ s, D i * P i + 2 * (1 / ρ) * ∑ i ∈ s, P i := by
      simp only [mul_add, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    _ ≤ _ := by
      apply add_le_add_right
      refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
      field_simp

/-- The absolute difference of total masses is bounded by the sum of the
absolute comparisons on each time piece. -/
theorem groupedComparison_of_pieces {τ : Type*} (pieces : ι → Finset τ)
    (enlarged original : ι → τ → ℝ)
    (he : ∀ i ∈ s, E i = ∑ t ∈ pieces i, enlarged i t)
    (hp : ∀ i ∈ s, P i = ∑ t ∈ pieces i, original i t)
    (hc : ∀ j ≤ w, (2 : ℝ)^j ≤ ρ →
      ∑ i ∈ s with level w ρ (D i) = j,
        ∑ t ∈ pieces i, |enlarged i t - original i t| ≤
      C * H * (√((2 : ℝ)^j * ρ * log (2 * ρ)) + (2 : ℝ)^j * log (2 * ρ))) :
    GroupedComparison s w ρ H C D E P := by
  intro j hj hjρ
  refine le_trans (sum_le_sum fun i hi => ?_) (hc j hj hjρ)
  rw [he i (mem_filter.mp hi).1, hp i (mem_filter.mp hi).1, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

private theorem absorb_error (hρ : 1 ≤ ρ) (hH : 0 ≤ H) (hC : 0 ≤ C) :
    2 * H + 6 * C * H * √ρ * log (2 * ρ)^2 ≤
      (32 + 24 * C) * H * (√ρ * log (2 * ρ)^4) := by
  have hl := half_le_log hρ
  let L := log (2 * ρ)
  have hl₂ : 1 / 4 ≤ L^2 := by unfold L; nlinarith
  have hl₄ : 1 / 16 ≤ L^4 := by nlinarith
  have hl' : L^2 ≤ 4 * L^4 := by nlinarith
  have hr := mul_le_mul (one_le_sqrt.mpr hρ) hl₄ (by norm_num) (sqrt_nonneg _)
  change 2 * H + 6 * C * H * √ρ * L^2 ≤ (32 + 24 * C) * H * (√ρ * L^4)
  linarith only [mul_le_mul_of_nonneg_left hr hH, mul_le_mul_of_nonneg_left hl'
    (show 0 ≤ C * H * √ρ by positivity)]

/-- The deterministic summation step of the moving-target bound (2).

* `D i` is the maximum target separation in units of the block width.
* `hm` is the ordered-clock bound on the original blocks.
* `hv` is the local variance estimate using the enlarged subblocks, with
  the interpolation improvement when subdivision reaches unit cells.
* `hc` supplies the grouped clock comparisons from (1).

The final error uses `B₀ = √ρ log⁴(2ρ)` and is independent of the number
of spatial labels. -/
theorem moving_variance (hρ : 1 ≤ ρ) (hH : 0 ≤ H) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hd : ∀ i ∈ s, D i ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i ∈ s, 0 ≤ P i)
    (hm : ∑ i ∈ s, P i ≤ H * ρ)
    (hv : ∀ i ∈ s, V i ≤ K * (2 : ℝ)^w * coefficient w (level w ρ (D i)) (D i) * E i)
    (hc : GroupedComparison s w ρ H C D E P) :
    ∑ i ∈ s, V i ≤ K * (2 : ℝ)^w *
      (2 * ∑ i ∈ s, D i * P i + (32 + 24 * C) * H * (√ρ * log (2 * ρ)^4)) := by
  let c := fun i => coefficient w (level w ρ (D i)) (D i)
  have hsum : ∑ i ∈ s, c i * E i ≤
      (∑ i ∈ s, c i * P i) + ∑ i ∈ s, c i * |E i - P i| := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (E i - P i)])
      (coefficient_nonneg _ _ _)
  have he := grouped_error hρ hH hC (fun i hi => (hd i hi).2) hc
  have hmain := main_cost (w := w) hρ hd hp hm
  refine (sum_le_sum hv).trans ?_
  simp only [mul_assoc, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine hsum.trans ((add_le_add hmain he).trans ?_)
  rw [add_assoc, ← mul_assoc (32 + 24 * C) H]
  exact add_le_add_right (absorb_error hρ hH hC) _

end
end KiwiLean.P5a.MovingVariance
