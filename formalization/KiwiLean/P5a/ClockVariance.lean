module

public import KiwiLean.P5a.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-step martingale estimates for integer targets

Outside the interval between the targets, differences of potential gains
are differences of nonnegative remainders. Telescoping their *squares*
charges these differences to the sum of the clocks on the interval.
-/

@[expose] public section
namespace KiwiLean.P5a

open MeasureTheory Finset

/-- Actual change of the absolute-value potential during one step. -/
noncomputable def clockGain (x y : ℝ) : ℝ := |x + y| - |x|

theorem abs_clockGain_le (x y : ℝ) : |clockGain x y| ≤ |y| := by
  simpa [clockGain] using abs_abs_sub_abs_le_abs_sub (x + y) x

theorem abs_clockGain_sub_le (x z y : ℝ) :
    |clockGain x y - clockGain z y| ≤ 2 * |x - z| := by
  have h := abs_abs_sub_abs_le_abs_sub (x + y) (z + y)
  rw [add_sub_add_right_eq_sub] at h
  unfold clockGain
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith [abs_abs_sub_abs_le_abs_sub x z])

private theorem abs_sq_sub_bound {f : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hf : ∀ i, 0 ≤ f i) (hstep : ∀ i, a ≤ i → i < b → |f (i + 1) - f i| ≤ 2) :
    |f a ^ 2 - f b ^ 2| ≤ 4 * (∑ i ∈ Icc a b, f i) - 2 * f a - 2 * f b := by
  induction b using Int.inductionOn' with
  | b => exact a
  | zero => simp; linarith
  | pred k hk _ => omega
  | succ k hk ih =>
    have h₁ := ih hk (fun i h₁ h₂ => hstep i h₁ (by omega))
    have h₂ := hstep k hk (by omega)
    have hs : Icc a (k + 1) = insert (k + 1) (Icc a k) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp)]
    apply (abs_sub_le _ (f k ^ 2) _).trans
    have h₃ : |f k ^ 2 - f (k + 1) ^ 2| ≤ 2 * f (k + 1) + 2 * f k := by
      rw [sq_sub_sq, abs_mul, abs_sub_comm, abs_of_nonneg (add_nonneg (hf _) (hf _))]
      have := mul_le_mul_of_nonneg_right h₂ (add_nonneg (hf k) (hf (k + 1)))
      linarith only [this]
    linarith

/-- The square of the gain difference, for a step starting outside the target interval. -/
theorem clockGain_sub_sq_le_of_outside {a b : ℤ} {x : ℝ} (hab : a ≤ b)
    (hx : x < a ∨ (b : ℝ) < x) (y : ℝ) :
    (clockGain (x - a) y - clockGain (x - b) y) ^ 2 ≤
      4 * ∑ i ∈ Icc a b, clockRemainder (x - i) y := by
  let f : ℤ → ℝ := fun i => clockRemainder (x - i) y
  have hf : ∀ i, 0 ≤ f i := fun _ => clockRemainder_nonneg _ _
  have heq : ∀ i j : ℤ, a ≤ i → i ≤ b → a ≤ j → j ≤ b →
      f i - f j = clockGain (x - i) y - clockGain (x - j) y := by
    intro i j hi hi' hj hj'
    unfold f clockRemainder clockGain
    rcases hx with hx | hx
    · have h₁ : x < i := hx.trans_le (Int.cast_le.mpr hi)
      have h₂ : x < j := hx.trans_le (Int.cast_le.mpr hj)
      rw [ite_eq_right (not_le.mpr (sub_neg.mpr h₁)), ite_eq_right (not_le.mpr (sub_neg.mpr h₂))]
      ring
    · have h₁ : (i : ℝ) < x := (Int.cast_le.mpr hi').trans_lt hx
      have h₂ : (j : ℝ) < x := (Int.cast_le.mpr hj').trans_lt hx
      rw [ite_eq_left (sub_nonneg.mpr h₁.le), ite_eq_left (sub_nonneg.mpr h₂.le)]
      ring
  have hstep : ∀ i, a ≤ i → i < b → |f (i + 1) - f i| ≤ 2 := by
    intro i hi hi'
    rw [heq _ _ (by omega) (by omega) hi hi'.le]
    apply (abs_clockGain_sub_le _ _ _).trans
    rw [show x - ((i + 1 : ℤ) : ℝ) - (x - i) = -1 by push_cast; ring]
    norm_num
  rw [← heq a b le_rfl hab hab le_rfl]
  have h₁ := abs_sq_sub_bound hab hf hstep
  have h₂ : (f a - f b) ^ 2 ≤ |f a ^ 2 - f b ^ 2| := by
    rcases le_total (f a) (f b) with h | h
    · linarith only [mul_le_mul_of_nonneg_left h (hf a), neg_le_abs (f a ^ 2 - f b ^ 2)]
    · linarith only [mul_le_mul_of_nonneg_left h (hf b), le_abs_self (f a ^ 2 - f b ^ 2)]
  exact h₂.trans (h₁.trans (by linarith [hf a, hf b]))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

theorem memLp_clockGain (hX : MemLp X 2 μ) (x : ℝ) :
    MemLp (fun ω => clockGain x (X ω)) 2 μ :=
  ((memLp_const x |>.add hX).abs).sub (memLp_const |x|)

theorem integral_clockGain (hX : Integrable X μ) (x : ℝ) :
    (∫ ω, clockGain x (X ω) ∂μ) = clock μ X x := by
  have hi : Integrable (fun ω => |x + X ω|) μ := ((integrable_const x).add hX).abs
  unfold clockGain clock
  rw [integral_sub hi (integrable_const |x|)]
  simp

/-- One-step second moment estimate on any interval with integer endpoints. -/
theorem integral_clockGain_sub_sq_le (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ z : ℝ, |z| ≤ 2 → 1 ≤ clock μ X z) (x : ℝ) {a b : ℤ} (hab : a ≤ b) :
    (∫ ω, (clockGain (x - a) (X ω) - clockGain (x - b) (X ω)) ^ 2 ∂μ) ≤
      4 * (1 + ∫ ω, X ω ^ 2 ∂μ) * ∑ i ∈ Icc a b, clock μ X (x - i) := by
  have hi := hX.integrable (by norm_num)
  have hd : Integrable (fun ω =>
      (clockGain (x - a) (X ω) - clockGain (x - b) (X ω)) ^ 2) μ :=
    ((memLp_clockGain hX _).sub (memLp_clockGain hX _)).integrable_sq
  have hnn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hsum : 0 ≤ ∑ i ∈ Icc a b, clock μ X (x - i) :=
    sum_nonneg (fun i _ => clock_nonneg hi hμ _)
  by_cases hx : x < a ∨ (b : ℝ) < x
  · refine le_trans (b := 4 * ∑ i ∈ Icc a b, clock μ X (x - i)) ?_
      (mul_le_mul_of_nonneg_right (by linarith) hsum)
    have hint : ∀ i ∈ Icc a b, Integrable (fun ω => clockRemainder (x - i) (X ω)) μ :=
      fun _ _ => integrable_clockRemainder hi _
    simp_rw [clock_eq_integral_remainder hi hμ]
    rw [← integral_finsetSum _ hint, ← integral_const_mul]
    exact integral_mono hd ((integrable_finsetSum _ hint).const_mul 4)
      (fun ω => clockGain_sub_sq_le_of_outside hab hx (X ω))
  · push Not at hx
    have hx' : ⌊x⌋ ∈ Icc a b := by
      refine mem_Icc.mpr ⟨Int.le_floor.mpr hx.1, ?_⟩
      simpa using Int.floor_mono hx.2
    have hp : 1 ≤ ∑ i ∈ Icc a b, clock μ X (x - i) := by
      refine le_trans (hpos (x - ⌊x⌋) ?_)
        (single_le_sum (f := fun i : ℤ => clock μ X (x - i)) (fun _ _ => clock_nonneg hi hμ _) hx')
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one x]
    refine le_trans (b := 4 * ∫ ω, X ω ^ 2 ∂μ) ?_ ?_
    · rw [← integral_const_mul]
      apply integral_mono hd (hX.integrable_sq.const_mul 4)
      intro ω
      change (_ - _) ^ 2 ≤ 4 * X ω ^ 2
      rw [show 4 * X ω ^ 2 = (2 * |X ω|) ^ 2 by rw [mul_pow, sq_abs]; ring]
      rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 2 * |X ω|)]
      apply (abs_sub _ _).trans
      linarith only [abs_clockGain_le (x - a) (X ω), abs_clockGain_le (x - b) (X ω)]
    · exact le_trans (by linarith : 4 * (∫ ω, X ω ^ 2 ∂μ) ≤ 4 * (1 + ∫ ω, X ω ^ 2 ∂μ))
        (le_mul_of_one_le_right (by positivity) hp)

private theorem integral_centered_sq_le {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    (∫ ω, ((∫ t, Y t ∂μ) - Y ω) ^ 2 ∂μ) ≤ ∫ ω, Y ω ^ 2 ∂μ := by
  let m := ∫ t, Y t ∂μ
  have h : Integrable (fun ω => m ^ 2 - 2 * m * Y ω) μ :=
    (integrable_const _).sub ((hY.integrable (by norm_num)).const_mul _)
  simp_rw [sub_sq]
  rw [integral_add h hY.integrable_sq,
    integral_sub (integrable_const _) ((hY.integrable (by norm_num)).const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  change m ^ 2 - 2 * m * m + _ ≤ _
  linarith [sq_nonneg m]

/-- Martingale increment at a target: expected gain minus realized gain. -/
noncomputable def clockNoise (μ : Measure Ω) (X : Ω → ℝ) (x y : ℝ) : ℝ :=
  clock μ X x - clockGain x y

theorem integral_clockNoise (hX : Integrable X μ) (x : ℝ) :
    (∫ ω, clockNoise μ X x (X ω) ∂μ) = 0 := by
  have h : Integrable (fun ω => clockGain x (X ω)) μ :=
    ((integrable_const x |>.add hX).abs).sub (integrable_const _)
  unfold clockNoise
  rw [integral_sub (integrable_const _) h, integral_clockGain hX]
  simp

theorem abs_clockNoise_sub_le (hX : Integrable X μ) (x z y : ℝ) :
    |clockNoise μ X x y - clockNoise μ X z y| ≤ 4 * |x - z| := by
  have h : |clock μ X x - clock μ X z| ≤ 2 * |x - z| := by
    simpa [Real.dist_eq] using (lipschitzWith_clock hX).dist_le_mul x z
  unfold clockNoise
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [h, abs_clockGain_sub_le x z y])

/-- For two integer targets, the centered cost of comparing them in one step is
controlled by the sum of clocks between them, including both endpoints. -/
theorem integral_clockNoise_sub_sq_le (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ z : ℝ, |z| ≤ 2 → 1 ≤ clock μ X z) (x : ℝ) {a b : ℤ} (hab : a ≤ b) :
    (∫ ω, (clockNoise μ X (x - a) (X ω) - clockNoise μ X (x - b) (X ω)) ^ 2 ∂μ) ≤
      4 * (1 + ∫ ω, X ω ^ 2 ∂μ) * ∑ i ∈ Icc a b, clock μ X (x - i) := by
  have hi := hX.integrable (by norm_num)
  have hd : MemLp (fun ω => clockGain (x - a) (X ω) - clockGain (x - b) (X ω)) 2 μ :=
    (memLp_clockGain hX _).sub (memLp_clockGain hX _)
  have h := integral_centered_sq_le hd
  rw [integral_sub ((memLp_clockGain hX _).integrable (by norm_num))
    ((memLp_clockGain hX _).integrable (by norm_num)), integral_clockGain hi,
    integral_clockGain hi] at h
  unfold clockNoise
  simp_rw [sub_sub_sub_comm (clock μ X (x - a)) _ (clock μ X (x - b))]
  exact h.trans (integral_clockGain_sub_sq_le hX hμ hpos x hab)

/-- On any path and time interval the clock difference agrees with the
sum of the noise differences up to twice the distance between the targets. -/
theorem clock_interval_comparison (μ : Measure Ω) (X : Ω → ℝ) (S : ℕ → ℝ)
    (u v : ℝ) {s t : ℕ} (hst : s ≤ t) :
    |(∑ i ∈ Ico s t, (clock μ X (S i - u) - clock μ X (S i - v))) -
      (∑ i ∈ Ico s t,
        (clockNoise μ X (S i - u) (S (i + 1) - S i) -
        clockNoise μ X (S i - v) (S (i + 1) - S i)))| ≤ 2 * |u - v| := by
  let f : ℕ → ℝ := fun i => |S i - u| - |S i - v|
  have hf (i : ℕ) : |f i| ≤ |u - v| := by
    unfold f
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [show S i - u - (S i - v) = v - u by ring, abs_sub_comm]
  have hstep (i : ℕ) :
      clock μ X (S i - u) - clock μ X (S i - v) -
        (clockNoise μ X (S i - u) (S (i + 1) - S i) -
        clockNoise μ X (S i - v) (S (i + 1) - S i)) = f (i + 1) - f i := by
    unfold clockNoise clockGain f
    rw [show S i - u + (S (i + 1) - S i) = S (i + 1) - u by ring,
        show S i - v + (S (i + 1) - S i) = S (i + 1) - v by ring]
    ring
  rw [← sum_sub_distrib]
  simp_rw [hstep]
  rw [sum_Ico_sub f hst]
  exact (abs_sub _ _).trans (by linarith only [hf s, hf t])

private theorem weighted_sq_le {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp' : ∑ i ∈ s, p i = 1) (f : ι → ℝ) :
    (∑ i ∈ s, p i * f i) ^ 2 ≤ ∑ i ∈ s, p i * (f i) ^ 2 := by
  let m := ∑ i ∈ s, p i * f i
  have h : ∑ i ∈ s, (2 * m * (p i * f i) - p i * m ^ 2) ≤
      ∑ i ∈ s, p i * f i ^ 2 := by
    apply sum_le_sum
    intro i hi
    linarith only [mul_nonneg (hp i hi) (sq_nonneg (f i - m))]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hp'] at h
  change m ^ 2 ≤ _
  change 2 * m * m - 1 * m ^ 2 ≤ _ at h
  linarith only [h]

omit [IsProbabilityMeasure μ] in
private theorem integral_weighted_sub_sq_le {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp' : ∑ i ∈ s, p i = 1) {Y : ι → Ω → ℝ} {Z : Ω → ℝ}
    {C : ℝ} (hY : ∀ i ∈ s, MemLp (Y i) 2 μ) (hZ : MemLp Z 2 μ)
    (h : ∀ i ∈ s, (∫ ω, (Y i ω - Z ω) ^ 2 ∂μ) ≤ C) :
    (∫ ω, ((∑ i ∈ s, p i * Y i ω) - Z ω) ^ 2 ∂μ) ≤ C := by
  have hi : ∀ i ∈ s, Integrable (fun ω => p i * (Y i ω - Z ω) ^ 2) μ :=
    fun i hi => ((hY i hi).sub hZ).integrable_sq.const_mul _
  have hs : MemLp (fun ω => ∑ i ∈ s, p i * Y i ω) 2 μ :=
    memLp_finsetSum s (f := fun i ω => p i * Y i ω) fun i hi => (hY i hi).const_mul _
  refine le_trans (integral_mono ((hs.sub hZ).integrable_sq) (integrable_finsetSum s hi) ?_) ?_
  · intro ω
    have hω := weighted_sq_le hp hp' (fun i => Y i ω - Z ω)
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hp', one_mul] at hω
    exact hω
  · rw [integral_finsetSum s hi]
    simp_rw [integral_const_mul]
    refine le_trans (b := ∑ i ∈ s, p i * C) ?_ ?_
    · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hp i hi)
    · rw [← sum_mul, hp', one_mul]

theorem memLp_clockNoise (hX : MemLp X 2 μ) (x : ℝ) :
    MemLp (fun ω => clockNoise μ X x (X ω)) 2 μ :=
  (memLp_const _).sub (memLp_clockGain hX _)

/-- The integer-target bound persists for two arbitrary convex combinations
in the same block. Zero weights allow each average to use its own subblock.
This includes adjacent-point interpolation and trapezoidal averages. -/
theorem integral_weighted_clockNoise_sub_sq_le (hX : MemLp X 2 μ)
    (hμ : ∫ ω, X ω ∂μ = 0) (hpos : ∀ z : ℝ, |z| ≤ 2 → 1 ≤ clock μ X z)
    (x : ℝ) {a b : ℤ} {p q : ℤ → ℝ}
    (hp : ∀ i ∈ Icc a b, 0 ≤ p i) (hp' : ∑ i ∈ Icc a b, p i = 1)
    (hq : ∀ i ∈ Icc a b, 0 ≤ q i) (hq' : ∑ i ∈ Icc a b, q i = 1) :
    (∫ ω, ((∑ i ∈ Icc a b, p i * clockNoise μ X (x - i) (X ω)) -
      (∑ i ∈ Icc a b, q i * clockNoise μ X (x - i) (X ω))) ^ 2 ∂μ) ≤
      4 * (1 + ∫ ω, X ω ^ 2 ∂μ) * ∑ i ∈ Icc a b, clock μ X (x - i) := by
  let Y : ℤ → Ω → ℝ := fun i ω => clockNoise μ X (x - i) (X ω)
  let C := 4 * (1 + ∫ ω, X ω ^ 2 ∂μ)
  have hC : 0 ≤ C := by
    have hnn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    unfold C
    positivity
  have hY (i : ℤ) : MemLp (Y i) 2 μ := memLp_clockNoise hX _
  have hpair (i j : ℤ) (hi : i ∈ Icc a b) (hj : j ∈ Icc a b) (hij : i ≤ j) :
      (∫ ω, (Y i ω - Y j ω) ^ 2 ∂μ) ≤ C * ∑ k ∈ Icc a b, clock μ X (x - k) := by
    apply (integral_clockNoise_sub_sq_le hX hμ hpos x hij).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply sum_le_sum_of_subset_of_nonneg
    · simp only [mem_Icc] at hi hj
      intro k hk
      simp only [mem_Icc] at hk ⊢
      omega
    · exact fun _ _ _ => clock_nonneg (hX.integrable (by norm_num)) hμ _
  have hqY : MemLp (fun ω => ∑ i ∈ Icc a b, q i * Y i ω) 2 μ :=
    memLp_finsetSum _ (f := fun i ω => q i * Y i ω) fun i _ => (hY i).const_mul _
  apply integral_weighted_sub_sq_le hp hp' (Y := Y) (fun i _ => hY i) hqY
  intro i hi
  simp_rw [sub_sq_comm (Y i _)]
  apply integral_weighted_sub_sq_le hq hq' (Y := Y) (fun j _ => hY j) (hY i)
  intro j hj
  rcases le_total j i with h | h
  · exact hpair j i hj hi h
  · simp_rw [sub_sq_comm (Y j _)]
    exact hpair i j hi hj h

end KiwiLean.P5a
