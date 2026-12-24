module

public import KiwiLean.P5a.Stopped
public import KiwiLean.P5a.QueryProfile

/-!
# Stopped error estimates for a survival profile

Positions are numbered from zero. At position i there are k−i rows remaining,
which is k−i+1 in the one-based notation in sharpwalk/lower.md.
-/

@[expose] public section

namespace KiwiLean.P5a

open Finset MeasureTheory Real

variable {r : ℕ → ℝ} {k i j : ℕ}

/-- Bounds on the sampled survival probabilities before the last row. -/
structure SurvivalGrid (k : ℕ) (r : ℕ → ℝ) : Prop where
  lower : ∀ i < k, (k - i : ℝ) ≤ 2 * k * r i
  upper : ∀ i < k, 2 * k * r i ≤ 3 * (k - i : ℝ)
  anti : ∀ i j, i ≤ j → j < k → r j ≤ r i

theorem query_survival_grid (σ : Query.Signs) {δ : ℝ} {h : ℕ}
    (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2) (k : ℕ) :
    SurvivalGrid k (fun i => Query.profile σ δ h (i / k)) := by
  have hbound (i : ℕ) (hi : i < k) :
      (k - i : ℝ) ≤ 2 * k * Query.profile σ δ h (i / k) ∧
      2 * k * Query.profile σ δ h (i / k) ≤ 3 * (k - i : ℝ) := by
    have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
    have hle : (i : ℝ) / k ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast hi.le)
    obtain ⟨hl, hu⟩ := Query.profile_bounds σ hd hs (by positivity) hle
    have hx : (k : ℝ) * (i / k) = i := mul_div_cancel₀ _ hk.ne'
    constructor <;> linarith [mul_le_mul_of_nonneg_left hl hk.le, mul_le_mul_of_nonneg_left hu hk.le]
  refine ⟨fun i hi => (hbound i hi).1, fun i hi => (hbound i hi).2, ?_⟩
  intro i j hij _
  have hle : (i : ℝ) / k ≤ j / (k : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  linarith [(Query.profile_step σ hd hs (by positivity) hle).1]

/-- The coefficient of row j in the error at position i, for j < i. -/
noncomputable def rowDiscount (r : ℕ → ℝ) (i j : ℕ) : ℝ := r i / r (j+1)

namespace SurvivalGrid

variable (h : SurvivalGrid k r)

include h in
theorem pos (hi : i < k) : 0 < r i := by
  have hi' : (i : ℝ) < k := by exact_mod_cast hi
  exact pos_of_mul_pos_right (lt_of_lt_of_le (sub_pos.mpr hi') (h.lower i hi)) (by positivity)

include h in
theorem discount_le_one (hi : i < k) (hj : j < i) : |rowDiscount r i j| ≤ 1 := by
  have hp' := h.pos (Nat.lt_of_le_of_lt hj hi : j+1 < k)
  have hi' := h.pos hi
  rw [rowDiscount, abs_of_pos (div_pos hi' hp'), div_le_one hp']
  exact h.anti _ _ hj hi

private theorem discount_term {d N x : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x)
    (hx' : x * d ≤ 3 * N) :
    x ^ 2 ≤ 18 * N ^ 2 / d - 18 * N ^ 2 / (d+1) := by
  have hd' : 0 < d := by linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hx hd'.le) hx' 2
  rw [div_sub_div _ _ hd'.ne' (by positivity), le_div_iff₀ (by positivity)]
  linarith only [hsq, mul_nonneg (mul_nonneg (sq_nonneg x) hd'.le) (sub_nonneg.mpr hd)]

include h in
/-- Telescope reciprocal remaining lengths to control the sum of squared discounts. -/
theorem discount_energy (hi : i < k) :
    ∑ j ∈ range i, rowDiscount r i j ^ 2 ≤ 18 * (k - i : ℝ) := by
  let F := fun j : ℕ => 18 * (k - i : ℝ)^2 / (k - j : ℝ)
  have hi' : (i : ℝ) < k := by exact_mod_cast hi
  have hn := sub_pos.mpr hi'
  refine le_trans (b := ∑ j ∈ range i, (F (j+1) - F j)) (sum_le_sum ?_) ?_
  · intro j hj
    have hj' : j+1 ≤ i := mem_range.mp hj
    have hjk := hj'.trans_lt hi
    have hl := h.lower _ hjk
    have hu := h.upper _ hi
    have hp := h.pos hjk
    have hp' := h.pos hi
    have hd : 1 ≤ (k : ℝ) - (↑(j+1 : ℕ) : ℝ) := by
      have he : (↑(j+1 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      linarith
    unfold F rowDiscount
    rw [show (k : ℝ) - j = (k : ℝ) - ↑(j+1 : ℕ) + 1 by push_cast; ring]
    refine discount_term hd (div_pos hp' hp).le ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hl hp'.le, mul_le_mul_of_nonneg_right hu hp.le]
  · rw [sum_range_sub, show F i = 18 * (k - i : ℝ) by unfold F; field_simp]
    exact sub_le_self _ (by unfold F; simp; positivity)

end SurvivalGrid

variable {Ω : Type*} {M : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ M} {a m : ℕ} {R : ℕ → Ω → Fin (2*m) → ℕ}
    {B : ℕ → Ω → Fin (2*m+1)} {E : ℕ → Ω → ℝ} {u : ℝ}

/-- A rounded recursion required only until the first failed test, inclusive.
B is the reserved prefix, which may be set to zero after failure. -/
structure StoppedRecurrence (ℱ : Filtration ℕ M) (R : ℕ → Ω → Fin (2*m) → ℕ)
    (B : ℕ → Ω → Fin (2*m+1)) (E : ℕ → Ω → ℝ) (r : ℕ → ℝ) (k : ℕ) (u : ℝ) : Prop where
  grid : SurvivalGrid k r
  predictable : ∀ j < k, Measurable[ℱ j] (B j)
  initial : ∀ ω, E 0 ω = 0
  step : ∀ j < k, ∀ ω, (∀ l ≤ j, |E l ω| ≤ u) →
    |E (j+1) ω - (r (j+1) / r j * E j ω + rowNoise (B j ω) (R j ω))| ≤ 1

namespace StoppedRecurrence

variable (h : StoppedRecurrence ℱ R B E r k u)

include h in
private theorem sum_succ (hi : i+1 < k) (ω : Ω) :
    stoppedSum R B (rowDiscount r (i+1)) (i+1) ω =
      r (i+1) / r i * stoppedSum R B (rowDiscount r i) i ω +
        rowNoise (B i ω) (R i ω) := by
  have hp := h.grid.pos hi
  have hp' := h.grid.pos (Nat.lt_of_succ_lt hi)
  unfold stoppedSum rowDiscount
  rw [sum_range_succ, div_self hp.ne', one_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  field_simp

include h in
/-- Before first failure, and also at the first failure, rounding contributes at most i. -/
theorem rounding_le (hi : i < k) (ω : Ω) (hok : ∀ j < i, |E j ω| ≤ u) :
    |E i ω - stoppedSum R B (rowDiscount r i) i ω| ≤ i := by
  induction i with
  | zero => simp [h.initial, stoppedSum]
  | succ i ih =>
    have hi' := Nat.lt_of_succ_lt hi
    have hprev := ih hi' (fun j hj => hok j (Nat.lt_succ_of_lt hj))
    have hstep := h.step i hi' ω (fun j hj => hok j (Nat.lt_succ_of_le hj))
    have hq : |r (i+1) / r i| ≤ 1 := by
      rw [abs_of_pos (div_pos (h.grid.pos hi) (h.grid.pos hi')), div_le_one (h.grid.pos hi')]
      exact h.grid.anti _ _ (Nat.le_succ i) hi
    rw [h.sum_succ hi, Nat.cast_succ]
    refine (abs_sub_le _ (r (i+1) / r i * E i ω + rowNoise (B i ω) (R i ω)) _).trans ?_
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, add_comm (i : ℝ)]
    exact add_le_add hstep ((mul_le_of_le_one_left (abs_nonneg _) hq).trans hprev)

end StoppedRecurrence

variable {ι : Type*} {P : Finset ι} {B' : ι → ℕ → Ω → Fin (2*m+1)}
    {E' : ι → ℕ → Ω → ℝ} {r' : ι → ℕ → ℝ}

/-- At a fixed endpoint use the true energy of the deterministic discounts.
No upper bound on the deviation t is required. -/
theorem stopped_endpoint_tail (h : FreshForestRows μ ℱ a m R) (ha : 1 ≤ a) (hm : 0 < m)
    (hs : ∀ p ∈ P, StoppedRecurrence ℱ R (B' p) (E' p) (r' p) k u)
    (hi : i < k) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ p ∈ P, (∀ j < i, |E' p j ω| ≤ u) ∧ (i : ℝ) + t ≤ |E' p i ω|} ≤
      P.card * (2 * exp (-min (t ^ 2 / (m * a * (18 * (k - i : ℝ)))) (t / a) / 128)) := by
  have hk : (i : ℝ) < k := by exact_mod_cast hi
  have hsum := stopped_profile_union h ha hm P B' (fun p => rowDiscount (r' p) i)
    (fun p hp j hj => (hs p hp).predictable j (hj.trans hi))
    (fun p hp _ hj => (hs p hp).grid.discount_le_one hi hj)
    (show 0 < 18 * (k - i : ℝ) by linarith)
    (fun p hp => (hs p hp).grid.discount_energy hi) ht
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) hsum
  rintro ω ⟨p, hp, hok, he⟩
  refine ⟨p, hp, ?_⟩
  have hround := (hs p hp).rounding_le hi ω hok
  linarith only [he, hround,
    abs_sub_abs_le_abs_sub (E' p i ω) (stoppedSum R (B' p) (rowDiscount (r' p) i) i ω)]

/-- The first failure probability, simultaneously over all possible profiles.
With w = k a the quadratic denominator here is 4wm. -/
theorem stopped_failure_tail (h : FreshForestRows μ ℱ a m R) (ha : 1 ≤ a) (hm : 0 < m)
    (hs : ∀ p ∈ P, StoppedRecurrence ℱ R (B' p) (E' p) (r' p) k u)
    (hk : 0 < k) (hu : 2 * (k : ℝ) ≤ u) :
    μ.real {ω | ∃ p ∈ P, ∃ i < k, u < |E' p i ω|} ≤
      k * (P.card * (2 * exp (-min ((u/2) ^ 2 / (m * a * k)) (u/2 / a) / 128))) := by
  classical
  let F := fun i => {ω | ∃ p ∈ P, u/2 ≤ |stoppedSum R (B' p) (rowDiscount (r' p) i) i ω|}
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have htail : ∀ i ∈ range k, μ.real (F i) ≤
      P.card * (2 * exp (-min ((u/2) ^ 2 / (m * a * k)) (u/2 / a) / 128)) := by
    intro i hi
    have hi' := mem_range.mp hi
    refine stopped_profile_union h ha hm P B' (fun p => rowDiscount (r' p) i)
      (fun p hp j hj => (hs p hp).predictable j (hj.trans hi'))
      (fun p hp _ hj => (hs p hp).grid.discount_le_one hi' hj)
      hk' ?_ (by linarith)
    intro p hp
    refine le_trans (b := ∑ _ ∈ range i, (1 : ℝ)) (sum_le_sum ?_) ?_
    · intro j hj
      have hj' := (hs p hp).grid.discount_le_one hi' (mem_range.mp hj)
      nlinarith [abs_le.mp hj']
    · simpa using (show (i : ℝ) ≤ k by exact_mod_cast hi'.le)
  have hunion := (measureReal_biUnion_finset_le (μ := μ) (range k) F).trans
    (sum_le_card_nsmul _ _ _ htail)
  rw [card_range, nsmul_eq_mul] at hunion
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) hunion
  rintro ω ⟨p, hp, hex⟩
  let i := Nat.find hex
  obtain ⟨hi, he⟩ : i < k ∧ u < |E' p i ω| := Nat.find_spec hex
  have hok : ∀ j < i, |E' p j ω| ≤ u :=
    fun j hj => le_of_not_gt (fun hj' => Nat.find_min hex hj ⟨hj.trans hi, hj'⟩)
  refine Set.mem_iUnion₂.mpr ⟨i, mem_range.mpr hi, p, hp, ?_⟩
  have hround := (hs p hp).rounding_le hi ω hok
  have hi' : (i : ℝ) < k := by exact_mod_cast hi
  linarith only [he, hround, hi', hu,
    abs_sub_abs_le_abs_sub (E' p i ω) (stoppedSum R (B' p) (rowDiscount (r' p) i) i ω)]

end KiwiLean.P5a
