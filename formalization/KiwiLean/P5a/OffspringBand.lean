module

public import KiwiLean.P5a.Offspring
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The gain from a band in the ordered forest

The sample space is the tuple of generation sizes of independent trees.
We compute the second and fourth moments of the centered sum and use them
to bound its expected positive part, as in §3 of `walks/forest.md`.
-/

noncomputable section

namespace KiwiLean.P5a

variable {ι κ : Type}

/-- Moments of a centered observable under a discrete probability mass. -/
structure BandMoments (p X : ι → ℝ) (v w : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  mass : HasSum p 1
  centered : HasSum (fun i => p i * X i) 0
  second : HasSum (fun i => p i * X i ^ 2) v
  fourth : HasSum (fun i => p i * X i ^ 4) w

private theorem discrete_product {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (a * b) := by
  apply hf.mul hg
  apply Summable.of_abs
  simp only [abs_mul]
  exact hf.summable.abs.mul_of_nonneg hg.summable.abs (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _)

namespace BandMoments

variable {p X : ι → ℝ} {q Y : κ → ℝ} {v w v' w' : ℝ}

private theorem cubic (h : BandMoments p X v w) :
    Summable (fun i => p i * X i ^ 3) := by
  refine Summable.of_norm_bounded (h.second.summable.add h.fourth.summable) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg i), abs_pow, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg i)
  have h4 : |X i| ^ 4 = X i ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  nlinarith [sq_abs (X i), sq_nonneg (|X i| ^ 2 - |X i|), sq_nonneg (X i)]

/-- For independent centered summands, all fourth-moment cross terms except
the one of bidegree `(2,2)` vanish. -/
theorem independent_add (h : BandMoments p X v w) (h' : BandMoments q Y v' w') :
    BandMoments (fun z : ι × κ => p z.1 * q z.2) (fun z => X z.1 + Y z.2)
      (v + v') (w + 6 * v * v' + w') := by
  refine ⟨fun z => mul_nonneg (h.nonneg _) (h'.nonneg _), ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul] using discrete_product h.mass h'.mass
  · have hs := (discrete_product h.centered h'.mass).add (discrete_product h.mass h'.centered)
    simp only [zero_mul, mul_zero, zero_add] at hs
    exact hs.congr_fun fun z => by ring
  · have hs := ((discrete_product h.second h'.mass).add
      ((discrete_product h.centered h'.centered).mul_left 2)).add
      (discrete_product h.mass h'.second)
    simp only [mul_zero, one_mul, mul_one, add_zero] at hs
    exact hs.congr_fun fun z => by ring
  · have hs := ((((discrete_product h.fourth h'.mass).add
      ((discrete_product h.cubic.hasSum h'.centered).mul_left 4)).add
      ((discrete_product h.second h'.second).mul_left 6)).add
      ((discrete_product h.centered h'.cubic.hasSum).mul_left 4)).add
      (discrete_product h.mass h'.fourth)
    simp only [zero_mul, mul_zero, mul_one, one_mul, add_zero, ← mul_assoc] at hs
    exact hs.congr_fun fun z => by ring

theorem of_equiv (e : κ ≃ ι) (h : BandMoments (p ∘ e) (X ∘ e) v w) :
    BandMoments p X v w := by
  refine ⟨?_, e.hasSum_iff.mp h.mass, e.hasSum_iff.mp h.centered,
    e.hasSum_iff.mp h.second, e.hasSum_iff.mp h.fourth⟩
  exact fun i => by simpa using h.nonneg (e.symm i)

end BandMoments

/-- Joint mass of `n` independent generation sizes, each at distance `a`. -/
def bandMass (a n : ℕ) (x : Fin n → ℕ) : ℝ := ∏ i, generationMass a (x i)

/-- The query statistic `Q`, the sum of generation sizes minus their means. -/
def bandSum (n : ℕ) (x : Fin n → ℕ) : ℝ := ∑ i, (x i - 1 : ℝ)

/-- Exact centered moments for a band, including the empty band. -/
theorem offspring_band_moments (a n : ℕ) :
    BandMoments (bandMass a n) (bandSum n) (2 * a * n)
      (n * (2 * a + 12 * (a : ℝ) ^ 2 + 24 * (a : ℝ) ^ 3) +
        12 * n * (n - 1 : ℝ) * (a : ℝ) ^ 2) := by
  induction n with
  | zero =>
    refine ⟨fun x => by simp [bandMass], ?_, ?_, ?_, ?_⟩
    · simpa [Fintype.sum_unique, bandMass] using hasSum_fintype (bandMass a 0)
    all_goals simp [bandSum]
  | succ n ih =>
    have h : BandMoments (generationMass a) (fun j => (j - 1 : ℝ))
        (2 * a) (2 * a + 12 * (a : ℝ) ^ 2 + 24 * (a : ℝ) ^ 3) :=
      ⟨generationMass_nonneg a, hasSum_generationMass a, hasSum_generation_centered a,
        hasSum_generation_variance a, hasSum_generation_fourth a⟩
    apply BandMoments.of_equiv (Fin.consEquiv (fun _ : Fin (n+1) => ℕ))
    have hp : bandMass a (n + 1) ∘ (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)) =
        fun z : ℕ × (Fin n → ℕ) => generationMass a z.1 * bandMass a n z.2 := by
      funext z
      simp [bandMass, Fin.prod_univ_succ, Fin.consEquiv_apply]
    have hx : bandSum (n + 1) ∘ (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)) =
        fun z : ℕ × (Fin n → ℕ) => (z.1 - 1 : ℝ) + bandSum n z.2 := by
      funext z
      simp [bandSum, Fin.sum_univ_succ, Fin.consEquiv_apply]
      ring
    rw [hp, hx, Nat.cast_succ]
    convert h.independent_add ih using 1 <;> ring

namespace BandMoments

variable {p X : ι → ℝ} {v w : ℝ}

theorem positive_part (h : BandMoments p X v w) :
    HasSum (fun i => p i * max (X i) 0) ((∑' i, |p i * X i|) / 2) := by
  have hs := (h.centered.summable.abs.hasSum.add h.centered).div_const 2
  rw [add_zero] at hs
  refine hs.congr_fun fun i => ?_
  rw [abs_mul, abs_of_nonneg (h.nonneg _)]
  rcases le_total 0 (X i) with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  · rw [max_eq_right hx, abs_of_nonpos hx]; ring

private theorem truncated_sq (x L : ℝ) (hL : 0 ≤ L) :
    x ^ 2 * L ^ 2 ≤ |x| * L ^ 3 + x ^ 4 := by
  rcases le_total |x| L with hx | hx
  · have h := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
    rw [← sq, sq_abs] at h
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg L), show 0 ≤ x ^ 4 by positivity]
  · have h := pow_le_pow_left₀ hL hx 2
    rw [sq_abs] at h
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg x),
      show 0 ≤ |x| * L ^ 3 by positivity]

/-- An elementary form of the second/fourth moment argument. -/
theorem positive_part_bounds {r : ℝ} (hr : 0 < r) (h : BandMoments p X (2 * r ^ 2) w)
    (hw : w ≤ 50 * r ^ 4) :
    r / 16 ≤ ∑' i, p i * max (X i) 0 ∧
      ∑' i, p i * max (X i) 0 ≤ r := by
  rw [h.positive_part.tsum_eq]
  have ha := h.centered.summable.abs.hasSum
  constructor
  · have hb := hasSum_le (fun i => ?_) (h.second.mul_right ((8 * r) ^ 2))
      ((ha.mul_right ((8 * r) ^ 3)).add h.fourth)
    · apply le_of_mul_le_mul_right _ (show 0 < r ^ 3 by positivity)
      linarith [show 0 ≤ r ^ 4 by positivity]
    · rw [abs_mul, abs_of_nonneg (h.nonneg i)]
      linarith only [mul_le_mul_of_nonneg_left (truncated_sq (X i) (8 * r) (by positivity))
        (h.nonneg i)]
  · have hb := hasSum_le (fun i => ?_) (ha.mul_right (2 * r))
      (h.second.add (h.mass.mul_right (r ^ 2)))
    · apply le_of_mul_le_mul_right _ hr
      linarith [sq_nonneg r]
    · rw [abs_mul, abs_of_nonneg (h.nonneg i)]
      have hs : 2 * r * |X i| ≤ (X i) ^ 2 + r ^ 2 := by
        nlinarith [sq_nonneg (|X i| - r), sq_abs (X i)]
      linarith only [mul_le_mul_of_nonneg_left hs (h.nonneg i)]

end BandMoments

open Real

/-- The expected positive part of a query of `n ≥ a` independent trees is
between `√(na)/16` and `√(na)`. The statistic is integrated against the
actual product mass of the tree counts. -/
theorem offspring_band_gain (a n : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    √((n : ℝ) * a) / 16 ≤ ∑' x, bandMass a n x * max (bandSum n x) 0 ∧
      ∑' x, bandMass a n x * max (bandSum n x) 0 ≤ √((n : ℝ) * a) := by
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hn : 0 < (n : ℝ) := by linarith
  have hr : 0 < √((n : ℝ) * a) := by positivity
  have h := offspring_band_moments a n
  have hv : 2 * (a : ℝ) * n = 2 * √((n : ℝ) * a) ^ 2 := by
    rw [sq_sqrt (by positivity)]; ring
  rw [hv] at h
  refine BandMoments.positive_part_bounds hr h ?_
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (by positivity)]
  have h4 := generation_fourth_le a
  rw [(hasSum_generation_fourth a).tsum_eq] at h4
  linarith only [mul_le_mul_of_nonneg_left h4 hn.le,
    mul_le_mul_of_nonneg_left han' (show 0 ≤ (n : ℝ) * a ^ (2 : ℕ) by positivity),
    show 0 ≤ (n : ℝ) * (a : ℝ) ^ 2 by positivity]

/-- Exponential estimate for any fixed weighted sum of independent centered
generation sizes. The exponent includes the weights, so that one can also
use the bound when a row contributes with a deterministic discount. -/
theorem offspring_weighted_mgf (a n : ℕ) (ha : 1 ≤ a) (t : Fin n → ℝ)
    (ht : ∀ i, |t i| ≤ 1 / (4 * a : ℝ)) :
    ∃ s : ℝ, HasSum (fun x => bandMass a n x * exp (∑ i, t i * (x i - 1 : ℝ))) s ∧
      s ≤ exp (16 * a * ∑ i, t i ^ 2) := by
  induction n with
  | zero =>
    refine ⟨1, ?_, by simp⟩
    simp [bandMass]
  | succ n ih =>
    obtain ⟨s, hs, hb⟩ := ih (fun i => t i.succ) (fun i => ht i.succ)
    obtain ⟨hm, hl, hu⟩ := generation_mgf_bounds a ha (t 0) (ht 0)
    have hp := discrete_product hm.hasSum hs
    refine ⟨(∑' j, generationMass a j * exp (t 0 * (j - 1 : ℝ))) * s, ?_, ?_⟩
    · apply (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff.mp
      refine hp.congr_fun fun x => ?_
      simp only [Function.comp_apply, bandMass, Fin.prod_univ_succ, Fin.sum_univ_succ,
        Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, exp_add]
      ring
    · rw [Fin.sum_univ_succ, mul_add, exp_add]
      apply mul_le_mul_of_nonneg_left hb (zero_le_one.trans hl) |>.trans
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact hu.trans (by rw [add_comm]; exact add_one_le_exp _)

end KiwiLean.P5a
