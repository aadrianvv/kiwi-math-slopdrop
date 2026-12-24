module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The two potential estimates for one split in the ordered forest.
An algebraic quadratic minorant for the two-thirds power holds even on failure.
The reciprocal estimate pays for the probability mass at zero separately.
-/

@[expose] public section

namespace KiwiLean.P5a

/-- The sharp quadratic minorant tangent at 1 and passing through the origin. -/
theorem two_thirds_minorant {y : ℝ} (hy : 0 ≤ y) :
    2 * (y - 1) - (y - 1)^2 ≤ 3 * (y ^ (2 / 3 : ℝ) - 1) := by
  let z := y ^ (1 / 3 : ℝ)
  have hz : 0 ≤ z := Real.rpow_nonneg hy _
  have h3 : z^3 = y := by
    rw [← Real.rpow_mul_natCast hy, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
      Real.rpow_one]
  have h2 : z^2 = y ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hy, show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]
  rw [← h2, ← h3]
  linarith only [show 0 ≤ z^2 * (z - 1)^2 * (z^2 + 2*z + 3) by positivity]

/-- The same bound centered at any positive density, with denominators cleared. -/
theorem split_power_bound {D x : ℝ} (hD : 0 < D) (hx : 0 ≤ x) :
    2 * D * (x - D) - (x - D)^2 ≤
      3 * D ^ (4 / 3 : ℝ) * (x ^ (2 / 3 : ℝ) - D ^ (2 / 3 : ℝ)) := by
  have h := two_thirds_minorant (div_nonneg hx hD.le)
  rw [Real.div_rpow hx hD.le] at h
  have hmul : D ^ (4 / 3 : ℝ) * D ^ (2 / 3 : ℝ) = D^2 := by
    rw [← Real.rpow_add hD, show (4 / 3 : ℝ) + 2 / 3 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  calc
    _ = D^2 * (2 * (x / D - 1) - (x / D - 1)^2) := by field_simp
    _ ≤ D^2 * (3 * (x ^ (2 / 3 : ℝ) / D ^ (2 / 3 : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by rw [← hmul]; field_simp

open scoped Classical

/-- Reciprocal expansion on the successful range, charging failure at most `1/d`. -/
theorem split_inverse_bound {d D x : ℝ} (hd : 0 < d) (hD : 0 < D)
    (hx : x = 0 ∨ D / 2 ≤ x) :
    D^3 * ((max d x)⁻¹ - D⁻¹) ≤ 2 * (x - D)^2 - D * (x - D) +
      D^3 / d * (if x = 0 then 1 else 0) := by
  rcases hx with rfl | hx
  · rw [max_eq_left hd.le, ite_eq_left rfl]
    field_simp
    nlinarith
  have hx' : 0 < x := by linarith
  rw [ite_eq_right hx'.ne', mul_zero, add_zero]
  have hinv : (max d x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx' (le_max_right _ _)
  calc
    _ ≤ D^3 * (x⁻¹ - D⁻¹) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hinv le_rfl) (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg (sq_nonneg (x - D)) (show 0 ≤ 2*x - D by linarith)]

variable {ι : Type*} [Fintype ι]

/-- Sufficient moment bounds for a gain of `g` in the two-thirds potential
and nonincreasing mean clipped inverse density. The law may charge zero. -/
theorem split_drift (p X : ι → ℝ) {d D g : ℝ}
    (hd : 0 < d) (hD : 0 < D) (hg : 0 ≤ g)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hsupport : ∀ i, X i = 0 ∨ D / 2 ≤ X i)
    (hmean : 2 * g * D ^ (1 / 3 : ℝ) ≤ ∑ i, p i * (X i - D))
    (hvar : (∑ i, p i * (X i - D)^2) ≤ g / 2 * D ^ (4 / 3 : ℝ))
    (hfail : D^3 / d * (∑ i, p i * (if X i = 0 then 1 else 0)) ≤ g * D ^ (4 / 3 : ℝ)) :
    D ^ (2 / 3 : ℝ) + g ≤ ∑ i, p i * X i ^ (2 / 3 : ℝ) ∧
    (∑ i, p i * (max d (X i))⁻¹) ≤ D⁻¹ := by
  have hmean' : 2 * g * D ^ (4 / 3 : ℝ) ≤ D * ∑ i, p i * (X i - D) := by
    calc
      _ = D * (2 * g * D ^ (1 / 3 : ℝ)) := by
        rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add_one hD.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean hD.le
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at hmean'
  constructor
  · have hpow : 0 < D ^ (4 / 3 : ℝ) := by positivity
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (split_power_bound hD
        (show 0 ≤ X i by rcases hsupport i with h|h <;> linarith)) (hp i))
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (p _) (2 * D),
      mul_left_comm (p _) (3 * D ^ (4 / 3 : ℝ)), ← Finset.mul_sum, ← Finset.sum_mul,
      hsum, one_mul] at h
    apply le_of_mul_le_mul_left _ hpow
    linarith only [h, hmean', hvar, mul_nonneg hg hpow.le]
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (split_inverse_bound hd hD (hsupport i)) (hp i))
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_left_comm (p _) (D^3), mul_left_comm (p _) 2, mul_left_comm (p _) D,
      mul_left_comm (p _) (D^3 / d), ← Finset.mul_sum, ← Finset.sum_mul,
      hsum, one_mul] at h
    apply le_of_mul_le_mul_left _ (show 0 < D^3 by positivity)
    linarith only [h, hmean', hvar, hfail]

/-- Both split constructions give powers `1/3` and `4/3` in the two moment bounds,
with a common multiplicity `h`. Failure probability `D⁻³` already suffices here. -/
theorem scaled_split_drift (p X : ι → ℝ) {d D a b h : ℝ} {n : ℕ}
    (hd : 1 ≤ d) (hD : d ≤ D) (ha : 0 < a) (hda : 2 ≤ d * a)
    (hb : 4 * b ≤ a) (hh : 1 ≤ h) (hn : 3 ≤ n)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hsupport : ∀ i, X i = 0 ∨ D / 2 ≤ X i)
    (hmean : a * D ^ (1 / 3 : ℝ) * h ≤ ∑ i, p i * (X i - D))
    (hvar : (∑ i, p i * (X i - D)^2) ≤ b * D ^ (4 / 3 : ℝ) * h)
    (hfail : (∑ i, p i * (if X i = 0 then 1 else 0)) ≤ 1 / D^n) :
    D ^ (2 / 3 : ℝ) + a / 2 * h ≤ ∑ i, p i * X i ^ (2 / 3 : ℝ) ∧
    (∑ i, p i * (max d (X i))⁻¹) ≤ D⁻¹ := by
  have hd' : 0 < d := by linarith
  have hD' : 0 < D := hd'.trans_le hD
  have hh' : 0 < h := by linarith
  apply split_drift p X hd' hD' (by positivity) hp hsum hsupport
  · convert hmean using 1
    ring
  · refine hvar.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb
      (show 0 ≤ D ^ (4 / 3 : ℝ) * h by positivity)]
  · calc
      _ ≤ D^3 / d * (1 / D^n) := mul_le_mul_of_nonneg_left hfail (by positivity)
      _ ≤ 1 / d := by
        have hpow := pow_le_pow_right₀ (hd.trans hD) hn
        field_simp
        exact hpow
      _ ≤ a / 2 := by field_simp; linarith
      _ ≤ a / 2 * h := le_mul_of_one_le_right (by positivity) hh
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (hd.trans hD) (by norm_num))

/-- The multiscale lower bound. Take `a = c * √ε`, `b = C₀ * ε²` and
`L = log k`, with `h` the number of query rounds. -/
theorem sharp_split_drift (p X : ι → ℝ) {d D a b h C L : ℝ}
    (hd : 1 ≤ d) (hD : d ≤ D) (ha : 0 < a) (hda : 2 ≤ d * a)
    (hb : 4 * b ≤ a) (hh : 1 ≤ h) (hC : 0 < C) (hL : L ≤ C * h)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hsupport : ∀ i, X i = 0 ∨ D / 2 ≤ X i)
    (hmean : a * D ^ (1 / 3 : ℝ) * h ≤ ∑ i, p i * (X i - D))
    (hvar : (∑ i, p i * (X i - D)^2) ≤ b * D ^ (4 / 3 : ℝ) * h)
    (hfail : (∑ i, p i * (if X i = 0 then 1 else 0)) ≤ 1 / D^20) :
    D ^ (2 / 3 : ℝ) + a / (2 * C) * L ≤ ∑ i, p i * X i ^ (2 / 3 : ℝ) ∧
    (∑ i, p i * (max d (X i))⁻¹) ≤ D⁻¹ := by
  obtain ⟨hpow, hinv⟩ := scaled_split_drift p X hd hD ha hda hb hh (by norm_num : 3 ≤ 20)
    hp hsum hsupport hmean hvar hfail
  refine ⟨le_trans ?_ hpow, hinv⟩
  apply add_le_add le_rfl
  field_simp
  exact hL

end KiwiLean.P5a
