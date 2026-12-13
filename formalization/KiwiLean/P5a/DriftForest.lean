module

public import KiwiLean.P5a.Drift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-schedule split of `walks/forest.md`, with explicit density thresholds. -/

@[expose] public section

namespace KiwiLean.P5a

private theorem forest_split_scales {A t k : ℝ} (hA : 1 ≤ A) (ht : 8 * A^5 ≤ t)
    (hk : A * t ≤ k) (hk' : k ≤ 2 * A * t) :
    t / (2 * A) ≤ Real.sqrt (t^3 / k) ∧
    (t^3)^2 / k^2 + t^3 * Real.log k ≤ 2 / A^2 * t^4 := by
  have hAp : 0 < A := by linarith
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hlog : Real.log k ≤ t / A^2 := by
    have hs : Real.sqrt k ≤ t / (2 * A^2) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hk'.trans ?_⟩
      field_simp
      linarith only [ht]
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hkp)
    rw [Real.log_sqrt hkp.le] at h
    linarith only [h, hs, show t / (2 * A^2) = t / A^2 / 2 by ring]
  constructor
  · apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hkp hk')
    field_simp
    linarith
  · calc
      _ ≤ (t^3)^2 / (A * t)^2 + t^3 * (t / A^2) :=
        add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hk 2))
          (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = _ := by field_simp; ring

open scoped Classical

/-- For the two-schedule construction, the raw bounds (2) and (3) of
`walks/forest.md` imply (6) with gain `c/(4A)`. The bound on `d` absorbs
the logarithmic remainder for every admissible choice of `k`. -/
theorem forest_split_drift {ι : Type*} [Fintype ι] (p X : ι → ℝ) {d D A k c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hA : 1 ≤ A) (hAc : 16 * C ≤ A * c)
    (hd : (8 * A^5)^3 ≤ d) (hdc : 4 * A ≤ d * c) (hD : d ≤ D)
    (hk : A * D ^ (1 / 3 : ℝ) ≤ k) (hk' : k ≤ 2 * A * D ^ (1 / 3 : ℝ))
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hsupport : ∀ i, X i = 0 ∨ D / 2 ≤ X i)
    (hmean : c * Real.sqrt (D / k) ≤ ∑ i, p i * (X i - D))
    (hvar : (∑ i, p i * (X i - D)^2) ≤ C * (D^2 / k^2 + D * Real.log k))
    (hfail : (∑ i, p i * (if X i = 0 then 1 else 0)) ≤ 1 / D^10) :
    D ^ (2 / 3 : ℝ) + c / (4 * A) ≤ ∑ i, p i * X i ^ (2 / 3 : ℝ) ∧
    (∑ i, p i * (max d (X i))⁻¹) ≤ D⁻¹ := by
  have hAp : 0 < A := by linarith
  have hd' : 1 ≤ d := (one_le_pow₀ (show 1 ≤ 8 * A^5 by linarith [one_le_pow₀ hA (n := 5)])
    (n := 3)).trans hd
  have hDp : 0 < D := by linarith
  have ht : 8 * A^5 ≤ D ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) (hd.trans hD) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  obtain ⟨hm, hv⟩ := forest_split_scales hA ht hk hk'
  have h3 : (D ^ (1 / 3 : ℝ))^3 = D := by
    rw [← Real.rpow_mul_natCast hDp.le, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
      Real.rpow_one]
  have h4 : (D ^ (1 / 3 : ℝ))^4 = D ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hDp.le, show (1 / 3 : ℝ) * (4 : ℕ) = 4 / 3 by norm_num]
  rw [h3] at hm
  rw [h3, h4] at hv
  rw [show c / (4 * A) = c / (2 * A) / 2 * 1 by ring]
  apply scaled_split_drift (b := C * (2 / A^2)) p X hd' hD (by positivity) _ _ le_rfl
    (by norm_num : 3 ≤ 10) hp hsum hsupport _ _ hfail
  · field_simp
    linarith
  · field_simp
    linarith
  · refine le_trans ?_ hmean
    convert mul_le_mul_of_nonneg_left hm hc.le using 1
    ring
  · refine hvar.trans ?_
    convert mul_le_mul_of_nonneg_left hv hC using 1
    ring

end KiwiLean.P5a
