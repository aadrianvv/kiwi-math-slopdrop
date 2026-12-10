module

public import KiwiLean.Audit1_1Triangles
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rational formal power series for the coefficient computation. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open PowerSeries Finset

/-- The geometric series with step `d`. Positive steps have constant coefficient one. -/
noncomputable def geom (d : ℕ) : ℚ⟦X⟧ := (1 - X^d)⁻¹

theorem geom_mul_factor {d : ℕ} (hd : 0 < d) : geom d * (1-X^d) = 1 := by
  apply PowerSeries.inv_mul_cancel
  simp [hd.ne']

theorem coeff_geom {d : ℕ} (hd : 0 < d) (n : ℕ) :
    coeff n (geom d) = if d ∣ n then 1 else 0 := by
  let f : ℚ⟦X⟧ := PowerSeries.mk (fun k => if d ∣ k then 1 else 0)
  have hf : f = geom d := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one (ψ := 1-X^d) (by simp [hd.ne'])).mpr
    ext k
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one]
    by_cases hle : d ≤ k
    · have hk : k ≠ 0 := by omega
      rw [ite_eq_left hle, ite_eq_right hk]
      simp only [f, coeff_mk, Nat.dvd_sub_iff_left hle (Nat.dvd_refl d), sub_self]
    · rw [ite_eq_right hle, sub_zero]
      have he : d ∣ k ↔ k = 0 := by
        constructor
        · intro hdiv
          by_contra hk
          exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdiv)
        · rintro rfl
          exact dvd_zero d
      simp only [f, coeff_mk, he]
  rw [← hf]
  simp only [f, coeff_mk]

/-- The finite rational correction to the common triangular-square factor. -/
noncomputable def rSeries : ℕ → ℚ⟦X⟧
  | 0 => geom 2
  | j+1 => rSeries j * (1 - X^(2*j+1))^2 * geom (2*j+2) * geom (2*j+4)

/-- Unshifted summand in the normalized source series. -/
noncomputable def normalizedF (j : ℕ) : ℚ⟦X⟧ := triSeries^2 * rSeries j

theorem normalizedF_succ (j : ℕ) :
    normalizedF (j+1) = normalizedF j * (1-X^(2*j+1))^2 * geom (2*j+2) * geom (2*j+4) := by
  simp only [normalizedF, rSeries, mul_assoc]

/-- The normalized coefficient at exponent `n`, including all contributing shifts. -/
noncomputable def normalizedCoeff (m n : ℕ) : ℚ :=
  ∑ j ∈ range (n+1), if (2*j+1)*m ≤ n then coeff (n-(2*j+1)*m) (normalizedF j) else 0

theorem normalizedCoeff_three {m r : ℕ} (hr : r < 2*m) :
    normalizedCoeff m (5*m+r) =
      coeff (4*m+r) (normalizedF 0) + coeff (2*m+r) (normalizedF 1) +
        coeff r (normalizedF 2) := by
  rw [normalizedCoeff, ← sum_subset (show range 3 ⊆ range (5*m+r+1) from
    range_subset_range.mpr (by omega))]
  · have h0 : (2*0+1)*m ≤ 5*m+r := by omega
    have h1 : (2*1+1)*m ≤ 5*m+r := by omega
    have h2 : (2*2+1)*m ≤ 5*m+r := by omega
    have e0 : 5*m+r-(2*0+1)*m = 4*m+r := by omega
    have e1 : 5*m+r-(2*1+1)*m = 2*m+r := by omega
    have e2 : 5*m+r-(2*2+1)*m = r := by omega
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
      ite_eq_left h0, ite_eq_left h1, ite_eq_left h2, e0, e1, e2, zero_add]
  · intro j _ h
    have hj : 7 ≤ 2*j+1 := by
      have hj' : ¬ j < 3 := fun h' => h (mem_range.mpr h')
      omega
    have hle : 7*m ≤ (2*j+1)*m := Nat.mul_le_mul_right _ hj
    exact ite_eq_right (by omega)

#print axioms normalizedCoeff_three

end KiwiLean.Audit1_1
