module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! R404 §5: accumulation of the finite-radius shell estimates into the
local bound (10). The per-shell probability estimates (9) are premises,
not axioms. The last, untruncated shell is treated separately. -/

open Finset

namespace KiwiLean.R404

private theorem geom_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (∑ k ∈ range N, q ^ k) ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq (ne_of_lt hq1), inv_eq_one_div]
  have pos : 0 < 1 - q := sub_pos.mpr hq1
  have eq : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    rw [show q ^ N - 1 = -(1 - q ^ N) by ring,
      show q - 1 = -(1 - q) by ring, neg_div_neg_eq]
  rw [eq]
  exact (div_le_div_iff_of_pos_right pos).2 (by linarith [pow_nonneg hq0 N])

theorem dyadic_local_bound {R v δ d D β C Ctop : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hvol : δ * R ^ d ≤ v)
    (hD : 0 ≤ D) (gap : 0 < d * D - β) (hC : 0 ≤ C)
    (N : ℕ) (shell : ℕ → ℝ) (last total : ℝ)
    (decomposition : total = (∑ k ∈ range N, shell k) + last)
    (small : ∀ k ∈ range N, |shell k| ≤
      C * (R * (1 / 2 : ℝ) ^ k) ^ (d * D - β) / v ^ D)
    (large : |last| ≤ Ctop * R ^ (-β)) :
    |total| ≤ (C / δ ^ D * (1 - (1 / 2 : ℝ) ^ (d * D - β))⁻¹ + Ctop) * R ^ (-β) := by
  let γ := d * D - β
  let q : ℝ := (1 / 2 : ℝ) ^ γ
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have q1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) gap
  have δR : 0 < δ * R ^ d := mul_pos hδ (Real.rpow_pos_of_pos hR _)
  have lower : δ ^ D * R ^ (d * D) ≤ v ^ D := by
    have t := Real.rpow_le_rpow δR.le hvol hD
    rwa [Real.mul_rpow hδ.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le] at t
  have hp : 0 < δ ^ D * R ^ (d * D) :=
    mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hR _)
  have single (k : ℕ) (hk : k ∈ range N) :
      |shell k| ≤ (C / δ ^ D * R ^ (-β)) * q ^ k := by
    calc
      _ ≤ C * (R * (1 / 2 : ℝ) ^ k) ^ γ / v ^ D := small k hk
      _ ≤ C * (R * (1 / 2 : ℝ) ^ k) ^ γ / (δ ^ D * R ^ (d * D)) :=
        div_le_div_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)) hp lower
      _ = (C / δ ^ D * R ^ (-β)) * q ^ k := by
        have power : ((1 / 2 : ℝ) ^ k) ^ γ = q ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          dsimp [q]
          rw [mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
            Real.rpow_natCast]
        rw [Real.mul_rpow hR.le (by positivity), power]
        have hr : R ^ γ = R ^ (d * D) * R ^ (-β) := by
          rw [← Real.rpow_add hR]
          congr 1
        rw [hr]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hδ D),
          ne_of_gt (Real.rpow_pos_of_pos hR (d * D))]
  have coeff : 0 ≤ C / δ ^ D * R ^ (-β) :=
    mul_nonneg (div_nonneg hC (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hR.le _)
  calc
    |total| ≤ (∑ k ∈ range N, |shell k|) + |last| := by
      rw [decomposition]
      exact (abs_add_le ..).trans (add_le_add (abs_sum_le_sum_abs ..) le_rfl)
    _ ≤ (C / δ ^ D * R ^ (-β)) * (∑ k ∈ range N, q ^ k) + Ctop * R ^ (-β) := by
      rw [mul_sum]
      exact add_le_add (sum_le_sum single) large
    _ ≤ (C / δ ^ D * R ^ (-β)) * (1 - q)⁻¹ + Ctop * R ^ (-β) :=
      add_le_add (mul_le_mul_of_nonneg_left (geom_bound q0 q1 N) coeff) le_rfl
    _ = _ := by dsimp [q, γ]; ring

/-- The manuscript's shell envelope, including its minimum cutoff.
Here `v` is the lattice volume argument (cast to a real). The theorem
does not assert that the percolation shell masses have this envelope. -/
theorem eq10_of_eq9 {R v δ d D a C Ctop : ℝ} (j N : ℕ)
    (hR : 0 < R) (hδ : 0 < δ) (hvol : δ * R ^ d ≤ v)
    (hD : 0 ≤ D) (gap : 0 < d * D - (a + d * (1 + j))) (hC : 0 ≤ C)
    (shell : ℕ → ℝ) (last total : ℝ)
    (decomposition : total = (∑ k ∈ range N, shell k) + last)
    (small : ∀ k ∈ range N, let r := R * (1 / 2 : ℝ) ^ k
      |shell k| ≤ C * r ^ (-(a + d * (1 + j))) * min 1 ((r ^ d / v) ^ D))
    (large : |last| ≤ Ctop * R ^ (-(a + d * (1 + j)))) :
    |total| ≤
      (C / δ ^ D * (1 - (1 / 2 : ℝ) ^ (d * D - (a + d * (1 + j))))⁻¹ + Ctop) *
        R ^ (-(a + d * (1 + j))) := by
  refine dyadic_local_bound hR hδ hvol hD gap hC N shell last total decomposition ?_ large
  intro k hk
  let r := R * (1 / 2 : ℝ) ^ k
  let β := a + d * (1 + j)
  have hr : 0 < r := by dsimp [r]; positivity
  have hv : 0 ≤ v := le_trans (mul_nonneg hδ.le (Real.rpow_nonneg hR.le _)) hvol
  change |shell k| ≤ C * r ^ (d * D - β) / v ^ D
  calc
    _ ≤ C * r ^ (-β) * min 1 ((r ^ d / v) ^ D) := small k hk
    _ ≤ C * r ^ (-β) * ((r ^ d / v) ^ D) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hC (Real.rpow_nonneg hr.le _))
    _ = _ := by
      rw [Real.div_rpow (Real.rpow_nonneg hr.le _) hv, ← Real.rpow_mul hr.le,
        ← mul_div_assoc, mul_assoc, ← Real.rpow_add hr]
      congr 2
      ring

#print axioms dyadic_local_bound
#print axioms eq10_of_eq9

end KiwiLean.R404
