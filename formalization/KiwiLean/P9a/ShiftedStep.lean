import KiwiLean.P9a.ShiftedBound
import KiwiLean.P9a.SliceCost
import KiwiLean.P9a.SlicePower

/-! Single-exponent dimension induction for the nonvertex bound. -/
namespace KiwiLean.P9a
noncomputable section

variable {d : ℕ} {A C D : ℝ}

theorem Poly.shifted_width (P : Poly d) (hd : 1 ≤ d) (hd' : 0 ≤ D)
    (hw : WidthBound d D) (hc : 2 * D ≤ (11/10 : ℝ) ^ d) :
    ∃ f : ZVec d →ₗ[ℤ] ℤ, f ≠ 0 ∧ ((P.pts.image f).card : ℝ) ≤
      (11/10 : ℝ) ^ (d : ℝ) * ((P.extra : ℝ) + 1) ^ (1 / (d : ℝ)) := by
  obtain ⟨f, hf, he⟩ := hw P
  have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨f, hf, he.trans ?_⟩
  have h := Real.rpow_le_rpow (by positivity) P.real_parity
    (show 0 ≤ 1 / (d : ℝ) by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
    show (d : ℝ) * (1 / d) = 1 by field_simp, Real.rpow_one] at h
  refine (mul_le_mul_of_nonneg_left h hd').trans ?_
  rw [← mul_assoc, mul_comm D, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem shifted_step (hd : 5 ≤ d + 1) (hC : 4 ≤ C)
    (hA : 0 ≤ A) (ha : A ≤ 2 ^ (d+1)) (ht : TotalBound (d+1) A)
    (hD : 0 ≤ D) (hw : WidthBound (d+1) D) (hc : 2 * D ≤ (11/10 : ℝ) ^ (d+1))
    (ih : ShiftedBound d C) : ShiftedBound (d+1) C := by
  intro P
  let j : ℝ := ↑(d+1 : ℕ)
  let K := (P.extra : ℝ) + 1
  have hj : 5 ≤ j := by unfold j; exact_mod_cast hd
  have hj' : 0 < j := by linarith
  have hC' : 0 ≤ C := by linarith
  have ha0 : 0 ≤ exponent d := exponent_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have ha1 : exponent d ≤ 1 := exponent_le_one (by positivity)
  rcases le_or_gt P.vertices.card P.extra with hv | hv
  · apply P.dense (by omega) hA ht _ hv
    exact mul_le_mul (by linarith) ha hA hC'
  rcases le_total K (2 ^ j) with hk | hk
  · apply P.small_power
    have hh := Real.rpow_le_rpow (by unfold K; positivity) hk
      (show 0 ≤ 2 / (j + 1) by positivity)
    rw [← Real.rpow_mul (by norm_num)] at hh
    have hl : j * (2/(j+1)) ≤ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    have h := hh.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hl)
    norm_num at h
    exact h.trans hC
  have hbig : K ^ (2 / (j+1)) ≤ 2 ^ (j+1) := by
    refine (P.sparse_power ht hv).trans ?_
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by simpa only [j, Real.rpow_natCast] using ha)
      (by norm_num)
  obtain ⟨f, hf, ht'⟩ := P.shifted_width (by omega) hD hw hc
  have hfin := shifted_cost hj hk hbig (by positivity) ht'
  have hex : exponent d = 1 - 2/j := by simp only [exponent, j, Nat.cast_add, Nat.cast_one]
  have hb := P.shifted_slice hf (C := C * 2^d) (by positivity) ha0 ha1 ih
  rw [hex, sub_sub_cancel] at hb
  refine hb.trans ?_
  have hi : (P.extra : ℝ) + (P.pts.image f).card ≤ K + (P.pts.image f).card := by
    unfold K
    linarith
  have hh := Real.rpow_le_rpow (by positivity) hi (hex ▸ ha0 : 0 ≤ 1 - 2/j)
  have hc' := (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ ((P.pts.image f).card : ℝ) ^ (2/j) by positivity)).trans hfin
  refine (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ C * 2^d)).trans_eq ?_
  change C * 2^d * (2 * K ^ exponent j) = C * 2^(d+1) * K ^ exponent j
  rw [pow_succ]
  ring

#print axioms shifted_step
end
end KiwiLean.P9a
