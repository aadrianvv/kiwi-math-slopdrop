import Mathlib.Analysis.SpecialFunctions.Pow.Real
import KiwiLean.P9a.LatticeParity

/-! The total-count bound automatically controls both the dense regime and
the cost of applying the linear parity bound in fixed dimension. -/
namespace KiwiLean.P9a
noncomputable section

def exponent (j : ℝ) : ℝ := 1 - 2 / (j + 1)

lemma exponent_nonneg {j : ℝ} (hj : 1 ≤ j) : 0 ≤ exponent j :=
  sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < j+1)).mpr (by linarith))

lemma exponent_le_one {j : ℝ} (hj : 0 ≤ j) : exponent j ≤ 1 :=
  sub_le_self _ (by positivity)

/-- Total lattice-point estimate used in the main geometric argument. -/
def TotalBound (d : ℕ) (A : ℝ) : Prop :=
  ∀ P : Poly d, (P.vertices.card : ℝ) ≤ A * (P.pts.card : ℝ) ^ exponent d

/-- Layer count measured against the total lattice-point count. -/
def WidthBound (d : ℕ) (D : ℝ) : Prop :=
  ∀ P : Poly d, ∃ f : ZVec d →ₗ[ℤ] ℤ, f ≠ 0 ∧
    ((P.pts.image f).card : ℝ) ≤ D * (P.pts.card : ℝ) ^ (1 / (d : ℝ))

def ShiftedBound (d : ℕ) (C : ℝ) : Prop :=
  ∀ P : Poly d, (P.vertices.card : ℝ) ≤
    C * 2 ^ d * ((P.extra : ℝ) + 1) ^ exponent d

namespace Poly

variable {d : ℕ} {A C : ℝ} (P : Poly d)

theorem real_parity : (P.pts.card : ℝ) ≤ 2 ^ (d : ℝ) * ((P.extra : ℝ) + 1) := by
  rw [Real.rpow_natCast]
  exact_mod_cast P.parity

theorem small_power (hc : ((P.extra : ℝ) + 1) ^ (2 / ((d : ℝ) + 1)) ≤ C) :
    (P.vertices.card : ℝ) ≤ C * 2 ^ d * ((P.extra : ℝ) + 1) ^ exponent d := by
  have hp := P.real_parity
  rw [Real.rpow_natCast] at hp
  have hv : (P.vertices.card : ℝ) ≤ P.pts.card := by
    exact_mod_cast Finset.card_le_card P.vertices_sub
  refine (hv.trans hp).trans ?_
  have h := mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (2 : ℝ)^d * ((P.extra : ℝ) + 1) ^ exponent d)
  rw [← mul_assoc, mul_comm _ ((2 : ℝ)^d), mul_assoc, ← Real.rpow_add (by positivity),
    show 2 / ((d : ℝ) + 1) + exponent d = 1 by unfold exponent; ring,
    Real.rpow_one, ← mul_assoc C] at h
  exact h

theorem dense (hd : 1 ≤ d) (ha : 0 ≤ A) (h : TotalBound d A)
    (hc : 2 * A ≤ C * 2^d) (hv : P.vertices.card ≤ P.extra) :
    (P.vertices.card : ℝ) ≤ C * 2 ^ d * ((P.extra : ℝ) + 1) ^ exponent d := by
  have h0 := exponent_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)
  have he : (P.pts.card : ℝ) ≤ 2 * ((P.extra : ℝ) + 1) := by
    exact_mod_cast (show P.pts.card ≤ 2 * (P.extra + 1) by have := P.count; omega)
  refine (h P).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) he h0) ha).trans ?_)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc, mul_comm A]
  have hi : (2 : ℝ) ^ exponent d ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (exponent_le_one (Nat.cast_nonneg d))).trans_eq (Real.rpow_one _)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hi ha).trans hc)
    (by positivity)

theorem sparse_power (h : TotalBound d A) (hv : P.extra < P.vertices.card) :
    ((P.extra : ℝ) + 1) ^ (2 / ((d : ℝ) + 1)) ≤ 2 * A := by
  have he : (P.extra : ℝ) + 1 ≤ P.pts.card := by
    exact_mod_cast (show P.extra + 1 ≤ P.pts.card by have := P.count; omega)
  have hl : (P.pts.card : ℝ) ≤ 2 * P.vertices.card := by
    exact_mod_cast (show P.pts.card ≤ 2 * P.vertices.card by have := P.count; omega)
  have hp : (0 : ℝ) < P.pts.card := lt_of_lt_of_le (by positivity) he
  refine (Real.rpow_le_rpow (by positivity) he (by positivity :
    0 ≤ 2 / ((d : ℝ) + 1))).trans ?_
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hp (exponent d))).mp
  rw [← Real.rpow_add hp,
    show 2 / ((d : ℝ) + 1) + exponent d = 1 by unfold exponent; ring,
    Real.rpow_one, mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left (h P) (by norm_num))

end Poly

theorem fixed_shifted {d : ℕ} {A C : ℝ} (hd : 1 ≤ d)
    (ha : 0 ≤ A) (h : TotalBound d A) (hc : 2 * A ≤ C) : ShiftedBound d C := by
  intro P
  rcases le_or_gt P.vertices.card P.extra with hv | hv
  · have hh : C ≤ C * 2^d :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
    exact P.dense hd ha h (hc.trans hh) hv
  exact P.small_power ((P.sparse_power h hv).trans hc)

#print axioms fixed_shifted
end
end KiwiLean.P9a
