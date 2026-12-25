import KiwiLean.R007.GenuineFiniteEntrance
import KiwiLean.R007.ExactEndpointPacket

/-! Uniform approximation for the raw packet sums on stable blocks.
Clipping the Borel decoder at zero agrees with the natural floor even
on exceptional inputs, so these estimates hold for every sample. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.EndpointPacket

def entranceCell (b k : ℕ) (x y : ℝ) : ℝ :=
  (min k b : ℕ) * (max x 0 / b - max y 0 / b)

theorem entrance_rounding_cell {M : ℝ} (mp : 0 < M) {b : ℕ} (bp : 0 < b)
    (k : ℕ) (x y : ℝ) :
    |-( (min k b : ℕ) * ((rounded (b/M) y : ℝ) - rounded (b/M) x)) / M -
      entranceCell b k x y| ≤ k / M := by
  have pos : 0 < (b : ℝ) := by exact_mod_cast bp
  have hp := div_pos pos mp
  have E (u : ℝ) : 0 ≤ max u 0 / (b : ℝ) - (rounded (b/M) u : ℝ) / M ∧
      max u 0 / (b : ℝ) - (rounded (b/M) u : ℝ) / M ≤ 1 / M := by
    have A : rounded (b/M) (max u 0) = rounded (b/M) u := by
      rcases le_total 0 u with h|h
      · rw [max_eq_left h]
      rw [max_eq_right h,rounded,rounded,Nat.floor_eq_zero.mpr (by simp),
        Nat.floor_eq_zero.mpr ((div_nonpos_of_nonpos_of_nonneg h hp.le).trans_lt zero_lt_one)]
    have H := rounded_remainder hp (le_max_right u 0)
    rw [A] at H
    constructor
    · rw [sub_nonneg,div_le_div_iff₀ mp pos]
      have N := sub_nonneg.mp H.1
      rw [div_mul_eq_mul_div,div_le_iff₀ mp,mul_comm (b : ℝ)] at N
      exact N
    · rw [sub_le_iff_le_add,← add_div,div_le_div_iff₀ pos mp]
      have N := sub_le_iff_le_add.mp H.2
      rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ mp] at N
      linarith only [N]
  let d := fun u : ℝ => max u 0 / (b : ℝ) - (rounded (b/M) u : ℝ) / M
  have diff : |d y - d x| ≤ 1 / M :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (E x).1).trans (E y).2,(sub_le_self _ (E y).1).trans (E x).2⟩
  have idn : -( (min k b : ℕ) * ((rounded (b/M) y : ℝ) - rounded (b/M) x)) / M -
      entranceCell b k x y = (min k b : ℕ) * (d y - d x) := by
    dsimp only [entranceCell,d]
    ring
  rw [idn,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul (Nat.cast_le.mpr (min_le_left k b)) diff (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (mul_one_div _ _)

def entranceBlock (L k : ℕ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, entranceCell (addr L i) k (x i) (y i)

theorem entrance_rounding_block {M : ℝ} (mp : 0 < M) {L n : ℕ} (lp : 0 < L)
    (k : ℕ) (x y : Fin n → ℝ) :
    let a := fun i : Fin n => (addr L i : ℝ) / M
    let v := ((fun i => rounded (a i) (x i)),fun i => rounded (a i) (y i))
    |-rawPart L k v / M - entranceBlock L k x y| ≤ (n : ℝ) * (k / M) := by
  intro a v
  rw [rawPart,← sum_neg_distrib,sum_div,entranceBlock,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ => (k : ℝ) / M) (fun i _ =>
    entrance_rounding_cell mp (lp.trans_le (Nat.le_add_right L i.val)) k (x i) (y i))).trans_eq
  simp

#print axioms entrance_rounding_block
end KiwiLean.R007.BlockApprox
