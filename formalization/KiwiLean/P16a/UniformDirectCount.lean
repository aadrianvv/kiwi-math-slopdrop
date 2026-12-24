module

public import KiwiLean.P16a.ProfileCore
public import KiwiLean.P16a.ThinBounds

/-! A weighted count for tuples of bucket indices. Charging a factor of
`(log n)^2` at each nonzero index handles growing numbers of slots. -/

@[expose] public section
namespace KiwiLean.P16a.Uniform
open Finset Real

private lemma harmonic_bound (n : ℕ) :
    ∑ i ∈ range n, ((i:ℝ)+1)⁻¹ ≤ 1 + log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    by_cases hn : n = 0
    · simp [hn]
    have hn' : 0 < (n:ℝ) := by positivity
    have hu := one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [Real.log_div (by positivity) hn'.ne', inv_div] at hu
    have he : ((n:ℝ)+1)⁻¹ = 1 - n / ((n:ℝ)+1) := by field_simp; ring
    linarith only [hu,ih,he]

noncomputable def fee (u : ℝ) (q : ℕ) : ℝ := if q = 0 then 1 else u^2*q

lemma fee_pos {u : ℝ} (hu : 0 < u) (q : ℕ) : 0 < fee u q := by
  unfold fee
  split <;> positivity

private lemma sum_fee {n : ℕ} {u : ℝ} (hu : 1 ≤ u) (hn : log n ≤ u) :
    ∑ q ∈ range (n+1), (fee u q)⁻¹ ≤ exp (2/u) := by
  have hp : 0 < u := by linarith
  rw [sum_range_succ']
  simp only [fee, Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one, ite_true,
    inv_one, mul_inv, ← mul_sum]
  apply le_trans _ (add_one_le_exp _)
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left ((harmonic_bound n).trans
    (show 1 + log n ≤ 2*u by linarith)) (by positivity : 0 ≤ (u^2)⁻¹)).trans_eq ?_
  field_simp

/-- All color tuples of bounded product cost are counted together.
The zero bucket, which also accommodates dummy entries, has cost one. -/
theorem count_colors {n J : ℕ} {u B : ℝ} (hu : 1 ≤ u) (hn : log n ≤ u)
    (hu' : exp 2 ≤ u) (hJ : (J:ℝ) ≤ u) (hB : 0 < B)
    (C : Finset (Fin J → ℕ)) (hc : ∀ c ∈ C, ∀ j, c j ≤ n)
    (hf : ∀ c ∈ C, ∏ j, fee u (c j) ≤ B) :
    (C.card:ℝ) ≤ u * B := by
  have hp : 0 < u := by linarith
  let U := Fintype.piFinset (fun _ : Fin J => range (n+1))
  have hs : C ⊆ U := fun c h => Fintype.mem_piFinset.mpr fun j =>
    mem_range.mpr (Nat.lt_succ_iff.mpr (hc c h j))
  rw [← div_le_iff₀ hB, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ c ∈ C, ∏ j, (fee u (c j))⁻¹ := by
      refine sum_le_sum fun c h => ?_
      rw [prod_inv_distrib]
      exact (inv_le_inv₀ hB (prod_pos fun j _ => fee_pos hp (c j))).mpr (hf c h)
    _ ≤ ∑ c ∈ U, ∏ j, (fee u (c j))⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs (fun c _ _ => prod_nonneg fun j _ =>
        (inv_pos.mpr (fee_pos hp (c j))).le)
    _ ≤ _ := by
      rw [show U = _ from rfl, sum_prod_piFinset (range (n+1)) (fun (_ : Fin J) q =>
        (fee u q)⁻¹), prod_const, card_univ, Fintype.card_fin]
      refine (pow_le_pow_left₀ (sum_nonneg fun q _ => (inv_pos.mpr (fee_pos hp q)).le)
        (sum_fee hu hn) J).trans ?_
      rw [← exp_nat_mul]
      apply le_trans _ hu'
      apply exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_iff₀ hp]
      linarith only [hJ]

end KiwiLean.P16a.Uniform
