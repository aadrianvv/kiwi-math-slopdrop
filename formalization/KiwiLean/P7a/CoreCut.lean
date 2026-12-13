import KiwiLean.P7a.CoreCounting

/-! A nearly complete cut from the degree variance and ordered triangle count. -/
namespace KiwiLean.P7a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma card_le_size (X : Finset V) : (X.card : ℝ) ≤ size V :=
  Nat.cast_le.mpr (card_le_univ X)

omit [DecidableEq V] in
private lemma sum_deg_lower (hn : 0 < size V)
    (hvar : (∑ x : V, (deg G x - size V / 2) ^ 2) ≤ size V ^ 3 / 10^12)
    (X : Finset V) :
    X.card * (size V / 2) - size V ^ 2 / 10^5 ≤ ∑ x ∈ X, deg G x := by
  have hc := sum_mul_sq_le_sq_mul_sq X (fun x => deg G x - size V / 2) (fun _ => 1)
  simp only [mul_one, one_pow, sum_sub_distrib, sum_const, nsmul_eq_mul] at hc
  have hsub : (∑ x ∈ X, (deg G x - size V / 2) ^ 2) ≤ size V ^ 3 / 10^12 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun _ _ _ => sq_nonneg _)) hvar
  have hsq := hc.trans (mul_le_mul hsub (card_le_size X) (Nat.cast_nonneg _) (by positivity))
  have hs : X.card * (size V / 2) - (∑ x ∈ X, deg G x) ≤ size V ^ 2 / 10^5 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hsq, show 0 ≤ size V ^ 4 by positivity]
  linarith only [hs]

/-- The selected vertex simultaneously has near-average degree and few triangles. -/
private lemma choose_center (hn : 0 < size V)
    (hvar : (∑ x : V, (deg G x - size V / 2) ^ 2) ≤ size V ^ 3 / 10^12)
    (htri : (∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y) ≤ size V ^ 3 / 10^12) :
    ∃ v, -(size V / 10^5) ≤ deg G v - size V / 2 ∧ deg G v - size V / 2 ≤ size V / 10^5 ∧
      (∑ x ∈ G.neighborFinset v, codeg G v x) ≤ size V ^ 2 / 10^10 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by unfold size at hn; exact_mod_cast hn)
  have h : (∑ v : V, ((deg G v - size V / 2) ^ 2 +
      ∑ x ∈ G.neighborFinset v, codeg G v x)) ≤ ∑ _v : V, (size V ^ 2 / 10^10) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]
    change _ ≤ size V * _
    linarith only [hvar, htri, show 0 ≤ size V ^ 3 by positivity]
  obtain ⟨v, _, hv⟩ := exists_le_of_sum_le univ_nonempty h
  have hc : 0 ≤ ∑ x ∈ G.neighborFinset v, codeg G v x :=
    sum_nonneg fun x _ => Nat.cast_nonneg _
  have hs : |deg G v - size V / 2| ≤ size V / 10^5 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hv, hc]
  refine ⟨v, (abs_le.mp hs).1, (abs_le.mp hs).2, ?_⟩
  linarith only [hv, sq_nonneg (deg G v - size V / 2)]

private lemma center_cross (v : V) :
    (∑ x ∈ G.neighborFinset v, degOn G x (G.neighborFinset v)ᶜ) =
      (∑ x ∈ G.neighborFinset v, deg G x) - ∑ x ∈ G.neighborFinset v, codeg G v x := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h : codeg G v x = degOn G x (G.neighborFinset v) := by
    rw [codeg, degOn, inter_comm]
  linarith only [h, degOn_add_compl G x (G.neighborFinset v)]

/-- Cutting at the neighborhood of a suitable center gives a balanced, dense cut. -/
lemma exists_dense_cut (hn : 0 < size V)
    (hvar : (∑ x : V, (deg G x - size V / 2) ^ 2) ≤ size V ^ 3 / 10^12)
    (htri : (∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y) ≤ size V ^ 3 / 10^12) :
    ∃ X : Finset V, (X.card : ℝ) ≤ 51 * size V / 100 ∧
      (Xᶜ.card : ℝ) ≤ 51 * size V / 100 ∧ misses G X Xᶜ ≤ size V ^ 2 / 10^4 := by
  obtain ⟨v, hlo, hhi, ht⟩ := choose_center G hn hvar htri
  let X := G.neighborFinset v
  have hx : (X.card : ℝ) = deg G v := rfl
  have hxy : (X.card : ℝ) + Xᶜ.card = size V := by
    rw [← Nat.cast_add, card_add_card_compl, size]
  refine ⟨X, by linarith, by linarith, ?_⟩
  have hprod : (X.card : ℝ) * Xᶜ.card ≤ size V ^ 2 / 4 := by
    linarith only [congrArg (fun z : ℝ => z^2) hxy,
      sq_nonneg ((X.card : ℝ) - Xᶜ.card)]
  have hxlo : size V / 2 - size V / 10^5 ≤ X.card := by linarith only [hlo, hx]
  rw [misses_eq_sub, center_cross]
  linarith only [hprod, sum_deg_lower G hn hvar X, mul_le_mul_of_nonneg_right hxlo hn.le,
    ht, sq_nonneg (size V)]

end
end KiwiLean.P7a
