module

public import KiwiLean.P16a.BicycleGrowth

/-! A logarithmic bound for the smallest bicycle in a multigraph.
The proof uses breadth-first search in a minimal dense subfamily. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle

variable {E V : Type} [DecidableEq E] [DecidableEq V] (a b : E → V)

/-- A positive-excess graph, connected in the sense that any partition of its
labels into two nonempty parts has a vertex in common. -/
structure IsBicycle (B : Finset E) : Prop where
  excess : (vertices a b B).card < B.card
  connected : ∀ T ⊂ B, T.Nonempty →
    (vertices a b T ∩ vertices a b (B \ T)).Nonempty

/-- Inclusion-minimal positive excess forces connectivity and excess one. -/
structure MinimalBicycle (B : Finset E) : Prop extends IsBicycle a b B where
  minimal : ∀ T ⊂ B, T.card ≤ (vertices a b T).card
  exact_excess : B.card = (vertices a b B).card + 1

theorem minimal_bicycle {U : Finset E} (h : (vertices a b U).card < U.card) :
    ∃ B ⊆ U, MinimalBicycle a b B := by
  obtain ⟨B,hB,hmin⟩ := exists_min_image
    (U.powerset.filter fun T => (vertices a b T).card < T.card) card
      ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨hbu,hb⟩ := mem_filter.mp hB
  have hsub := mem_powerset.mp hbu
  have ht (T : Finset E) (hT : T ⊂ B) : T.card ≤ (vertices a b T).card := by
    by_contra! h'
    exact (card_lt_card hT).not_ge (hmin T
      (mem_filter.mpr ⟨mem_powerset.mpr (hT.1.trans hsub),h'⟩))
  refine ⟨B,hsub,⟨hb,?_⟩,ht,?_⟩
  · intro T hT hn
    obtain ⟨e,he⟩ := hn
    have hc : B \ T ⊂ B := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨e,hT.1 he,fun h => (mem_sdiff.mp h).2 he⟩
    have hcard := card_union_add_card_inter (vertices a b T) (vertices a b (B \ T))
    rw [← vertices_union, union_sdiff_of_subset hT.1] at hcard
    have := card_sdiff_add_card_eq_card hT.1
    have := ht _ hT
    have := ht _ hc
    exact card_pos.mp (by omega)
  · obtain ⟨e,he⟩ := card_pos.mp (Nat.zero_lt_of_lt hb)
    have hdel := (ht _ (erase_ssubset he)).trans (card_le_card (vertices_mono a b (erase_subset _ _)))
    have := card_erase_add_one he
    omega

namespace Bicycle

private theorem radius {v u : ℝ} (hv : 1 ≤ v) (hu : 0 < u) :
    ∃ k : ℕ, v < (1 + u/v)^k ∧
      4*(k:ℝ) + 2 ≤ 16 * (1 + v/u) * Real.log (2*v) := by
  have hv' : 0 < v := by linarith
  let W := 1 + v/u
  let ρ := 1 + u/v
  have hρ : 1 < ρ := lt_add_of_pos_right _ (div_pos hu hv')
  have hp : 0 < ρ := by linarith
  have hw : 1 ≤ W := le_add_of_nonneg_right (div_nonneg hv'.le hu.le)
  have hw' : 0 < W := by linarith
  have hlog : 1 ≤ W * Real.log ρ := by
    calc
      1 = W * (1 - ρ⁻¹) := by unfold W ρ; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hw'.le
  have hl := Real.log_nonneg hv
  let k := ⌊W * Real.log v⌋₊ + 1
  have hk : W * Real.log v < k := by
    simpa [k] using Nat.lt_floor_add_one (W * Real.log v)
  have hku : (k : ℝ) ≤ W * Real.log v + 1 := by
    simpa [k] using add_le_add_left (Nat.floor_le (mul_nonneg hw'.le hl)) 1
  refine ⟨k,?_,?_⟩
  · by_contra! h
    change ρ^k ≤ v at h
    have h' := Real.log_le_log (pow_pos hp k) h
    rw [Real.log_pow] at h'
    linarith only [hk, mul_le_mul_of_nonneg_left h' hw'.le,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)]
  · have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num) using 1
      norm_num
    rw [Real.log_mul (by norm_num) hv'.ne']
    change 4*(k:ℝ) + 2 ≤ 16*W*(Real.log 2 + Real.log v)
    linarith only [hku, hw, mul_le_mul_of_nonneg_left hl2 hw'.le, mul_nonneg hw'.le hl]

end Bicycle

/-- The small bicycle lemma for any positive excess `u`, including loops and
parallel labels. An ambient upper bound `v` on the number of vertices suffices. -/
theorem small_bicycle (A : Finset E) {v u : ℕ} (hu : 0 < u)
    (hv : (vertices a b A).card ≤ v) (he : v + u ≤ A.card) :
    ∃ B ⊆ A, MinimalBicycle a b B ∧
      (B.card : ℝ) ≤ 16 * (1 + (v:ℝ)/u) * Real.log (2*v) := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hv' : 0 < v := by
    obtain ⟨e,he⟩ := hA
    exact lt_of_lt_of_le (card_pos.mpr ⟨a e,(mem_vertices a b).mpr ⟨e,he,Or.inl rfl⟩⟩) hv
  have hv₀ : (1:ℝ) ≤ v := by exact_mod_cast hv'
  have hu₀ : (0:ℝ) < u := by exact_mod_cast hu
  let ρ := 1 + (u:ℝ)/v
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hd : ρ * (vertices a b A).card ≤ A.card := by
    calc
      _ ≤ ρ * v := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) hρ
      _ = (v:ℝ) + u := by unfold ρ; field_simp
      _ ≤ _ := by exact_mod_cast he
  obtain ⟨H,hsub,hn,hex⟩ := dense_subfamily a b hA hρ hd
  obtain ⟨k,hk,hsize⟩ := radius hv₀ hu₀
  rcases growth hn hρ hex k with ⟨U,hu,hc,hbound⟩ | ⟨S,hs,P,_,hpow⟩
  · obtain ⟨B,hb,hmin⟩ := minimal_bicycle a b hc
    refine ⟨B,hb.trans (hu.trans hsub),hmin, le_trans ?_ hsize⟩
    exact_mod_cast (card_le_card hb).trans hbound
  · have hvc := (card_le_card (hs.trans (vertices_mono a b hsub))).trans hv
    exact (hk.not_ge (hpow.trans (Nat.cast_le.mpr hvc))).elim

end KiwiLean.P16a
