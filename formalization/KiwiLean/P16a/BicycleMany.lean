module

public import KiwiLean.P16a.Bicycle

/-! Repeated extraction of short bicycles. Erasing just one label per
iteration allows the witnesses to overlap without losing excess. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle

variable {E V : Type} [DecidableEq E] [DecidableEq V] {a b : E → V}

/-- A minimal bicycle contributes one unit of excess whenever at least one
of its edges is new. -/
theorem MinimalBicycle.gain {B T : Finset E} (hb : MinimalBicycle a b B)
    {e : E} (he : e ∈ B) (ht : e ∉ T) :
    (vertices a b (B ∪ T)).card + T.card + 1 ≤
      (B ∪ T).card + (vertices a b T).card := by
  have hc : B ∩ T ⊂ B := (ssubset_iff_of_subset inter_subset_left).mpr
    ⟨e,he,fun h => ht (mem_inter.mp h).2⟩
  have hsub : vertices a b (B ∩ T) ⊆ vertices a b B ∩ vertices a b T :=
    subset_inter (vertices_mono a b inter_subset_left) (vertices_mono a b inter_subset_right)
  have := hb.excess
  have := (hb.minimal _ hc).trans (card_le_card hsub)
  have := card_union_add_card_inter B T
  have := card_union_add_card_inter (vertices a b B) (vertices a b T)
  rw [vertices_union]
  omega

/-- Each unit of requested excess costs at most one label in the hypothesis
on the remaining density. -/
theorem many_bicycles (a b : E → V) (A : Finset E) {v u : ℕ} (hu : 0 < u)
    (hv : (vertices a b A).card ≤ v) (s : ℕ) (he : v + u + s ≤ A.card + 1) :
    ∃ T ⊆ A, (vertices a b T).card + s ≤ T.card ∧
      (T.card : ℝ) ≤ s * (16 * (1 + (v:ℝ)/u) * Real.log (2*v)) := by
  induction s generalizing A with
  | zero => exact ⟨∅, empty_subset _, by simp [vertices], by simp⟩
  | succ s ih =>
    obtain ⟨B,hb,hmin,hsize⟩ := small_bicycle a b A hu hv (by omega)
    obtain ⟨e,he'⟩ := card_pos.mp (Nat.zero_lt_of_lt hmin.excess)
    have hdel := card_erase_add_one (hb he')
    obtain ⟨T,ht,hgain,hcost⟩ := ih (A.erase e)
      ((card_le_card (vertices_mono a b (erase_subset _ _))).trans hv) (by omega)
    refine ⟨B ∪ T,union_subset hb (ht.trans (erase_subset _ _)),?_,?_⟩
    · have := hmin.gain (T := T) he' (fun h => notMem_erase _ _ (ht h))
      omega
    · apply (Nat.cast_le.mpr (card_union_le B T)).trans
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [hsize,hcost]

/-- In a graph with at least twice as many edges as vertices, any number
of excess units up to one quarter of the edge count costs O(log v) each. -/
theorem dense_bicycles (a b : E → V) (A : Finset E) {v s : ℕ}
    (hv : (vertices a b A).card ≤ v) (he : 2*v ≤ A.card) (hs : 4*s ≤ A.card) :
    ∃ T ⊆ A, (vertices a b T).card + s ≤ T.card ∧
      (T.card : ℝ) ≤ 48 * s * Real.log (2*v) := by
  by_cases hn : A.Nonempty
  · have hv' : 0 < v := by
      obtain ⟨e,he⟩ := hn
      exact lt_of_lt_of_le (card_pos.mpr ⟨a e,(mem_vertices a b).mpr ⟨e,he,Or.inl rfl⟩⟩) hv
    let u := A.card - (v+s)
    have hu : 0 < u := by unfold u; omega
    have hratio : (v:ℝ)/u ≤ 2 := by
      rw [div_le_iff₀ (by exact_mod_cast hu : (0:ℝ) < u)]
      exact_mod_cast (show v ≤ 2*u by unfold u; omega)
    obtain ⟨T,ht,hg,hc⟩ := many_bicycles a b A hu hv s (by unfold u; omega)
    refine ⟨T,ht,hg,hc.trans ?_⟩
    rw [← mul_assoc]
    have hl : 0 ≤ Real.log (2*v) := Real.log_nonneg (by
      have : (1:ℝ) ≤ v := by exact_mod_cast hv'
      linarith)
    apply mul_le_mul_of_nonneg_right _ hl
    linarith only [mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg (α := ℝ) s)]
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty] at hs
    have : s = 0 := by omega
    subst s
    exact ⟨∅,empty_subset _,by simp [vertices],by simp⟩

end KiwiLean.P16a
