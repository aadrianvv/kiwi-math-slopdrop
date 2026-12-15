import KiwiLean.R549.FiniteCounting
import Mathlib.Algebra.Group.Fin.Basic

/-!
# R549 edge-budget companion: the cyclic bipartite endpoint component

The two parts have `b` vertices. An edge goes from `i` to `i+s`
for one of the first `d` cyclic offsets. Both neighbor maps are actual
bijections with `Fin d`. In particular this is a \(d\)-regular graph,
and its two whole sides supply different independent sets of size `b`.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace KiwiLean.R549

/-- The two-sided cyclic graph used in the arbitrary-budget endpoint
construction, with a forward offset measured from left to right. -/
def cyclicEndpointBlock (b d : ℕ) : SimpleGraph (Fin b ⊕ Fin b) where
  Adj
    | .inl i, .inr j => (j - i).val < d
    | .inr j, .inl i => (j - i).val < d
    | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (v | v) h <;> exact h⟩

instance cyclicEndpointBlockDecidableAdj (b d : ℕ) : DecidableRel (cyclicEndpointBlock b d).Adj
  | .inl i, .inr j => inferInstanceAs (Decidable ((j - i).val < d))
  | .inr j, .inl i => inferInstanceAs (Decidable ((j - i).val < d))
  | .inl _, .inl _ => isFalse not_false
  | .inr _, .inr _ => isFalse not_false

private def cyclicLeftNeighbors {b d : ℕ} [NeZero b] (hle : d ≤ b) (i : Fin b) :
    Fin d ≃ (cyclicEndpointBlock b d).neighborSet (Sum.inl i) where
  toFun s := ⟨.inr (s.castLE hle + i), by
    change ((s.castLE hle + i - i : Fin b).val < d)
    rw [add_sub_cancel_right]
    exact s.isLt⟩
  invFun x := match x with
    | ⟨.inl _, blocked⟩ => False.elim blocked
    | ⟨.inr j, adjacent⟩ => ⟨(j - i).val, adjacent⟩
  left_inv := by
    intro s
    apply Fin.ext
    change (s.castLE hle + i - i : Fin b).val = s.val
    rw [add_sub_cancel_right]
    rfl
  right_inv := by
    rintro ⟨j, adjacent⟩
    rcases j with j | j
    · exact False.elim adjacent
    · apply Subtype.ext
      change Sum.inr ((⟨(j - i).val, adjacent⟩ : Fin d).castLE hle + i) = Sum.inr j
      refine congrArg Sum.inr ?_
      have same : (⟨(j - i).val, adjacent⟩ : Fin d).castLE hle = j - i := Fin.ext rfl
      rw [same, sub_add_cancel]

private def cyclicRightNeighbors {b d : ℕ} [NeZero b] (hle : d ≤ b) (j : Fin b) :
    Fin d ≃ (cyclicEndpointBlock b d).neighborSet (Sum.inr j) where
  toFun s := ⟨.inl (j - s.castLE hle), by
    change ((j - (j - s.castLE hle) : Fin b).val < d)
    rw [sub_sub_cancel]
    exact s.isLt⟩
  invFun x := match x with
    | ⟨.inl i, adjacent⟩ => ⟨(j - i).val, adjacent⟩
    | ⟨.inr _, blocked⟩ => False.elim blocked
  left_inv := by
    intro s
    apply Fin.ext
    change (j - (j - s.castLE hle) : Fin b).val = s.val
    rw [sub_sub_cancel]
    rfl
  right_inv := by
    rintro ⟨i, adjacent⟩
    rcases i with i | i
    · apply Subtype.ext
      change Sum.inl (j - (⟨(j - i).val, adjacent⟩ : Fin d).castLE hle) = Sum.inl i
      refine congrArg Sum.inl ?_
      have same : (⟨(j - i).val, adjacent⟩ : Fin d).castLE hle = j - i := Fin.ext rfl
      rw [same, sub_sub_cancel]
    · exact False.elim adjacent

/-- The shifts really supply \(d\) distinct neighbors on both sides. -/
theorem cyclicEndpointBlock_regular {b d : ℕ} [NeZero b] (hle : d ≤ b) :
    (cyclicEndpointBlock b d).IsRegularOfDegree d := by
  rintro (i | j)
  · have card := Fintype.card_congr (cyclicLeftNeighbors hle i)
    rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] at card
    exact card.symm
  · have card := Fintype.card_congr (cyclicRightNeighbors hle j)
    rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] at card
    exact card.symm

theorem cyclicEndpointBlock_edge_count {b d : ℕ} [NeZero b] (hle : d ≤ b) :
    (cyclicEndpointBlock b d).edgeFinset.card = b * d := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    _ = ∑ v : Fin b ⊕ Fin b, (cyclicEndpointBlock b d).degree v :=
      (SimpleGraph.sum_degrees_eq_twice_card_edges _).symm
    _ = Fintype.card (Fin b ⊕ Fin b) * d := by
      rw [← Finset.card_univ]
      exact Finset.sum_const_nat (fun v _ => (cyclicEndpointBlock_regular hle).degree_eq v)
    _ = _ := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      ring

/-- Both whole sides of this graph are actual independent sets of
size \(b\); they are distinct when \(b>0\). -/
theorem cyclicEndpointBlock_independentSets_lower {b d : ℕ} (bPositive : 0 < b) :
    2 ≤ independentSetCount (cyclicEndpointBlock b d) b := by
  let L : Finset (Fin b ⊕ Fin b) := (univ : Finset (Fin b)).map Function.Embedding.inl
  let R : Finset (Fin b ⊕ Fin b) := (univ : Finset (Fin b)).map Function.Embedding.inr
  let G := cyclicEndpointBlock b d
  have left : L ∈ G.indepSetFinset b := by
    rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨(independent_iff_noAdj G).mpr ?_, by simp [L]⟩
    intro a ha z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hz
    exact not_false
  have right : R ∈ G.indepSetFinset b := by
    rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨(independent_iff_noAdj G).mpr ?_, by simp [R]⟩
    intro a ha z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hz
    exact not_false
  have distinct : L ≠ R := by
    let i : Fin b := ⟨0, bPositive⟩
    intro same
    have inLeft : Sum.inl i ∈ L := by simp [L]
    rw [same] at inLeft
    simp [R] at inLeft
  have pairSub : ({L, R} : Finset (Finset (Fin b ⊕ Fin b))) ⊆ G.indepSetFinset b := by
    intro T h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact left
    · exact right
  change 2 ≤ independentSetCount G b
  rw [independentSetCount_eq_card_indepSetFinset]
  simpa [distinct] using Finset.card_le_card pairSub

#print axioms cyclicEndpointBlock_regular
#print axioms cyclicEndpointBlock_edge_count
#print axioms cyclicEndpointBlock_independentSets_lower

end KiwiLean.R549
