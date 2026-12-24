import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# R399 §3: the weighted one-inclusion graph

Index binary words by subsets of the column set. Give absent words
weight zero; each unit-distance edge costs the smaller endpoint weight.
For a coordinate split we sort the two weights above each smaller word.
Sorting preserves total weight and can only increase the contribution
from other coordinates. The lower layer has one less unit of VC budget.
This proves the integer-weighted Haussler–Littlestone–Warmuth bound
directly, without a separate summation over weight thresholds.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399.OneInclusion

variable {C : Type*} (X : Finset C) (w : Finset C → ℕ)

/-- Every trace on S occurs among the words of positive weight. -/
def Shattered (S : Finset C) : Prop :=
  ∀ T ⊆ S, ∃ U ⊆ X, 0 < w U ∧ S ∩ U = T

/-- Weight of all edges in direction x. Each occurs once, indexed by
the endpoint without x. -/
def edgeWeight (x : C) : ℕ :=
  ∑ U ∈ (X.erase x).powerset, min (w U) (w (insert x U))

private def high (a : C) (U : Finset C) : ℕ := max (w U) (w (insert a U))
private def low (a : C) (U : Finset C) : ℕ := min (w U) (w (insert a U))

private theorem shattered_high {a : C} (ha : a ∉ X) {S : Finset C}
    (hS : S ⊆ X) (hs : Shattered X (high w a) S) :
    Shattered (insert a X) w S := by
  intro T hT
  obtain ⟨U,hU,hp,h⟩ := hs T hT
  rcases lt_max_iff.mp hp with h₁ | h₂
  · exact ⟨U,hU.trans (subset_insert _ _),h₁,h⟩
  · exact ⟨insert a U,insert_subset_insert a hU,h₂,
      (inter_insert_of_notMem (notMem_mono hS ha)).trans h⟩

private theorem shattered_low {a : C} (ha : a ∉ X) {S : Finset C}
    (hs : Shattered X (low w a) S) :
    Shattered (insert a X) w (insert a S) := by
  intro T hT
  obtain ⟨U,hU,hp,h⟩ := hs _ (subset_insert_iff.mp hT)
  by_cases ht : a ∈ T
  · refine ⟨insert a U,insert_subset_insert a hU,(lt_min_iff.mp hp).2,?_⟩
    rw [← insert_inter_distrib,h,insert_erase ht]
  · refine ⟨U,hU.trans (subset_insert _ _),(lt_min_iff.mp hp).1,?_⟩
    rw [insert_inter_of_notMem (notMem_mono hU ha),h,erase_eq_of_notMem ht]

private theorem sorted_min (a b c d : ℕ) :
    min a b + min c d ≤
      min (max a c) (max b d) + min (min a c) (min b d) := by
  omega

private theorem split_edges {a : C} (ha : a ∉ X) {x : C} (hx : x ∈ X) :
    edgeWeight (insert a X) w x ≤
      edgeWeight X (high w a) x + edgeWeight X (low w a) x := by
  have hax : a ≠ x := fun h => ha (h ▸ hx)
  unfold edgeWeight
  rw [erase_insert_of_ne hax,sum_powerset_insert (notMem_mono (erase_subset _ _) ha),
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  rw [insert_comm x a]
  exact sorted_min _ _ _ _

private theorem split_mass {a : C} (ha : a ∉ X) :
    ∑ U ∈ (insert a X).powerset, w U =
      (∑ U ∈ X.powerset, high w a U) + ∑ U ∈ X.powerset, low w a U := by
  rw [sum_powerset_insert ha,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold high low; omega

/-- Carry an offset e accounting for all lower-layer choices already made.
This also handles the dimension-zero and empty-support cases. -/
private theorem aux {d e : ℕ}
    (h : ∀ S ⊆ X, Shattered X w S → S.card + e ≤ d) :
    (∑ x ∈ X, edgeWeight X w x) + e * (∑ U ∈ X.powerset, w U) ≤
      d * (∑ U ∈ X.powerset, w U) := by
  induction X using Finset.induction_on generalizing e w with
  | empty =>
    by_cases hw : 0 < w ∅
    · have h₀ := h ∅ Subset.rfl (by
        intro T hT
        rw [subset_empty.mp hT]
        exact ⟨∅,Subset.rfl,hw,rfl⟩)
      simp only [card_empty,zero_add] at h₀
      simpa using Nat.mul_le_mul_right (w ∅) h₀
    · simp [Nat.eq_zero_of_not_pos hw]
  | @insert a X ha ih =>
    have hh := ih (high w a) (e := e) (fun S hS hs =>
      h S (hS.trans (subset_insert _ _)) (shattered_high X w ha hS hs))
    have hl := ih (low w a) (e := e + 1) (fun S hS hs => by
      have hh' := h _ (insert_subset_insert a hS) (shattered_low X w ha hs)
      rw [card_insert_of_notMem (notMem_mono hS ha)] at hh'
      omega)
    have hsplit := sum_le_sum (s := X) fun x hx => split_edges X w ha hx
    rw [sum_add_distrib] at hsplit
    have he : edgeWeight (insert a X) w a = ∑ U ∈ X.powerset, low w a U := by
      rw [edgeWeight,erase_insert ha]
      rfl
    rw [sum_insert ha,he,split_mass X w ha,Nat.mul_add,Nat.mul_add]
    rw [Nat.add_mul,one_mul] at hl
    omega

/-- The weighted unit-distance graph of a VC-d family has total edge
weight at most d times its total vertex weight. -/
theorem weighted_bound {d : ℕ} (h : ∀ S ⊆ X, Shattered X w S → S.card ≤ d) :
    (∑ x ∈ X, edgeWeight X w x) ≤ d * ∑ U ∈ X.powerset, w U := by
  simpa using aux X w (e := 0) h

end KiwiLean.R399.OneInclusion
