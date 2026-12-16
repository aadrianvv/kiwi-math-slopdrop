import KiwiLean.R399.TrimErrors
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# R399 §3, equation (1): uniform representatives

The static-cluster proof uses majority words. To recover the formulation
with actual representatives drawn uniformly from each group, sum the
triangle inequality through the majority word over ordered row pairs.
All averages below are exact finite rational sums.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399.Projection

variable {C R : Type*} (row : R → C → Prop) (F : Finset R) (X : Finset C)

/-- Total number of errors across all rows in a group, averaged over
one uniform choice of a representative in that same group. The empty
group contributes zero. -/
def groupLoss (G : Finset R) : ℚ :=
  (↑(∑ u ∈ G, ∑ v ∈ G, (disagree row X u v).card) : ℚ) / G.card

/-- Expected total number of errors for a given sample, with a uniform
representative of each nonempty group. -/
def sampleLoss (S : Finset C) : ℚ :=
  ∑ T ∈ S.powerset, groupLoss row X (F.filter fun u => trace row S u = T)

private theorem groupLoss_le (S G' : Finset C) (G : Finset R)
    (hg : ∀ u ∈ G, trace row S u = G') :
    groupLoss row X G ≤ ↑(2 * ∑ u ∈ G, (errors row F X S u).card) := by
  by_cases hn : G.Nonempty
  · rw [groupLoss,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn)),← Nat.cast_mul]
    apply Nat.cast_le.mpr
    let e := fun u => (errors row F X S u).card
    calc
      _ ≤ ∑ u ∈ G, ∑ v ∈ G, (e u + e v) := by
        refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
        have ha : Agree row S u v :=
          (agree_iff_trace row).mpr ((hg u hu).trans (hg v hv).symm)
        exact (card_le_card (error_union row F X ha)).trans (card_union_le _ _)
      _ = G.card * (∑ u ∈ G, e u) + G.card * (∑ u ∈ G, e u) := by
        simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum]
      _ = _ := by unfold e; ring
  · simp [groupLoss,not_nonempty_iff_eq_empty.mp hn]

theorem sampleLoss_le (S : Finset C) :
    sampleLoss row F X S ≤ ↑(2 * ∑ u ∈ F, (errors row F X S u).card) := by
  have he := sum_fiberwise_of_maps_to (s := F) (t := S.powerset) (g := trace row S)
    (fun _ _ => mem_powerset.mpr (filter_subset _ _)) (fun u => (errors row F X S u).card)
  rw [← he,mul_sum,Nat.cast_sum]
  exact sum_le_sum fun T _ => groupLoss_le row F X S T _ fun u hu => (mem_filter.mp hu).2

/-- Equation (1) for a uniform m-subset, with actual uniform
representatives. The VC hypothesis says that a set with all possible
traces has at most d columns. Repeated rows are allowed. -/
theorem uniform_projection {d m : ℕ}
    (h : ∀ T ⊆ X, 2^T.card ≤ (F.image (trace row T)).card → T.card ≤ d)
    (hm : m ≤ X.card) :
    (∑ S ∈ X.powersetCard m, sampleLoss row F X S) / (X.powersetCard m).card ≤
      (2 * (d : ℚ) * (X.card - (m : ℚ)) * F.card) / (m + (1 : ℚ)) := by
  have ht : (∑ S ∈ X.powersetCard m, sampleLoss row F X S) ≤
      ↑(2 * (X.card.choose (m+1) * (d * F.card))) := by
    refine le_trans ?_ (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (sum_error row F X h m)))
    rw [mul_sum,Nat.cast_sum]
    exact sum_le_sum fun S _ => sampleLoss_le row F X S
  rw [card_powersetCard,← Nat.cast_sub hm,← Nat.cast_one,← Nat.cast_add]
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hm))
    (Nat.cast_pos.mpr (Nat.succ_pos m))]
  refine (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans ?_
  have hchoose : (X.card.choose (m+1) : ℚ) * (↑(m+1 : ℕ) : ℚ) =
      (X.card.choose m : ℚ) * (↑(X.card-m) : ℚ) := by
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_succ_right_eq]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = 2 * d * (F.card : ℚ) * (X.card.choose (m+1) * (↑(m+1 : ℕ) : ℚ)) := by ring
    _ ≤ _ := le_of_eq (by rw [hchoose]; ring)

end KiwiLean.R399.Projection
