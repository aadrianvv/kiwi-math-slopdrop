import KiwiLean.R552.ClassCount
import KiwiLean.R552.Rebalance
import KiwiLean.R552.OppositeIndex

/-!
# A balanced labeling on all vertices

Initial labels are the good classes; exceptions have no label.
The total deficiency bound controls both newly assigned and moved
vertices. Every retained facing pair lands on opposite sides.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q d : ℕ}

def labels (d : ℕ) (a : V) : Option (Class G d) :=
  if h : Good G d a then some (color G a h) else none

lemma labels_some {a : V} {C : Class G d} :
    labels G d a = some C ↔ Good G d a ∧ group G d a = C.1 := by
  by_cases ha : Good G d a
  · rw [labels,dite_eq_left ha,Option.some.injEq,Subtype.ext_iff,and_iff_right ha]
    rfl
  · simp [labels,ha]

variable {G}
namespace Small
variable (h : Small G d)
include h

lemma exact_population (C : Class G d) : population (labels G d) C = C.1 := by
  have he := h.class_fiber C.2
  ext a
  conv_rhs => rw [← he]
  simp only [population,mem_filter,mem_univ,true_and,labels_some,mem_regularSet]

lemma label_deficiency : ((∑ C, (d - (population (labels G d) C).card) : ℕ) : ℝ) ≤
    4004 * errorRatio G d * d := by
  refine le_trans ?_ h.imbalance_bound
  rw [imbalance,← sum_coe_sort (classes G d),Nat.cast_sum]
  refine sum_le_sum fun C _ => ?_
  rw [h.exact_population]
  by_cases hc : C.1.card ≤ d
  · rw [Nat.cast_sub hc]
    linarith [neg_le_abs ((C.1.card:ℝ) - d)]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc),Nat.cast_zero]
    exact abs_nonneg _

theorem balanced_labels (hn : Fintype.card V = 2*q*d) :
    ∃ (e : V ≃ BlockVertices q d) (X : Finset V), (X.card:ℝ) ≤ 4004 * errorRatio G d * d ∧
      ∀ a b, a ∉ X → b ∉ X → a ∈ regularSet G d ∧ b ∈ regularSet G d ∧
        (Faces G d a b → (blockGraph q d).Adj (e a) (e b)) := by
  have hc : Fintype.card (Class G d) = 2*q := by
    exact (Fintype.card_coe (classes G d)).trans (h.class_count hn)
  obtain ⟨e,he⟩ := rebalance (labels G d) (d := d) (by rw [hc,hn])
  obtain ⟨f,hf⟩ := block_slots h.opposite h.opposite_involutive h.opposite_ne hc d
  refine ⟨e.trans f,changes (labels G d) e,
    (Nat.cast_le.mpr he).trans h.label_deficiency,?_⟩
  have hl (a : V) (ha : a ∉ changes (labels G d) e) :
      Good G d a ∧ group G d a = (e a).1.1 :=
    (labels_some G).mp (by by_contra hn'; exact ha (mem_filter.mpr ⟨mem_univ _,hn'⟩))
  intro a b ha hb
  obtain ⟨ha',he₁⟩ := hl a ha
  obtain ⟨hb',he₂⟩ := hl b hb
  refine ⟨(mem_regularSet G).mpr ha',(mem_regularSet G).mpr hb',?_⟩
  intro hface
  apply hf
  have h₁ : color G a ha' = (e a).1 := Subtype.ext he₁
  have h₂ : color G b hb' = (e b).1 := Subtype.ext he₂
  rw [← h₁,← h₂]
  exact h.opposite_facing ha' hface

#print axioms balanced_labels
end Small
end KiwiLean.R552.Rounding
