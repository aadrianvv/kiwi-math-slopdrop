import KiwiLean.R552.RowCut
import KiwiLean.R552.TraceLimit

/-!
# Exception budget and the size of each majority class

Use a fixed local cutoff. The globally small error ratio then bounds
the total exception count linearly, regardless of the graph order.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}

def exceptions (d : ℕ) := univ.filter (fun a => ¬Good G d a)

def group (d : ℕ) (a : V) := (cut G d a).filter (Good G d)

@[simp] lemma mem_exceptions {a : V} : a ∈ exceptions G d ↔ ¬Good G d a := by
  simp [exceptions]

lemma mem_group {a b : V} : b ∈ group G d a ↔ b ∈ cut G d a ∧ Good G d b := mem_filter

lemma group_subset (a : V) : group G d a ⊆ cut G d a := filter_subset _ _

lemma missing_group (a : V) : cut G d a \ group G d a ⊆ exceptions G d := by
  intro b hb
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  exact (mem_exceptions G).mpr (fun h => hb' ((mem_group G).mpr ⟨hb,h⟩))

lemma exception_budget (hr : G.IsRegularOfDegree d) :
    ((exceptions G d).card : ℝ) * (d:ℝ)^3 ≤ 1000 * (deficit G d + d * triangles G) := by
  let f (a : V) := 1000 * (deficitAt G d a + d * triangleAt G a)
  have he : (∑ a, f a) = 1000 * (deficit G d + d * triangles G) := by
    simp only [f,deficit,triangleAt,triangles,← mul_sum,sum_add_distrib]
  rw [← he]
  have ht (a : V) : 0 ≤ (d:ℝ) * triangleAt G a :=
    mul_nonneg (by positivity) (triangleAt_nonneg G a)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (exceptions G d))
    (fun a _ _ => show 0 ≤ f a from mul_nonneg (by norm_num)
      (add_nonneg (deficitAt_nonneg G hr a) (ht a))))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  have h := (mem_exceptions G).mp ha
  dsimp only [f]
  by_cases hh : 1000 * deficitAt G d a ≤ (d:ℝ)^3
  · have hh' : (d:ℝ)^2 < 1000 * triangleAt G a := not_le.mp (fun h' => h ⟨hh,h'⟩)
    linarith [deficitAt_nonneg G hr a,mul_le_mul_of_nonneg_left hh'.le (Nat.cast_nonneg d)]
  · linarith [ht a]

structure Small (d : ℕ) : Prop where
  regular : G.IsRegularOfDegree d
  pos : 0 < (d:ℝ)
  tiny : 100000 * errorRatio G d < 1

variable {G}

lemma Small.exceptions_le (h : Small G d) :
    ((exceptions G d).card : ℝ) ≤ 1000 * errorRatio G d * d := by
  have hd := h.pos
  have he := exception_budget G h.regular
  rw [errorRatio]
  field_simp
  linarith

lemma Small.exceptions_few (h : Small G d) :
    100 * ((exceptions G d).card : ℝ) < d := by
  linarith [h.exceptions_le,mul_lt_mul_of_pos_right h.tiny h.pos]

lemma Small.group_size (h : Small G d) {a : V} (ha : Good G d a) :
    (d:ℝ) ≤ 2 * ((group G d a).card : ℝ) := by
  have hc : (↑(cut G d a).card : ℝ) ≤
      ((group G d a).card : ℝ) + ((exceptions G d).card : ℝ) := by
    have hu := card_le_card (missing_group (d := d) G a)
    have hv := card_sdiff_add_card_eq_card (group_subset (d := d) G a)
    exact_mod_cast (show (cut G d a).card ≤ (group G d a).card + (exceptions G d).card by omega)
  linarith [(good_cut G h.regular h.pos ha).1,h.exceptions_few]

#print axioms Small.exceptions_le
#print axioms Small.group_size
end KiwiLean.R552.Rounding
