import KiwiLean.P6b.ExactSlots
import KiwiLean.P6b.ExactBinomial

/-! All nonextremal comparisons between two chains have total failure
probability at most 258d/S times the best single comparison probability.
Here S is the larger chain length. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

def innerRectangles (d : ℕ) :=
  ((range d) ×ˢ (range d)).filter fun z ↦ 2 ≤ z.1 ∧ 2 ≤ z.2 ∧ z.1*z.2 ≤ d

def minorFailures (s t d : ℕ) : Finset (Finset ℕ) :=
  ((range (d-1)).biUnion fun a ↦ failed s t 1 (a+1)) ∪
  ((range (d-1)).biUnion fun a ↦ failed s t (a+1) 1) ∪
  ((innerRectangles d).biUnion fun z ↦ failed s t z.1 z.2)

variable {s t S i j d : ℕ}

theorem minor_cover (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i*j ≤ d)
    (h₁ : i ≠ 1 ∨ j ≠ d) (h₂ : j ≠ 1 ∨ i ≠ d) :
    failed s t i j ⊆ minorFailures s t d := by
  intro X hx
  by_cases ha : i = 1
  · subst i
    rw [one_mul] at hij
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
      ⟨j-1,mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel hj]⟩))
  by_cases hb : j = 1
  · subst j
    rw [mul_one] at hij
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨i-1,mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel hi]⟩))
  have hi' : 2 ≤ i := by omega
  have hj' : 2 ≤ j := by omega
  have h₃ : i < d := by nlinarith only [hi',hj',hij]
  have h₄ : j < d := by nlinarith only [hi',hj',hij]
  exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr h₃,mem_range.mpr h₄⟩,hi',hj',hij⟩,hx⟩)

private theorem inner_bound (hd : 1 ≤ d) (hs : d ≤ s) (ht : d ≤ t)
    (hn : s+t ≤ 2*S) (hS : 16*d ≤ S) :
    ((innerRectangles d).biUnion fun z ↦ failed s t z.1 z.2).card ≤
      256 * (S+(d-2)).choose (d-2) := by
  have hc : (innerRectangles d).card ≤ d^2 := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_product,card_range,sq]
  refine card_biUnion_le.trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < d^2)
  rw [mul_sum]
  calc
    _ ≤ ∑ _z ∈ innerRectangles d, 256 * (S+(d-2)).choose (d-2) := by
      refine sum_le_sum fun z hz ↦ ?_
      obtain ⟨hz',hi,hj,hij⟩ := mem_filter.mp hz
      obtain ⟨h₁,h₂⟩ := mem_product.mp hz'
      have hi' := mem_range.mp h₁
      have hj' := mem_range.mp h₂
      exact (Nat.mul_le_mul_left _ (failed_bound (by omega : 1 ≤ z.1)
        (hi'.le.trans hs) (by omega : 1 ≤ z.2) (hj'.le.trans ht))).trans
        (rectangle_binomial hn hS hi hj hij)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc

private theorem final_step (S d : ℕ) (hd : 2 ≤ d) :
    S * (S+(d-2)).choose (d-2) ≤ d * (S+(d-1)).choose (d-1) := by
  have he := Nat.add_one_mul_choose_eq (S+(d-2)) (d-2)
  rw [Nat.add_assoc,show d-2+1=d-1 by omega] at he
  calc
    _ ≤ (S+(d-1))*(S+(d-2)).choose (d-2) := Nat.mul_le_mul_right _ (by omega)
    _ = (S+(d-1)).choose (d-1) * (d-1) := he
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)

theorem minor_count (hd : 1 ≤ d) (hs : d ≤ s) (ht : d ≤ t)
    (hs' : s ≤ S) (ht' : t ≤ S) (hS : 16*d ≤ S) :
    S * (minorFailures s t d).card ≤ 258*d * (S+d-1).choose (d-1) := by
  by_cases hone : d = 1
  · subst d
    have hh : innerRectangles 1 = ∅ := by
      ext z
      simp only [innerRectangles,mem_filter,mem_product,mem_range,notMem_empty,iff_false]
      omega
    simp [minorFailures,hh]
  let R := ∑ a ∈ range (d-1), (S+a).choose a
  have h₁ : ((range (d-1)).biUnion fun a ↦ failed s t 1 (a+1)).card ≤ R := by
    refine card_biUnion_le.trans (sum_le_sum fun a ha ↦ ?_)
    have := mem_range.mp ha
    rw [failed_first (by omega : 1 ≤ a+1) (by omega : a+1 ≤ t),
      ← Nat.add_assoc,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact Nat.choose_le_choose _ (by omega)
  have h₂ : ((range (d-1)).biUnion fun a ↦ failed s t (a+1) 1).card ≤ R := by
    refine card_biUnion_le.trans (sum_le_sum fun a ha ↦ ?_)
    have := mem_range.mp ha
    rw [failed_last (by omega : 1 ≤ a+1) (by omega : a+1 ≤ s) (by omega : 1 ≤ t),
      ← Nat.add_assoc,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact Nat.choose_le_choose _ (by omega)
  have h₃ := inner_bound hd hs ht (S := S) (by omega) hS
  have hb : (minorFailures s t d).card ≤ R+R+256*(S+(d-2)).choose (d-2) :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) h₃)
  have hh : S * R ≤ d * (S+(d-1)).choose (d-1) :=
    (shorter_rows S (d-1)).trans (Nat.mul_le_mul_right _ (by omega))
  refine (Nat.mul_le_mul_left S hb).trans ?_
  have hstep := final_step S d (by omega)
  rw [show S+d-1 = S+(d-1) by omega]
  nlinarith only [hh,hstep]

#print axioms minor_cover
#print axioms minor_count
end
end KiwiLean.P6b.Exact
