import KiwiLean.P6b.SplitOrders
import KiwiLean.P6a.Realizes

/-! Exact comparison counts for the two complementary orders. -/
namespace KiwiLean.P6b.Split
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V]

def count (R : V → V → Prop) : ℕ :=
  ∑ x, ∑ y, if R x y then 1 else 0

def sameCount (c : V → I) := count (fun x y ↦ c x = c y)

theorem count_lt [PartialOrder V] : count (fun x y : V ↦ x < y) = comparisons V := by
  rw [count,← Fintype.sum_prod_type (fun p : V × V ↦ if p.1 < p.2 then 1 else 0),
    sum_boole,Nat.cast_id]
  rfl

theorem count_swap (R : V → V → Prop) : count (fun x y ↦ R y x) = count R := by
  unfold count
  rw [sum_comm]

theorem sameCount_sigma [Fintype I] (m : I → ℕ) :
    sameCount (fun x : Σ i, Fin (m i) ↦ x.1) = ∑ i, (m i)^2 := by
  have row (x : Σ i, Fin (m i)) :
      (∑ y : Σ i, Fin (m i), if x.1 = y.1 then 1 else 0 : ℕ) = m x.1 := by
    rw [Fintype.sum_sigma]
    change (∑ i, ∑ _ : Fin (m i), if x.1 = i then 1 else 0 : ℕ) = _
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
  unfold sameCount count
  simp_rw [row]
  rw [Fintype.sum_sigma]
  simp [sq]

namespace Frame
variable (F : Frame V I)

private theorem edge_count : count (fun x y ↦ x = F.p ∧ y ∈ F.S) = F.S.card := by
  unfold count
  rw [sum_comm]
  calc
    _ = ∑ y, if y∈F.S then 1 else 0 := by
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y∈F.S <;> simp [hy]
    _ = _ := by simp

private theorem oriented : count F.cut + F.S.card =
    count (fun x y ↦ F.c x = F.c y ∧ F.l x < F.l y) := by
  rw [← F.edge_count]
  unfold count
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases h : x=F.p ∧ y∈F.S
  · obtain ⟨rfl,hy⟩ := h
    simp [cut,F.same hy,F.zero,F.pos hy,hy]
  · simp [cut,h]

theorem cut_count : 2*count F.cut + Fintype.card V + 2*F.S.card = sameCount F.c := by
  have he : count (fun x y : V ↦ x=y) = Fintype.card V := by simp [count]
  rw [show 2*count F.cut + Fintype.card V + 2*F.S.card =
    2*(count F.cut+F.S.card) + Fintype.card V by ring,F.oriented,two_mul,← he]
  conv_lhs => lhs; rhs; rw [← count_swap]
  unfold sameCount count
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  have hi : F.c x = F.c y → F.l x = F.l y → x = y := F.inj
  grind

variable [LinearOrder I]

theorem stack_count : 2*count F.stack + sameCount F.c =
    (Fintype.card V)^2 + 2*F.S.card := by
  have he : count F.stack = count (fun x y ↦ F.c x < F.c y) + F.S.card := by
    rw [← F.edge_count]
    unfold count
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    by_cases h : x=F.p ∧ y∈F.S
    · obtain ⟨rfl,hy⟩ := h
      simp [stack,F.same hy,hy]
    · simp [stack,h]
  have htotal : count (fun _ _ : V ↦ True) = (Fintype.card V)^2 := by simp [count,sq]
  rw [he,mul_add,add_right_comm,← htotal,two_mul]
  apply congrArg (· + 2*F.S.card)
  conv_lhs => lhs; rhs; rw [← count_swap]
  unfold sameCount count
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rcases lt_trichotomy (F.c x) (F.c y) with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt]

end Frame
#print axioms Frame.cut_count
#print axioms Frame.stack_count
end
end KiwiLean.P6b.Split
