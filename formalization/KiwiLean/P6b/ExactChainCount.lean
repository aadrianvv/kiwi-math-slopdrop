import KiwiLean.P6b.ExactDemands
import KiwiLean.P6b.SplitCounts

/-! The budget measured by the cross rectangles is exactly the
surplus over the chain counts, counted in the original order. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Split Finset
open scoped Classical
noncomputable section

private theorem count_filter {W : Type} [Fintype W] (R : W → W → Prop) :
    count R = (univ.filter fun p : W × W ↦ R p.1 p.2).card := by
  rw [count,← Fintype.sum_prod_type (fun p : W × W ↦ if R p.1 p.2 then 1 else 0),
    sum_boole,Nat.cast_id]

private theorem count_eq_card {W : Type} [Fintype W] :
    count (fun x y : W ↦ x=y) = Fintype.card W := by simp [count]

variable {V I : Type} [Fintype V] [PartialOrder V] [Fintype I] [DecidableEq I]
  {m : I → ℕ}

theorem chain_count (e : Blocks m ≃ V) (hc : ChainBoxes e) :
    2*comparisons V + Fintype.card V = (∑ a, (m a)^2) + 2*(crossPairs e).card := by
  let R (x y : Blocks m) := e x < e y
  let W (x y : Blocks m) := x.1 = y.1 ∧ R x y
  let D (x y : Blocks m) := x.1 ≠ y.1 ∧ R x y
  have he : count R = comparisons V := by
    rw [← count_lt,count,count]
    calc
      _ = ∑ x : Blocks m, ∑ y : V, if e x < y then 1 else 0 := by
        refine sum_congr rfl fun x _ ↦ ?_
        exact Equiv.sum_comp e (fun y ↦ if e x < y then (1:ℕ) else 0)
      _ = _ := Equiv.sum_comp e (fun x ↦ ∑ y : V, if x < y then 1 else 0)
  have he' : count D = (crossPairs e).card := by
    rw [count_filter]
    apply congrArg Finset.card
    ext z
    simp only [mem_filter,crossPairs,D,R]
  have hs : count R = count W + count D := by
    unfold count W D
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    by_cases h : x.1 = y.1 <;> simp [h]
  have hid : count (fun x y : Blocks m ↦ x=y) = Fintype.card V := by
    exact count_eq_card.trans (Fintype.card_congr e)
  have hw : 2*count W + Fintype.card V = ∑ a, (m a)^2 := by
    rw [two_mul,← hid,← sameCount_sigma]
    conv_lhs => lhs; rhs; rw [← count_swap]
    unfold sameCount count W R
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    have hcomp : x.1 = y.1 → x = y ∨ e x < e y ∨ e y < e x := by
      rcases x with ⟨a,i⟩
      rcases y with ⟨b,j⟩
      change a = b → _
      rintro rfl
      rcases lt_trichotomy i j with hij|hij|hij
      · exact Or.inr (Or.inl (hc a hij))
      · exact Or.inl (congrArg (Sigma.mk a) hij)
      · exact Or.inr (Or.inr (hc a hij))
    have h₁ : e x < e y → ¬e y < e x := fun h ↦ h.not_gt
    have h₂ : ¬e x < e x := lt_irrefl _
    grind
  rw [← he,hs,he']
  omega

#print axioms chain_count
end
end KiwiLean.P6b.Exact
