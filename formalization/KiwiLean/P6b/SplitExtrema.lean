import KiwiLean.P6b.SplitCounts
import KiwiLean.P6b.SplitShuffle
import KiwiLean.P6b.ExtremalScale

/-! A cut of h comparisons in one chain costs at most h+1 on the
disjoint side. Polarity gives the reverse estimate on the layered side. -/
namespace KiwiLean.P6b.Split
open KiwiLean.P6a KiwiLean.P6b.Extremes Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [LinearOrder I]

theorem realize_order (O : PartialOrder V) (R : V → V → Prop)
    (h : ∀ x y, @LT.lt V O.toLT x y ↔ R x y) :
    Realizes (Fintype.card V) (count R) (@extensions V _ _ O) ∧
    gridVolume (@compGraph V O) = (@extensions V _ _ O:ℝ)/(Fintype.card V).factorial := by
  let _ := O
  have he : count (fun x y : V ↦ x < y) = count R :=
    congrArg count (funext fun x ↦ funext fun y ↦ propext (h x y))
  exact ⟨⟨V,inferInstance,inferInstance,O,rfl,(count_lt (V := V)).symm.trans he,rfl⟩,
    volume_extensions V⟩

namespace Frame
variable (F : Frame V I)

theorem product :
    (Fintype.card V).factorial ≤ @extensions V _ _ F.cutOrder * @extensions V _ _ F.stackOrder := by
  have hc := (realize_order F.cutOrder F.cut (fun _ _ ↦ Iff.rfl)).2
  have hs := (realize_order F.stackOrder F.stack (fun _ _ ↦ Iff.rfl)).2
  have he := volume_product (@compGraph V F.cutOrder)
  rw [← F.complementary,hc,hs,mul_div_cancel₀ _ (by positivity),← mul_div_assoc,
    one_le_div (by positivity)] at he
  exact_mod_cast he

variable [Fintype I] {m : I → ℕ}

theorem extrema {p : ℝ} (e : (Σ i, Fin (m i)) ≃ V)
    (hc : ∀ i j, F.c (e ⟨i,j⟩) = i)
    (hfit : (sameCount F.c:ℝ) ≤ p*(Fintype.card V:ℝ)^2 +
      (1-p)*(Fintype.card V:ℝ) + 2*F.S.card) :
    (∏ i, (m i).factorial) ≤ (F.S.card+1)*fPlus (Fintype.card V) (1-p) ∧
    fMinus (Fintype.card V) p * (∏ i, (m i).factorial) ≤ (F.S.card+1)*(Fintype.card V).factorial := by
  let n := Fintype.card V
  let A := @extensions V _ _ F.cutOrder
  let B := @extensions V _ _ F.stackOrder
  let W := ∏ i, (m i).factorial
  let K := F.S.card+1
  have he : A*W ≤ K*n.factorial := by
    let _ := F.cutOrder
    exact shuffle_bound F e hc (fun _ _ ↦ Iff.rfl)
  have hc' : Realizes n (count F.cut) A :=
    (realize_order F.cutOrder F.cut (fun _ _ ↦ Iff.rfl)).1
  have hs' : Realizes n (count F.stack) B :=
    (realize_order F.stackOrder F.stack (fun _ _ ↦ Iff.rfl)).1
  have h₁ : 2*(count F.cut:ℝ) + (n:ℝ) + 2*F.S.card = sameCount F.c := by
    exact_mod_cast F.cut_count
  have h₂ : 2*(count F.stack:ℝ) + (sameCount F.c:ℝ) =
      (n:ℝ)^2 + 2*F.S.card := by exact_mod_cast F.stack_count
  change (sameCount F.c:ℝ) ≤ p*(n:ℝ)^2 + (1-p)*n + 2*F.S.card at hfit
  have hc₀ : (count F.cut:ℝ) ≤ p*(n.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    linarith only [h₁,hfit]
  have hs₀ : (1-p)*(n.choose 2:ℝ) ≤ count F.stack := by
    rw [Nat.cast_choose_two]
    linarith only [h₂,hfit]
  have hmin : fMinus n p ≤ A := Nat.sInf_le ⟨_,hc',hc₀⟩
  have hmax : B ≤ fPlus n (1-p) := le_csSup (bounded_extensions n (1-p)) ⟨_,hs',hs₀⟩
  refine ⟨?_,(Nat.mul_le_mul_right W hmin).trans he⟩
  have hh : W * n.factorial ≤ (K * B) * n.factorial := calc
    _ ≤ W * (A * B) := Nat.mul_le_mul_left _ F.product
    _ = A * W * B := by ring
    _ ≤ K * n.factorial * B := Nat.mul_le_mul_right _ he
    _ = _ := by ring
  exact (Nat.le_of_mul_le_mul_right hh (Nat.factorial_pos n)).trans (Nat.mul_le_mul_left K hmax)

end Frame
#print axioms Frame.extrema
end
end KiwiLean.P6b.Split
