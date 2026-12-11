import KiwiLean.WeightEnumerator.Wave41_8Selector

namespace KiwiLean.Wave41_8
open scoped BigOperators Classical
noncomputable section

variable {A B U V : Type*}

def selectorEquiv : (Bit × Mask A × Mask B) ≃ Mask (SelVars A B) where
  toFun p := selAssign p.1 p.2.1 p.2.2
  invFun u := (u (.inl ()),fun a => u (.inr (.inl a)),fun b => u (.inr (.inr b)))
  left_inv := fun _ => rfl
  right_inv := by
    intro m
    funext a
    rcases a with ⟨⟩|a
    · rfl
    · cases a <;> rfl

def satCount [Finite A] (C : U → Clause A) : ℕ := Nat.card {m : Mask A // formulaSat C m}

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem sum_sat_indicator {R : Type*} [AddCommMonoidWithOne R] (F : U → Clause A) :
    (∑ x : Mask A, if formulaSat F x then (1:R) else 0) = (satCount F:R) := by
  classical
  have H := Finset.card_filter (s:=(Finset.univ : Finset (Mask A))) (p:=formulaSat F)
  have he : ((Finset.univ : Finset (Mask A)).filter (formulaSat F)).card=satCount F := by
    rw [satCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [he] at H
  have E := congrArg (fun n : ℕ => (n:R)) H
  push_cast at E
  exact E.symm

theorem selected_signed_total {R : Type*} [CommRing R] (F : U → Clause A) (G : V → Clause B) :
    (∑ u : Mask (SelVars A B), if formulaSat (selected F G) u then signBit (u (.inl ())) else (0:R)) =
      (satCount F:R)-(satCount G:R) := by
  classical
  let f (z : Bit × Mask A × Mask B) :=
    if formulaSat (selected F G) (selAssign z.1 z.2.1 z.2.2) then (signBit z.1:R) else 0
  rw [←Fintype.sum_equiv (selectorEquiv (A:=A) (B:=B)) f _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type,bit_sum]
  change
    (∑ p : Mask A×Mask B, if formulaSat (selected F G) (selAssign 0 p.1 p.2)
      then (signBit 0:R) else 0) +
    (∑ p : Mask A×Mask B, if formulaSat (selected F G) (selAssign 1 p.1 p.2)
      then (signBit 1:R) else 0) = _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [selected_sat_zero,selected_sat_one,signBit,show (1:Bit)≠0 by decide,ite_true,ite_false]
  have z (x : Mask A) : (∑ y : Mask B, if formulaSat F x ∧ y=0 then (1:R) else 0) =
      if formulaSat F x then 1 else 0 := by
    by_cases h : formulaSat F x <;> simp [h]
  have o (y : Mask B) : (∑ x : Mask A, if formulaSat G y ∧ x=0 then (-1:R) else 0) =
      if formulaSat G y then -1 else 0 := by
    by_cases h : formulaSat G y <;> simp [h]
  rw [Finset.sum_comm (s:=(Finset.univ : Finset (Mask A))) (t:=(Finset.univ : Finset (Mask B)))
      (f:=fun x y => if formulaSat G y ∧ x=0 then (-1:R) else 0)]
  simp_rw [z,o]
  have H (y : Mask B) : (if formulaSat G y then (-1:R) else 0) =
      -(if formulaSat G y then (1:R) else 0) := by split <;> simp_all
  simp_rw [H,Finset.sum_neg_distrib,sum_sat_indicator]
  exact (sub_eq_add_neg ..).symm

#print axioms selected_signed_total
end
end KiwiLean.Wave41_8
