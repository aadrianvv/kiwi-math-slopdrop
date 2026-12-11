import KiwiLean.WeightEnumerator.Wave41_8Factor

namespace KiwiLean.Wave41_8
open scoped BigOperators

theorem weight_sum {α β : Type*} [Finite α] [Finite β] (f : α → Bit) (g : β → Bit) :
    weight (Sum.elim f g) = weight f+weight g := by
  unfold weight
  rw [←Nat.card_sum]
  apply Nat.card_congr
  exact
    ⟨fun ⟨u,h⟩ => match u with
      | .inl a => .inl ⟨a,h⟩
      | .inr b => .inr ⟨b,h⟩,
      fun u => match u with
      | .inl ⟨a,h⟩ => ⟨.inl a,h⟩
      | .inr ⟨b,h⟩ => ⟨.inr b,h⟩,
      fun ⟨u,h⟩ => by cases u <;> rfl,
      fun u => by cases u <;> rfl⟩

theorem weight_sigma {α : Type*} {β : α → Type*} [Fintype α] [∀ a,Finite (β a)]
    (f : ∀ a,β a → Bit) : weight (fun x : Σ a,β a => f x.1 x.2)=∑ a,weight (f a) := by
  unfold weight
  rw [←Nat.card_sigma]
  apply Nat.card_congr
  exact ⟨fun ⟨⟨a,b⟩,h⟩ => ⟨a,⟨b,h⟩⟩,fun ⟨a,⟨b,h⟩⟩ => ⟨⟨a,b⟩,h⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem weight_equiv {α β : Type*} [Finite α] [Finite β] (e : α ≃ β) (g : β → Bit) :
    weight (fun a => g (e a)) = weight g :=
  Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem weight_unit (b : Bit) : weight (fun _ : Unit => b)=b.val := by
  rcases bit_zero_or_one b with rfl|rfl
  · let H : IsEmpty {u : Unit // (0:Bit)=1} := ⟨fun x => (by decide : (0:Bit)≠1) x.prop⟩
    change Nat.card {u : Unit // (0:Bit)=1}=(0:Bit).val
    let := Fintype.ofFinite {u : Unit // (0:Bit)=1}
    rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]
    decide
  · have E : {u : Unit // (1:Bit)=1} ≃ Unit := ⟨Subtype.val,fun u => ⟨u,rfl⟩,fun _ => rfl,fun _ => rfl⟩
    change Nat.card {u : Unit // (1:Bit)=1}=(1:Bit).val
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_unit]
    decide

theorem weight_pair_one (b : Bit) : weight (fun t : Bit => b+t)=1 := by
  have E : {t : Bit // b+t=1} ≃ Unit :=
    ⟨fun _ => (),fun _ => ⟨1-b,by abel⟩,
      fun t => Subtype.ext (eq_sub_of_add_eq' t.prop).symm,fun _ => rfl⟩
  rw [weight,Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_unit]

theorem weight_base_one {I : Type*} [Fintype I] (m : Mask I) :
    weight (Sum.elim (fun _ : Unit => (1:Bit)) (fun v : I×Bit => m v.1+v.2))=1+Fintype.card I := by
  rw [weight_sum,weight_unit,show (1:Bit).val=1 by decide]
  have H := weight_equiv ((Equiv.sigmaEquivProd I Bit).symm) (fun v : Σ _ : I,Bit => m v.1+v.2)
  change weight (fun v : I×Bit => m v.1+v.2)=_ at H
  rw [H,weight_sigma (fun (i : I) (t : Bit) => m i+t)]
  simp [weight_pair_one]

#print axioms weight_base_one
end KiwiLean.Wave41_8
