import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace KiwiLean.Wave41_8
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Mask (α : Type*) := α → Bit

variable {α : Type*} [Fintype α]

def dot (u v : Mask α) : Bit := ∑ i,u i*v i

theorem bit_zero_or_one (x : Bit) : x=0 ∨ x=1 := by decide +revert

theorem dot_add (u v w : Mask α) : dot (u+v) w=dot u w+dot v w := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dot_right_add (u v w : Mask α) : dot u (v+w)=dot u v+dot u w := by
  simp [dot,mul_add,Finset.sum_add_distrib]

theorem dot_zero_right (u : Mask α) : dot u 0=0 := by simp [dot]

noncomputable def toggle [DecidableEq α] (i : α) : Mask α :=
  fun j => if i=j then 1 else 0

theorem dot_toggle [DecidableEq α] (u : Mask α) (i : α) : dot u (toggle i)=u i := by
  classical
  unfold dot toggle
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

theorem dot_half_count (u : Mask α) (hu : u≠0) :
    Nat.card {m : Mask α // dot u m=0} = Nat.card {m : Mask α // dot u m=1} := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,u i=1 := by
    by_contra! h
    apply hu
    funext j
    exact (bit_zero_or_one (u j)).resolve_right (h j)
  let t := toggle i
  have H (m : Mask α) : dot u (m+t)=dot u m+1 := by rw [dot_right_add,dot_toggle,hi]
  have HT (m : Mask α) : m+t+t=m := by
    funext j
    have H₀ (x : Bit) : x+x=0 := by decide +revert
    change m j+t j+t j=m j
    rw [add_assoc,H₀,add_zero]
  let e : {m : Mask α // dot u m=0} ≃ {m : Mask α // dot u m=1} :=
    { toFun := fun m => ⟨m.val+t,by rw [H,m.prop,zero_add]⟩
      invFun := fun m => ⟨m.val+t,by rw [H,m.prop]; decide⟩
      left_inv := fun m => Subtype.ext (HT m.val)
      right_inv := fun m => Subtype.ext (HT m.val) }
  exact Nat.card_congr e

theorem dot_count_zero [Nonempty α] (u : Mask α) (hu : u≠0) :
    Nat.card {m : Mask α // dot u m=0} = 2^(Fintype.card α-1) := by
  classical
  have e := Equiv.sumCompl (fun m : Mask α => dot u m=0)
  have he := Nat.card_congr e
  rw [Nat.card_sum] at he
  have h₁ : Nat.card {m : Mask α // ¬dot u m=0}=Nat.card {m : Mask α // dot u m=1} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun m => ⟨(bit_zero_or_one (dot u m)).resolve_left,
      fun h => by rw [h]; decide⟩))
  rw [h₁,←dot_half_count u hu,Nat.card_eq_fintype_card (α:=Mask α),Fintype.card_fun,ZMod.card] at he
  have H := Nat.succ_pred_eq_of_pos (Fintype.card_pos (α:=α))
  have HE : 2^(Fintype.card α)=2*2^(Fintype.card α-1) := by
    conv_lhs => rw [←H]
    rw [pow_succ,Nat.mul_comm]
    rfl
  omega

#print axioms dot_count_zero
end KiwiLean.Wave41_8
