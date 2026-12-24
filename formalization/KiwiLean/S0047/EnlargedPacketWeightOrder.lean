import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
/-! An interval word separates the genuine positions of a fixed-weight packet.
No character dimensions, decomposition guesses, or probabilistic tests enter. -/
namespace KiwiLean.S0047.IntervalPacket
open Finset
theorem unique_low_set {ι:Type*} [DecidableEq ι] (A B:Finset ι) (W:ι→ℕ) (T:ℕ)
    (card:B.card=A.card) (dif:B≠A)
    (lo:∀i∈A,W i<T) (hi:∀i∉A,T≤W i) :
    (∑i∈A,W i)<∑i∈B,W i :=by
  have nsub : ¬A⊆B:=fun h=>dif (Finset.eq_of_subset_of_card_le h card.le).symm
  have ne : (A \ B).Nonempty:=Finset.sdiff_nonempty.mpr nsub
  have num : (A \ B).card=(B \ A).card:=Finset.card_sdiff_eq_card_sdiff_iff.mpr card.symm
  have left : (∑i∈A \ B,W i)<∑_i∈A \ B,T:=Finset.sum_lt_sum_of_nonempty ne fun i h=>lo _ (Finset.mem_sdiff.mp h).1
  have right : (∑_i∈B \ A,T)≤∑i∈B \ A,W i:=Finset.sum_le_sum fun i h=>hi _ (Finset.mem_sdiff.mp h).2
  have mx :(∑_i∈A \ B,T)=(∑_i∈B \ A,T):=by simp [num]
  have V:=left.trans_le (mx.le.trans right)
  have EA:=Finset.sum_inter_add_sum_sdiff A B W
  have EB:=Finset.sum_inter_add_sum_sdiff B A W
  rw [Finset.inter_comm B A] at EB
  omega
#print axioms unique_low_set
end KiwiLean.S0047.IntervalPacket
