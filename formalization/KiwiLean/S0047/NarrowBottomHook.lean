import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
/-! Actual bottom-hook boxes: each physical code c<j appears c+1 times,
once in the first column and all extras in globally distinct later columns. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open Finset
abbrev hookTokens (j : ℕ) := Σ c : Fin j, Fin c.val
lemma card_hookTokens (j : ℕ) : Fintype.card (hookTokens j)=j.choose 2 := by
  change Fintype.card (Σ c : Fin j, Fin c.val)=_
  rw [Fintype.card_sigma];simp only [Fintype.card_fin]
  induction j with
  | zero=>simp
  | succ k ih=>
    rw [Fin.sum_univ_castSucc,Nat.choose_succ_succ k 1,Nat.choose_one_right]
    change (∑i:Fin k,i.val)+k=k+k.choose 2
    rw [ih,Nat.add_comm]
def hookIndex (j : ℕ) : (Σ c : Fin j,Fin c.val) ≃ Fin (j.choose 2) := (Fintype.equivFin _).trans (finCongr (card_hookTokens j))
def extraSlot {j H : ℕ} (h : j.choose 2<H) : (Σ c : Fin j,Fin c.val) ↪ Fin H where
  toFun x := ⟨(hookIndex j x).val+1,by have := (hookIndex j x).isLt; omega⟩
  inj' := by intro x y he; apply (hookIndex j).injective; apply Fin.ext; have h' := congrArg Fin.val he; change _+1=_+1 at h'; omega

def bottomSlots {j H : ℕ} (h : j.choose 2<H) (c : Fin j) : Finset (Fin H) :=
  let t : Fin c.val ↪ Fin H := ⟨fun i=>extraSlot h ⟨c,i⟩,fun i i' he=>by have E := (extraSlot h).injective he; simpa using E⟩
  insert ⟨0,by omega⟩ (univ.map t)
lemma bottomSlots_mem {j H : ℕ} (h : j.choose 2<H) (c : Fin j) (k : Fin H) :
    k∈bottomSlots h c ↔ k.val=0 ∨ ∃ i : Fin c.val, extraSlot h ⟨c,i⟩=k := by
  simp [bottomSlots,Fin.ext_iff];rfl
lemma bottomSlots_card {j H : ℕ} (h : j.choose 2<H) (c : Fin j) : (bottomSlots h c).card=c.val+1 := by
  let t : Fin c.val ↪ Fin H := ⟨fun i=>extraSlot h ⟨c,i⟩,fun i i' he=>by have E := (extraSlot h).injective he; simpa using E⟩
  have he : (⟨0,by omega⟩ : Fin H)∉univ.map t := by
    rintro hh; obtain ⟨i,_,e⟩ := Finset.mem_map.mp hh
    have E := congrArg Fin.val e; change (hookIndex j ⟨c,i⟩).val+1=0 at E; omega
  change (insert _ (univ.map t)).card=c.val+1
  rw [Finset.card_insert_of_notMem he,Finset.card_map,Finset.card_univ,Fintype.card_fin]
lemma bottomSlots_unique {j H : ℕ} (h : j.choose 2<H) {k : Fin H} (hk : k.val≠0) {a b : Fin j}
    (ha : k∈bottomSlots h a) (hb : k∈bottomSlots h b) : a=b := by
  obtain ⟨i,hi⟩ := ((bottomSlots_mem h _ _).mp ha).resolve_left hk
  obtain ⟨l,hl⟩ := ((bottomSlots_mem h _ _).mp hb).resolve_left hk
  exact congrArg Sigma.fst ((extraSlot h).injective (hi.trans hl.symm))
lemma bottomSlots_occupied {j H : ℕ} (h : j.choose 2<H) {k : Fin H} (hk : 0<k.val) :
    (∃ c : Fin j,k∈bottomSlots h c) ↔ k.val≤j.choose 2 := by
  constructor
  · rintro ⟨c,hc⟩; obtain ⟨i,hi⟩ := ((bottomSlots_mem h _ _).mp hc).resolve_left (by omega)
    have he := congrArg Fin.val hi; change (hookIndex j ⟨c,i⟩).val+1=k.val at he
    have := (hookIndex j ⟨c,i⟩).isLt; omega
  · intro hb
    let z : Fin (j.choose 2) := ⟨k.val-1,by omega⟩
    let x := (hookIndex j).symm z
    refine ⟨x.1,(bottomSlots_mem h _ _).mpr (Or.inr ⟨x.2,?_⟩)⟩
    apply Fin.ext; change (hookIndex j x).val+1=k.val
    rw [show hookIndex j x=z from (hookIndex j).apply_symm_apply _]; dsimp [z]; omega
#print axioms bottomSlots_occupied
#print axioms bottomSlots_card
end
end KiwiLean.S0047.Slonim
