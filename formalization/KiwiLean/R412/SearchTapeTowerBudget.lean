import KiwiLean.R412.SearchTapeCenters

/-! No unit-cost tower oracle: bound all seed, selection, and complete
arbitrary-generation ancestor lookups by the *stored* split and level
table lengths. No regularity or truthfulness of a split is required. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump
variable {X : Type} {M : ℕ}

def TapeTower.Dim (s : TapeTower X M) (n : ℕ) :=
  ∀v∈s.layers,v.2.names.length≤M*n ∧ v.2.pads.length≤n

theorem initDim (x:X) (n) : (⟨x,[]⟩:TapeTower X M).Dim n := by simp [TapeTower.Dim]

theorem nextDim (s : TapeTower X M) (n : ℕ) (H : s.Dim n) (j : ℕ) (r : SplitRows X M)
    (N : r.names.length≤M*n) (P : r.pads.length≤n) : (s.push j r).Dim n := by
  intro v hv;rcases List.mem_cons.mp hv with e|e
  · subst v;exact ⟨N,P⟩
  exact H v e

private theorem property_of_fetch {α β : Type} (eq : α→α→Bool×ℕ) (q : β) (P : β→Prop)
    (i : α) (l : List (α×β)) (D : P q) (H : ∀u∈l,P u.2) : P (firstCell eq q i l).1 := by
  induction l with
  | nil=>exact D
  | cons u l ih=>
    rcases u with ⟨a,b⟩;rw [firstCell];dsimp only;split
    · exact H _ List.mem_cons_self
    exact ih (fun z hz=>H _ (List.mem_cons_of_mem _ hz))

theorem storedLayer_dim (s : TapeTower X M) (n : ℕ) (H : s.Dim n) (j : ℕ) :
    (s.layer j).1.names.length≤M*n ∧ (s.layer j).1.pads.length≤n :=
  property_of_fetch eqAddr _ (fun r : SplitRows X M=>r.names.length≤M*n ∧ r.pads.length≤n) j s.layers
    ⟨Nat.zero_le _,Nat.zero_le _⟩ H

def tagBill (N h n M eq : ℕ) := (1+N*(2*h+5))+(1+(M*n)*(eq+3))+3
def padBill (N h n eq : ℕ) := (1+N*(2*h+5))+(1+n*(eq+3))+3
def stepBill (N h n M eq tag : ℕ) := tagBill N h n M tag+padBill N h n eq+eq+6

theorem storedTower_visits (s : TapeTower X M) (hm : 0<M) (eq : X→X→Bool×ℕ)
    (tag : Fin M×X→Fin M×X→Bool×ℕ) (n N J E K : ℕ) (H : s.Dim n) (L:s.layers.length≤N)
    (C : ∀a b,(eq a b).2≤E) (T : ∀a b,(tag a b).2≤K)
    (j : ℕ) (hj : j≤J) :
    (∀i x,(s.col tag j i x).2≤tagBill N J n M K) ∧
    (∀x,(s.pad hm eq j x).2≤padBill N J n E) := by
  let v:=s.layer j
  have B : v.2≤1+N*(2*J+5) := (layer_visits s j).trans (Nat.add_le_add_left (Nat.mul_le_mul L (by omega)) 1)
  have D:=storedLayer_dim s n H j
  constructor
  · intro i x
    have V:=(firstCell_cost tag K T s.root (i,x) v.1.names).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ D.1) 1)
    exact Nat.add_le_add_right (Nat.add_le_add B V) 3
  intro x
  have V:=(firstCell_cost eq E C (⟨0,hm⟩:Fin M) x v.1.pads).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ D.2) 1)
  exact Nat.add_le_add_right (Nat.add_le_add B V) 3

theorem storedCenter_work (s : TapeTower X M) (hm : 0<M) (eq : X→X→Bool×ℕ)
    (tag : Fin M×X→Fin M×X→Bool×ℕ) (n N J E K : ℕ) (H : s.Dim n) (L:s.layers.length≤N)
    (C : ∀a b,(eq a b).2≤E) (T : ∀a b,(tag a b).2≤K)
    (j : ℕ) (hj : j≤J) (a : Cell X M) (x : X) (i : ℕ) :
    (centerAt (seedAt s eq tag) (selectAt s hm eq tag) j a x i).2≤centerFee j (stepBill N J n M E K) := by
  apply centerAt_work
  · intro h hh q
    have B:=(storedTower_visits s hm eq tag n N J E K H L C T h (hh.trans hj)).1 q.1 q.2
    have V:=C (s.col tag h q.1 q.2).1 q.2
    change (s.col tag h q.1 q.2).2+(eq (s.col tag h q.1 q.2).1 q.2).2+3≤_
    unfold stepBill;omega
  intro h hh y
  have B:=storedTower_visits s hm eq tag n N J E K H L C T h (hh.trans hj)
  have P:=B.2 y;have V:=B.1 (s.pad hm eq h y).1 y
  change (s.pad hm eq h y).2+(s.col tag h (s.pad hm eq h y).1 y).2+3≤_
  unfold stepBill;omega

#print axioms storedLayer_dim
#print axioms storedTower_visits
#print axioms storedCenter_work
end KiwiLean.R412.BitWork
