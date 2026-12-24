import KiwiLean.R007.BallotOrbit
/-! Average the sign-orbit ballot inequality over the *exact*
area/side fiber. A fixed sequence of swaps is a genuine permutation
of that fiber, so no Boltzmann independence is assumed there. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset

abbrev AFiber (n d:ℕ):= {v:ArrayPair d // sizeOfArrays d v=n}
def cGood {d:ℕ} (v:ArrayPair d):Prop:=gapTests (fun _=>0) ⟨d,v⟩
local instance fiberFinite (n d:ℕ):Finite (AFiber n d):=Finite.of_equiv _ (sizedSideArrays n d)

def spinPerm (n d:ℕ) (b:Fin d→Bool):AFiber n d ≃ AFiber n d where
  toFun v:=⟨spins v.val b,(spins_area _ _).trans v.property⟩
  invFun v:=⟨spins v.val b,(spins_area _ _).trans v.property⟩
  left_inv _:=Subtype.ext (spins_involution _ _)
  right_inv _:=Subtype.ext (spins_involution _ _)

open Classical in
theorem average_permutations {A I:Type*} [Fintype A] [Fintype I] [Nonempty I]
    (f:I→A≃A) (C:A→Prop) (s:ℕ)
    (H:∀x:A,Fintype.card I≤(∑i:I,if C (f i x) then 1 else 0)*s):
    Fintype.card A≤Nat.card {x:A // C x}*s := by
  classical
  have E:(∑x:A,∑i:I,if C (f i x) then (1:ℕ) else 0)=
      Fintype.card I*Nat.card {x:A // C x} := by
    rw [sum_comm]
    calc
      _=∑_i:I,∑x:A,if C x then (1:ℕ) else 0 := sum_congr rfl fun i _=>Equiv.sum_comp (f i) _
      _=_ := by simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have K:Fintype.card I*Fintype.card A≤Fintype.card I*(Nat.card {x:A // C x}*s) := calc
    _=∑_x:A,Fintype.card I := by simp [Nat.mul_comm]
    _≤∑x:A,(∑i:I,if C (f i x) then 1 else 0)*s := sum_le_sum fun x _=>H x
    _=_ := by rw [←sum_mul,E,Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left K Fintype.card_pos

theorem fiber_conjugate_count (n d:ℕ):
    Nat.card (AFiber n d)≤Nat.card {v:AFiber n d // cGood v.val}*(1+n) := by
  classical
  let : Fintype (AFiber n d):=Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α:=AFiber n d)]
  apply average_permutations (spinPerm n d)
  intro x
  have H:=orbit_conjugate_count x.val
  rw [x.property] at H
  have R:(2:ℕ)^d≤(∑b:Fin d→Bool,if cGood (spins x.val b) then (1:ℕ) else 0)*(1+n) := by
    dsimp [cGood]
    exact_mod_cast H
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact R

#print axioms fiber_conjugate_count
end KiwiLean.R007.Switch
