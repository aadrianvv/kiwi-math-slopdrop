import KiwiLean.R412.SearchTapeRestart
import KiwiLean.R412.SearchExpectedSpend
import KiwiLean.R412.GuessExpectation

/-! A genuinely streaming terminal-test and first-exit work sum, with no
time parameter on the per-round cap and no recomputation of earlier
observations. The cost of the new fair block is separate from row
evaluation, materialization, and cross-product price comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
open scoped Classical
namespace KiwiLean.R412.BitWork
open PrivateGrid
variable {I : Type} {A : Type*} {B : I→Type}
def wordHistory (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (l : List I) :
    (n : ℕ)→(Fin n→∀i,B i)→WireState I A
  | 0,_ => l.map (fun i=>(i,none))
  | n+1,w => (tickWord f (w (Fin.last n)) (wordHistory f l n fun j=>w j.castSucc)).1

theorem wordHistory_erase (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (l : List I)
    (n : ℕ) (w : Fin n→∀i,B i) :
    eraseState (wordHistory f l n w)=Arena.history (fun i z=>eraseCell (f i z).1) l n w := by
  induction n with
  | zero => simp [wordHistory,Arena.history,Arena.initial,eraseState,List.map_map,Function.comp_def,eraseCell]
  | succ n ih => rw [wordHistory,Arena.history,tickWord_value,ih]

theorem tickWord_size (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (u : ∀i,B i) (s : WireState I A)
    (w : ℕ) (fs : ∀i,Sized w (f i (u i)).1) (ss : ∀p∈s,Sized w p.2) :
    ∀ p∈(tickWord f u s).1,Sized w p.2 := by
  induction s with
  | nil => simp [tickWord]
  | cons p l ih =>
    rcases p with ⟨i,p⟩
    have H:=ih (fun q h=>ss q (List.mem_cons_of_mem _ h))
    cases p with
    | none => simpa [tickWord] using And.intro (fs i) H
    | some v => simpa [tickWord] using And.intro (ss (i,some v) (by simp)) H

theorem wordHistory_size (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (l : List I)
    (w : ℕ) (fs : ∀i z,Sized w (f i z).1) (n : ℕ) (u : Fin n→∀i,B i) :
    ∀p∈wordHistory f l n u,Sized w p.2 := by
  induction n with
  | zero => simp [wordHistory,Sized]
  | succ n ih => exact tickWord_size f _ _ w (fun i=>fs i _) (ih _)

def roundWork (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (s : WireState I A) (u : ∀i,B i) (coins : ℕ) :=
  let v:=tickWord f u s; let z:=wordFinish v.1
  v.2+z.2+coins+3

def roundBill (n k w coins : ℕ) := (1+n*(k+4))+(1+n*(qUnit w+5*(3*w+2)+16))+coins+3

theorem roundWork_le (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (s : WireState I A) (u : ∀i,B i)
    (w k coins : ℕ) (fs : ∀i,Sized w (f i (u i)).1) (fc : ∀i,(f i (u i)).2≤k)
    (ss : ∀p∈s,Sized w p.2) :
    roundWork f s u coins≤roundBill s.length k w coins := by
  have H:=tickWord_work f u s k fc
  have T:=(wordFinish_spec (tickWord f u s).1 (tickWord_size f u s w fs ss)).2.2
  rw [H.2] at T
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add H.1 T) _) _

theorem wordHistory_length (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (l : List I)
    (k : ℕ) (fc : ∀i z,(f i z).2≤k) (n : ℕ) (w : Fin n→∀i,B i) : (wordHistory f l n w).length=l.length := by
  induction n with
  | zero => simp [wordHistory]
  | succ n ih => rw [wordHistory,(tickWord_work f _ _ k (fun i=>fc i _)).2,ih]

theorem streaming_first_exit [Fintype I] [∀i,Fintype (B i)] [∀i,Nonempty (B i)]
    (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (l : List I) (w k coins : ℕ)
    (fs : ∀i z,Sized w (f i z).1) (fc : ∀i z,(f i z).2≤k)
    (retry : ∀i,prob (fun v=>(f i v).1=none)≤7/8) :
    let still:=fun n z=>Arena.read (fun i v=>eraseCell (f i v).1) l n z=none
    let run:=fun n z u=>roundWork f (wordHistory f l n z) u coins
    ∃ c : ℝ,HasSum (fun n=>Arena.spent (still n) (run n)) c ∧
      c≤(roundBill l.length k w coins:ℝ)*(8*Fintype.card I) := by
  classical
  intro still run
  have er (i) : prob (fun u=>eraseCell (f i u).1=none)≤7/8 := by simpa [eraseCell] using retry i
  obtain ⟨t,ht,tc⟩:=Arena.expected_rounds (fun i v=>eraseCell (f i v).1) l er
  have C (n) (z : Fin n→∀i,B i) (_ : still n z) (u) : run n z u≤roundBill l.length k w coins := by
    have H:=roundWork_le f (wordHistory f l n z) u w k coins (fun i=>fs i _) (fun i=>fc i _)
      (wordHistory_size f l w fs n z)
    rwa [wordHistory_length f l k fc] at H
  obtain ⟨c,hc,cb⟩:=Arena.first_exit_cost still run _ C ht
  exact ⟨c,hc,cb.trans (mul_le_mul_of_nonneg_left tc (by positivity))⟩

#print axioms wordHistory_erase
#print axioms streaming_first_exit
end KiwiLean.R412.BitWork
