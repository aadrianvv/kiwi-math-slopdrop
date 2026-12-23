import Mathlib.Algebra.Order.BigOperators.Group.Finset
import KiwiLean.S0047.NarrowIntegralFlow
/-! Compute EVERY cut of the two-tier capacity network. The only
non-redundant inequalities are the subset inequalities
sum of demands ≤ sum_j min(height_j, lower_count + min(gate_j,top_count)).
No extra hypothesis quantifies over unspecified graph vertices or edges. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped Classical BigOperators

abbrev Node (A B J:Type*) := (A ⊕ B) ⊕ (J ⊕ J)
variable {A B J:Type*} [Fintype A] [Fintype B] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq J]
def topNode (a:A):Node A B J:=.inl (.inl a)
def botNode (b:B):Node A B J:=.inl (.inr b)
def gateNode (j:J):Node A B J:=.inr (.inl j)
def colNode (j:J):Node A B J:=.inr (.inr j)
def cap (g:J→ℕ):Node A B J→Node A B J→ℕ
  | .inl (.inl _),.inr (.inl _) =>1
  | .inl (.inr _),.inr (.inr _) =>1
  | .inr (.inl i),.inr (.inr j) =>if i=j then g i else 0
  | _,_ =>0
def supp (a:A→ℕ) (b:B→ℕ):Node A B J→ℕ
  | .inl (.inl k)=>a k | .inl (.inr k)=>b k | _=>0
def dem (z:J→ℕ):Node A B J→ℕ
  | .inr (.inr k)=>z k | _=>0

def fee (p q:Prop)(x:ℕ):ℕ:=if p ∧ ¬q then x else 0
private theorem fee0 (p q:Prop):fee p q 0=0:=by simp [fee]
private theorem crossunit {T:Type*} [Fintype T] (p:T→Prop) (q:Prop) [DecidablePred p] [Decidable q]:
    (∑t,fee (p t) q 1)=(if q then 0 else (univ.filter p).card):=by
  by_cases h:q <;> simp [h,fee,Finset.card_filter]
private theorem crossdiag (g:J→ℕ) (s:J→Prop) (t:J→Prop) (i:J):
    (∑j,fee (s i) (t j) (if i=j then g i else 0))=fee (s i) (t i) (g i):=by
  calc _ = ∑j,if i=j then fee (s i) (t i) (g i) else 0 := by
         apply sum_congr rfl;intro j _;by_cases e:i=j
         · subst j;simp
         · simp [e,fee0]
       _ = _ := by simp

theorem boundary_gate (g:J→ℕ) (X:Finset (Node A B J)):
    boundaryCapacity (cap g) X =
      ∑j:J, ((if gateNode j∈X then 0 else (univ.filter (fun a:A=>topNode a∈X)).card)+
        (if colNode j∈X then 0 else (univ.filter (fun b:B=>botNode b∈X)).card)+
        fee (gateNode j∈X) (colNode j∈X) (g j)):=by
  have asFee:boundaryCapacity (cap g) X=∑v:Node A B J,∑w:Node A B J,fee (v∈X) (w∈X) (cap g v w):=by
    unfold boundaryCapacity;apply sum_congr rfl;intro v _;apply sum_congr rfl;intro w _
    by_cases h:v∈X ∧ w∉X <;> simp [h,fee]
  rw [asFee]
  simp only [Fintype.sum_sum_type,cap,fee0,sum_const_zero,zero_add,add_zero]
  let a:=fun i:A=>topNode (B:=B) (J:=J) i∈X
  let b:=fun i:B=>botNode (A:=A) (J:=J) i∈X
  let s:=fun i:J=>gateNode (A:=A) (B:=B) i∈X
  let t:=fun i:J=>colNode (A:=A) (B:=B) i∈X
  change ((∑i:A,∑j:J,fee (a i) (s j) 1)+(∑i:B,∑j:J,fee (b i) (t j) 1))+
    (∑i:J,∑j:J,fee (s i) (t j) (if i=j then g i else 0))=_
  rw [sum_comm (f:=fun i j=>fee (a i) (s j) 1),sum_comm (f:=fun i j=>fee (b i) (t j) 1)]
  have diag:(∑i:J,∑j:J,fee (s i) (t j) (if i=j then g i else 0))=∑i:J,fee (s i) (t i) (g i):=
    sum_congr rfl (fun i _=>crossdiag g s t i)
  rw [diag];simp only [crossunit,sum_add_distrib,a,b,s,t]

theorem gate_cuts (a:A→ℕ) (b:B→ℕ) (z g:J→ℕ)
    (rank:∀P:Finset A,∀Q:Finset B,(∑i∈P,a i)+(∑i∈Q,b i)≤∑j:J,min (z j) (min (g j) P.card+Q.card)):
    ∀X:Finset (Node A B J),load (supp a b) X ≤ load (dem z) X + boundaryCapacity (cap g) X:=by
  intro X
  let P:=univ.filter (fun i:A=>topNode (B:=B) (J:=J) i∈X)
  let Q:=univ.filter (fun i:B=>botNode (A:=A) (J:=J) i∈X)
  have L:load (supp a b) X=(∑i∈P,a i)+(∑i∈Q,b i):=by
    simp only [load,Fintype.sum_sum_type,supp,ite_self,sum_const_zero,add_zero,P,Q,topNode,botNode]
    apply congrArg₂ (·+·)
    · convert (sum_filter (s:=univ) (fun i:A=>(Sum.inl (Sum.inl i):Node A B J)∈X) a).symm using 1
      apply sum_congr rfl;intro i _;rfl
    · convert (sum_filter (s:=univ) (fun i:B=>(Sum.inl (Sum.inr i):Node A B J)∈X) b).symm using 1
      apply sum_congr rfl;intro i _;rfl
  have R:load (dem z) X=∑j:J,if colNode j∈X then z j else 0:=by
    simp only [load,Fintype.sum_sum_type,dem,ite_self,sum_const_zero,zero_add,colNode]
    apply sum_congr rfl;intro j _;by_cases h:(Sum.inr (Sum.inr j):Node A B J)∈X <;> simp [h]
  have pay (j:J):min (z j) (min (g j) P.card+Q.card) ≤
      (if colNode j∈X then z j else 0)+((if gateNode j∈X then 0 else P.card)+
        (if colNode j∈X then 0 else Q.card)+fee (gateNode j∈X) (colNode j∈X) (g j)):=by
    by_cases h:colNode j∈X <;> by_cases s:gateNode j∈X <;> simp only [h,s,fee,ite_true,ite_false,not_true_eq_false,not_false_eq_true,and_self,false_and,and_false,zero_add,add_zero] <;> omega
  calc load (supp a b) X = _ :=L
       _ ≤ _ :=rank P Q
       _ ≤ _ :=sum_le_sum (fun j _=>pay j)
       _ = _ :=by rw [R,boundary_gate,sum_add_distrib]

#print axioms gate_cuts
end
end KiwiLean.S0047.NarrowGate
