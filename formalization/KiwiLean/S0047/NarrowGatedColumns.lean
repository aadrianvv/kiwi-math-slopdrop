import KiwiLean.S0047.NarrowGatedCut
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The capacity inequalities produce an actual assignment of distinct
colours to every column, simultaneously meeting every prescribed count
and each column's upper-colour gate. All witnesses are integral. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped Classical BigOperators

variable {A B J:Type*} [Fintype A] [Fintype B] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq J]
private def edges (f:Node A B J→Node A B J→ℕ):Node A B J→Node A B J→ℕ
  | .inl (.inl a),.inr (.inl j)=>f (topNode a) (gateNode j)
  | .inl (.inr b),.inr (.inr j)=>f (botNode b) (colNode j)
  | .inr (.inl i),.inr (.inr j)=>if i=j then f (gateNode i) (colNode i) else 0
  | _,_=>0

omit [Fintype A] [Fintype B] [Fintype J] [DecidableEq A] [DecidableEq B] in
private theorem supported {g:J→ℕ} (f:Node A B J→Node A B J→ℕ) (H:∀u v,f u v≤cap g u v):edges f=f:=by
  funext u v
  have zero {u v:Node A B J} (h:cap g u v=0):0=f u v:=Nat.eq_zero_of_le_zero ((H u v).trans_eq h) |>.symm
  rcases u with (a|b)|(i|j) <;> rcases v with (a'|b')|(k|l)
  all_goals try first | rfl | (change 0 = f _ _;apply zero;rfl)
  by_cases e:i=l
  · subst l;simp [edges,gateNode,colNode]
  · simp only [edges,ite_eq_right e];exact zero (by simp [cap,e])

private theorem one_count {K:Type*} [Fintype K] (h:K→ℕ) (small:∀i,h i≤1):
    (univ.filter (fun i=>h i≠0)).card=∑i,h i:=by
  rw [card_filter];apply sum_congr rfl;intro i _
  by_cases e:h i=0
  · simp [e]
  · have one:h i=1:=by have:=small i;omega
    simp [one]

/-- Sharp two-tier column assignment, stated on ordinary finite sets, not
abstract flow/cut hypotheses. This is the numerical-to-combinatorial
direction required by the narrow staircase signed proof. -/
theorem fill_gates (a:A→ℕ) (b:B→ℕ) (z g:J→ℕ) (balance:(∑i,a i)+(∑i,b i)=∑j,z j)
    (rank:∀P:Finset A,∀Q:Finset B,(∑i∈P,a i)+(∑i∈Q,b i)≤∑j:J,min (z j) (min (g j) P.card+Q.card)):
    ∃P:J→Finset A,∃Q:J→Finset B,
      (∀i:A,(univ.filter (fun j=>i∈P j)).card=a i) ∧
      (∀i:B,(univ.filter (fun j=>i∈Q j)).card=b i) ∧
      (∀j,(P j).card≤g j) ∧ (∀j,(P j).card+(Q j).card=z j):=by
  have balanced:(∑v:Node A B J,supp a b v)=∑v:Node A B J,dem z v:=by
    simpa [Fintype.sum_sum_type,supp,dem] using balance
  obtain ⟨f,H,flow⟩:=integral_flow (cap g) (supp a b) (dem z) balanced (gate_cuts a b z g rank)
  have joined:=supported f H
  let upper:=fun (i:A) (j:J)=>f (topNode i) (gateNode j)
  let lower:=fun (i:B) (j:J)=>f (botNode i) (colNode j)
  let mid:=fun j:J=>f (gateNode j) (colNode j)
  have u1 (i:A)(j:J):upper i j≤1:=H _ _
  have l1 (i:B)(j:J):lower i j≤1:=H _ _
  have g1 (j:J):mid j≤g j:=by simpa only [mid,gateNode,colNode,cap,ite_true] using H (gateNode j) (colNode j)
  have flow' v: (∑i,edges f i v)+supp a b v=(∑j,edges f v j)+dem z v:=by rw [joined];exact flow v
  have ru(i:A):(∑j,upper i j)=a i:=by
    simpa [Fintype.sum_sum_type,edges,topNode,supp,dem,upper] using (flow' (topNode i)).symm
  have rl(i:B):(∑j,lower i j)=b i:=by
    simpa [Fintype.sum_sum_type,edges,botNode,supp,dem,lower] using (flow' (botNode i)).symm
  have gu(j:J):(∑i,upper i j)=mid j:=by
    simpa [Fintype.sum_sum_type,edges,gateNode,supp,dem,upper,mid] using flow' (gateNode j)
  have gz(j:J):(∑i,lower i j)+mid j=z j:=by
    simpa [Fintype.sum_sum_type,edges,colNode,supp,dem,lower,mid] using flow' (colNode j)
  let P:=fun j:J=>univ.filter fun i:A=>upper i j≠0
  let Q:=fun j:J=>univ.filter fun i:B=>lower i j≠0
  have pu(j:J):(P j).card=mid j:=(one_count _ (fun i=>u1 i j)).trans (gu j)
  have ql(j:J):(Q j).card=∑i,lower i j:=one_count _ (fun i=>l1 i j)
  refine ⟨P,Q,?_,?_,fun j=>(pu j).le.trans (g1 j),?_⟩
  · intro i;simpa [P] using (one_count (upper i) (u1 i)).trans (ru i)
  · intro i;simpa [Q] using (one_count (lower i) (l1 i)).trans (rl i)
  · intro j;rw [pu,ql,add_comm];exact gz j

#print axioms fill_gates
end
end KiwiLean.S0047.NarrowGate
