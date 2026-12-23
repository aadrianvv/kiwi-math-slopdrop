import KiwiLean.R412.SearchBFSTableWork
import KiwiLean.R412.ConeResult
import KiwiLean.R412.ConeCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The listed finite experiment: compiles mutually dependent transport and semantic layers in one environment. -/

section
-- SearchForestReprice

/-! Measured operations for the actual forest's tree-membership and weight-update
passes. The per-distance counter charges *every* query for visiting the whole
generated tree if necessary, not one unit for treating it as an adjacency oracle. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run
variable {X J : Type} [DecidableEq X]

/-- Eager exact tree test. On a `join`, both recursive answers, the terminal
comparisons and their Boolean combination are paid for. -/
def inspect : Result X → X → X → Bool × ℕ
  | .leaf,_,_ => (false,1)
  | .mark a,x,y => let u:=inspect a x y; (u.1,u.2+1)
  | .join a b p q,x,y =>
    let u:=inspect a x y
    let v:=inspect b x y
    (u.1 || v.1 || decide (((x=p ∧ y=q) ∨ (x=q ∧ y=p)) ∧ x≠y),u.2+v.2+10)

theorem inspect_value (a : Result X) (x y : X) : (inspect a x y).1=a.test x y := by
  induction a with
  | leaf => rfl
  | mark a ih => exact ih
  | join a b p q h k => simp only [inspect,Result.test,h,k]

theorem inspect_work (a : Result X) (x y : X) : (inspect a x y).2≤10*a.steps := by
  induction a with
  | leaf => change 1 ≤ 10*1; decide
  | mark a ih => change (inspect a x y).2+1≤10*(a.steps+1); omega
  | join a b p q h k => change (inspect a x y).2+(inspect b x y).2+10≤10*(a.steps+b.steps+1);omega

variable [Fintype X]

def treeDistance (a : Result X) (xs : List X) (o z : X) :=
  let u:=BFSWork.distance (fun x y=>(inspect a x y).1) xs o z
  (u.1,u.2*(10*a.steps+1))

theorem treeDistance_value (a : Result X) (xs : List X) (hv : ∀u,u∈xs) (o z : X) :
    (treeDistance a xs o z).1=rank a.test o z := by
  change (BFSWork.distance _ xs o z).1=_
  have he : (fun x y=>(inspect a x y).1) = a.test := funext (fun x=>funext (inspect_value a x))
  rw [he,BFSWork.distance_value _ _ hv]

def distanceCharge (n t : ℕ) := 4*(n+2)^4*(10*t+1)

theorem treeDistance_work (a : Result X) (xs : List X) (hv : xs.length=Fintype.card X) (o z : X) :
    (treeDistance a xs o z).2≤distanceCharge (Fintype.card X) a.steps := by
  let g:=fun x y=>(inspect a x y).1
  have t:=BFSWork.table_work g xs [(o,z)] hv
  have t' : (BFSWork.distance g xs o z).2+1 ≤ 4*(Fintype.card X+2)^4 := by
    simpa only [BFSWork.table,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero,Nat.one_mul] using t
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt t')

/-- Visit every stored price once and replace it by the same weight used in
`Run.rounds`; integer multiply/add and the endpoint, write and list accesses
are included. -/
def reprice (a : Result X) (xs : List X) (src dst : J→X) : List (J×ℕ)→List (J×ℕ) × ℕ
  | [] => ([],0)
  | p::ps =>
    let d:=treeDistance a xs (dst p.1) (src p.1)
    let tail:=reprice a xs src dst ps
    ((p.1,p.2*(Fintype.card X+d.1))::tail.1,d.2+6+tail.2)

theorem reprice_value (a : Result X) (xs : List X) (hv : ∀u,u∈xs) (src dst : J→X) (ps : List (J×ℕ)) :
    (reprice a xs src dst ps).1=ps.map fun p=>(p.1,p.2*(Fintype.card X+rank a.test (dst p.1) (src p.1))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [reprice,List.map_cons,treeDistance_value a xs hv,ih]

theorem reprice_work (a : Result X) (xs : List X) (hv : xs.length=Fintype.card X) (src dst : J→X) (ps : List (J×ℕ)) :
    (reprice a xs src dst ps).2≤ps.length*(distanceCharge (Fintype.card X) a.steps+6) := by
  induction ps with
  | nil => simp [reprice]
  | cons p ps ih =>
    change (treeDistance a xs (dst p.1) (src p.1)).2+6+(reprice a xs src dst ps).2≤_
    calc
      _ ≤ (distanceCharge (Fintype.card X) a.steps+6)+ps.length*(distanceCharge (Fintype.card X) a.steps+6) :=
        Nat.add_le_add (Nat.add_le_add_right (treeDistance_work a xs hv _ _) _) ih
      _ = _ := by rw [List.length_cons,Nat.succ_mul,Nat.add_comm]

#print axioms inspect_work
#print axioms treeDistance_value
#print axioms reprice_value
#print axioms reprice_work
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

end

section
-- SearchForestScans

/-! Primitive visits in a centre/wedge boundary test. Each stored-set membership
is charged as a full scan, including the final branch. The candidate scan stores
all successful radii and charges insertion and minimum extraction. -/
set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run
variable {X J : Type} [DecidableEq X] (src dst : J→X)

def boundaryBit (U A:Finset X) (j:J) : ℕ := if src j∈U ∧ dst j∈U ∧
  ((src j∈A ∧ dst j∉A) ∨ (src j∉A ∧ dst j∈A)) then 1 else 0

def volumeBit (A:Finset X) (j:J) : ℕ := (if src j∈A then 1 else 0)+(if dst j∈A then 1 else 0)

/-- A boundary term uses ≤2 scans of U and ≤4 of A; its associated volume
term uses ≤2 more of A. The endpoints and arithmetic are charged separately. -/
def edgeScan (U A : Finset X) : List J → (ℕ×ℕ)×ℕ
  | [] => ((0,0),0)
  | j::js =>
    let t:=edgeScan U A js
    ((boundaryBit src dst U A j+t.1.1,volumeBit src dst A j+t.1.2),2*U.card+6*A.card+24+t.2)

theorem edgeScan_value (U A:Finset X) (js:List J) :
    (edgeScan src dst U A js).1=((js.map (boundaryBit src dst U A)).sum,(js.map (volumeBit src dst A)).sum) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [edgeScan,ih,List.map_cons,List.sum_cons]

theorem edgeScan_work (U A:Finset X) (js:List J) :
    (edgeScan src dst U A js).2=js.length*(2*U.card+6*A.card+24) := by
  induction js with
  | nil => simp [edgeScan]
  | cons j js ih => simp only [edgeScan,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def cheapScan (js:List J) (U A:Finset X) (d:ℕ) :=
  let t:=edgeScan src dst U A js
  (decide (d*t.1.1≤t.1.2),t.2+3)

theorem cheapScan_value [Fintype J] (js:List J) (order : js.Perm (univ:Finset J).toList) (U A:Finset X) (d:ℕ) :
    (cheapScan src dst js U A d).1=cheap src dst U A d := by
  rw [cheapScan,edgeScan_value, (order.map (boundaryBit src dst U A)).sum_eq,(order.map (volumeBit src dst A)).sum_eq]
  simp only [sum_map_toList,cheap]
  rfl

def hits (test : ℕ→Bool×ℕ) : List ℕ→Finset ℕ×ℕ
  | [] => (∅,0)
  | i::is =>
    let p:=test i
    let t:=hits test is
    (if p.1 then insert i t.1 else t.1,p.2+t.1.card+3+t.2)

theorem hits_value (test:ℕ→Bool×ℕ) (is:List ℕ) :
    (hits test is).1=is.toFinset.filter (fun i=>(test i).1=true) := by
  induction is with
  | nil => simp [hits]
  | cons i is ih => cases h:(test i).1 <;> simp [hits,ih,h,filter_insert]

theorem hits_count (test:ℕ→Bool×ℕ) (is:List ℕ) : (hits test is).1.card≤ is.length :=
  (congrArg Finset.card (hits_value test is)).le.trans ((card_filter_le ..).trans (List.toFinset_card_le _))

theorem hits_work (test:ℕ→Bool×ℕ) (is:List ℕ) (b:ℕ) (h:∀i∈is,(test i).2≤b) :
    (hits test is).2≤ is.length*(b+is.length+3) := by
  induction is with
  | nil => simp [hits]
  | cons i is ih =>
    have hp:=h i (by simp)
    have hc:=hits_count test is
    have ht:=ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    change (test i).2+(hits test is).1.card+3+(hits test is).2≤_
    rw [List.length_cons,Nat.succ_mul]
    calc
      _ ≤ (b+is.length+1+3)+is.length*(b+(is.length+1)+3) :=
        Nat.add_le_add (by omega) (ht.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by omega

def sparseScan (js:List J) (U:Finset X) (k d:ℕ) (W:ℕ→Finset X×ℕ) :=
  let test:=fun i=>let m:=W i;let q:=cheapScan src dst js U m.1 d; (q.1,m.2+q.2+1)
  let t:=hits test (List.range (k*d))
  (least t.1,t.2+t.1.card+2)

theorem sparseScan_value [Fintype J] (js:List J) (order:js.Perm (univ:Finset J).toList)
    (U:Finset X) (k d:ℕ) (W:ℕ→Finset X×ℕ) :
    (sparseScan src dst js U k d W).1=sparse src dst U k d (fun i=>(W i).1) := by
  simp only [sparseScan,hits_value,cheapScan_value src dst js order,List.toFinset_range,sparse]

theorem sparseScan_work [Fintype X] (js:List J) (U:Finset X) (k d b:ℕ) (W:ℕ→Finset X×ℕ)
    (cost:∀i<k*d,(W i).2≤b) :
    let l:=k*d
    let c:=b+js.length*(8*Fintype.card X+24)+4
    (sparseScan src dst js U k d W).2≤l*(c+l+3)+l+2 := by
  intro l c
  let test:=fun i=>let m:=W i;let q:=cheapScan src dst js U m.1 d; (q.1,m.2+q.2+1)
  have bt (i) (hi:i∈List.range l) : (test i).2≤c := by
    change (W i).2+((edgeScan src dst U (W i).1 js).2+3)+1≤_
    rw [edgeScan_work]
    have h := cost i (List.mem_range.mp hi)
    have hU:=U.card_le_univ
    have hA:=(W i).1.card_le_univ
    have hn:=Nat.mul_le_mul_left js.length (show 2*U.card+6*(W i).1.card+24≤8*Fintype.card X+24 by omega)
    dsimp [c]; omega
  have hw:=hits_work test (List.range l) c bt
  have hc:=hits_count test (List.range l)
  simp only [List.length_range] at hw hc
  exact Nat.add_le_add_right (Nat.add_le_add hw hc) 2

#print axioms cheapScan_value
#print axioms sparseScan_value
#print axioms sparseScan_work
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

end
