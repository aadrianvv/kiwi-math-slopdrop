import KiwiLean.R412.SearchTerminalTopology

/-! Uniform polynomial work bounds on arbitrary printed frames, not
just successful candidates. All path lookups, list scans and ordinal
comparisons are included. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing
variable {n f y : ℕ}

def middleBill (n P K : ℕ) := K+P*(n+1)+2
theorem middlePaid_cost (path : Fin f→List (Fin n)×ℕ) (g : Fin f) (P K : ℕ)
    (hp : ∀ i,(path i).1.length≤P) (hk : ∀ i,(path i).2≤K) :
    (middlePaid path g).1.length≤P ∧ (middlePaid path g).2≤middleBill n P K := by
  constructor
  · have H : ((path g).1.tail.dropLast).length=(path g).1.tail.length-1:=List.length_dropLast
    have J : (path g).1.tail.length=(path g).1.length-1:=List.length_tail
    change ((path g).1.tail.dropLast).length≤P
    rw [H,J];have :=hp g;omega
  · change (path g).2+(path g).1.length*(n+1)+2≤_
    unfold middleBill
    have :=hk g
    have H:=Nat.mul_le_mul_right (n+1) (hp g)
    omega

def ribbonBill (n P K : ℕ) := K+middleBill n P K+10*(P+2)^2*(n+1)
def freshBill (n P K : ℕ) := middleBill n P K+5*(P+1)*(n+1)
def disjointBill (n f P K : ℕ) := 2*middleBill n P K+5*(2*P+f+1)*(n+1)
def coverBill (n f y P K : ℕ) :=
  (1+y*(n+y+5))+(1+f*(middleBill n P K+3*(P+1)*(n+1)+3))+3

variable (path : Fin f→List (Fin n)×ℕ) (P K : ℕ)
    (hp : ∀ i,(path i).1.length≤P) (hk : ∀ i,(path i).2≤K)

include hp hk in
theorem ribbonCheck_cost (D : Diagram (Fin y) (Fin f)) (v : Fin y→Fin n) (g : Fin f) :
    (ribbonCheck path D v g).2≤ribbonBill n P K := by
  have H := (middlePaid_cost path g P K hp hk).2
  have J := hk g
  have A:=Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (Nat.add_le_add_right (hp g) 2) 2))
  change (path g).2+(middlePaid path g).2+10*((path g).1.length+2)^2*(n+1)≤_
  unfold ribbonBill;omega

include hp hk in
theorem freshCheck_cost (v : Fin y→Fin n) (g : Fin f) (x : Fin n) (u : Fin y) :
    (freshCheck path v g x u).2≤freshBill n P K := by
  obtain ⟨L,C⟩:=middlePaid_cost path g P K hp hk
  have H:=Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_left 5 (Nat.add_le_add_right L 1))
  change (middlePaid path g).2+5*((middlePaid path g).1.length+1)*(n+1)≤_
  unfold freshBill;omega

include hp hk in
theorem disjointCheck_cost (g h : Fin f) (x : Fin n) :
    (disjointCheck path g h x).2≤disjointBill n f P K := by
  obtain ⟨L,C⟩:=middlePaid_cost path g P K hp hk
  obtain ⟨L',C'⟩:=middlePaid_cost path h P K hp hk
  have A : (middlePaid path g).1.length+(middlePaid path h).1.length+f+1≤2*P+f+1:=by omega
  have H:=Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_left 5 A)
  change (middlePaid path g).2+(middlePaid path h).2+5*((middlePaid path g).1.length+(middlePaid path h).1.length+f+1)*(n+1)≤_
  unfold disjointBill;omega

include hp hk in
theorem coverCheck_cost (v : Fin y→Fin n) (x : Fin n) :
    (coverCheck path v x).2≤coverBill n f y P K := by
  let a:=fun u:Fin y=>(decide (v u=x),n+y+2)
  let b:=fun g:Fin f=>let m:=middlePaid path g;(decide (x∈m.1),m.2+3*(m.1.length+1)*(n+1))
  have A := (finiteQ_charge a (List.finRange y) (n+y+2) (fun _ _=>le_rfl)).2.1
  have B (g : Fin f) : (b g).2≤middleBill n P K+3*(P+1)*(n+1) := by
    obtain ⟨L,C⟩:=middlePaid_cost path g P K hp hk
    have H:=Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_left 3 (Nat.add_le_add_right L 1))
    change (middlePaid path g).2+3*((middlePaid path g).1.length+1)*(n+1)≤_
    omega
  have E := (finiteQ_charge b (List.finRange f) _ (fun g _=>B g)).2.1
  rw [List.length_finRange,show n+y+2+3=n+y+5 by omega] at A
  rw [List.length_finRange] at E
  change (anyQ a (List.finRange y)).2+(anyQ b (List.finRange f)).2+3≤_
  unfold coverBill;omega

def allBill (n L : ℕ) := 1+n*(L+3)

theorem everyCost {a : ℕ} (p : Fin a→Bool×ℕ) (K : ℕ) (h : ∀ i,(p i).2≤K) :
    (everyQ p (List.finRange a)).2≤allBill a K := by
  simpa only [allBill,List.length_finRange] using (finiteQ_charge p (List.finRange a) K (fun i _=>h i)).1

def topologyBill (n f y P K : ℕ) :=
  allBill y (allBill y (4*(n+y+1)))+allBill f (ribbonBill n P K)+
  allBill f (allBill n (allBill y (freshBill n P K)))+
  allBill f (allBill f (allBill n (disjointBill n f P K)))+
  allBill n (coverBill n f y P K)+8

include hp hk in
theorem terminalFixed_work (D : Diagram (Fin y) (Fin f)) (v : Fin y→Fin n) :
    (terminalFixed path D v).2≤topologyBill n f y P K := by
  have A := everyCost (fun i=>everyQ (vertexInject v i) (List.finRange y)) _ (fun i=>everyCost _ _ (fun _=>le_rfl))
  have B := everyCost (ribbonCheck path D v) _ (ribbonCheck_cost path P K hp hk D v)
  have C := everyCost (fun g=>everyQ (fun x=>everyQ (freshCheck path v g x) (List.finRange y)) (List.finRange n)) _
    (fun g=>everyCost _ _ (fun x=>everyCost _ _ (freshCheck_cost path P K hp hk v g x)))
  have E := everyCost (fun g=>everyQ (fun h=>everyQ (disjointCheck path g h) (List.finRange n)) (List.finRange f)) _
    (fun g=>everyCost _ _ (fun h=>everyCost _ _ (disjointCheck_cost path P K hp hk g h)))
  have H := everyCost (coverCheck path v) _ (coverCheck_cost path P K hp hk v)
  change (everyQ (fun i=>everyQ (vertexInject v i) (List.finRange y)) (List.finRange y)).2≤allBill y (allBill y (4*(n+y+1))) at A
  unfold terminalFixed topologyBill
  dsimp only
  omega

def feeBill (f P K L B N : ℕ) :=
  allBill f (1+P*(L+4*(B+N+1)+3)+K+3*P+2)

theorem terminalFees_work (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ)
    (N B P K L : ℕ) (hp : ∀ i,(path i).1.length≤P) (hk : ∀ i,(path i).2≤K)
    (hf : ∀ g x y,(fee g x y).1≤B) (hc : ∀ g x y,(fee g x y).2≤L) :
    (terminalFees path fee N).2≤feeBill f P K L B N := by
  let c:=L+4*(B+N+1)
  have H (g : Fin f) (p : Fin n×Fin n) : (feeCheck fee N g p).2≤c := by
    have H₁:=hf g p.1 p.2
    have H₂:=hc g p.1 p.2
    change (fee g p.1 p.2).2+4*((fee g p.1 p.2).1+N+1)≤_
    unfold c;omega
  let row (g : Fin f):=let p:=path g
                        let q:=everyQ (feeCheck fee N g) (Frame.Stored.consecutive p.1)
                        (q.1,q.2+p.2+3*p.1.length+2)
  have R (g : Fin f) : (row g).2≤1+P*(c+3)+K+3*P+2 := by
    have E:=(finiteQ_charge (feeCheck fee N g) (Frame.Stored.consecutive (path g).1) c (fun p _=>H g p)).1
    have E' := E.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Frame.Stored.consecutive_count _).trans (hp g))) 1)
    have h₁:=hk g
    have h₂:=hp g
    change (everyQ (feeCheck fee N g) (Frame.Stored.consecutive (path g).1)).2+(path g).2+3*(path g).1.length+2≤_
    omega
  exact everyCost row _ R

#print axioms terminalFees_work
#print axioms terminalFixed_work
end KiwiLean.R412.BitWork
