import KiwiLean.R412.SearchTerminalExamine
import KiwiLean.R412.SearchTerminalRateCost
import KiwiLean.R412.SearchTerminalTopologyCost

/-! Polynomial bounds on the actual emitted arcs, finite graph
distance operations and final fully measured rational score. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing Routing.Frame.Stored Stretch.Cone.Run Routing.Diagram.Search
open scoped Classical
variable {n f y v : ℕ}

theorem tollRows_cost (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ)
    (P K L : ℕ) (hp : ∀ i,(path i).1.length≤P) (hk : ∀ i,(path i).2≤K)
    (hf : ∀ g x y,(fee g x y).2≤L) (gs : List (Fin f)) :
    (tollRows path fee gs).1.length≤gs.length*P ∧
    (tollRows path fee gs).2≤1+gs.length*(K+P*(L+3)+3*P+2) := by
  induction gs with
  | nil=>simp [tollRows]
  | cons g gs ih=>
    let a:=(consecutive (path g).1).map (fun q=>let c:=fee g q.1 q.2;((q.1,q.2,c.1),c.2+3))
    have Lcap : a.length≤P:=by rw [List.length_map];exact (consecutive_count _).trans (hp g)
    have S : (a.map Prod.snd).sum≤a.length*(L+3) := by
      have H : ∀ i∈a.map Prod.snd,i≤L+3 := by
        intro i hi
        obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hi
        obtain ⟨p,_hp',hpq⟩:=List.mem_map.mp hq
        subst q
        change (fee g p.1 p.2).2+3≤L+3
        exact Nat.add_le_add_right (hf g p.1 p.2) 3
      have H':=List.sum_le_length_nsmul (a.map Prod.snd) (L+3) H
      change (a.map Prod.snd).sum≤(a.map Prod.snd).length*(L+3) at H'
      simpa only [List.length_map] using H'
    have B:=S.trans (Nat.mul_le_mul_right _ Lcap)
    have hk':=(hk g);have hp':=(hp g)
    constructor
    · change (a.map Prod.fst++(tollRows path fee gs).1).length≤_
      rw [List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      have h:=ih.1;omega
    · change (path g).2+(tollRows path fee gs).2+(a.map Prod.snd).sum+3*(path g).1.length+2≤_
      rw [List.length_cons,show (gs.length+1)*(K+P*(L+3)+3*P+2)=gs.length*(K+P*(L+3)+3*P+2)+(K+P*(L+3)+3*P+2) from Nat.succ_mul ..]
      have h:=ih.2;omega

def arcBill (f P K L : ℕ) := 1+f*(K+P*(L+3)+3*P+2)+5*(f*P)+3

theorem terminalArcs_cost (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ)
    (P K L : ℕ) (hp : ∀ i,(path i).1.length≤P) (hk : ∀ i,(path i).2≤K)
    (hf : ∀ g x y,(fee g x y).2≤L) :
    (terminalArcs path fee).1.length≤2*(f*P) ∧ (terminalArcs path fee).2≤arcBill f P K L := by
  have H:=tollRows_cost path fee P K L hp hk hf (List.finRange f)
  rw [List.length_finRange] at H
  obtain ⟨A,B⟩:=H
  unfold terminalArcs arcBill
  simp only [List.length_append,List.length_map]
  omega

theorem priceCell_bound (es : List (Toll (Fin n))) (N : ℕ) (x y : Fin n) :
    (priceCell es (List.finRange n) N n x y).1≤n*N := by
  unfold priceCell;dsimp only;split <;> omega

theorem rank_bound (g : Adj (Fin v)) (x y : Fin v) : rank g x y≤v := by
  unfold rank least
  split
  · next h=>
    have H:=Finset.mem_filter.mp (Finset.min'_mem _ h)
    have G:=Finset.mem_range.mp H.1
    exact Nat.le_of_lt_succ (G.trans_le (by rw [Fintype.card_fin]))
  · omega

def rateSourceBill (v : ℕ) := (v+1)*BFSWork.hitUnit v v+(v+1)+1
def rateTargetBill (n N a : ℕ) := 2+n*tableStep n a N n+(1+4*((n+1)*(n*N+1)))+5

theorem physicalRate_work (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ)
    (g : Adj (Fin v)) (m : Fin v→Fin n) (N : ℕ) :
    let a:=(terminalArcs path fee).1.length
    let B:=max v (n*N)
    let K:=max (rateSourceBill v) (rateTargetBill n N a)
    (terminalRate (BFSWork.distance g (List.finRange v))
      (priceCell (terminalArcs path fee).1 (List.finRange n) N n) m
      ((List.finRange v) ×ˢ (List.finRange v))).2≤2+v*v*rateStepBill n v B K := by
  dsimp only
  let src:=BFSWork.distance g (List.finRange v)
  let es:=(terminalArcs path fee).1
  let dst:=priceCell es (List.finRange n) N n
  let B:=max v (n*N)
  let K:=max (rateSourceBill v) (rateTargetBill n N es.length)
  have hs (x y : Fin v) : (src x y).1≤B:=by
    rw [show (src x y).1=rank g x y from BFSWork.distance_value g _ (fun i=>by simp) x y]
    exact (rank_bound g x y).trans (le_max_left ..)
  have hd (x y : Fin n) : (dst x y).1≤B:=(priceCell_bound es N x y).trans (le_max_right ..)
  have cs (x y : Fin v) : (src x y).2≤K:=by
    have H:=BFSWork.distance_work g (List.finRange v) x y
    simp only [Fintype.card_fin,List.length_finRange] at H
    exact H.trans (le_max_left ..)
  have cd (x y : Fin n) : (dst x y).2≤K:=by
    have H:=priceCell_work es (List.finRange n) N n x y
    simp only [List.length_finRange] at H
    exact H.trans (le_max_right ..)
  have R:=(terminalRate_work src dst m B K hs hd cs cd ((List.finRange v) ×ˢ (List.finRange v))).2
  simpa only [List.length_product,List.length_finRange] using R

def examineBill (n f y v N B P K L A : ℕ) :=
  topologyBill n f y P K+feeBill f P K L B N+arcBill f P K L+
  (2+v*v*rateStepBill n v (max v (n*N)) (max (rateSourceBill v) (rateTargetBill n N A)))+3

theorem terminalExamine_work (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ)
    (D : Diagram (Fin y) (Fin f)) (u : Fin y→Fin n) (g : Adj (Fin v)) (m : Fin v→Fin n)
    (N B P K L : ℕ) (hp : ∀ i,(path i).1.length≤P) (hk : ∀ i,(path i).2≤K)
    (hf : ∀ g x y,(fee g x y).1≤B) (hc : ∀ g x y,(fee g x y).2≤L) :
    (terminalExamine path fee D u g m N).2≤examineBill n f y v N B P K L (terminalArcs path fee).1.length := by
  have F:=terminalFixed_work path P K hp hk D u
  have G:=terminalFees_work path fee N B P K L hp hk hf hc
  have A:=(terminalArcs_cost path fee P K L hp hk hc).2
  have R:=physicalRate_work path fee g m N
  unfold terminalExamine examineBill
  dsimp only
  split
  · dsimp only
    omega
  · omega

#print axioms terminalExamine_work
#print axioms terminalArcs_cost
#print axioms physicalRate_work
end KiwiLean.R412.BitWork
