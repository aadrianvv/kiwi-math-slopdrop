import KiwiLean.R412.SearchTerminalBalls
import KiwiLean.R412.SearchPriceEdges

/-! Explicit all-row topology and fee checks for arbitrary printed paths.
Finite identities are bounded vertex/edge ordinals, and lists are
charged at their actual lengths, even when the frame is rejected. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing
variable {n f y : ℕ}

def middlePaid (path : Fin f→List (Fin n)×ℕ) (g : Fin f) : List (Fin n)×ℕ :=
  let p:=path g
  (p.1.tail.dropLast,p.2+p.1.length*(n+1)+2)

def vertexInject (v : Fin y→Fin n) (i j : Fin y) : Bool×ℕ :=
  (decide (v i=v j → i=j),4*(n+y+1))

def ribbonCheck (path : Fin f→List (Fin n)×ℕ) (D : Diagram (Fin y) (Fin f))
    (v : Fin y→Fin n) (g : Fin f) : Bool×ℕ :=
  let p:=path g
  let m:=middlePaid path g
  (decide (v (D.src g)::(m.1++[v (D.dst g)])=p.1 ∧ m.1.Nodup),
   p.2+m.2+10*(p.1.length+2)^2*(n+1))

def freshCheck (path : Fin f→List (Fin n)×ℕ) (v : Fin y→Fin n) (g : Fin f)
    (x : Fin n) (u : Fin y) : Bool×ℕ :=
  let m:=middlePaid path g
  (decide (x∈m.1→v u≠x),m.2+5*(m.1.length+1)*(n+1))

def disjointCheck (path : Fin f→List (Fin n)×ℕ) (g h : Fin f) (x : Fin n) : Bool×ℕ :=
  let a:=middlePaid path g
  let b:=middlePaid path h
  (decide (x∈a.1→x∈b.1→ g = h),a.2+b.2+5*(a.1.length+b.1.length+f+1)*(n+1))

def coverCheck (path : Fin f→List (Fin n)×ℕ) (v : Fin y→Fin n) (x : Fin n) : Bool×ℕ :=
  let a:=anyQ (fun u:Fin y=>(decide (v u=x),n+y+2)) (List.finRange y)
  let b:=anyQ (fun g=>let m:=middlePaid path g;(decide (x∈m.1),m.2+3*(m.1.length+1)*(n+1))) (List.finRange f)
  (a.1||b.1,a.2+b.2+3)

def terminalFixed (path : Fin f→List (Fin n)×ℕ) (D : Diagram (Fin y) (Fin f))
    (v : Fin y→Fin n) : Bool×ℕ :=
  let A:=everyQ (fun i=>everyQ (vertexInject v i) (List.finRange y)) (List.finRange y)
  let B:=everyQ (ribbonCheck path D v) (List.finRange f)
  let C:=everyQ (fun g=>everyQ (fun x=>everyQ (freshCheck path v g x) (List.finRange y)) (List.finRange n)) (List.finRange f)
  let E:=everyQ (fun g=>everyQ (fun h=>everyQ (disjointCheck path g h) (List.finRange n)) (List.finRange f)) (List.finRange f)
  let H:=everyQ (coverCheck path v) (List.finRange n)
  (A.1&&B.1&&C.1&&E.1&&H.1,A.2+B.2+C.2+E.2+H.2+8)

private theorem fixed_def {X F Y : Type} [Fintype F] [Fintype Y] [Fintype X]
    [DecidableEq X] [DecidableEq Y] [DecidableEq F] (Z : Frame X F) (D : Diagram Y F) (v : Y→X) :
    Z.fixed D v=true ↔
      ((∀ x y,v x=v y→x=y) ∧ (∀ g,v (D.src g)::(Z.middle g++[v (D.dst g)])=Z.path g) ∧
        (∀ g,(Z.middle g).Nodup) ∧ (∀ g x,x∈Z.middle g→∀ u,v u≠x) ∧
        (∀ g h x,x∈Z.middle g→x∈Z.middle h→ g = h) ∧
        ∀ x,(∃u,v u=x)∨∃g,x∈Z.middle g) := by
  exact decide_eq_true_iff

theorem terminalFixed_read (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ)
    (D : Diagram (Fin y) (Fin f)) (v : Fin y→Fin n) :
    (terminalFixed path D v).1=(Frame.mk (fun g=>(path g).1) fee).fixed D v := by
  apply Bool.eq_iff_iff.mpr
  rw [fixed_def]
  unfold terminalFixed
  simp only [Bool.and_eq_true,everyQ_true,List.mem_finRange,true_implies,vertexInject,
    ribbonCheck,freshCheck,disjointCheck,coverCheck,anyQ_true,true_and,Bool.or_eq_true,
    decide_eq_true_eq]
  simp only [middlePaid,Frame.middle]
  constructor
  · intro H
    exact ⟨H.1.1.1.1,fun g=>(H.1.1.1.2 g).1,fun g=>(H.1.1.1.2 g).2,
      fun g x h u=>H.1.1.2 g x u h,H.1.2,H.2⟩
  · rintro ⟨A,B,C,E,H,I⟩
    exact ⟨⟨⟨⟨A,fun g=>⟨B g,C g⟩⟩,fun g x u h=>E g x h u⟩,H⟩,I⟩

def feeCheck (fee : Fin f→Fin n→Fin n→ℕ×ℕ) (N : ℕ) (g : Fin f) (p : Fin n×Fin n) : Bool×ℕ :=
  let a:=fee g p.1 p.2
  (decide (0<a.1 ∧ a.1≤N),a.2+4*(a.1+N+1))

def terminalFees (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ) (N : ℕ) : Bool×ℕ :=
  everyQ (fun g=>let p:=path g
                 let q:=everyQ (feeCheck fee N g) (Frame.Stored.consecutive p.1)
                 (q.1,q.2+p.2+3*p.1.length+2)) (List.finRange f)

theorem terminalFees_read (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ) (N : ℕ) :
    (terminalFees path fee N).1=(Frame.mk (fun g=>(path g).1) (fun g x y=>(fee g x y).1)).goodFees N := by
  apply Bool.eq_iff_iff.mpr
  rw [Frame.goodFees_iff]
  unfold terminalFees Frame.Fees Frame.net Routing.Positive
  simp only [everyQ_true,List.mem_finRange,true_implies,feeCheck,decide_eq_true_eq]
  constructor
  · intro H
    constructor <;> rintro x y c ⟨g,hg,rfl⟩
    · exact (H g (x,y) ((Frame.Stored.consecutive_iff _ _ _).mpr hg)).1
    · exact (H g (x,y) ((Frame.Stored.consecutive_iff _ _ _).mpr hg)).2
  · rintro ⟨H,K⟩ g ⟨x,y⟩ h
    exact ⟨H ⟨g,(Frame.Stored.consecutive_iff _ _ _).mp h,rfl⟩,K ⟨g,(Frame.Stored.consecutive_iff _ _ _).mp h,rfl⟩⟩

#print axioms terminalFixed_read
#print axioms terminalFees_read
end KiwiLean.R412.BitWork
