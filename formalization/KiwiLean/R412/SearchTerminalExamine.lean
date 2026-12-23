import KiwiLean.R412.SearchTerminalTopology
import KiwiLean.R412.SearchTerminalRate

/-! Exact final rejection/score program on the literal printed frame.
Topology and positivity are checked before shortest-path pricing, so
invalid candidates cannot exploit the bounded-cost Bellman assumptions. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing Routing.Frame.Stored Stretch.Cone.Run Routing.Diagram.Search
variable {n f y v : ℕ}

def frameFromReads (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ) :
    Frame (Fin n) (Fin f) := ⟨fun g=>(path g).1,fun g x y=>(fee g x y).1⟩

def tollRows (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ) :
    List (Fin f)→List (Toll (Fin n))×ℕ
  | []=>([],1)
  | g::gs=>
    let p:=path g
    let r:=tollRows path fee gs
    let a:=(consecutive p.1).map (fun q=>let c:=fee g q.1 q.2;((q.1,q.2,c.1),c.2+3))
    (a.map Prod.fst++r.1,p.2+r.2+(a.map Prod.snd).sum+3*p.1.length+2)

theorem tollRows_read (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ)
    (gs : List (Fin f)) : (tollRows path fee gs).1=direct (frameFromReads path fee) gs := by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>simp [tollRows,direct,frameFromReads,List.map_map,Function.comp_def,ih]

def terminalArcs (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ) :=
  let p:=tollRows path fee (List.finRange f)
  (p.1++p.1.map (fun x=>(x.2.1,x.1,x.2.2)),p.2+5*p.1.length+3)

theorem terminalArcs_read (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ) :
    (terminalArcs path fee).1=arcs (frameFromReads path fee) (List.finRange f) := by
  simp only [terminalArcs,arcs,tollRows_read]

def terminalExamine (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ)
    (D : Diagram (Fin y) (Fin f)) (u : Fin y→Fin n) (g : Adj (Fin v)) (m : Fin v→Fin n) (N : ℕ) :
    Option Fraction×ℕ :=
  let a:=terminalFixed path D u
  let b:=terminalFees path fee N
  if a.1&&b.1 then
    let es:=terminalArcs path fee
    let t:=terminalRate (BFSWork.distance g (List.finRange v))
      (priceCell es.1 (List.finRange n) N n) m ((List.finRange v) ×ˢ (List.finRange v))
    (if t.1.1 then some t.1.2 else none,a.2+b.2+es.2+t.2+3)
  else (none,a.2+b.2+2)

theorem terminalExamine_read (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ)
    (D : Diagram (Fin y) (Fin f)) (u : Fin y→Fin n) (g : Adj (Fin v)) (m : Fin v→Fin n) (N : ℕ) :
    (terminalExamine path fee D u g m N).1.map Fraction.read=(frameFromReads path fee).verify D u g m N := by
  let Z:=frameFromReads path fee
  have H : (terminalFixed path D u).1=Z.fixed D u:=terminalFixed_read path _ D u
  have K : (terminalFees path fee N).1=Z.goodFees N:=terminalFees_read ..
  unfold terminalExamine Frame.verify
  dsimp only
  rw [H,K]
  split
  · next h=>
    have HH : Z.fixed D u=true ∧ Z.goodFees N=true := by simpa only [Bool.and_eq_true] using h
    have hfees : Z.Fees N:=(Z.goodFees_iff N).mp HH.2
    have HJ:=judge_exact Z g m (List.finRange f) (List.finRange n) (List.finRange v) N
      (fun i=>by simp) (fun i=>by simp) (fun i=>by simp) hfees
    have HR:=terminalRate_read (BFSWork.distance g (List.finRange v))
      (priceCell (terminalArcs path fee).1 (List.finRange n) N n) m ((List.finRange v) ×ˢ (List.finRange v))
    rw [terminalArcs_read] at HR
    -- At Fin n the target cardinal is exactly n.
    unfold judgePairs at HJ
    simp only [Fintype.card_fin] at HJ
    rw [terminalArcs_read]
    rw [HR.2.1,HJ.1]
    change (Option.map Fraction.read (if Z.dominates g m then some _ else none))=(if Z.fixed D u&&Z.goodFees N&&Z.dominates g m then some (Z.measure g m) else none)
    rw [h,Bool.true_and]
    split
    · simp only [Option.map_some,Option.some.injEq];exact HR.2.2.trans HJ.2
    · rfl
  · next h=>
    have hfalse : (Z.fixed D u&&Z.goodFees N)=false:=by cases e:(Z.fixed D u&&Z.goodFees N) <;> simp_all
    change none=(if Z.fixed D u&&Z.goodFees N&&Z.dominates g m then some (Z.measure g m) else none)
    rw [hfalse];rfl

#print axioms terminalExamine_read
end KiwiLean.R412.BitWork
