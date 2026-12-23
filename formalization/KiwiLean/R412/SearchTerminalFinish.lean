import KiwiLean.R412.SearchTerminalExamineBridge
import KiwiLean.R412.SearchTerminalTry
import KiwiLean.R412.PriceSubmit

/-! Final measured attempt preserving the actual submitted frame,
including retry, rejected guess, and scored success. The verifier
uses the measured ordinal copy but returns original source labels. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact PrivateGrid Adaptive Bump.Exact
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions
variable {n z t e f y v a b M N m l k : ℕ} {I L : Type} {q : Fin e→ℕ}

def terminalFinish (i : (Fin n⊕Fin z)≃Fin t)
    (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (closed : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (d : Fin n→Fin n→ℕ×ℕ) (N limit : ℕ)
    (D : Diagram (Fin y) (Fin f)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin v)) (m : Fin v→Fin n⊕Fin z) :
    Option (Frame (Fin n⊕Fin z) (Fin f)×Fraction)×ℕ :=
  let p:=framePathPaid xs piece src dst closed order
  let c:=frameFeePaid xs piece d N
  let Z : Frame (Fin n⊕Fin z) (Fin f):=⟨fun g=>(p g).1,fun g x y=>(c g x y).1⟩
  let r:=terminalExamine (ordinalPaths i p) (ordinalFees i c) D (i∘u) g (i∘m) limit
  (r.1.map (fun q=>(Z,q)),r.2+3)

theorem terminalFinish_read (i : (Fin n⊕Fin z)≃Fin t)
    (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (closed : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (d : Fin n→Fin n→ℕ×ℕ) (N limit : ℕ)
    (D : Diagram (Fin y) (Fin f)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin v)) (m : Fin v→Fin n⊕Fin z) :
    (terminalFinish i xs piece src dst closed order d N limit D u g m).1.map
      (fun p=>(p.1,p.2.read))=
      let Z:=Frame.render xs piece src dst closed (fun a b=>(d a b).1) N (fun i=>(order i).1)
      (Z.verify D u g m limit).map (fun q=>(Z,q)) := by
  let Z:=Frame.render xs piece src dst closed (fun a b=>(d a b).1) N (fun i=>(order i).1)
  unfold terminalFinish
  dsimp only
  rw [renderedFrame_read xs piece src dst closed order d N]
  have H:=terminalRenderedExamine_read i xs piece src dst closed order d N limit D u g m
  rw [←H]
  simp [Option.map_map,Function.comp_def]

/-- With the literal measured order from the original Accepted report,
the guarded branch has exactly the original submit/finish outcome. -/
theorem terminalTryFinish_read (i : (Fin n⊕Fin z)≃Fin t)
    (J : Blueprint (Fin n) (Fin e) (Fin b) (Fin f) (Fin z))
    (W : Menu (Fin n) I (Fin e) (Fin a))
    (B : Tables (Fin n) I L (Fin e) N m q)
    (aux : Finset (Fin n)) (s : Report (Fin n) (Fin e) M m)
    (c : Paint (Fin n) l M) (σ : Slots (Fin n) (Fin e) l M→Fin k)
    (D : Diagram (Fin y) (Fin f)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin v)) (mt : Fin v→Fin n⊕Fin z)
    (extras permit crowded : Bool×ℕ) (order : Fin e→List (Fin n)×ℕ) (d : Fin n→Fin n→ℕ×ℕ)
    (he : extras.1=true ↔ W.extras=aux.card)
    (hp : permit.1=(W.bins B aux s l).permit l M k)
    (hc : crowded.1=(W.bins B aux s l).crowded c σ)
    (ho : ∀ i,(order i).1=J.orders W B ⟨s,c,σ⟩ i)
    (hd : ∀ x y,(d x y).1=J.d x y) :
    (terminalTry extras permit crowded
        (terminalFinish i J.edges J.piece J.src J.dst J.closed order d J.size n D u g mt)).1.map
        (Option.map (fun p=>(p.1,p.2.read))) =
      (W.tryGrid B aux s c σ).map (fun r=>r.bind (J.examine W B D u g mt)) := by
  apply terminalTry_read W B aux s c σ extras permit crowded _ _ _ he hp hc
  rw [terminalFinish_read]
  simp only [Blueprint.examine,Blueprint.result,ho,hd,Fintype.card_fin]

#print axioms terminalFinish_read
#print axioms terminalTryFinish_read
end KiwiLean.R412.BitWork
