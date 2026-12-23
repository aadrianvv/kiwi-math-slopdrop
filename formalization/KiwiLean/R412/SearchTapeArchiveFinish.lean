import KiwiLean.R412.SearchTapeOutputRead
import KiwiLean.R412.SearchTerminalFinishUniform

/-! Serialize an actual verified geometric proposal to finite bit arrays.
The output retains the exact rational certainty score, name of each source
and host vertex, all fee entries, dimensions and paths. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
namespace KiwiLean.R412.BitWork
open Routing Stretch.Cone.Run PrivateGrid
variable {n z t e f y v:ℕ}

def bakeRender (xs:List (Fin e)) (piece:Fin e→Fin f) (src dst:Fin f→Fin n⊕Fin z)
    (closed:Fin e→Bool) (order:Fin e→List (Fin n)×ℕ) (d:Fin n→Fin n→ℕ×ℕ) (N:ℕ)
    (firstV to':Fin f→Fin y×ℕ) (host:Fin y→(Fin n⊕Fin z)×ℕ) (embed:Fin v→(Fin n⊕Fin z)×ℕ):=
  diskFrame (framePathPaid xs piece src dst closed order) (frameFeePaid xs piece d N) firstV to' host embed

theorem bakeRender_agrees (xs:List (Fin e)) (piece:Fin e→Fin f) (src dst:Fin f→Fin n⊕Fin z)
    (closed:Fin e→Bool) (order:Fin e→List (Fin n)×ℕ) (d:Fin n→Fin n→ℕ×ℕ) (N:ℕ)
    (firstV to':Fin f→Fin y×ℕ) (host:Fin y→(Fin n⊕Fin z)×ℕ) (embed:Fin v→(Fin n⊕Fin z)×ℕ):
    (bakeRender xs piece src dst closed order d N firstV to' host embed).1.Agrees
      (Frame.render xs piece src dst closed (fun x y=>(d x y).1) N (fun i=>(order i).1))
      ⟨fun i=>(firstV i).1,fun i=>(to' i).1⟩ (fun u=>(host u).1) (fun u=>(embed u).1):=by
  have H:=diskFrame_reads (framePathPaid xs piece src dst closed order) (frameFeePaid xs piece d N) firstV to' host embed
  rw [renderedFrame_read xs piece src dst closed order d N] at H;exact H

def bakeBill (n z f y v q P K N B L E:ℕ):=
  diskBill n z f y v (P+2) (1+q*(f+2)+K+(P+1)*(n+z+1)+4) (max N B) (1+q*(f+2)+L+3) E
theorem bakeRender_cost (xs:List (Fin e)) (piece:Fin e→Fin f) (src dst:Fin f→Fin n⊕Fin z)
    (closed:Fin e→Bool) (order:Fin e→List (Fin n)×ℕ) (d:Fin n→Fin n→ℕ×ℕ) (N:ℕ)
    (firstV to':Fin f→Fin y×ℕ) (host:Fin y→(Fin n⊕Fin z)×ℕ) (embed:Fin v→(Fin n⊕Fin z)×ℕ)
    (P K B L E:ℕ) (hp:∀i,(order i).1.length≤P) (hk:∀i,(order i).2≤K)
    (hb:∀i j,(d i j).1≤B) (hl:∀i j,(d i j).2≤L)
    (hs:∀g,(firstV g).2≤E) (ht:∀g,(to' g).2≤E) (hh:∀u,(host u).2≤E) (hm:∀u,(embed u).2≤E):
    (bakeRender xs piece src dst closed order d N firstV to' host embed).2≤bakeBill n z f y v xs.length P K N B L E:=by
  apply diskFrame_fee _ _ _ _ _ _ _ _ _ _ _ (fun g=>framePathPaid_work xs piece src dst closed order g P K hp hk) _ hs ht hh hm
  intro g a b
  refine ⟨?_,frameFeePaid_work xs piece d N L g a b hl⟩
  unfold frameFeePaid;dsimp only;split
  · exact le_max_left ..
  · cases a <;> cases b <;>first|exact (hb _ _).trans (le_max_right ..)|exact le_max_left ..

def release {α:Type} (offer:Guarded (α×Fraction)×ℕ) (build:Unit→DiskFrame×ℕ):Guarded (DiskFrame×Fraction)×ℕ:=
  match offer.1 with
  | none=>(none,offer.2+2)
  | some none=>(some none,offer.2+2)
  | some (some p)=>let r:=build ();(some (some (r.1,p.2)),offer.2+r.2+4)

theorem release_fee {α:Type} (offer:Guarded (α×Fraction)×ℕ) (build:Unit→DiskFrame×ℕ):
    (release offer build).2≤offer.2+(build ()).2+4:=by unfold release;split <;>dsimp only <;>omega

theorem release_read {α:Type} {β:Type*} (offer:Guarded (α×Fraction)×ℕ) (build:Unit→DiskFrame×ℕ)
    (readA:α→β) (readDisk:DiskFrame→β) (ok:∀a q,offer.1=some (some (a,q))→ readDisk (build ()).1=readA a):
    (release offer build).1.map (Option.map (fun p=>(readDisk p.1,p.2.read)))=
      offer.1.map (Option.map (fun p=>(readA p.1,p.2.read))) := by
  rcases H:offer.1 with _|(_|⟨a,q⟩)
  · simp [release,H]
  · simp [release,H]
  · simp [release,H,ok a q H]

#print axioms bakeRender_agrees
#print axioms bakeRender_cost
#print axioms release_read
end KiwiLean.R412.BitWork
