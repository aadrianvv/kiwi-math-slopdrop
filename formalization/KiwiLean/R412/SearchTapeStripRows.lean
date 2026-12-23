import KiwiLean.R412.SearchTapeArray
import KiwiLean.R412.SearchTapeUpdate
import KiwiLean.R412.SearchTapeStripPeak
import KiwiLean.R412.RationalTables

/-! Materialized LP columns drive every ruler distance and colour.
The two row variants use the printed address at the actual level and
edge. A chosen owner set is computed by scanning stored sites, not
selected as an auxiliary certificate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Bump.Exact
variable {X I : Type} {n m : ℕ}

structure RailFace (X I : Type) (n m : ℕ) where
  col : RulerIndex X I n→Fin m×ℕ
  site : Fin (n+1)→X×ℕ
  root : X×ℕ
  norm : Fraction×ℕ

def RailFace.probe (p:RailFace X I n m) (y:TapeRow m) (a:RulerIndex X I n) :=
  let k:=p.col a;let v:=y.fetch k.1;(v.1,k.2+v.2+3)

def RailFace.separated (p:RailFace X I n m) (y:TapeRow m) (ε:Fraction) (i j:Fin (n+1)) :=
  let a:=p.site i;let b:=p.site j;let d:=p.probe y (.inl (a.1,b.1));let c:=leQ ε d.1
  (c.1,a.2+b.2+d.2+c.2+5)

structure RailFace.Reads (p:RailFace X I n m) (y:TapeRow m) (Q:Strip X n) : Prop where
  distance : ∀x z,y.point (p.col (.inl (x,z))).1=Q.d x z
  value : ∀i x,y.point (p.col (.inr (i,.inl x))).1=Q.value i x
  site : ∀i,(p.site i).1=Q.site i
  root : p.root.1=Q.left
  norm : p.norm.1.read=Q.norm

theorem RailFace.selected_spec (p:RailFace X I n m) (y:TapeRow m) (Q:Strip X n)
    (H:p.Reads y Q) (ok:y.ok) (ε:Fraction) (v:ε.valid) :
    let l:=(stripSelections n (p.separated y ε)).1
    l.Nodup ∧ l.toFinset=Q.chosen ε.read := by
  apply stripSelections_spec Q ε.read
  intro i j
  let c:=p.col (.inl ((p.site i).1,(p.site j).1))
  have E: (p.probe y (.inl ((p.site i).1,(p.site j).1))).1.read=Q.d (Q.site i) (Q.site j) := by
    change y.point c.1=_
    exact (H.distance ..).trans (congrArg₂ Q.d (H.site i) (H.site j))
  change (leQ ε (y.fetch c.1).1).1=true ↔ _
  change (y.fetch c.1).1.read=_ at E
  rw [leQ_read v (ok c.1).1,E]

def RailFace.betaWord (p:RailFace X I n m) (y:TapeRow m) (mass:I→Fraction×ℕ)
    (on:I→X→Bool×ℕ) (xs:List X) (labels:List I) (s ε K:Fraction) (i:Fin (n+1)) (x:X) :=
  let c:=colourWire mass on (fun a=>p.probe y (.inr (i,.inl a))) xs p.root.1 labels s ε K x
  (c.1,c.2+p.root.2+2)

theorem RailFace.betaWord_read (p:RailFace X I n m) (y:TapeRow m) (Q:Strip X n) (H:p.Reads y Q) (ok:y.ok)
    (B:Weights I X) (mass:I→Fraction×ℕ) (on:I→X→Bool×ℕ) (xs:List X) (labels:List I)
    (s ε K:Fraction) (ev:ε.valid) (kv:K.valid) (nd:labels.Nodup) (labels_ok:∀i,i∈labels ↔ i∈B.labels)
    (all:∀u,u∈xs) (M:∀i∈labels,(mass i).1.valid ∧ (mass i).1.read=B.mass i)
    (P:∀i∈labels,∀u,(on i u).1=true ↔ u∈B.points i) (i:Fin (n+1)) (x:X) :
    CertifiedTape (p.betaWord y mass on xs labels s ε K i x).1 ∧
    (p.betaWord y mass on xs labels s ε K i x).1.read=Q.beta B s.read ε.read K.read i x := by
  have E:=colourWire_read B mass on (fun a=>p.probe y (.inr (i,.inl a))) (Q.value i) xs
    p.root.1 labels s ε K x ev kv nd labels_ok all M P
    (fun z=>⟨(ok (p.col (.inr (i,.inl z))).1).1,H.value i z⟩)
  exact ⟨E.1,E.2.trans (by rw [H.root];rfl)⟩

def RailFace.direction (p:RailFace X I n m) (y:TapeRow m) (mass:I→Fraction×ℕ)
    (on:I→X→Bool×ℕ) (xs:List X) (labels:List I) (s ε K:Fraction) (x z:X) :=
  let l:=stripSelections n (p.separated y ε)
  let a:=netPeak (p.betaWord y mass on xs labels s ε K) l.1 p.norm.1 p.root.1 x z
  (a.1,l.2+p.norm.2+p.root.2+a.2+6)

def RailFace.directTotal (p:RailFace X I n m) (y:TapeRow m) (mass:I→Fraction×ℕ)
    (on:I→X→Bool×ℕ) (xs:List X) (labels:List I) (s ε K:Fraction) (x:X) :=
  let l:=stripSelections n (p.separated y ε)
  let a:=netTotal (p.betaWord y mass on xs labels s ε K) l.1 p.norm.1 p.root.1 x
  (a.1,l.2+p.norm.2+p.root.2+a.2+6)

theorem RailFace.numerics_read (p:RailFace X I n m) (y:TapeRow m) (Q:Strip X n) (H:p.Reads y Q) (ok:y.ok)
    (B:Weights I X) (mass:I→Fraction×ℕ) (on:I→X→Bool×ℕ) (xs:List X) (labels:List I)
    (s ε K:Fraction) (ev:ε.valid) (kv:K.valid) (nd:labels.Nodup) (labels_ok:∀i,i∈labels ↔ i∈B.labels)
    (all:∀u,u∈xs) (M:∀i∈labels,(mass i).1.valid ∧ (mass i).1.read=B.mass i)
    (P:∀i∈labels,∀u,(on i u).1=true ↔ u∈B.points i) (x z:X) :
    let d:=p.direction y mass on xs labels s ε K x z
    let a:=p.directTotal y mass on xs labels s ε K x
    (d.1.valid ∧ d.1.read=Q.peak B s.read ε.read K.read x z) ∧
    (a.1.valid ∧ a.1.read=Q.total B s.read ε.read K.read x) := by
  let f:=p.betaWord y mass on xs labels s ε K
  let l:=(stripSelections n (p.separated y ε)).1
  obtain ⟨N,L⟩:=p.selected_spec y Q H ok ε ev
  have F (i) (_:i∈l) (u) : (f i u).1.valid ∧ (f i u).1.read=Q.beta B s.read ε.read K.read i u := by
    have e:=p.betaWord_read y Q H ok B mass on xs labels s ε K ev kv nd labels_ok all M P i u
    exact ⟨e.1.1,e.2⟩
  have D:=netPeak_read Q B s.read ε.read K.read f l p.norm.1 x z N L H.norm F
  have A:=netTotal_spec Q B s.read ε.read K.read f l p.norm.1 x N L H.norm F
  change _ ∧ (_ ∧ (netTotal f l p.norm.1 p.root.1 x).1.read=_)
  rw [show (p.direction y mass on xs labels s ε K x z).1=(netPeak f l p.norm.1 Q.left x z).1 by
    change (netPeak f l p.norm.1 p.root.1 x z).1=_;rw [H.root],H.root]
  exact ⟨D,(certified_product ..).1,A⟩

#print axioms RailFace.selected_spec
#print axioms RailFace.numerics_read
end KiwiLean.R412.BitWork
