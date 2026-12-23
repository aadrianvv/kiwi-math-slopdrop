import KiwiLean.R412.SearchTapeArchiveFinish

/-! A single interpreter for differently sized winning records. Its type
does not depend on the serial candidate: the finitary target vertex/edge
types are read from the archive itself, not supplied by an advisor. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Routing Stretch.Cone.Run PrivateGrid
variable {n z t e f y v:ℕ}

def DiskFrame.dim (r:DiskFrame) (i:ℕ):ℕ:=(r.dimensions.map value)[i]?.getD 0
def DiskFrame.interpret (r:DiskFrame) (v:ℕ):Proposal (Fin v):=
  if h:0<r.dim 0 then r.proposal (n:=r.dim 0) (z:=r.dim 1) (f:=r.dim 2) h
  else ⟨Unit,Fin 0,fun _=>(),⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩⟩
theorem DiskFrame.Agrees.interprets {r:DiskFrame} {Z:Frame (Fin n⊕Fin z) (Fin f)} {D:Diagram (Fin y) (Fin f)}
    {u:Fin y→Fin n⊕Fin z} {m:Fin v→Fin n⊕Fin z} (F:r.Agrees Z D u m) (h:0<n):
    r.interpret v=(⟨_,_,m,Z⟩:Proposal (Fin v)):=by
  have E:r.dim 0=n:=by simp [DiskFrame.dim,F.dimensions]
  have A:r.dim 1=z:=by simp [DiskFrame.dim,F.dimensions]
  have B:r.dim 2=f:=by simp [DiskFrame.dim,F.dimensions]
  simp only [DiskFrame.interpret,E,A,B,dite_eq_left h]
  exact F.proposal h

def publishGate (i:(Fin n⊕Fin z)≃Fin t) (xs:List (Fin e)) (piece:Fin e→Fin f) (src dst:Fin f→Fin n⊕Fin z)
    (closed:Fin e→Bool) (order:Fin e→List (Fin n)×ℕ) (d:Fin n→Fin n→ℕ×ℕ) (N lim:ℕ)
    (hs ht:Fin f→Fin y×ℕ) (u:Fin y→(Fin n⊕Fin z)×ℕ) (g:Adj (Fin v)) (m:Fin v→(Fin n⊕Fin z)×ℕ)
    (extras permit crowded:Bool×ℕ):Guarded (DiskFrame×Fraction)×ℕ:=
  let z:=terminalFinish i xs piece src dst closed order d N lim ⟨fun a=>(hs a).1,fun a=>(ht a).1⟩
    (fun a=>(u a).1) g (fun a=>(m a).1)
  release (terminalTry extras permit crowded z) (fun _=>bakeRender xs piece src dst closed order d N hs ht u m)

theorem publishGate_actual (i:(Fin n⊕Fin z)≃Fin t) (xs:List (Fin e)) (piece:Fin e→Fin f) (src dst:Fin f→Fin n⊕Fin z)
    (closed:Fin e→Bool) (order:Fin e→List (Fin n)×ℕ) (d:Fin n→Fin n→ℕ×ℕ) (N lim:ℕ)
    (hs ht:Fin f→Fin y×ℕ) (u:Fin y→(Fin n⊕Fin z)×ℕ) (g:Adj (Fin v)) (m:Fin v→(Fin n⊕Fin z)×ℕ)
    (extras permit crowded:Bool×ℕ) (hn:0<n):
    let z:=terminalFinish i xs piece src dst closed order d N lim ⟨fun a=>(hs a).1,fun a=>(ht a).1⟩
      (fun a=>(u a).1) g (fun a=>(m a).1)
    (publishGate i xs piece src dst closed order d N lim hs ht u g m extras permit crowded).1.map
      (Option.map (fun p=>(p.1.interpret v,p.2.read)))=
    (terminalTry extras permit crowded z).1.map (Option.map (fun p=>
      ((⟨_,_,fun a=>(m a).1,p.1⟩:Proposal (Fin v)),p.2.read))) := by
  intro z'
  refine release_read (terminalTry extras permit crowded z')
    (fun _=>bakeRender xs piece src dst closed order d N hs ht u m)
    (fun frame=>(⟨_,_,fun x=>(m x).1,frame⟩:Proposal (Fin v))) (fun disk=>disk.interpret v) ?_
  intro out q yes
  let p:=framePathPaid xs piece src dst closed order
  let c:=frameFeePaid (z:=z) xs piece d N
  let Z:Frame (Fin n⊕Fin z) (Fin f):=⟨fun i=>(p i).1,fun g a b=>(c g a b).1⟩
  have kept:z'.1=some (out,q):=by
    unfold terminalTry at yes;split at yes
    · split at yes
      · contradiction
      exact Option.some.inj yes
    simp at yes
  have head:out=Z:=by
    change (Option.map (fun s=>(Z,s)) _)=some (out,q) at kept
    obtain ⟨a,_,same⟩:=Option.map_eq_some_iff.mp kept
    exact (congrArg Prod.fst same).symm
  have agree:=bakeRender_agrees xs piece src dst closed order d N hs ht u m
  rw [←renderedFrame_read xs piece src dst closed order d N] at agree
  exact head.symm ▸ agree.interprets hn

theorem publishGate_cost (i:(Fin n⊕Fin z)≃Fin t) (xs:List (Fin e)) (piece:Fin e→Fin f) (src dst:Fin f→Fin n⊕Fin z)
    (closed:Fin e→Bool) (order:Fin e→List (Fin n)×ℕ) (d:Fin n→Fin n→ℕ×ℕ) (N L:ℕ)
    (hs ht:Fin f→Fin y×ℕ) (u:Fin y→(Fin n⊕Fin z)×ℕ) (g:Adj (Fin v)) (m:Fin v→(Fin n⊕Fin z)×ℕ)
    (ex pe cr:Bool×ℕ) (P K B C E:ℕ)
    (hp:∀i,(order i).1.length≤P) (hk:∀i,(order i).2≤K)
    (hb:∀i j,(d i j).1≤B) (hc:∀i j,(d i j).2≤C)
    (asrc:∀g,(hs g).2≤E) (adst:∀g,(ht g).2≤E) (au:∀a,(u a).2≤E) (am:∀a,(m a).2≤E):
    let F:=examineBill t f y v L (max N B) (P+2) (ordinalPathBill n z t f P K xs.length)
      (ordinalFeeBill n z t f C xs.length) (2*(f*(P+2)))+3
    (publishGate i xs piece src dst closed order d N L hs ht u g m ex pe cr).2≤
      ex.2+pe.2+cr.2+F+4+bakeBill n z f y v xs.length P K N B C E+4:=by
  intro F
  let D:Diagram (Fin y) (Fin f):=⟨fun a=>(hs a).1,fun a=>(ht a).1⟩
  let r:=terminalFinish i xs piece src dst closed order d N L D (fun a=>(u a).1) g (fun a=>(m a).1)
  have f':r.2≤F:=terminalFinish_uniform i xs piece src dst closed order d N L D _ g _ P K B C hp hk hb hc
  have b':=(bakeRender_cost xs piece src dst closed order d N hs ht u m P K B C E hp hk hb hc asrc adst au am)
  have a:=terminalTry_work ex pe cr r
  exact (release_fee (terminalTry ex pe cr r) _).trans (Nat.add_le_add_right
    (Nat.add_le_add (a.trans (Nat.add_le_add_right (Nat.add_le_add_left f' _) 4)) b') 4)
#print axioms DiskFrame.Agrees.interprets
#print axioms publishGate_actual
#print axioms publishGate_cost
end KiwiLean.R412.BitWork
