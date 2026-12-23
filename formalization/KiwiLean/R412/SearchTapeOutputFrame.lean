import KiwiLean.R412.SearchTapeOutputRows
import KiwiLean.R412.PrintGaps

/-! The released object is a bounded hierarchy of lists of Boolean words,
with independent decoding of the source map, the host map and graph,
every named path and every edge fee.  No fields are functions. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Routing
variable {n z f v y:ℕ}

structure DiskEdge where
  xx : DiskMatrix
  xz : DiskMatrix
  zx : DiskMatrix
  zz : DiskMatrix
deriving Inhabited

def DiskEdge.atPair (a:DiskEdge) (u v:ℕ⊕ℕ):ℕ:=
  match u,v with
  | .inl i,.inl j=>a.xx.read i j
  | .inl i,.inr j=>a.xz.read i j
  | .inr i,.inl j=>a.zx.read i j
  | .inr i,.inr j=>a.zz.read i j

def writeEdge (r:(Fin n⊕Fin z)→(Fin n⊕Fin z)→ℕ×ℕ):DiskEdge×ℕ:=
  let a:=writeBlock (fun i j=>r (.inl i) (.inl j))
  let b:=writeBlock (fun i j=>r (.inl i) (.inr j))
  let c:=writeBlock (fun i j=>r (.inr i) (.inl j))
  let d:=writeBlock (fun i j=>r (.inr i) (.inr j))
  (⟨a.1,b.1,c.1,d.1⟩,a.2+b.2+c.2+d.2+5)
theorem writeEdge_read (r:(Fin n⊕Fin z)→(Fin n⊕Fin z)→ℕ×ℕ) (u v:Fin n⊕Fin z):
    (writeEdge r).1.atPair (interpretedName u) (interpretedName v)=(r u v).1:=by
  cases u <;> cases v <;>apply writeBlock_read
def edgeBill (n z B K:ℕ):=
  let c:=K+32*(B+2)^2+2
  arrayBill n (arrayBill n c)+arrayBill n (arrayBill z c)+arrayBill z (arrayBill n c)+arrayBill z (arrayBill z c)+5
theorem writeEdge_fee (r:(Fin n⊕Fin z)→(Fin n⊕Fin z)→ℕ×ℕ) (B K:ℕ) (H:∀u v,(r u v).1≤B ∧ (r u v).2≤K):
    (writeEdge r).2≤edgeBill n z B K:=by
  have a:=writeBlock_fee (fun i j=>r (.inl i) (.inl j)) B K (fun i j=>H _ _)
  have b:=writeBlock_fee (fun i j=>r (.inl i) (.inr j)) B K (fun i j=>H _ _)
  have c:=writeBlock_fee (fun i j=>r (.inr i) (.inl j)) B K (fun i j=>H _ _)
  have d:=writeBlock_fee (fun i j=>r (.inr i) (.inr j)) B K (fun i j=>H _ _)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d) 5

structure DiskFrame where
  dimensions : List Word
  paths : List (List DiskName)
  prices : List DiskEdge
  sources : List Word
  targets : List Word
  hostMap : List DiskName
  embedding : List DiskName

def writeOrdinals {x y:ℕ} (a:Fin x→Fin y×ℕ):=printArray x fun i=>writeFee ((a i).1.val,(a i).2)
theorem writeOrdinals_read {x y:ℕ} (a:Fin x→Fin y×ℕ) (u:Fin x):
    value (walkAt [] (writeOrdinals a).1 u).1=(a u).1.val:=
  (congrArg value (printArray_read [] x _ u)).trans (writeFee_read _)
theorem writeOrdinals_fee {x y:ℕ} (a:Fin x→Fin y×ℕ) (k:ℕ) (K:∀i,(a i).2≤k):
    (writeOrdinals a).2≤arrayBill x (k+32*(y+2)^2+2):=
  printArray_fee _ _ _ fun i=>writeFee_fee _ (Nat.le_of_lt (a i).1.isLt) (K i)

def diskFrame (path:Fin f→List (Fin n⊕Fin z)×ℕ) (fee:Fin f→(Fin n⊕Fin z)→(Fin n⊕Fin z)→ℕ×ℕ)
    (src dst:Fin f→Fin y×ℕ) (host:Fin y→(Fin n⊕Fin z)×ℕ) (emb:Fin v→(Fin n⊕Fin z)×ℕ):DiskFrame×ℕ:=
  let h:=gather emitSmall [n,z,f,y,v];let p:=printArray f (fun g=>writePath (path g))
  let c:=printArray f (fun g=>writeEdge (fee g));let a:=writeOrdinals src;let b:=writeOrdinals dst
  let j:=writePlace host;let m:=writePlace emb
  (⟨h.1,p.1,c.1,a.1,b.1,j.1,m.1⟩,h.2+p.2+c.2+a.2+b.2+j.2+m.2+8)

structure DiskFrame.Agrees (r:DiskFrame) (S:Frame (Fin n⊕Fin z) (Fin f)) (D:Diagram (Fin y) (Fin f))
    (u:Fin y→Fin n⊕Fin z) (m:Fin v→Fin n⊕Fin z):Prop where
  dimensions:r.dimensions.map value=[n,z,f,y,v]
  path:∀g:Fin f,(walkAt [] r.paths g).1.map DiskName.address=(S.path g).map interpretedName
  fee:∀(g:Fin f) (x y:Fin n⊕Fin z),(walkAt default r.prices g).1.atPair (interpretedName x) (interpretedName y)=S.fee g x y
  source:∀a:Fin f,value (walkAt [] r.sources a).1=(D.src a).val
  target:∀a:Fin f,value (walkAt [] r.targets a).1=(D.dst a).val
  host:∀a:Fin y,(DiskName.address (walkAt (false,[]) r.hostMap a).1)=interpretedName (u a)
  embed:∀a:Fin v,(DiskName.address (walkAt (false,[]) r.embedding a).1)=interpretedName (m a)

theorem diskFrame_reads (path:Fin f→List (Fin n⊕Fin z)×ℕ) (fee:Fin f→(Fin n⊕Fin z)→(Fin n⊕Fin z)→ℕ×ℕ)
    (src dst:Fin f→Fin y×ℕ) (host:Fin y→(Fin n⊕Fin z)×ℕ) (emb:Fin v→(Fin n⊕Fin z)×ℕ):
    (diskFrame path fee src dst host emb).1.Agrees ⟨fun g=>(path g).1,fun g x y=>(fee g x y).1⟩
      ⟨fun g=>(src g).1,fun g=>(dst g).1⟩ (fun u=>(host u).1) (fun u=>(emb u).1):=by
  refine ⟨?_,?_,?_,writeOrdinals_read src,writeOrdinals_read dst,writePlace_read host,writePlace_read emb⟩
  · simp [diskFrame,gather_rows,emitSmall_number]
  · intro g
    exact (congrArg (List.map DiskName.address) (printArray_read [] f _ g)).trans (writePath_read _)
  intro g x y
  exact (congrArg (fun a:DiskEdge=>a.atPair (interpretedName x) (interpretedName y)) (printArray_read default f _ g)).trans
    (writeEdge_read _ x y)

def diskBill (n z f y v P K B L E:ℕ):=
  1+5*(32*(n+z+f+y+v+2)^2+3)+arrayBill f (K+(1+P*(nameBill n z+3))+3)+arrayBill f (edgeBill n z B L)+
    arrayBill f (E+32*(y+2)^2+2)+arrayBill f (E+32*(y+2)^2+2)+arrayBill y (E+nameBill n z+3)+
    arrayBill v (E+nameBill n z+3)+8
theorem diskFrame_fee (path:Fin f→List (Fin n⊕Fin z)×ℕ) (fee:Fin f→(Fin n⊕Fin z)→(Fin n⊕Fin z)→ℕ×ℕ)
    (src dst:Fin f→Fin y×ℕ) (host:Fin y→(Fin n⊕Fin z)×ℕ) (emb:Fin v→(Fin n⊕Fin z)×ℕ)
    (P K B L E:ℕ) (hp:∀g,(path g).1.length≤P ∧ (path g).2≤K) (hc:∀g x y,(fee g x y).1≤B ∧ (fee g x y).2≤L)
    (hs:∀g,(src g).2≤E) (ht:∀g,(dst g).2≤E) (hh:∀u,(host u).2≤E) (hm:∀u,(emb u).2≤E):
    (diskFrame path fee src dst host emb).2≤diskBill n z f y v P K B L E:=by
  have headers (j:ℕ) (H:j∈[n,z,f,y,v]):(emitSmall j).2≤32*(n+z+f+y+v+2)^2:=by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    exact (emitSmall_work j).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rcases H with h|h|h|h|h <;>omega) _))
  have A:=gather_cost emitSmall [n,z,f,y,v] _ headers
  have B':=printArray_fee f _ (fun g=>writePath (path g)) (fun g=>writePath_fee _ (hp g).1 (hp g).2)
  have C:=printArray_fee f _ (fun g=>writeEdge (fee g)) (fun g=>writeEdge_fee _ B L (hc g))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add A B') C) (writeOrdinals_fee src E hs)) (writeOrdinals_fee dst E ht)) (writePlace_fee host E hh)) (writePlace_fee emb E hm)) 8
#print axioms diskFrame_reads
#print axioms diskFrame_fee
end KiwiLean.R412.BitWork
