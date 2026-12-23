import KiwiLean.R412.SearchTapeBreakpoints
import KiwiLean.R412.SearchFinsetWire
import KiwiLean.R412.SearchTapeFiniteTests
import KiwiLean.R412.RationalPatch

/-! A patch uses only real, precomputed row lookups. Its fences are
constructed anew by filtering the actual vertex list; the old metric is
the stored preceding stage, never a recursive replay of an old layer. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact
variable {X:Type}

structure PatchPorts (X:Type) where
  eq:X→X→Bool×ℕ
  carrier:X→Bool×ℕ
  region:X→Bool×ℕ
  blocked:X→Bool×ℕ
  colour:X→X×ℕ
  metric:X→X→Fraction×ℕ
  old:X→X→Fraction×ℕ
  profile:X→X→Fraction×ℕ

structure PatchPorts.Reads (p:PatchPorts X) (Q:Table X) : Prop where
  eq:∀x y,(p.eq x y).1=true ↔ x=y
  carrier:∀x,(p.carrier x).1=true ↔ x∈Q.carrier
  region:∀x,(p.region x).1=true ↔ x∈Q.region
  blocked:∀x,(p.blocked x).1=true ↔ x∈Q.blocked
  colour:∀x,(p.colour x).1=Q.color x
  metric:∀x y,(p.metric x y).1.valid ∧ (p.metric x y).1.read=Q.metric x y
  old:∀x y,(p.old x y).1.valid ∧ (p.old x y).1.read=Q.previous x y
  profile:∀x y,(p.profile x y).1.valid ∧ (p.profile x y).1.read=Q.profile x y

def criterion (q r:Bool×ℕ) := (q.1&&r.1,q.2+r.2+3)
def negateTest (q:Bool×ℕ) := (!q.1,q.2+2)
def PatchPorts.inner (p:PatchPorts X) (x:X) := criterion (p.carrier x) (p.region x)
def PatchPorts.fence (p:PatchPorts X) (j x:X) :=
  let v:=p.colour x;let e:=p.eq v.1 j;let b:=p.blocked x
  criterion (p.inner x) (!e.1||b.1,v.2+e.2+b.2+3)

theorem PatchPorts.inner_true [DecidableEq X] (p:PatchPorts X) (Q:Table X) (H:p.Reads Q) (x:X) :
    (p.inner x).1=true ↔ x∈Q.inside := by
  simp only [PatchPorts.inner,criterion,Bool.and_eq_true,H.carrier,H.region,Table.inside,Finset.mem_inter]

theorem PatchPorts.fence_true [DecidableEq X] (p:PatchPorts X) (Q:Table X) (H:p.Reads Q) (j x:X) :
    (p.fence j x).1=true ↔ x∈Q.fence j := by
  simp only [PatchPorts.fence,criterion,Bool.and_eq_true,p.inner_true Q H,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,H.colour,H.blocked,Table.fence,Finset.mem_filter]
  exact and_congr_right (fun _=>or_congr_left (not_congr (H.eq (Q.color x) j)))

def screenedWall (xs:List X) (where_:X→Bool×ℕ) (f:X→Fraction×ℕ) (cap:Fraction) :=
  let s:=filterWire where_ xs;let z:=wallWire f cap s.1;(z.1,s.2+z.2+3)

theorem screenedWall_read (xs:List X) (all:∀x,x∈xs) (where_:X→Bool×ℕ) (S:Finset X)
    (test:∀x,(where_ x).1=true ↔ x∈S) (d:X→X→ℚ) (x:X) (f:X→Fraction×ℕ)
    (D:∀u,(f u).1.valid ∧ (f u).1.read=d x u) (cap:Fraction) (C:cap.valid) :
    (screenedWall xs where_ f cap).1.valid ∧ (screenedWall xs where_ f cap).1.read=wallQ d S cap.read x := by
  let v:=(filterWire where_ xs).1
  have P (u:X):u∈v ↔ u∈S := by
    rw [show v=xs.filter (fun z=>(where_ z).1) from filterWire_eq ..,List.mem_filter,test,and_iff_right (all u)]
  let ext:=extreme false (fun _=>(cap,1)) f v
  have FV:ext.1.valid:=extreme_holds false _ _ _ Fraction.valid C (fun u _=>⟨(D u).1,(D u).1⟩)
  have V:=(lowQ_read C FV).2
  have W:(lowQ cap ext.1).1.valid:=V.elim (fun h=>h.symm ▸ C) (fun h=>h.symm ▸ FV)
  exact ⟨W,wallWire_read x f d cap C v P (fun z _=>(D z).1) (fun z=>(D z).2)⟩

def PatchPorts.rawClock (p:PatchPorts X) (xs:List X) (θ:Fraction) (j x:X) :=
  screenedWall xs (p.fence j) (p.metric x) θ

def PatchPorts.ownClock (p:PatchPorts X) (xs:List X) (θ:Fraction) (x:X) :=
  let j:=p.colour x;let z:=p.rawClock xs θ j.1 x;(z.1,j.2+z.2+3)

theorem PatchPorts.rawClock_read [DecidableEq X] (p:PatchPorts X) (Q:Table X) (H:p.Reads Q)
    (xs:List X) (all:∀x,x∈xs) (θ:Fraction) (v:θ.valid) (j x:X) :
    (p.rawClock xs θ j x).1.valid ∧ (p.rawClock xs θ j x).1.read=Q.raw θ.read j x :=
  screenedWall_read xs all (p.fence j) (Q.fence j) (p.fence_true Q H j) Q.metric x (p.metric x) (H.metric x) θ v

theorem PatchPorts.ownClock_read [DecidableEq X] (p:PatchPorts X) (Q:Table X) (H:p.Reads Q)
    (xs:List X) (all:∀x,x∈xs) (θ:Fraction) (v:θ.valid) (x:X) :
    (p.ownClock xs θ x).1.valid ∧ (p.ownClock xs θ x).1.read=Q.own θ.read x := by
  have E:=p.rawClock_read Q H xs all θ v (p.colour x).1 x
  exact ⟨E.1,E.2.trans (congrArg (fun j=>Q.raw θ.read j x) (H.colour x))⟩

#print axioms screenedWall_read
#print axioms PatchPorts.rawClock_read
#print axioms PatchPorts.ownClock_read
end KiwiLean.R412.BitWork
