import KiwiLean.R412.SearchTapeCenterTable
import KiwiLean.R412.SearchTapePackBound
import KiwiLean.R412.SearchTapeMetricGuard

/-! A complete, stored random split from one batch of addressed Boolean
random words. Both partition guards read the same physical distance table;
the first threshold is closed, the full width test is open. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Shifts Shifts.Exact
variable {X:Type} {M:ℕ}

def shareRadius (M:ℕ) (u:Fraction) :=
  let n:=emitSmall (8*M);let s:=invQ (integral n.1);let p:=mulQ u s.1
  (p.1,8*M+n.2+s.2+p.2+5)

theorem shareRadius_read (M:ℕ) (u:Fraction) :
    CertifiedTape (shareRadius M u).1 ∧ (shareRadius M u).1.read=u.read/(8*M) := by
  refine ⟨certified_product ..,?_⟩
  change (mulQ _ _).1.read=_
  rw [mulQ_read,invQ_read,integral_read,emitSmall_number,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv]

def distanceTest (strict:Bool) (d:X→X→Fraction×ℕ) (cut:Fraction) (x y:X) :=
  let v:=d x y;let c:=if strict then leQ cut v.1 else leQ v.1 cut
  (if strict then !c.1 else c.1,v.2+c.2+3)

theorem distanceTest_eq (d:X→X→Fraction×ℕ) (p:Fraction) (x y:X) (P:p.valid) (V:(d x y).1.valid) :
    ((distanceTest false d p x y).1=true ↔ (d x y).1.read≤p.read) ∧
    ((distanceTest true d p x y).1=true ↔ (d x y).1.read<p.read) := by
  refine ⟨leQ_read V P,?_⟩
  change (!(leQ p (d x y).1).1)=true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr (leQ_read P V)).trans not_le

def batchDraw (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (U:Fraction) (coins:Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) :=
  let p:=shareRadius M U;let table:=voteTable p.1 xs coins d
  let name:=readName table.1 tag root
  let ans:=drawStore hm xs name (namedAt name eq) (sameAt name eq)
    (distanceTest false d p.1) (distanceTest true d U)
  (ans.1,p.2+(M+1)*(M+2)+3*M*xs.length+table.2+ans.2+6)

theorem batchDraw_read [Fintype X] [DecidableEq X] (hm:0<M) (xs:List X) (root:X)
    (all:∀x,x∈xs) (once:xs.Nodup) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (T:∀a b,(tag a b).1=true ↔ a=b)
    (U:Fraction) (coins:Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (u:Batch X M)
    (uv:U.valid) (cv:∀i x,value (coins i x).1=(u i x).val) (ok:∀x y,(d x y).1.valid) :
    (batchDraw hm xs root eq tag U coins d).1.map (fun v=>v.decode root hm eq tag)=
      draw (fun x y=>(d x y).1.read) U.read xs hm u := by
  let p:=(shareRadius M U).1; let D (x y:X):=(d x y).1.read;let q:=raw D U.read xs u
  let table:=voteTable p xs coins d;let name:=readName table.1 tag root
  have P:=shareRadius_read M U
  have N (i x) : (name i x).1=q i x := (voteTable_read p xs coins d tag root T all i x).trans
    (voted_read p xs coins d D u _ P.2 cv ok (fun _ _=>rfl) (i,x))
  exact drawStore_read hm xs root all once D U.read u name (namedAt name eq) (sameAt name eq)
    (distanceTest false d p) (distanceTest true d U) eq tag E T N
    (fun i x y=>(namedAt_correct name q eq N E i x y).1)
    (fun i x y=>(namedAt_correct name q eq N E i x y).2)
    (fun x y=>(distanceTest_eq d p x y P.1.1 (ok x y)).1.trans (by rw [P.2];rfl))
    (fun x y=>(distanceTest_eq d U x y uv (ok x y)).2)

def firstBatch (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (U:Fraction) {t:ℕ} (coins:Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) :=
  let z:=firstSuccess (fun i=>batchDraw hm xs root eq tag U (coins i) d) (List.finRange t)
  (z.1,z.2+(t+1)*(t+2)+3)

private theorem findSome_map {α β γ:Type} (f:α→Option β) (g:β→γ) (l:List α) :
    (l.findSome? f).map g=l.findSome? (fun i=>(f i).map g) := by
  induction l with | nil=>rfl | cons i l ih=>cases e:f i <;>simp [List.findSome?,e,ih]

theorem firstBatch_read [Fintype X] [DecidableEq X] (hm:0<M) (xs:List X) (root:X)
    (all:∀x,x∈xs) (once:xs.Nodup) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (T:∀a b,(tag a b).1=true ↔ a=b)
    (U:Fraction) {t:ℕ} (coins:Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ) (u:Tape X M t)
    (uv:U.valid) (cv:∀j i x,value (coins j i x).1=(u j i x).val) (ok:∀x y,(d x y).1.valid) :
    (firstBatch hm xs root eq tag U coins d).1.map (fun v=>v.decode root hm eq tag)=
      takeFirst (fun x y=>(d x y).1.read) U.read xs hm u := by
  change (firstSuccess _ _).1.map _=_
  rw [firstSuccess_result,findSome_map,takeFirst]
  apply congrArg (List.findSome? · (List.finRange t));funext j
  exact batchDraw_read hm xs root all once eq tag E T U (coins j) d (u j) uv (cv j) ok

#print axioms batchDraw_read
#print axioms firstBatch_read
end KiwiLean.R412.BitWork
