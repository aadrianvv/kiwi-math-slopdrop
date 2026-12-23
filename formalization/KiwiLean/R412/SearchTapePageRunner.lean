import KiwiLean.R412.SearchTapeReportDevice
import KiwiLean.R412.SearchTapeGuardedPaint
import KiwiLean.R412.SearchTapePageGame

/-! A physical attempt follows the three-way result on one immutable row
and one already-sliced random string. A missing metric is final, a failed
padding batch retries, and a passing batch invokes the actual submission.
No stop/continue decision is drawn independently of the preceding clock. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 160000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid Adaptive Adaptive.ExactLP
variable {X I E L A B C:Type} {m M N l t T:ℕ} {n:E→ℕ}

def chainWire (x:Guarded A×ℕ) (f:A→Guarded B×ℕ):Guarded B×ℕ:=
  match x.1 with
  | none=>(none,x.2+2)
  | some none=>(some none,x.2+2)
  | some (some a)=>let b:=f a;(b.1,x.2+b.2+4)
def mapPublic {A B:Type*} (f:A→B) (v:Guarded A):Guarded B:=v.map (Option.map f)
def chainGuard {Z:Type*} (x:Guarded A) (f:A→Guarded Z):Guarded Z:=
  x.bind (fun a=>match a with | none=>some none | some v=>f v)

theorem chainWire_read {A':Type} {B':Type*} (x:Guarded A×ℕ) (f:A→Guarded B×ℕ) (g:A'→Guarded B')
    (p:A→A') (v:B→B') (F:∀a,x.1=some (some a)→mapPublic v (f a).1=g (p a)):
    mapPublic v (chainWire x f).1=chainGuard (mapGuard p x.1) g:=by
  rcases H:x.1 with _|(_|a)
  · simp [chainWire,chainGuard,mapGuard,mapPublic,H]
  · simp [chainWire,chainGuard,mapGuard,mapPublic,H]
  · simpa only [chainWire,chainGuard,mapGuard,mapPublic,H,Option.map_some,Option.bind_some] using F a H
theorem chainWire_fee (x:Guarded A×ℕ) (f:A→Guarded B×ℕ) (K:ℕ)
    (F:∀a,x.1=some (some a)→(f a).2≤K):
    (chainWire x f).2≤x.2+K+4:=by
  cases h:x.1 with
  | none=>simp only [chainWire,h];omega
  | some u=>cases u with
    | none=>simp only [chainWire,h];omega
    | some a=>simp only [chainWire,h];exact Nat.add_le_add_right (Nat.add_le_add_left (F a h) x.2) 4

def ReportDevice.post (p:ReportDevice X I E L N m n) (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ)
    (tag:Fin M×X→Fin M×X→Bool×ℕ) (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ)
    (v:ActiveRecord (TapeStage X M) m)
    (submit:ReportStore X E→List (Fin (l+4)×SplitRows X M)→Guarded A×ℕ):Guarded A×ℕ:=
  match v.2 with
  | none=>(some none,2)
  | some s=>
    let r:=p.reportSheet M l v.1 s
    let d:=r.1.distance p.eq
    let draw:=checkedPaint hm xs root eq tag coins d
    let z:=chainWire draw (submit r.1)
    (z.1,r.2+z.2+4)

def pageAttempt (c:ClockCart X I m) (p:ReportDevice X I E L N m n) (hm:0<M) (b A':ℕ) (row:List RawLine)
    (sh:SupplySheet X E (outer m A') M N l T t)
    (send:ReportStore X E→List (Fin (l+4)×SplitRows X M)→Guarded A×ℕ):Guarded A×ℕ:=
  let gate:=c.attempt hm b A' row sh
  chainWire gate (fun v=>p.post hm c.xs c.root c.eq (c.tag M) (fun j k i x=>sh.paintWord c.eq (j,k,i,x)) v send)

theorem ReportDevice.post_fee (p:ReportDevice X I E L N m n) (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ)
    (tag:Fin M×X→Fin M×X→Bool×ℕ) (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ)
    (v:ActiveRecord (TapeStage X M) m) (submit:ReportStore X E→List (Fin (l+4)×SplitRows X M)→Guarded A×ℕ)
    (mem paint final:ℕ)
    (H:∀s,v.2=some s→let r:=p.reportSheet M l v.1 s;let z:=checkedPaint hm xs root eq tag coins (r.1.distance p.eq)
      r.2≤mem ∧ z.2≤paint ∧ ∀c,z.1=some (some c)→(submit r.1 c).2≤final):
    (p.post hm xs root eq tag coins v submit).2≤mem+(paint+final+4)+4:=by
  cases h:v.2 with
  | none=>simp only [ReportDevice.post,h];omega
  | some s=>
    let r:=p.reportSheet M l v.1 s
    let z:=checkedPaint hm xs root eq tag coins (r.1.distance p.eq)
    obtain ⟨R,P,F⟩:=H s h
    have B:=(chainWire_fee z (submit r.1) final F).trans (Nat.add_le_add_right (Nat.add_le_add_right P final) 4)
    simp only [ReportDevice.post,h]
    exact Nat.add_le_add_right (Nat.add_le_add R B) 4

#print axioms chainWire_read
#print axioms ReportDevice.post_fee
end KiwiLean.R412.BitWork
