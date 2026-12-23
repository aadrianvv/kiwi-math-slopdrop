import KiwiLean.R412.SearchTapeProbeTrace
import KiwiLean.R412.SearchTapeProbeRow
import KiwiLean.R412.ClockKernel

/-! The adaptive separating scan uses the actual ancestor recovered from
the saved tower at each level, preserving both the selected labeled walks
and their repeated physical LP column addresses. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Adaptive Bump Bump.Exact Clock.ExactClock
variable {X:Type} [Fintype X] [DecidableEq X] {m M N:ℕ}

def probePaths (eq:X→X→Bool×ℕ) (base:ℕ→X→X→Fin m×ℕ)
    (extra:ℕ→ℕ→X→X→X→Fin m×ℕ) (center:ℕ→X×ℕ) (v:TapeRow m) (xs:List X) (x:X) (k:ℕ) :=
  let a:=center k;let p:=traceWord eq (makeLinks base extra center k) (base k) v xs x a.1
  (p.1,a.2+p.2+3)

def probeFrom (eq:X→X→Bool×ℕ) (base:ℕ→X→X→Fin m×ℕ) (extra:ℕ→ℕ→X→X→X→Fin m×ℕ)
    (center:ℕ→X×ℕ) (v:TapeRow m) (xs:List X) (j:Fin (N+1)) (x:X) :=
  let a:=center j;let k:=base j x a.1
  let l:=tracedBundle (probePaths eq base extra center v xs x) j
  let c:=pathTotal v l.1;let s:=addQ c.1 (bitsOf (1/8));let t:=v.fetch k.1
  let z:=leQ t.1 s.1
  if z.1 then (none,a.2+k.2+l.2+c.2+s.2+t.2+z.2+8)
  else let u:=rowWord k.1 l.1;(some u.1,a.2+k.2+l.2+c.2+s.2+t.2+z.2+u.2+9)

def witnessed (d:Coordinates X m) (xs:List X) (v:Point m) (q:Probe X N) :=
  if d.failedProbe xs v q then some (row (d.targetIndex q) (d.selected xs q v).flatten) else none

theorem probeFrom_read (eq:X→X→Bool×ℕ) (E:∀x y,(eq x y).1=true ↔ x=y)
    (base:ℕ→X→X→Fin m×ℕ) (extra:ℕ→ℕ→X→X→X→Fin m×ℕ)
    (center:ℕ→X×ℕ) (d:Coordinates X m) (q:Probe X N) (v:TapeRow m) (ok:v.ok)
    (xs:List X) (L:xs.length=Fintype.card X)
    (B:∀h≤q.level.val,∀x y,(base h x y).1=d.base h x y)
    (F:∀h≤q.level.val,∀i<h,∀z x y,(extra h i z x y).1=d.extra h i z x y)
    (C:∀i≤q.level.val,(center i).1=q.centres i) :
    (probeFrom eq base extra center v xs q.level q.start).1.map TapeRow.point=witnessed d xs v.point q ∧
    ∀z∈(probeFrom eq base extra center v xs q.level q.start).1,z.ok := by
  let p:=probePaths eq base extra center v xs q.start
  have P (h) (hj:h≤q.level.val) : (p h).1=d.paths xs q v.point h := by
    change (traceWord _ _ _ _ _ _ _).1=_
    rw [traceWord_read eq E _ _ _ ok _ L, C h hj]
    unfold Coordinates.paths
    apply congrArg₂ (fun l b=>Bellman.shortest l b v.point xs q.start (q.centres h))
    · funext a b;rw [makeLinks_val,B h hj];apply congrArg (List.cons _)
      apply List.map_congr_left;intro i hi
      have z:=List.mem_range.mp hi
      rw [F h hj i z,C i (z.le.trans hj)]
    exact funext fun a=>funext (B h hj a)
  let l:=tracedBundle p q.level
  have traces:l.1=(d.selected xs q v.point).flatten := by
    rw [show l.1=(bundle (fun i=>(p i).1) q.level).flatten from tracedBundle_eq ..]
    apply congrArg List.flatten;unfold bundle Coordinates.selected
    apply List.map_congr_left;intro k hk;exact P k (Nat.le_of_lt_succ (List.mem_range.mp hk))
  let target:=base q.level q.start (center q.level).1
  have key:target.1=d.targetIndex q:=by rw [show target.1=d.base q.level q.start (center q.level).1 from B _ le_rfl ..,C _ le_rfl];rfl
  let c:=pathTotal v l.1;let s:=addQ c.1 (bitsOf (1/8));let t:=v.fetch target.1;let k:=leQ t.1 s.1
  have A:=pathTotal_spec v ok l.1
  have val:s.1.read=cost v.point (d.selected xs q v.point).flatten+1/8:=by rw [show s.1.read=c.1.read+(bitsOf (1/8)).read from addQ_read A.1.1 (bitsOf_valid _),A.2,bitsOf_read,traces]
  have yes:k.1=true ↔ ¬d.failedProbe xs v.point q=true := by
    rw [show (k.1=true) ↔ t.1.read≤s.1.read from leQ_read (ok _).1 (addQ_valid ..),val]
    change v.point target.1≤_ ↔ _;rw [key,Coordinates.failedProbe,decide_eq_true_iff,not_lt]
  by_cases K:k.1=true
  · have no:=yes.mp K;unfold probeFrom witnessed
    change (if k.1 then (_:Option (TapeRow m)×ℕ) else _).1.map _=_ ∧ ∀z∈(if k.1 then (_:Option (TapeRow m)×ℕ) else _).1,_
    rw [ite_eq_left K,ite_eq_right no];simp
  have no: d.failedProbe xs v.point q=true:=by by_contra e;exact K (yes.mpr e)
  unfold probeFrom witnessed
  change (if k.1 then (_:Option (TapeRow m)×ℕ) else _).1.map _=_ ∧ ∀z∈(if k.1 then (_:Option (TapeRow m)×ℕ) else _).1,_
  rw [ite_eq_right K,ite_eq_left no]
  have R:=rowWord_exact target.1 l.1
  constructor
  · change some (rowWord target.1 l.1).1.point=some _
    exact congrArg some (R.2.trans (by rw [key,traces]))
  · intro z hz
    change z∈some (rowWord target.1 l.1).1 at hz
    obtain rfl:=Option.mem_some_iff.mp hz
    exact R.1

#print axioms probeFrom_read
end KiwiLean.R412.BitWork
