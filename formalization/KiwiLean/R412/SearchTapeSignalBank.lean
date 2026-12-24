import KiwiLean.R412.SearchTapeSignalFields
import KiwiLean.R412.SearchTapeMemo
import KiwiLean.R412.RationalRound

/-! Indexed report reads use a materialized score table, so neither the
ruler net nor an LP round is repeated for each menu query. Guarded
failure and successful geometry use exactly the same implementation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 210000
namespace KiwiLean.R412.BitWork
open Bump.Exact Perturbation.Exact Adaptive
variable {X I E L:Type} {N m M l:ℕ} {n:E→ℕ}

structure SignalPage (X E:Type) where
  scores:List ((E×X)×Fraction)
  lengths:List (E×Fraction)
  amp:Fraction
  longer:Fraction

def SignalPage.score (p:SignalPage X E) (eqE:E→E→Bool×ℕ) (eqX:X→X→Bool×ℕ) (e:E) (x:X):QRead:=
  firstCell (bothKeys eqE eqX) zeroTape (e,x) p.scores
def SignalPage.length (p:SignalPage X E) (eqE:E→E→Bool×ℕ) (e:E):QRead:=
  firstCell eqE zeroTape e p.lengths
def SignalPage.amplitude (p:SignalPage X E):QRead:=(p.amp,2*p.amp.width+3)
def SignalPage.long (p:SignalPage X E):QRead:=(p.longer,2*p.longer.width+3)

def writeScore (M:ℕ) (raw:E→X→QRead) (right:E→X×ℕ) (D delta:QRead)
    (part:E→X→Fin (N+1)→Bool→QRead) (k:E×X) : QRead:=
  let z:=right k.1
  let r:=radialWord (raw k.1 k.2) (raw k.1 z.1) D
  let v:=bookOp .plus (bookOp .times (ampT delta M) r) (pulseWord (part k.1 k.2))
  (v.1,z.2+v.2+4)

theorem writeScore_values [DecidableEq X] (T:Tables X I L E N m n) (M:ℕ) (y:Point m)
    (raw:E→X→QRead) (right:E→X×ℕ) (D delta:QRead) (part:E→X→Fin (N+1)→Bool→QRead)
    (radius:E→X→ℚ) (d v:ℚ) (e:E) (x:X)
    (r:GoodRead (radialWord (raw e x) (raw e (right e).1) D) (T.radius d radius e x))
    (p:GoodRead (pulseWord (part e x)) (T.pulse M y e x)) (b:GoodRead delta v):
    GoodRead (writeScore M raw right D delta part (e,x)) (T.score M d (ampScale v M) radius y e x):=by
  let z:=radialWord (raw e x) (raw e (right e).1) D
  let t:=ampT delta M;let f:=pulseWord (part e x)
  let a:=bookOp .times t z;let u:=bookOp .plus a f
  have E:(writeScore M raw right D delta part (e,x)).1=u.1:=rfl
  have rr:GoodRead z (T.radius d radius e x):=r
  have tt:GoodRead t (ampScale v M):=ampT_read b M
  have ff:GoodRead f (T.pulse M y e x):=p
  have A:GoodRead a (ampScale v M*T.radius d radius e x):=
    goodOp (a:=t) (b:=z) .times tt rr
  have U:GoodRead u (ampScale v M*T.radius d radius e x+T.pulse M y e x):=
    goodOp (a:=a) (b:=f) .plus A ff
  change (writeScore M raw right D delta part (e,x)).1.valid ∧ (writeScore M raw right D delta part (e,x)).1.read=_
  rw [E];exact ⟨U.1,U.2⟩

def packSignals (M l:ℕ) (xs:List X) (es:List E) (eqE:E→E→Bool×ℕ) (eqX:X→X→Bool×ℕ)
    (score:E×X→QRead) (right:E→X×ℕ) (b:QRead) : SignalPage X E×ℕ:=
  let keys:=es ×ˢ xs
  let sh:=tabKeys score keys
  let e:=bothKeys eqE eqX
  let length (i:E):=let u:=right i;let q:=firstCell e zeroTape (i,u.1) sh.1;(q.1,u.2+q.2+3)
  let lh:=tabKeys length es
  let peak:=extreme true (fun _=>(zeroTape,2)) (fun i=>firstCell eqE zeroTape i lh.1) es
  let a:=amplitudeWord b l M;let f:=longWord b (a.1,2) (peak.1,2) (lipschitzWord l M) xs.length
  ((⟨sh.1,lh.1,a.1,f.1⟩:SignalPage X E),sh.2+lh.2+peak.2+a.2+f.2+8*(keys.length+es.length+xs.length+2)^2+9)

def writeSignals (M l:ℕ) (xs:List X) (es:List E) (eqE:E→E→Bool×ℕ) (eqX:X→X→Bool×ℕ)
    (raw:E→X→QRead) (right:E→X×ℕ) (D delta b:QRead) (part:E→X→Fin (N+1)→Bool→QRead) :=
  packSignals M l xs es eqE eqX (writeScore M raw right D delta part) right b

structure SignalPage.Reads (p:SignalPage X E) (eqE:E→E→Bool×ℕ) (eqX:X→X→Bool×ℕ) (S:Signals X E):Prop where
  score:∀e x,GoodRead (p.score eqE eqX e x) (S.score e x)
  length:∀e,GoodRead (p.length eqE e) (S.length e)
  amplitude:GoodRead p.amplitude S.amp
  longer:GoodRead p.long S.longer

theorem goodRead_first {x y:QRead} {v:ℚ} (e:x.1=y.1) (H:GoodRead y v):GoodRead x v:=by
  change x.1.valid ∧ x.1.read=v;rw [e];exact H


#print axioms writeScore_values
end KiwiLean.R412.BitWork
