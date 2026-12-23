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

theorem packSignals_read [Fintype E] (S:Signals X E) (M l:ℕ) (xs:List X) (es:List E)
    (Xall:∀x,x∈xs) (Eall:∀e,e∈es) (eqE:E→E→Bool×ℕ) (eqX:X→X→Bool×ℕ)
    (EC:∀a b,(eqE a b).1=true↔a=b) (XC:∀a b,(eqX a b).1=true↔a=b)
    (score:E×X→QRead) (right:E→X×ℕ) (b:QRead) (br:ℚ) (bv:GoodRead b br)
    (sc:∀a:E×X,GoodRead (score a) (S.score a.1 a.2)) (ln:∀e,S.score e (right e).1=S.length e)
    (amp:1000*br^2*(((l+4:ℕ):ℚ)*M)=S.amp)
    (long:100*br*(1+(S.amp*(if t:(Finset.univ:Finset E).Nonempty then Finset.univ.sup' t S.length else 0)+
      (((l+4:ℕ):ℚ)*M)*xs.length))=S.longer) :
    (packSignals M l xs es eqE eqX score right b).1.Reads eqE eqX S:=by
  let keys:=es ×ˢ xs
  let sh:=tabKeys score keys
  let cmp:=bothKeys eqE eqX
  let read (e:E) (x:X):QRead:=firstCell cmp zeroTape (e,x) sh.1
  have sr (e x):GoodRead (read e x) (S.score e x):=
    goodRead_first (x:=read e x) (y:=score (e,x)) (firstCell_printed cmp (bothKeys_eq _ _ EC XC)
      zeroTape score keys (e,x) (List.mem_product.mpr ⟨Eall e,Xall x⟩)) (sc (e,x))
  let length (e:E):QRead:=let u:=right e;let q:=read e u.1;(q.1,u.2+q.2+3)
  let lh:=tabKeys length es
  let get (e:E):QRead:=firstCell eqE zeroTape e lh.1
  have L (e:E):GoodRead (get e) (S.length e):=by
    have H:=sr e (right e).1
    have V:GoodRead (length e) (S.length e):=⟨H.1,H.2.trans (ln e)⟩
    exact goodRead_first (x:=get e) (y:=length e) (firstCell_printed eqE EC zeroTape length es e (Eall e)) V
  let peak:=extreme true (fun _=>(zeroTape,2)) get es
  let p:=if t:(Finset.univ:Finset E).Nonempty then Finset.univ.sup' t S.length else 0
  have PK:(peak.1).read=p:=by
    have H:=extreme_high (S:=Finset.univ) (fun _=>(zeroTape,2)) get es
      (fun e=>iff_of_true (Eall e) (Finset.mem_univ e)) (fun e _=>(L e).1)
    have f:(fun e=>(get e).1.read)=S.length:=funext fun e=>(L e).2
    rw [f,zeroTape_ok.1] at H;exact H
  have vp:peak.1.valid:=extreme_holds true _ get es Fraction.valid zeroTape_ok.2.1 (fun e _=>⟨(L e).1,(L e).1⟩)
  let a:=amplitudeWord b l M
  have am:GoodRead a S.amp:=⟨(amplitudeWord_read bv l M).1,(amplitudeWord_read bv l M).2.trans amp⟩
  let f:=longWord b (a.1,2) (peak.1,2) (lipschitzWord l M) xs.length
  have fl:GoodRead f S.longer:=by
    have v:=longWord_read bv (show GoodRead (a.1,2) S.amp from am)
      (show GoodRead (peak.1,2) p from ⟨vp,PK⟩) (lipschitzWord_read l M) xs.length
    exact ⟨v.1,v.2.trans long⟩
  exact ⟨sr,L,am,fl⟩

theorem writeSignals_read [Fintype X] [DecidableEq X] [Fintype E] (T:Tables X I L E N m n)
    (M l:ℕ) (y:Point m) (Dq δ:ℚ) (radius:E→X→ℚ) (forbidden:E→Finset X)
    (xs:List X) (es:List E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es) (len:xs.length=Fintype.card X)
    (eqE:E→E→Bool×ℕ) (eqX:X→X→Bool×ℕ)
    (EC:∀a b,(eqE a b).1=true ↔ a=b) (XC:∀a b,(eqX a b).1=true ↔ a=b)
    (raw:E→X→QRead) (right:E→X×ℕ) (D delta b:QRead) (part:E→X→Fin (N+1)→Bool→QRead)
    (DR:GoodRead D Dq) (de:GoodRead delta δ) (bv:GoodRead b T.b)
    (R:∀e x,GoodRead (raw e x) (radius e x)) (Right:∀e,(right e).1=T.right e)
    (P:∀e x j u,GoodRead (part e x j u) (T.part M y e j u x)) :
    (writeSignals M l xs es eqE eqX raw right D delta b part).1.Reads eqE eqX
      (signals T M l Dq (ampScale δ M) radius forbidden y) := by
  let S:=signals T M l Dq (ampScale δ M) radius forbidden y
  let score:=writeScore M raw right D delta part
  have K (a:E×X):GoodRead (score a) (S.score a.1 a.2) := by
    have r:=radialWord_read (R a.1 a.2) (R a.1 (right a.1).1) DR
    have q:GoodRead (radialWord (raw a.1 a.2) (raw a.1 (right a.1).1) D) (T.radius Dq radius a.1 a.2):=
      ⟨r.1,r.2.trans (by unfold Tables.radius;rw [Right])⟩
    have pq:=pulseWord_read (M:=M) T y a.1 a.2 (part a.1 a.2) (P a.1 a.2)
    exact writeScore_values T M y raw right D delta part radius Dq δ a.1 a.2 q pq de
  apply packSignals_read S M l xs es Xall Eall eqE eqX EC XC score right b T.b bv K
  · intro e;change S.score e (right e).1=S.score e (T.right e);rw [Right]
  · rfl
  · rw [len];rfl

#print axioms packSignals_read
#print axioms writeSignals_read
end KiwiLean.R412.BitWork
