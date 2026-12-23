import KiwiLean.R412.SearchTapeLPInput
import KiwiLean.R412.SearchTapeMinimumBudget
import KiwiLean.R412.SearchTapeAffineCost
import KiwiLean.R412.SearchTapeObjectiveSize
import KiwiLean.R412.SearchTapeFiniteRound
import KiwiLean.R412.SearchOrdinalKernel
import KiwiLean.R412.LPAdaptiveCharges

/-! The literal front-to-back signed LP program. No feasibility or optimization function is a runtime input, and no correctness or cost theorem about this program is imported. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
namespace KiwiLean.R412.BitWork
section
open Adaptive
variable {m:ℕ}

def correctStep (lp : TapeRow m→TapeRow m×ℕ) (tol step : Fraction) (z x : TapeRow m) :=
  let d:=deltaRow x z; let v:=lp d.1; let g:=gapWords x d.1 v.1
  let c:=leQ g.1 tol; let y:=moveWords x v.1 step
  ((if c.1 then (true,x) else (false,y.1)),d.2+v.2+g.2+c.2+y.2+7)


def correctWords (lp : TapeRow m→TapeRow m×ℕ) (tol step : Fraction) (z : TapeRow m) :
    ℕ→TapeRow m→Option (TapeRow m)×ℕ
  | 0,_=>(none,1)
  | j+1,x=>let t:=correctStep lp tol step z x
           if t.1.1 then (some x,t.2+2)
           else let v:=correctWords lp tol step z j t.1.2; (v.1,t.2+v.2+3)

end

section
open Adaptive
variable {r m:ℕ}

def unitWord (i : Fin m) := tabulate fun j:Fin m=>
  let t:=idxEq j i
  (if t.1 then bitsOf 1 else bitsOf 0,t.2+3)


def sweepWords (ps : List (Fin r×Inequality m)) (s : ℕ) :
    List (Fin m)→List (Inequality m)→List (Fin m×Fraction)×ℕ
  | [],_ => ([],1)
  | i::z,rs =>
      let u:=unitWord i; let k:=minWord ps rs u.1 s
      let v:=sweepWords ps s z (⟨k.1,u.1⟩::rs)
      ((i,k.1)::v.1,u.2+k.2+v.2+5)


def pickWord (i : Fin m) : List (Fin m×Fraction)→Fraction×ℕ
  | [] => (bitsOf 0,1)
  | (j,x)::t => let e:=idxEq i j
                 if e.1 then (x,e.2+2) else let z:=pickWord i t; (z.1,e.2+z.2+3)


def selectWords (ps : List (Fin r×Inequality m)) (s : ℕ) (c : TapeRow m) :=
  let v:=minWord ps [] c s; let a:=sweepWords ps s (List.finRange m) [⟨v.1,c⟩]
  let x:=tabulate (fun i=>pickWord i a.1)
  (x.1,v.2+a.2+x.2+(m+1)*(m+2)+5)

end

section
open Adaptive
variable {r m:ℕ}

def oracleWords (ps : List (Fin r×Inequality m)) (s : ℕ) (c : TapeRow m) :=
  let v:=objectiveSize c
  let z:=selectWords ps (s+v.1) c
  (z.1,v.2+z.2+s+v.1+3)

end

section
open Adaptive Adaptive.ExactLP PrivateGrid
variable {σ τ α β:Type} {m r:ℕ}

abbrev ActiveRecord (σ:Type) (m:ℕ):=TapeRow m×Option σ

def ActiveRecord.view (g:σ→τ) (q:ActiveRecord σ m):Point m×Option τ:=(q.1.point,q.2.map g)


def restoreCut (ps:List (Fin r×Inequality m)) (b A:ℕ) (x a:TapeRow m) :=
  let v:=recipSmall (8*A^2);let z:=shiftWords x a v.1
  let t:=recipSmall (256*A^2);let d:=recipSmall (4096*m*A^2)
  let c:=correctWords (oracleWords ps b) t.1 d.1 z.1 (inner m A) x
  (c.1,v.2+z.2+t.2+d.2+c.2+10*(m+A+inner m A+2)^2+7)


def probeAdvance (ps:List (Fin r×Inequality m)) (b A:ℕ) (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ)
    (q:ActiveRecord σ m) (s:σ) :Option (ActiveRecord σ m)×ℕ:=
  let z:=inspect q.1 s
  match z.1 with
  | none=>(some (q.1,some s),z.2+4)
  | some a=>let c:=restoreCut ps b A q.1 a;(c.1.map (fun v=>(v,none)),z.2+c.2+4)


def adaptiveTick (ps:List (Fin r×Inequality m)) (b A:ℕ) (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ)
    (run:TapeRow m→α→Guarded σ×ℕ) (q:ActiveRecord σ m) (_:ℕ) (a:α):Guarded (ActiveRecord σ m)×ℕ:=
  match q.2 with
  | some _=>(some (some q),3)
  | none=>
    let v:=run q.1 a
    match v.1 with
    | none=>(none,v.2+3)
    | some none=>(some none,v.2+3)
    | some (some p)=>let z:=probeAdvance ps b A inspect q p;(some z.1,v.2+z.2+4)


def wordGate (ps:List (Fin r×Inequality m)) (b A:ℕ) (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ)
    (run:TapeRow m→α→Guarded σ×ℕ) (u:Fin (outer m A)→α) :=
  let d:=binaryGate ps b
  if d.1 then let z:=zrow m;let x:=oracleWords ps b z.1
              let v:=forwardCells (adaptiveTick ps b A inspect run) (x.1,none) (outer m A) u
              (v.1,d.2+z.2+x.2+v.2+7)
  else (some none,d.2+3)

end

section
open Adaptive Adaptive.ExactLP PrivateGrid
variable {ι σ τ α β:Type} {m:ℕ}

def printedWordGate (m b A:ℕ) (rows:List RawLine) (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ)
    (run:TapeRow m→α→Guarded σ×ℕ) (u:Fin (outer m A)→α) :=
  let names:=admitRows m rows;let c:=wordGate names.1 b A inspect run u
  (c.1,names.2+c.2+3)

end

#print axioms wordGate
#print axioms printedWordGate
end KiwiLean.R412.BitWork
