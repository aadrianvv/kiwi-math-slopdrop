import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic

namespace KiwiLean.Wave56_7

/-- A request for an unknown gap, or the final truth value. -/
abbrev ProfileQuery := Except Nat Bool

def profileGap (g : Array (Option Nat)) (j : Nat) : Except Nat Nat :=
  match g[j]?.join with
  | none => .error j
  | some a => .ok a

/-- Stop as soon as the tail length exceeds the permitted allowance. -/
def profileTail (g : Array (Option Nat)) (lim t : Nat) : List Nat → Except Nat Nat
  | [] => .ok t
  | j :: js =>
    if lim < t then .ok t else do profileTail g lim (t + (← profileGap g j)) js

/-- Ordinary keys can be returned as zero because the tests compare only to high markers. -/
def profileLast (ord : List Nat) (g : Array (Option Nat)) (b k : Nat) :
    List Nat → Except Nat Nat
  | [] => .ok 0
  | j :: js => do
    let a ← profileGap g j
    if k ≤ a then return 0
    let r := k-a
    if j = 0 then return 0
    let v := ord[j-1]?.getD 0
    if v ≤ b then profileLast ord g b r js
    else if r = 1 then return v else profileLast ord g b (r-1) js

def profileWitness (ord : List Nat) (g : Array (Option Nat)) (b : Nat) : ProfileQuery := do
  let i := ord.idxOf b
  let t ← profileTail g (3-b) ((ord.drop (i+1)).countP (b < ·)) (List.range' (i+1) (8-i))
  if t > 3-b then return false
  let D := 3-b-t
  let tops := [8,7,6,5,4].filter (fun v => (ord.take i).contains v)
  let M := tops[0]?.getD 0
  let p := ord.idxOf M
  let gaps := (List.range (i+1)).reverse
  let r1 ← profileLast ord g b 1 gaps
  if r1 = M then return true
  if D < 1 then return false
  let a := tops[1]?.getD 0
  let b₂ := tops[2]?.getD 0
  let r2 ← profileLast ord g b 2 gaps
  if r2 = M || (r1 = a && p < ord.idxOf b₂) then return true
  if D < 2 then return false
  let c := tops[3]?.getD 0
  let e := tops[4]?.getD 0
  if (← profileLast ord g b 3 gaps) = M then return true
  if r2 = a && p < ord.idxOf (if r1 = b₂ then c else b₂) then return true
  if r1 = b₂ && p < ord.idxOf a && ord.idxOf a < ord.idxOf c then return true
  return ((r1 = a && ord.idxOf b₂ < p) || (r1 = b₂ && ord.idxOf a < p)) &&
    p < min (ord.idxOf c) (ord.idxOf e)

def profileBad (ord : List Nat) (g : Array (Option Nat)) : ProfileQuery := do
  if ← profileWitness ord g 1 then return true
  if ← profileWitness ord g 2 then return true
  profileWitness ord g 3

/-- Exponents of A, Q, R, z, (1+x)z²/2, x in order. -/
abbrev ProfileWeight := Nat × Nat × Nat × Nat × Nat × Nat

def profileWeight (ord : List Nat) (g : Array (Option Nat)) : ProfileWeight :=
  (List.range 9).foldl (fun (A,Q,R,u,v,d) i =>
    let l := if i > 0 then ord[i-1]? else none
    let r := ord[i]?
    let d0 := match l,r with
      | some a,some b => if a>b then 1 else 0
      | _,_ => 0
    let d1 := (if l.any (3 < ·) then 1 else 0) +
              (if r.any (· ≤ 3) then 1 else 0)
    match g[i]?.join with
    | none => if d1 = d0 then (A+1,Q,R,u,v,d+d0) else (A,Q+1,R,u,v,d+d0)
    | some 0 => (A,Q,R,u,v,d+d0)
    | some 1 => (A,Q,R,u+1,v,d+d1)
    | some 2 => (A,Q,R,u,v+1,d+d1)
    | some (_+3) => (A,Q,R+1,u,v,d+d1)) (0,0,0,0,0,0)

def profileLeaves (ord : List Nat) (g : Array (Option Nat)) : Nat → List ProfileWeight
  | 0 => []
  | k+1 =>
    match profileBad ord g with
    | .ok true => [profileWeight ord g]
    | .ok false => []
    | .error i => (List.range 4).flatMap (fun j => profileLeaves ord (g.set! i (some j)) k)

def markerWords : List (List Nat) := (List.range' 1 8).permutations'

def allProfileLeaves : List ProfileWeight :=
  markerWords.flatMap (fun w => profileLeaves w (Array.replicate 9 none) 10)

end KiwiLean.Wave56_7
