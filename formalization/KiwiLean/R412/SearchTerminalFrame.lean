import KiwiLean.R412.SearchTerminalBalls
import KiwiLean.R412.PrintGaps

/-! Materialized paths and fees of the actual Frame.render, retaining
first-match order and separate names of parallel pieces. Both used
and unused sockets have literal measured paths. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing
variable {n z e f : ℕ}

def findPiece (piece : Fin e→Fin f) (g : Fin f) :
    List (Fin e)→Option (Fin e)×ℕ
  | []=>(none,1)
  | i::xs=>if piece i=g then (some i,f+2)
    else let p:=findPiece piece g xs;(p.1,p.2+f+2)

theorem findPiece_read (piece : Fin e→Fin f) (g : Fin f) (xs : List (Fin e)) :
    (findPiece piece g xs).1=xs.find? (fun i=>piece i=g) := by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>by_cases h:piece i=g <;> simp [findPiece,h,ih]

theorem findPiece_work (piece : Fin e→Fin f) (g : Fin f) (xs : List (Fin e)) :
    (findPiece piece g xs).2≤1+xs.length*(f+2) := by
  induction xs with
  | nil=>simp [findPiece]
  | cons i xs ih=>
    rw [findPiece,List.length_cons,Nat.succ_mul]
    split <;> dsimp only <;> omega

def framePathPaid (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (internal : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (g : Fin f) :
    List (Fin n⊕Fin z)×ℕ :=
  let p:=findPiece piece g xs
  match p.1 with
  | none=>([src g,dst g],p.2+3)
  | some i =>
    let r:=order i
    (r.1.map Sum.inl ++ (if internal i then [] else [dst g]),p.2+r.2+(r.1.length+1)*(n+z+1)+4)

def frameFeePaid (xs : List (Fin e)) (piece : Fin e→Fin f) (d : Fin n→Fin n→ℕ×ℕ)
    (N : ℕ) (g : Fin f) (u v : Fin n⊕Fin z) : ℕ×ℕ :=
  let p:=findPiece piece g xs
  match p.1 with
  | none=>(N,p.2+3)
  | some _=>match u,v with
    | .inl a,.inl b=>let r:=d a b;(r.1,p.2+r.2+3)
    | _,_=>(N,p.2+3)

theorem framePathPaid_read (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (internal : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (d : Fin n→Fin n→ℕ)
    (N : ℕ) (g : Fin f) :
    (framePathPaid xs piece src dst internal order g).1=
      (Frame.render xs piece src dst internal d N (fun i=>(order i).1)).path g := by
  unfold framePathPaid Frame.render
  dsimp only
  rw [←findPiece_read]
  cases (findPiece piece g xs).1 <;> rfl

theorem frameFeePaid_read (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (internal : Fin e→Bool) (order : Fin e→List (Fin n)) (d : Fin n→Fin n→ℕ×ℕ)
    (N : ℕ) (g : Fin f) (u v : Fin n⊕Fin z) :
    (frameFeePaid xs piece d N g u v).1=
      (Frame.render xs piece src dst internal (fun a b=>(d a b).1) N order).fee g u v := by
  unfold frameFeePaid Frame.render
  dsimp only
  rw [←findPiece_read]
  cases (findPiece piece g xs).1
  · rfl
  · cases u <;> cases v <;> rfl

theorem framePathPaid_work (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (internal : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (g : Fin f) (P K : ℕ)
    (hp : ∀ i,(order i).1.length≤P) (hk : ∀ i,(order i).2≤K) :
    (framePathPaid xs piece src dst internal order g).1.length≤P+2 ∧
    (framePathPaid xs piece src dst internal order g).2≤1+xs.length*(f+2)+K+(P+1)*(n+z+1)+4 := by
  have H:=findPiece_work piece g xs
  unfold framePathPaid
  dsimp only
  split
  · constructor <;> simp; omega
  · next i he=>
    have h:=hp i
    have q:=hk i
    have w:=Nat.mul_le_mul_right (n+z+1) (Nat.add_le_add_right h 1)
    constructor
    · simp only [List.length_append,List.length_map]
      split <;> simp <;> omega
    · omega

theorem frameFeePaid_work (xs : List (Fin e)) (piece : Fin e→Fin f) (d : Fin n→Fin n→ℕ×ℕ)
    (N K : ℕ) (g : Fin f) (u v : Fin n⊕Fin z) (hk : ∀ a b,(d a b).2≤K) :
    (frameFeePaid xs piece d N g u v).2≤1+xs.length*(f+2)+K+3 := by
  have H:=findPiece_work piece g xs
  unfold frameFeePaid
  dsimp only
  split
  · omega
  · cases u <;> cases v
    all_goals simp only
    · rename_i _ _ a b
      have :=hk a b
      omega
    all_goals omega

#print axioms framePathPaid_read
#print axioms frameFeePaid_read
#print axioms framePathPaid_work
#print axioms frameFeePaid_work
end KiwiLean.R412.BitWork
