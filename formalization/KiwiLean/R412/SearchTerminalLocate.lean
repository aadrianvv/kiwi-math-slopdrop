import KiwiLean.R412.SearchTerminalSharing
import KiwiLean.R412.SearchTerminalName
import KiwiLean.R412.RationalPositions

/-! Exact first eligible name selection with the junction-port check.
A bad or incompatible proposed name remains a total failing computation;
the output carries the actual chosen local coordinate, not an arbitrary
admissible witness. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation.Exact
variable {f v j n e a : ℕ}

def terminalGlobal (reverse : Bool×ℕ) (point shift : Fraction×ℕ) :=
  timesPaid (terminalSign reverse) (subPaid point shift)
theorem terminalGlobal_spec (reverse : Bool×ℕ) (point shift : Fraction×ℕ)
    (hp : CertifiedTape point.1) (hs : CertifiedTape shift.1) :
    CertifiedTape (terminalGlobal reverse point shift).1 ∧
    (terminalGlobal reverse point shift).1.read=
      (if reverse.1 then -1 else 1)*(point.1.read-shift.1.read) := by
  refine ⟨timesPaid_cert ..,?_⟩
  rw [terminalGlobal,timesPaid_read,(terminalSign_spec reverse).2,subPaid_read hp hs]

def terminalPort (port : Fin e→Bool×ℕ) (base : Fin e)
    (reverse : Bool×ℕ) (point shift nominal : Fraction×ℕ) : Bool×ℕ :=
  let p:=anyQ port (List.finRange e)
  let b:=port base
  let g:=equalPaid (terminalGlobal reverse point shift) nominal
  (!p.1||(b.1&&g.1),p.2+b.2+g.2+4)

theorem terminalPort_read (port : Fin e→Bool×ℕ) (base : Fin e)
    (reverse : Bool×ℕ) (point shift nominal : Fraction×ℕ)
    (hp : CertifiedTape point.1) (hs : CertifiedTape shift.1) (hn : CertifiedTape nominal.1) :
    (terminalPort port base reverse point shift nominal).1=true ↔
      (∃ i,(port i).1=true) → (port base).1=true ∧
        (if reverse.1 then -1 else 1)*(point.1.read-shift.1.read)=nominal.1.read := by
  classical
  have H:=terminalGlobal_spec reverse point shift hp hs
  unfold terminalPort
  rw [Bool.or_eq_true,Bool.and_eq_true,equalPaid_read H.1 hn,H.2]
  have F : (anyQ port (List.finRange e)).1=true ↔ ∃ i,(port i).1=true := by
    simp [anyQ_true]
  cases h:(anyQ port (List.finRange e)).1
  · have no : ¬∃ i,(port i).1=true := fun t=>by simpa [h] using F.mpr t
    simp [no]
  · have yes := F.mp h
    simp [yes]

def terminalCandidate (Q : CutTape v f j) (z : Fin f→Fraction×ℕ) (tag : Bool×ℕ)
    (port : Fin e→Bool×ℕ) (base : Fin e) (reverse : Bool×ℕ)
    (shift nominal : Fraction×ℕ) : Option Fraction×ℕ :=
  let b:=Q.owns z
  let p:=Q.point z (Q.u Q.focus)
  let c:=terminalPort port base reverse p shift nominal
  (if tag.1&&b.1&&c.1 then some p.1 else none,tag.2+b.2+p.2+c.2+5)

def terminalLocate (candidate : Fin a→Option Fraction×ℕ) : List (Fin a)→Option (Fin a×Fraction)×ℕ
  | []=>(none,1)
  | i::xs=>let p:=candidate i
           match p.1 with
           | some q=>(some (i,q),p.2+2)
           | none=>let r:=terminalLocate candidate xs;(r.1,p.2+r.2+2)

def locateSpec (candidate : Fin a→Option ℚ) : List (Fin a)→Option (Fin a×ℚ)
  | []=>none
  | i::xs=>match candidate i with
           | some q=>some (i,q)
           | none=>locateSpec candidate xs

theorem terminalLocate_read (candidate : Fin a→Option Fraction×ℕ)
    (expected : Fin a→Option ℚ)
    (h : ∀ i,(candidate i).1.map Fraction.read=expected i) (xs : List (Fin a)) :
    (terminalLocate candidate xs).1.map (fun p=>(p.1,p.2.read))=locateSpec expected xs := by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    rw [terminalLocate,locateSpec,←h i]
    cases he:(candidate i).1 <;> simp [ih]

theorem terminalLocate_work (candidate : Fin a→Option Fraction×ℕ) (K : ℕ)
    (h : ∀ i,(candidate i).2≤K) (xs : List (Fin a)) :
    (terminalLocate candidate xs).2≤1+xs.length*(K+2) := by
  induction xs with
  | nil=>simp [terminalLocate]
  | cons i xs ih=>
    rw [terminalLocate]
    cases he:(candidate i).1 <;> simp only [List.length_cons,Nat.succ_mul]
    all_goals have hi:=h i;omega

#print axioms terminalPort_read
#print axioms terminalLocate_read
#print axioms terminalLocate_work
end KiwiLean.R412.BitWork
