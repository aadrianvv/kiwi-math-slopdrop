import KiwiLean.R412.SearchTerminalScriptRun
import KiwiLean.R412.GuardRound

/-! Explicit optional-report/paint wrapper for the actual terminal
stage. A missing physical stage rejects without consuming randomness
or calling the terminal verifier; success/retry is not conflated. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation.Exact Bump.Exact PrivateGrid
variable {R P T : Type}

def terminalIfReady (r : Option R×ℕ) (p : Option P×ℕ) (finish : R→P→Guarded T×ℕ) : Guarded T×ℕ :=
  match r.1,p.1 with
  | some a,some b=>
    let v:=finish a b
    (v.1,r.2+p.2+v.2+3)
  | _,_=>(some none,r.2+p.2+2)

theorem terminalIfReady_read {R' P' T' : Type} (r : Option R×ℕ) (p : Option P×ℕ)
    (readR : R→R') (readP : P→P') (readT : T→T')
    (finish : R→P→Guarded T×ℕ) (spec : R'→P'→Guarded T')
    (h : ∀ a b,(finish a b).1.map (Option.map readT)=spec (readR a) (readP b)) :
    (terminalIfReady r p finish).1.map (Option.map readT)=
      (match r.1.map readR,p.1.map readP with
       | some a,some b=>spec a b
       | _,_=>some none) := by
  unfold terminalIfReady
  cases hR:r.1 <;> cases hP:p.1 <;> simp [h]

theorem terminalIfReady_work (r : Option R×ℕ) (p : Option P×ℕ) (finish : R→P→Guarded T×ℕ)
    (K : ℕ) (h : ∀ a b,(finish a b).2≤K) :
    (terminalIfReady r p finish).2≤r.2+p.2+K+3 := by
  unfold terminalIfReady
  cases hR:r.1 <;> cases hP:p.1 <;> dsimp only
  all_goals first | omega | exact Nat.add_le_add_right (Nat.add_le_add_left (h _ _) _) _

#print axioms terminalIfReady_read
#print axioms terminalIfReady_work
end KiwiLean.R412.BitWork
