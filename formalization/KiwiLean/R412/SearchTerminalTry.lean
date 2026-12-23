import KiwiLean.R412.GuardMenu
import KiwiLean.R412.SearchTerminalPermit
import KiwiLean.R412.SearchTerminalCrowding

/-! Guarded branch selection with measured preflight and crowded checks.
Unlike a success-only evaluator, this distinguishes retry from rejected
reports, and makes no assumption that a guessed geometry is genuine. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Adaptive Bump Bump.Exact PrivateGrid Shifts.Exact

def terminalTry {A : Type*} (extras permit crowded : Bool×ℕ) (render : Option A×ℕ) :
    Guarded A×ℕ :=
  if extras.1&&permit.1 then
    if crowded.1 then (none,extras.2+permit.2+crowded.2+3)
    else (some render.1,extras.2+permit.2+crowded.2+render.2+4)
  else (some none,extras.2+permit.2+2)

theorem terminalTry_work {A : Type*} (extras permit crowded : Bool×ℕ) (render : Option A×ℕ) :
    (terminalTry extras permit crowded render).2≤extras.2+permit.2+crowded.2+render.2+4 := by
  unfold terminalTry
  split
  · split <;> omega
  · omega

variable {X I E A L : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype A] {M N m l k : ℕ} {n : E→ℕ}

theorem terminalTry_read {R S : Type*} (Z : Menu X I E A) (B : Tables X I L E N m n)
    (aux : Finset X) (s : Report X E M m) (c : Paint X l M) (σ : Slots X E l M→Fin k)
    (extras permit crowded : Bool×ℕ) (render : Option R×ℕ) (read : R→S)
    (finish : Accepted X E M m l k→Option S)
    (he : extras.1=true ↔ Z.extras=aux.card)
    (hp : permit.1=(Z.bins B aux s l).permit l M k)
    (hc : crowded.1=(Z.bins B aux s l).crowded c σ)
    (hf : render.1.map read=finish ⟨s,c,σ⟩) :
    (terminalTry extras permit crowded render).1.map (Option.map read)=
      (Z.tryGrid B aux s c σ).map (fun q=>q.bind finish) := by
  classical
  unfold terminalTry Menu.tryGrid
  simp only [Bool.and_eq_true,he,hp,hc]
  split <;> rename_i h
  · simp only [h,ite_true]
    split <;> simp_all
  · simp

#print axioms terminalTry_read
#print axioms terminalTry_work
end KiwiLean.R412.BitWork
