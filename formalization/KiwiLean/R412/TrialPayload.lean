import KiwiLean.R412.RandomRestart

/-!
# R412: keep the trial payload through an adaptive execution

A payload carried along a trial but ignored by the oracle has no
effect on failure, returned LP point, selected trial or total charge.
The identity is pointwise on tapes, not just equality in law.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP

variable {Ω T U : Type*} {m : ℕ}

def Progress.project (p : U → T) (s : Progress U m) : Progress T m :=
  ⟨s.x,s.found.map p,s.charge⟩

namespace TrialKernel

variable (K : TrialKernel Ω T m) (p : U → T) (draw' : Point m → Ω → Option U)

def carrying : TrialKernel Ω U m where
  A := K.A
  meter := K.meter
  draw := draw'
  inspect x u := K.inspect x (p u)

lemma project_advance (s : Progress U m) (t : U) :
    ((K.carrying p draw').advance s t).map (Progress.project p) =
      K.advance (s.project p) (p t) := by
  simp only [advance,carrying,Progress.project]
  cases K.inspect s.x (p t) <;> simp [Function.comp_def,Progress.project]

variable (h : ∀ x u, (draw' x u).map p = K.draw x u)

include h in
lemma project_step (s : Progress U m) (j : ℕ) (u : Ω) :
    ((K.carrying p draw').step s j u).map (Progress.project p) =
      K.step (s.project p) j u := by
  cases hs : s.found with
  | none =>
    have hh := h s.x u
    cases ht : draw' s.x u with
    | none =>
      rw [ht] at hh
      simp only [step,carrying,Progress.project,hs,← hh,ht]
      rfl
    | some t =>
      rw [ht] at hh
      simp only [step,carrying,Progress.project,hs,← hh,ht]
      exact K.project_advance p draw' s t
  | some t =>
    simp [step,Progress.project,hs]

include h in
lemma project_evolve (n : ℕ) (w : Fin n → Ω) :
    (PrivateGrid.evolve (K.carrying p draw').step (K.carrying p draw').start n w).map
      (Progress.project p) = PrivateGrid.evolve K.step K.start n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PrivateGrid.evolve,PrivateGrid.evolve,← ih]
    cases PrivateGrid.evolve (K.carrying p draw').step (K.carrying p draw').start n
      (fun i => w i.succ) with
    | none => rfl
    | some s => exact K.project_step p draw' h s n (w 0)

include h in
theorem project_run (w : Fin (outer m K.A) → Ω) :
    ((K.carrying p draw').run w).map (Progress.project p) = K.run w :=
  K.project_evolve p draw' h _ w

#print axioms project_run
end TrialKernel
end KiwiLean.R412.Adaptive.ExactLP
