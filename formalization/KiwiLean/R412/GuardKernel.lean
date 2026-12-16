import KiwiLean.R412.GuardTape
import KiwiLean.R412.RandomRestartBound

/-!
# R412: the guarded LP iteration

A deterministic correction with exhausted fuel discards the guess.
A random retry can arise only from the random part of a live trial.
A valid separating row never exhausts that budget; hence on the true
guess this change introduces no risk of premature rejection.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP.TrialKernel
open PrivateGrid

variable {Ω T : Type*} {m n b C : ℕ} (K : TrialKernel Ω T m)
    (test : Point m → Ω → Guarded T)

def guardStep (s : Progress T m) (_ : ℕ) (u : Ω) : Guarded (Progress T m) :=
  match s.found with
  | none => (test s.x u).map (fun r => r.bind (K.advance s))
  | some _ => some (some s)

def attempt (w : Fin (outer m K.A) → Ω) :=
  Guarded.fold (K.guardStep test) K.start _ w

variable {K test} {P : Point m → Prop} {lp : Point m → Point m}
  {w : Point m} {ok : Point m → T → Prop} {s : Progress T m}
  (H : K.Sound P lp w ok n b C)
  (eq : ∀ x, P x → ∀ u, test x u = (K.draw x u).map some)

include H eq in
theorem Sound.guard_eq {j : ℕ} (hs : K.InRange P w ok n b C s j)
    (hj : j < outer m K.A) (u : Ω) :
    K.guardStep test s j u = (K.step s j u).map some := by
  rw [guardStep,step]
  cases he : s.found with
  | some t => rfl
  | none =>
    rw [eq s.x hs.pos.feasible]
    cases ht : K.draw s.x u with
    | none => rfl
    | some t =>
      obtain ⟨r,hr,_⟩ := H.progress hs hj he ht
      change some (K.advance s t) = (K.advance s t).map some
      rw [hr]
      rfl

include H eq in
theorem Sound.attempt_eq (u : Fin (outer m K.A) → Ω) :
    K.attempt test u = (K.run u).map some :=
  Guarded.agrees (R := K.InRange P w ok n b C) (N := outer m K.A) H.start_ok
    (fun _ _ hj hr => H.step_ok hr hj)
    (fun _ _ hj hr => H.guard_eq eq hr hj) le_rfl u

theorem attempt_retry [Fintype Ω] [Nonempty Ω] (K : TrialKernel Ω T m)
    {p : ℝ} (hp : 0 ≤ p) (hr : ∀ x, prob (fun u => test x u = none) ≤ p) :
    prob (fun u => K.attempt test u = none) ≤ (outer m K.A:ℝ)*p := by
  refine Guarded.failure hp ?_
  intro a j _
  refine (prob_mono ?_).trans (hr a.x)
  intro u hu
  rw [guardStep] at hu
  cases h : a.found with
  | some t => simp [h] at hu
  | none => simpa only [h,Option.map_eq_none_iff] using hu

#print axioms Sound.attempt_eq
#print axioms attempt_retry
end KiwiLean.R412.Adaptive.ExactLP.TrialKernel
