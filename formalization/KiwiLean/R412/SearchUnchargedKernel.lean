import KiwiLean.R412.GuardKernel

/-! Exact erasure of the LP row-inspection counter on *all* tapes. The
still-live, hard rejection, random retry and accepted payload are preserved.
The removed natural is never used as a running-time estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.Adaptive.ExactLP
open PrivateGrid
variable {S Y Ω T : Type*} {m : ℕ}

def observeProgress (a : Progress T m) := (a.x,a.found)

theorem measured_projection (meter : Point m→Point m×ℕ) (A : ℕ) (z : Point m) (j : ℕ) (x : Point m) :
    (measuredCorrect meter A z j x).1=correct (fun p=>(meter p).1) A z j x := by
  induction j generalizing x with
  | zero=>rfl
  | succ j ih=>
    rw [measuredCorrect,correct]; dsimp only
    split
    · exact ih _
    rfl

def observedAdvance (lp : Point m→Point m) (inspect : Point m→T→Option (Point m)) (A : ℕ)
    (s : Point m×Option T) (t : T) : Option (Point m×Option T) :=
  match inspect s.1 t with
  | none=>some (s.1,some t)
  | some a=>(correct lp A (target s.1 a A) (inner m A) s.1).map fun z=>(z,none)

def observedStep (lp : Point m→Point m) (inspect : Point m→T→Option (Point m)) (A : ℕ)
    (test : Point m→Ω→Guarded T) (s : Point m×Option T) (_ : ℕ) (u : Ω) : Guarded (Point m×Option T) :=
  match s.2 with
  | none=>(test s.1 u).map (fun q=>q.bind (observedAdvance lp inspect A s))
  | some _=>some (some s)

theorem observe_advance (K : TrialKernel Ω T m) (s : Progress T m) (t : T) :
    (K.advance s t).map observeProgress=
      observedAdvance (fun p=>(K.meter p).1) K.inspect K.A (observeProgress s) t := by
  cases h : K.inspect s.x t with
  | none=>simp [TrialKernel.advance,observedAdvance,observeProgress,h]
  | some a=>
    simp only [TrialKernel.advance,observedAdvance,observeProgress,h,Option.map_map,measured_projection,Function.comp_def]

theorem observe_step (K : TrialKernel Ω T m) (test : Point m→Ω→Guarded T) (s : Progress T m) (j : ℕ) (u : Ω) :
    (K.guardStep test s j u).map (Option.map observeProgress)=
      observedStep (fun p=>(K.meter p).1) K.inspect K.A test (observeProgress s) j u := by
  cases h : s.found with
  | some t=>simp [TrialKernel.guardStep,observedStep,observeProgress,h]
  | none=>
    rw [TrialKernel.guardStep,observedStep]; dsimp only [observeProgress]; rw [h]
    cases q : test s.x u with
    | none=>rfl
    | some v=>cases v with
      | none=>rfl
      | some t=>exact congrArg some (observe_advance K s t)

theorem exportFold (f : S→ℕ→Ω→Option S) (g : Y→ℕ→Ω→Option Y) (obs : S→Y)
    (e : ∀s j u,(f s j u).map obs=g (obs s) j u) (s : S) (n : ℕ) (w : Fin n→Ω) :
    (evolve f s n w).map obs=evolve g (obs s) n w := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [evolve,evolve,←ih (fun i=>w i.succ)]
    cases t : evolve f s n (fun i=>w i.succ) with
    | none=>rfl
    | some a=>exact e a n (w 0)

theorem exportGuarded (f : S→ℕ→Ω→Guarded S) (g : Y→ℕ→Ω→Guarded Y) (obs : S→Y)
    (e : ∀s j u,(f s j u).map (Option.map obs)=g (obs s) j u) (s : S) (n : ℕ) (w : Fin n→Ω) :
    (Guarded.fold f s n w).map (Option.map obs)=Guarded.fold g (obs s) n w := by
  apply exportFold (Guarded.next f) (Guarded.next g) (Option.map obs)
  intro v j u;cases v with
  | none=>rfl
  | some a=>exact e a j u

theorem observe_attempt (K : TrialKernel Ω T m) (test : Point m→Ω→Guarded T)
    (w : Fin (outer m K.A)→Ω) :
    (K.attempt test w).map (Option.map observeProgress)=
      Guarded.fold (observedStep (fun p=>(K.meter p).1) K.inspect K.A test)
        ((K.meter (fun _=>0)).1,none) _ w :=
  exportGuarded _ _ _ (observe_step K test) K.start _ w

#print axioms measured_projection
#print axioms exportGuarded
#print axioms observe_attempt
end KiwiLean.R412.Adaptive.ExactLP
