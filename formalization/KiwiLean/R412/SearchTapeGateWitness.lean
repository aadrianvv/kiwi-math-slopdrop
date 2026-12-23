import KiwiLean.R412.SearchTapeAdaptiveRun
import KiwiLean.R412.SearchTapeFoldInvariant

/-! A retained tower originates in an actual complete internal clock run
at the very same printed LP point. A later LP correction never copies
an old tower to a new point. This is needed even on losing guesses. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.ExactLP PrivateGrid
variable {σ α:Type} {m r:ℕ}

def ProducedBy (run:TapeRow m→α→Guarded σ×ℕ) (q:ActiveRecord σ m):Prop:=
  ∀s,q.2=some s→∃a,(run q.1 a).1=some (some s)

theorem adaptiveTick_produced (ps:List (Fin r×Inequality m)) (b A:ℕ)
    (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ) (run:TapeRow m→α→Guarded σ×ℕ)
    (q:ActiveRecord σ m) (old:ProducedBy run q) (j:ℕ) (a:α) (z:ActiveRecord σ m)
    (live:(adaptiveTick ps b A inspect run q j a).1=some (some z)):ProducedBy run z:=by
  rcases q with ⟨x,hit⟩;cases hit with
  | some g=>
    change some (some (x,some g))=some (some z) at live
    cases Option.some.inj (Option.some.inj live);exact old
  | none=>
    cases R:(run x a).1 with
    | none=>simp only [adaptiveTick,R,reduceCtorEq] at live
    | some val=>cases val with
      | none=>
        simp only [adaptiveTick,R] at live
        cases Option.some.inj live
      | some s=>
        cases I:(inspect x s).1 with
        | none=>
          simp only [adaptiveTick,R,probeAdvance,I,Option.some.injEq] at live
          subst z
          intro v e;cases Option.some.inj e;exact ⟨a,R⟩
        | some w=>
          simp only [adaptiveTick,R,probeAdvance,I,Option.some.injEq] at live
          obtain ⟨v,_,eq⟩:=Option.map_eq_some_iff.mp live
          cases eq
          intro g h;contradiction

theorem wordGate_produced (ps:List (Fin r×Inequality m)) (b A:ℕ)
    (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ) (run:TapeRow m→α→Guarded σ×ℕ)
    (u:Fin (outer m A)→α) (q:ActiveRecord σ m)
    (H:(wordGate ps b A inspect run u).1=some (some q)):ProducedBy run q:=by
  unfold wordGate at H;dsimp only at H;split at H
  · apply forwardCells_invariant (adaptiveTick ps b A inspect run) _ (fun _ z=>ProducedBy run z) _ _ _ u _ H
    · intro s h;contradiction
    intro i p good v z ok;exact adaptiveTick_produced ps b A inspect run p good i v z ok
  cases Option.some.inj H

#print axioms wordGate_produced
end KiwiLean.R412.BitWork
