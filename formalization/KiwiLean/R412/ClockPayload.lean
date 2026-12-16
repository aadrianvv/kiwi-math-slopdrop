import KiwiLean.R412.ClockKernel

/-!
# R412: the last rational score table belongs to the passing history

The tower alone is sufficient for separation. Keeping the last
memoized table as well makes the joint metric computable later.
The score statement and the passing statement refer to one and
the same history.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact
open Adaptive Adaptive.ExactLP Clock.ExactClock Shifts.Exact PrivateGrid

variable {X I : Type*} [Fintype X] [DecidableEq X] {m M N T : ℕ}

namespace Kit

def full (Q : Kit X I M N m) (x : X) (hm : 0 < M) (w : Script X M N T) :=
  evolve (Q.step hm) (Stage.start x hm) (N+1) w

theorem Models.full_spec {Q : Kit X I M N m} {C : Clock X I M N m} (H : Q.Models C)
    {x : X} {hm : 0 < M} {w : Script X M N T} {S : Stage X M} (h : Q.full x hm w = some S) :
    ∃ W, C.Complete W ∧ W.previous 0 = Clock.initial X ∧ W.tower = S.tower ∧
      S.tower.SelfNamed ∧ Scores S.previous (C.delta W N) := by
  have he : S.Good C (N+1) := evolve_spec (R := fun s n => Stage.Good s C n)
    (N := N+1) (Stage.start_good C x hm)
    (fun _ _ hj hr _ _ hu => H.step_spec hr (Nat.le_of_lt_succ hj) hu) le_rfl h
  obtain ⟨W,hW,hd,hT⟩ := he
  refine ⟨W,⟨⟨hW.carriers.1,fun _ hi => hW.carriers.2 _ (by omega)⟩,
    fun _ hi => hW.next _ (by omega),fun _ hi => hW.valid _ (by omega)⟩,
    hd,hT.tower.symm,by rw [hT.tower]; exact hT.named,?_⟩
  rw [← hW.next N (Nat.lt_succ_self N)]
  exact hT.previous

end Kit

namespace RandomClock

def PassedFull (Q : Point m → Kit X I M N m) (R : Point m → Clock X I M N m → Prop)
    (y : Point m) (S : Stage X M) :=
  ∃ (C : Clock X I M N m) (W : History X M),
    (Q y).Models C ∧ R y C ∧ C.values = y ∧ C.Input ∧ C.Complete W ∧
    W.previous 0 = Clock.initial X ∧ W.tower = S.tower ∧ S.tower.SelfNamed ∧
    C.Passing W ∧ Scores S.previous (C.delta W N)

variable {P : Point m → Prop} {d : Coordinates X m} {v : List X}
    {Q : Point m → Kit X I M N m} {R : Point m → Clock X I M N m → Prop}
    {y : Point m} {S : Stage X M}

theorem Supplies.passed_full (H : Supplies P d v Q R) (hy : P y)
    {hm : 0 < M} {x : X} {s : Kit.Script X M N T}
    (ht : (Q y).full x hm s = some S) (hi : inspect d v N y S.tower = none) :
    PassedFull Q R y S := by
  obtain ⟨C,hQ,hC,hd,hv,hx,hR⟩ := H y hy
  obtain ⟨W,hw,h0,he,hn,hs⟩ := hQ.full_spec ht
  rw [inspect,Option.map_eq_none_iff,← he,← hd,← hv,← hx] at hi
  refine ⟨C,W,hQ,hR,hx,hC,hw,h0,he,hn,?_,hs⟩
  rw [← he] at hn
  intro q hq
  exact (Coordinates.scan_iff C.data.complete C.data.positive ()).mp hi q
    (namedProbes_cover hn C.data.complete hq)

#print axioms Kit.Models.full_spec
#print axioms Supplies.passed_full
end RandomClock
end KiwiLean.R412.Bump.Exact
