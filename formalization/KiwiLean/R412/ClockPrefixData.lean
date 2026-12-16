import KiwiLean.R412.ClockMemo
import KiwiLean.R412.ColorTape

/-!
# R412: the causal invariant of the executable state

The geometric history is a proof witness only. Between levels the
program carries a tower and one rational table. Appending a successful
draw preserves the geometric prefix and the self-labelled convention.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Exact
open Shifts Shifts.Exact Clock

variable {X I : Type*} [Fintype X] [DecidableEq X] {M N m h : ℕ}

namespace Stage

structure Tracks (S : Stage X M) (W : History X M) (h : ℕ) : Prop where
  named : W.tower.SelfNamed
  tower : S.tower = W.tower
  previous : Scores S.previous (W.previous h)

def Good (S : Stage X M) (C : Clock X I M N m) (h : ℕ) : Prop :=
  ∃ W, C.Ready W h ∧ W.previous 0 = initial X ∧ S.Tracks W h

variable {S : Stage X M} {W : History X M} {C : Clock X I M N m}

lemma start_good (C : Clock X I M N m) (x : X) (hm : 0 < M) :
    (start x hm).Good C 0 := by
  let W : History X M :=
    ⟨(start x hm).tower,fun _ => ⟨fun _ _ => x,fun _ _ _ => x⟩,fun _ => initial X⟩
  refine ⟨W,⟨⟨fun _ _ _ => rfl,fun _ h => by omega⟩,fun _ h => by omega,
    fun _ h => by omega⟩,rfl,⟨fun _ _ _ => rfl,rfl,?_⟩⟩
  exact fun _ _ => Rat.cast_zero

omit [Fintype X] [DecidableEq X] in
lemma Tracks.updated (H : S.Tracks W h) (c : Colors X (Cell X M) M) :
    S.Tracks (Clock.update W h c) h := ⟨H.named,H.tower,H.previous⟩

omit [Fintype X] [DecidableEq X] in
lemma Tracks.install (H : S.Tracks W h) {D : PseudoMetricSpace X} {d : X → X → ℚ}
    (hd : Scores d D) {q : Fin M → X → X} {p : X → Fin M}
    (hi : ∀ i x, q i (q i x) = q i x) :
    (S.install h q p d).Tracks (append W h D q p) (h+1) := by
  refine ⟨?_,?_,?_⟩
  · intro j i x
    by_cases hj : j = h+1
    · subst j
      simp only [append,Function.update_self]
      exact hi i x
    simp only [append,Function.update_of_ne hj]
    exact H.named j i x
  · simp only [Stage.install,append,H.tower]
  simp only [Stage.install,append,Function.update_self]
  exact hd

lemma completes (H : S.Good C (N+1)) :
    ∃ W, C.Complete W ∧ W.previous 0 = initial X ∧ W.tower = S.tower ∧ S.tower.SelfNamed := by
  obtain ⟨W,hW,hd,hT⟩ := H
  exact ⟨W,⟨⟨hW.carriers.1,fun _ hi => hW.carriers.2 _ (by omega)⟩,
    fun _ hi => hW.next _ (by omega),fun _ hi => hW.valid _ (by omega)⟩,
    hd,hT.tower.symm,by rw [hT.tower]; exact hT.named⟩

end Stage

namespace Kit

variable (Q : Kit X I M N m) (S : Stage X M) (h : ℕ)

def atLevel := Q.layer S.tower h S.previous

def table (c : Colors X (Cell X M) M) :=
  square Q.vertices (Q.delta S.tower h S.previous c)

variable {Q S h} {W : History X M} {C : Clock X I M N m}

omit [Fintype X] [DecidableEq X] in
lemma Models.cover (H : Q.Models C) (x : X) : x ∈ Q.vertices := by
  rw [H.vertices]
  exact C.data.complete x

lemma Models.atLevel_eq (H : Q.Models C) (ht : S.Tracks W h) (hh : h ≤ N) :
    (Q.atLevel S h).Models (C.level W h) := by
  rw [atLevel,ht.tower]
  exact H.layer_eq ht.named hh ht.previous

lemma Models.table_eq (H : Q.Models C) (ht : S.Tracks W h) (hh : h ≤ N)
    (c : Colors X (Cell X M) M) :
    Scores (Q.table S h c) (C.delta (Clock.update W h c) h) := by
  have he := H.delta_eq (W := Clock.update W h c) ht.named hh ht.previous
  rw [table,square_eq H.cover,ht.tower]
  simpa only [Clock.update,Function.update_self] using he

#print axioms Stage.start_good
#print axioms Models.table_eq
end Kit
end KiwiLean.R412.Bump.Exact
