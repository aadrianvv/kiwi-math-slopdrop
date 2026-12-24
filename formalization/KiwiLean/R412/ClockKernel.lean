import KiwiLean.R412.ClockTape

/-!
# R412: the trial object and row oracle for the randomized clock search

A trial is the tower of actual cells from a complete generated history.
There are no representative guesses or probe inputs. All row estimates
are uniform over the chosen tower. In particular a single witness works
simultaneously for all future random tapes.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact.RandomClock
open Adaptive Adaptive.ExactLP Clock.ExactClock

variable {X I Y ι : Type*} [Fintype X] [DecidableEq X] {m M N : ℕ}

def Supplies (P : Point m → Prop) (d : Coordinates X m) (v : List X)
    (Q : Point m → Kit X I M N m) (R : Point m → Clock X I M N m → Prop) :=
  ∀ y, P y → ∃ C : Clock X I M N m,
    (Q y).Models C ∧ C.Input ∧ C.coor = d ∧ C.vertices = v ∧ C.values = y ∧ R y C

def Passed (Q : Point m → Kit X I M N m) (R : Point m → Clock X I M N m → Prop)
    (y : Point m) (A : Tower X M) :=
  ∃ (C : Clock X I M N m) (W : History X M),
    (Q y).Models C ∧ R y C ∧ C.values = y ∧ C.Input ∧ C.Complete W ∧
    W.previous 0 = Clock.initial X ∧ W.tower = A ∧ A.SelfNamed ∧ C.Passing W

def inspect (d : Coordinates X m) (v : List X) (N : ℕ) (y : Point m) (A : Tower X M) :=
  (d.scan v (fun _ _ => namedProbes (N := N) A v) (fun _ _ _ => ()) () y).map Prod.fst

variable {P : Point m → Prop} {d : Coordinates X m} {v : List X}
    {Q : Point m → Kit X I M N m} {R : Point m → Clock X I M N m → Prop}
    {y a b : Point m} {A : Tower X M}

omit [Fintype X] [DecidableEq X] in
lemma Supplies.positive (H : Supplies P d v Q R) (y : Point m) (hy : P y) :
    d.Positive N y := by
  obtain ⟨C,_,_,hd,_,hx,_⟩ := H y hy
  rw [← hd,← hx]
  exact C.data.positive

theorem Supplies.passed (H : Supplies P d v Q R) (hy : P y)
    {T : ℕ} {hm : 0 < M} {x : X} {s : Kit.Script X M N T}
    (ht : (Q y).build x hm s = some A) (hi : inspect d v N y A = none) :
    Passed Q R y A := by
  obtain ⟨C,hQ,hC,hd,hv,hx,hR⟩ := H y hy
  obtain ⟨W,hw,h0,he,hn⟩ := hQ.build_spec ht
  rw [inspect,Option.map_eq_none_iff] at hi
  refine ⟨C,W,hQ,hR,hx,hC,hw,h0,he,hn,?_⟩
  subst A
  subst d
  subst v
  subst y
  intro q hq
  exact (Coordinates.scan_iff C.data.complete C.data.positive ()).mp hi q
    (namedProbes_cover hn C.data.complete hq)

variable [PseudoMetricSpace Y] {w : Fin m → ℝ} {scales : ℕ → ℝ} {f : X → Y}

theorem Supplies.cut (H : Supplies P d v Q R) (hv : ∀ x, x ∈ v)
    (hW : d.Witness w scales f N)
    (hb : ∀ i p, List.length p ≤ (N+1)*Fintype.card X → w i ≤ cost w p → b i ≤ cost b p)
    (hy : P y) (hi : inspect d v N y A = some a) :
    Failed (cutBound N (Fintype.card X)) y a b ∧
    ∀ j, Short (cutBound N (Fintype.card X)) (a j) := by
  obtain ⟨⟨c,t⟩,hc,rfl⟩ := Option.map_eq_some_iff.mp hi
  refine ⟨?_,scan_short d hv hc⟩
  have ha := hW.path_tests hv H.positive (fun _ _ => namedProbes (N := N) A v)
    (fun _ _ _ => ()) () y c t hy hc
  obtain ⟨i,p,rfl,hl,hh,hz,he⟩ := ha
  exact path_failure hl hh hz (hb i _ ((flatten_bound p hh).trans (Nat.mul_le_mul_right _ hl)) he)

#print axioms Supplies.passed
#print axioms Supplies.cut
end KiwiLean.R412.Bump.Exact.RandomClock
