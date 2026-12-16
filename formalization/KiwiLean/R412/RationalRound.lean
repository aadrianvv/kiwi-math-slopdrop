import KiwiLean.R412.RationalLimit
import KiwiLean.R412.RationalPanel
import KiwiLean.R412.RationalTerminal
import KiwiLean.R412.TapeProduct

/-!
# R412: the solver, the final partition batches and the common grid

This is an executable finite-tape pipeline on explicit rational and
discrete data. In particular neither an LP witness, a successful
tower, the joint metric, the balancing pairs nor an overload predicate
are parameters of the program. Output keeps the point, tower, table
and coloring needed to use an accepted draw.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Perturbation.Exact
open Bump Bump.Exact Adaptive Adaptive.ExactLP

structure Menu (X I E A : Type*) where
  names : A → Name X E
  width : A → ℚ
  label : I → X
  raw : E → X → ℚ
  forbidden : E → Finset X
  D : ℚ
  Δ : ℚ
  extras : ℕ

structure Report (X E : Type*) (M m : ℕ) where
  y : Point m
  tower : Tower X M
  charge : ℕ
  d : X → X → ℚ
  S : Signals X E

structure Accepted (X E : Type*) (M m l k : ℕ) where
  report : Report X E M m
  colors : Paint X l M
  grid : Slots X E l M → Fin k

abbrev Supply (X E : Type*) [Fintype X] (M N m l k T t : ℕ) :=
  RandomClock.Tape X M N m T × Blocks X l M t × (Slots X E l M → Fin k)

namespace Menu

variable {X I E A L ι : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype A] [Fintype ι] [DecidableEq ι] {M N m l k T t : ℕ} {n : E → ℕ}
    (Z : Menu X I E A) (B : Tables X I L E N m n)

def report (l : ℕ) (s : Progress (Stage X M) m) (r : Stage X M) : Report X E M m where
  y := s.x
  tower := r.tower
  charge := s.charge
  d := B.terminal Z.D Z.raw s.x r
  S := signals B M l Z.D (ampScale Z.Δ M) Z.raw Z.forbidden s.x

def generate (l : ℕ) (P : System ι m) (o : List ι) (b : ℕ)
    (x : X) (hm : 0 < M) (u : RandomClock.Tape X M N m T) :=
  (RandomClock.solveFull P o b B.coor B.vertices (B.kit M) x hm T u).bind
    fun s => s.found.map (Z.report B l s)

def ceilingQ (M l : ℕ) :=
  limit M N (Fintype.card E) l (Fintype.card A) (Fintype.card X) Z.extras B.b Z.Δ B.K

def fails (s : Report X E M m) (c : Paint X l M) (σ : Slots X E l M → Fin k) :=
  check Z.names Z.width B.labels Z.label s.S s.d c (Z.ceilingQ B M l) σ

def filterGrid (s : Report X E M m) (c : Paint X l M) (σ : Slots X E l M → Fin k) :
    Option (Accepted X E M m l k) :=
  if Z.fails B s c σ then none else some ⟨s,c,σ⟩

def run (P : System ι m) (o : List ι) (b : ℕ) (x : X) (hm : 0 < M)
    (u : Supply X E M N m l k T t) :=
  (Z.generate B l P o b x hm u.1).bind fun s =>
    (paint s.d B.vertices hm u.2.1).bind fun c => Z.filterGrid B s c u.2.2

omit [DecidableEq E] [Fintype A] in
theorem generate_iff {P : System ι m} {o : List ι} {b : ℕ} {x : X} {hm : 0 < M}
    {u : RandomClock.Tape X M N m T} {s : Report X E M m} :
    Z.generate B l P o b x hm u = some s ↔
      ∃ p r, RandomClock.solveFull P o b B.coor B.vertices (B.kit M) x hm T u = some p ∧
        p.found = some r ∧ Z.report B l p r = s := by
  rw [generate,Option.bind_eq_some_iff]
  simp only [Option.map_eq_some_iff]
  exact ⟨fun ⟨p,h,r,hr,he⟩ => ⟨p,r,h,hr,he⟩,fun ⟨p,r,h,hr,he⟩ => ⟨p,h,r,hr,he⟩⟩

theorem run_iff {P : System ι m} {o : List ι} {b : ℕ} {x : X} {hm : 0 < M}
    {u : Supply X E M N m l k T t} {a : Accepted X E M m l k} :
    Z.run B P o b x hm u = some a ↔
    Z.generate B l P o b x hm u.1 = some a.report ∧
    paint a.report.d B.vertices hm u.2.1 = some a.colors ∧
    Z.fails B a.report a.colors u.2.2 = false ∧ a.grid = u.2.2 := by
  rw [run,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨c,hc,he⟩ := Option.bind_eq_some_iff.mp h
    rw [filterGrid] at he
    split at he
    · contradiction
    next ht =>
      obtain rfl := Option.some.inj he
      exact ⟨hs,hc,Bool.eq_false_iff.mpr ht,rfl⟩
  rintro ⟨hs,hc,hh,hg⟩
  exact ⟨a.report,hs,Option.bind_eq_some_iff.mpr ⟨a.colors,hc,by
    simp only [filterGrid,hh,Bool.false_eq_true,ite_false]
    rw [← hg]⟩⟩

#print axioms generate_iff
#print axioms run_iff
end Menu
end KiwiLean.R412.Perturbation.Exact
