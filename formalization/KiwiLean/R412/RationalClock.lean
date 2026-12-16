import KiwiLean.R412.RationalLevel
import KiwiLean.R412.CanonicalProbes

/-!
# R412: the executable input tables for clock evaluation

A rational kit contains no metric spaces or real parameters. The
geometric clock serves as a semantic model of its data. Every path
distance is evaluated by the same Bellman routine as in the actual
probe test, with centers read using the executable seed convention.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact Adaptive Clock.ExactClock

structure Kit (X I : Type*) (M N m : ℕ) where
  values : Point m
  coor : Coordinates X m
  vertices : List X
  labels : Weights I X
  K : ℚ
  b : ℚ
  s : ℕ → ℚ
  profile : ℕ → X → X → ℚ
  blocked : ℕ → Finset X

namespace Kit
variable {X I : Type*} {M N m : ℕ}

structure Models (Q : Kit X I M N m) (C : Clock X I M N m) : Prop where
  values : Q.values = C.values
  coor : Q.coor = C.coor
  vertices : Q.vertices = C.vertices
  labels : Q.labels.Models C.labels
  K : (Q.K:ℝ) = C.K
  b : (Q.b:ℝ) = C.b
  s : ∀ j ≤ N, (Q.s j:ℝ) = C.s j
  profile : ∀ j ≤ N, Scores (Q.profile j) (C.profile j)
  blocked : ∀ j ≤ N, Q.blocked j = C.blocked j

variable [Fintype X] [DecidableEq X] (Q : Kit X I M N m)

def path (T : Tower X M) (h : ℕ) (t : Cell X M) (x y : X) :=
  let c := centresWith T T.fastSeed h t T.fallback
  let edges := fun u v => Q.coor.base h u v ::
    (List.range h).map fun i => Q.coor.extra h i (c i) u v
  cost Q.values (Bellman.shortest edges (Q.coor.base h) Q.values Q.vertices x y)

def layer (T : Tower X M) (h : ℕ) (previous : X → X → ℚ) : Layer X (Cell X M) where
  carriers t := univ.filter fun x => T.color h t.1 x = t.2
  blocked := Q.blocked h
  previous := previous
  profile := Q.profile h
  path := Q.path T h

variable {Q} {C : Clock X I M N m} {W : History X M} {h : ℕ} {a : X → X → ℚ}

lemma centers_eq {T : Tower X M} (H : T.SelfNamed) (h : ℕ) (t : Cell X M) (y : X) :
    centresWith T T.fastSeed h t y = T.centres h t y := by
  funext i
  simp only [centresWith,Tower.centres,Tower.ancestor,
    climbWith_eq _ _ (Tower.fastSeed_eq H),Tower.fastSeed_eq H]

lemma Models.path_eq (H : Q.Models C) (ht : W.tower.SelfNamed)
    (hh : h ≤ N) (t : Cell X M) :
    Scores (Q.path W.tower h t) ((C.level W h).path t) := by
  intro x y
  simp only [path,centers_eq ht,H.coor,H.values,H.vertices]
  exact (C.data.path_eq _ hh x y).symm

theorem Models.layer_eq (H : Q.Models C) (ht : W.tower.SelfNamed)
    (hh : h ≤ N) (ha : Scores a (W.previous h)) :
    (Q.layer W.tower h a).Models (C.level W h) := by
  refine ⟨?_,H.blocked _ hh,ha,H.profile _ hh,H.path_eq ht hh⟩
  funext t
  ext x
  rw [Clock.level,Tower.cells_iff]
  simp [layer]

#print axioms Models.layer_eq
end Kit
end KiwiLean.R412.Bump.Exact
