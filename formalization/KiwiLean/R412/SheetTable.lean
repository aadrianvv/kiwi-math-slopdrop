import KiwiLean.R412.Sheet

/-!
# R412: the static chart discipline and its dynamic table

The side and auxiliary tests refer only to endpoint indices,
forced-zero pairs and observed coordinates. No zero test on the
unknown LP solution is a premise. The start-star relation is also
static. Recover the exact suppression table for every feasible
solution and level.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {X I B L E : Type*} {N n m : ℕ} {D b : ℝ}

namespace Ruler

variable (R : Ruler X n D)

def endpoint (x : X) := x = R.left ∨ x = R.right

def attached (x : X) := ∃ y, R.endpoint y ∧ (x = y ∨ R.tied x y)

def side (u : Bool) (x : X) := if u then R.ρ x else R.ρ R.right - R.ρ x

variable {R} {A : Threshold.Family I X} {f : X → X → ℝ} {v : Fin (n+1) → X → ℝ}
  {s K : ℝ} {x : X}

theorem Legal.end_zero (h : R.Legal A f v s K) (hx : R.attached x) : h.chain.endZero x := by
  obtain ⟨y,hy,rfl|ht⟩ := hx
  · exact ⟨_,hy,h.dist.metric.diag _⟩
  · exact ⟨_,hy,h.dist.zero _ _ ht⟩

end Ruler

namespace Sheet

variable (S : Sheet X I B L E N)

def Sides (P : Parts X E) :=
  ∀ j k : Fin P.n, j ≠ k → ∃ u : Bool,
    (10*S.D < (S.ruler (P.edge k)).side u (P.src k) →
      (S.ruler (P.edge j)).attached (P.src j)) ∧
    (10*S.D < (S.ruler (P.edge k)).side u (P.dst k) →
      (S.ruler (P.edge j)).attached (P.dst j))

def Ends (P : Parts X E) :=
  ∀ j : Fin P.n, (S.ruler (P.edge j)).attached (P.dst j)

def Start (P Q : Parts X E) :=
  ∀ j : Fin Q.n, (S.ruler (Q.edge j)).endpoint (Q.src j) ∨
    ∃ k : Fin P.n, Q.edge j = P.edge k ∧ Q.src j = P.src k

variable [Fintype L] [DecidableEq L]

structure Discipline (aux : X → Prop) (b : ℝ) : Prop where
  enough : ∀ x y, ∃ p, S.atlas.path x y p
  count : ∀ x y p, p ∈ S.atlas.choices x y → ((S.parts x y p).n:ℝ) ≤ b
  sides : ∀ x y p, p ∈ S.atlas.choices x y → S.Sides (S.parts x y p)
  ends : ∀ x y p, p ∈ S.atlas.choices x y → aux y → S.Ends (S.parts x y p)
  starts : ∀ x y p, p ∈ S.atlas.choices x y → ∀ z q, q ∈ S.atlas.choices x z →
    S.Start (S.parts x y p) (S.parts x z q)

variable {S} {aux : X → Prop} {J : S.Columns ↪ Fin m} {w : Fin m → ℝ}

def Valid.table (h : S.Valid J w) (A : S.Discipline aux b) (j : Fin (N+1)) :
    ChartTable S.atlas (fun e => (h.directions j e).chain) aux b where
  parts := S.parts
  enough := A.enough
  count := A.count
  zeros x y p hp i k hi := by
    obtain ⟨u,h₁,h₂⟩ := A.sides x y p hp i k hi
    exact ⟨u,fun hg => (h.directions j _).end_zero (h₁ hg),
      fun hg => (h.directions j _).end_zero (h₂ hg)⟩
  endZeros x y p hp ha i := (h.directions j _).end_zero (A.ends x y p hp ha i)
  starts := A.starts

theorem Discipline.local_size (A : S.Discipline aux b) {r : ℕ} (h : b+1 ≤ (2:ℝ)^r)
    (x y : X) (o : Option L) (hp : S.atlas.path x y (localRoute o)) :
    (S.parts x y (localRoute o)).n+1 ≤ 2^r := by
  have ht := (add_le_add_left (A.count x y _ (local_choice hp)) 1).trans h
  exact_mod_cast ht

end Sheet
end KiwiLean.R412.Adaptive
