module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# R399 §§3–5: binary traces, static clusters and probes

The row and column sorts may be different. For an undirected graph
instantiate both by the vertices and take `row := G.Adj`, always open
adjacency. Part labels need not be canonical representatives.
-/

@[expose] public section

set_option autoImplicit false
open Finset
open scoped Classical

noncomputable section

namespace KiwiLean.R399

variable {R C B : Type*} (row : R → C → Prop)

/-- The set of columns where this row has a one. -/
def trace (X : Finset C) (u : R) : Finset C := X.filter (row u)

/-- Pointwise agreement on a column set. -/
def Agree (X : Finset C) (u v : R) : Prop := ∀ x ∈ X, row u x = row v x

/-- Columns at which two binary rows differ. -/
def disagree (X : Finset C) (u v : R) : Finset C :=
  X.filter fun x => row u x ≠ row v x

/-- Part labels on which adjacency to x is nonconstant. -/
def mixedParts (part : R → B) (parts : Finset B) (x : C) : Finset B :=
  parts.filter fun c => ∃ u v, part u = c ∧ part v = c ∧ row u x ≠ row v x

/-- Linear trace growth on every nonempty column set. -/
def TraceBound [Fintype R] (a : ℕ) : Prop :=
  ∀ X : Finset C, X.Nonempty → (univ.image (trace row X)).card ≤ a*X.card

/-- A probe hits every pair of rows differing on at least h columns.
The quantifier is over all rows, not just the two rows of one event. -/
def Probe (h : ℕ) (Z W : Finset C) : Prop :=
  W ⊆ Z ∧ ∀ u v, h ≤ (disagree row Z u v).card → ¬Agree row W u v

/-- Output specification for the static clustering argument in §3. -/
structure StaticClusters (X : Finset C) (part : R → B) (parts : Finset B)
    (a k q : ℕ) : Prop where
  inside : ∀ u, part u ∈ parts
  size : parts.card * q ≤ 2*a*X.card
  diameter : ∀ u v, part u = part v → (disagree row X u v).card ≤ 2*k^2
  crossing : ∀ x ∈ X, (mixedParts row part parts x).card ≤ 2*a

theorem mem_trace {X : Finset C} {x : C} {u : R} :
    x ∈ trace row X u ↔ x ∈ X ∧ row u x := mem_filter

theorem mem_disagree {X : Finset C} {x : C} {u v : R} :
    x ∈ disagree row X u v ↔ x ∈ X ∧ row u x ≠ row v x := mem_filter

theorem agree_iff_trace {X : Finset C} {u v : R} :
    Agree row X u v ↔ trace row X u = trace row X v := by
  constructor
  · intro h
    ext x
    by_cases hx : x ∈ X
    · simp [mem_trace,hx,h x hx]
    · simp [mem_trace,hx]
  · intro h x hx
    apply propext
    simpa only [mem_trace,hx,true_and] using congrArg (fun t => x ∈ t) h |>.to_iff

end KiwiLean.R399
