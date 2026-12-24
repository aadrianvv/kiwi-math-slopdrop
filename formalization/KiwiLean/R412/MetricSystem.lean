import KiwiLean.R412.SparseRows
import KiwiLean.R412.BaseRows

/-!
# R412: the rational coefficient arrays of the metric rows

All entries are actual coordinate indices. The system uses
two-sided boxes, diagonal and symmetry tests, directed triangle
rows, caps, base graph edge bounds and domination rows. Inactive
tests are literal zero rows.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Tests

variable {X J : Type*} {m : ℕ}

def between (u : J → Fin m) (l r : ℚ) : Tests (J ⊕ J) m :=
  merge (fun j => ⟨[],[u j],-l⟩) (fun j => ⟨[u j],[],r⟩)

theorem holds_between (u : J → Fin m) (l r : ℚ) (w : Fin m → ℝ) :
    (between u l r).Holds w ↔ ∀ j, w (u j) ∈ Set.Icc (l:ℝ) (r:ℝ) := by
  rw [between, holds_merge]
  simp [Holds,SparseRow.valid,cost,Set.mem_Icc,forall_and]

def box (m : ℕ) := between (id : Fin m → Fin m) (-2) 2

theorem holds_box (w : Fin m → ℝ) : (box m).Holds w ↔ ∀ i, |w i| ≤ 2 := by
  simp [box,holds_between,abs_le]

abbrev MetricIndex (X : Type*) :=
  ((X × X) ⊕ (X × X)) ⊕ X ⊕ (X × X) ⊕ (X × X × X)

def metric (f : X → X → Fin m) : Tests (MetricIndex X) m :=
  merge (between (fun p : X × X => f p.1 p.2) 0 1)
    (merge (fun i => ⟨[f i i],[],0⟩)
      (merge (fun p => ⟨[f p.1 p.2],[f p.2 p.1],0⟩)
        (fun p => ⟨[f p.1 p.2.2],[f p.1 p.2.1,f p.2.1 p.2.2],0⟩)))

theorem holds_metric (f : X → X → Fin m) (w : Fin m → ℝ) :
    (metric f).Holds w ↔ MetricRows (fun x y => w (f x y)) ∧ ∀ x y, w (f x y) ≤ 1 := by
  rw [metric,holds_merge,holds_between,holds_merge,holds_merge]
  simp only [Holds,SparseRow.valid,cost,Prod.forall,Set.mem_Icc,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,sub_zero,Rat.cast_zero,Rat.cast_one,sub_nonpos]
  constructor
  · rintro ⟨h,hh,hs,ht⟩
    exact ⟨⟨fun x y => (h x y).1,fun x => le_antisymm (hh x) (h x x).1,
      fun x y => le_antisymm (hs x y) (hs y x),ht⟩,fun x y => (h x y).2⟩
  · rintro ⟨h,hc⟩
    exact ⟨fun x y => ⟨h.nn x y,hc x y⟩,fun x => (h.diag x).le,
      fun x y => (h.sym x y).le,h.tri⟩

def edges (G : SimpleGraph X) (f : X → X → Fin m) (s : ℚ) : Tests (X × X) m :=
  fun p => guard (G.Adj p.1 p.2) ⟨[f p.1 p.2],[],1/s⟩

theorem holds_edges (G : SimpleGraph X) (f : X → X → Fin m) (s : ℚ) (w : Fin m → ℝ) :
    (edges G f s).Holds w ↔ ∀ x y, G.Adj x y → w (f x y) ≤ 1/(s:ℝ) := by
  simp only [Holds,edges,Prod.forall,valid_guard]
  simp [SparseRow.valid,cost]

def dominates (f g : X → X → Fin m) : Tests (X × X) m :=
  fun p => ⟨[g p.1 p.2],[f p.1 p.2],0⟩

theorem holds_dominates (f g : X → X → Fin m) (w : Fin m → ℝ) :
    (dominates f g).Holds w ↔ ∀ x y, w (g x y) ≤ w (f x y) := by
  simp [Holds,dominates,SparseRow.valid,cost]

end KiwiLean.R412.Adaptive.Tests
