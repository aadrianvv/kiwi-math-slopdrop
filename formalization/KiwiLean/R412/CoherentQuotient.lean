import KiwiLean.R412.RouteEnumeration
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# R412 §§4–5: quotient pseudometric with a coherent choice of lift

The projected distance is a minimum *after* taking the maximum over
all directional clocks and the radial term. A single minimizing route
attains that value simultaneously, even with an infinite lift space.
The argument uses local realization of charts and the explicit finite
enumeration, not an assumed triangle inequality downstairs.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412

variable {X Y I L B : Type*}

/-- Read distances from any one of several pseudometrics on the same set. -/
abbrev pdist (D : PseudoMetricSpace Y) : Y → Y → ℝ :=
  @dist Y (@PseudoMetricSpace.toDist Y D)

/-- The hypotheses are all upstairs. `read` records the chart of an
actual pair of lifts; `follow` lifts an arbitrary valid path starting
on the prescribed sheet, simultaneously for *all* coordinate families. -/
structure Realizes (G : Links B L) (tag : X → B) (proj : Y → X)
    (C : I → ChartCost X L) (D : I → PseudoMetricSpace Y) : Prop where
  onto : Function.Surjective proj
  read : ∀ u v, ∃ p, Route.valid G (tag (proj u)) (tag (proj v)) p ∧
    ∀ i, (C i).cost (proj u) (proj v) p = pdist (D i) u v
  follow : ∀ u y p, Route.valid G (tag (proj u)) (tag y) p →
    ∃ v, proj v = y ∧ ∀ i, (C i).cost (proj u) y p = pdist (D i) u v

/-- Descend an attained fibre minimum to a genuine Mathlib pseudometric.
The lift chosen at the intermediate vertex can be used again for the
second side of the triangle. -/
theorem fibre_min_pseudometric (proj : Y → X) (ho : Function.Surjective proj)
    (D : PseudoMetricSpace Y) (d : X → X → ℝ)
    (hle : ∀ u v, d (proj u) (proj v) ≤ pdist D u v)
    (hatt : ∀ u y, ∃ v, proj v = y ∧ d (proj u) y = pdist D u v) :
    ∃ Q : PseudoMetricSpace X, pdist Q = d := by
  let _ := D
  have hzero (x : X) : d x x = 0 := by
    obtain ⟨u,rfl⟩ := ho x
    obtain ⟨v,_,he⟩ := hatt u (proj u)
    exact le_antisymm ((hle u u).trans_eq (dist_self u)) (he ▸ dist_nonneg)
  have hcomm (x y : X) : d x y ≤ d y x := by
    obtain ⟨u,rfl⟩ := ho y
    obtain ⟨v,rfl,he⟩ := hatt u x
    exact (hle v u).trans_eq ((dist_comm v u).trans he.symm)
  have htri (x y z : X) : d x z ≤ d x y + d y z := by
    obtain ⟨u,rfl⟩ := ho x
    obtain ⟨v,rfl,he⟩ := hatt u y
    obtain ⟨w,rfl,hf⟩ := hatt v z
    rw [he,hf]
    exact (hle u w).trans (dist_triangle u v w)
  exact ⟨{ dist := d, dist_self := hzero, dist_comm := fun x y =>
    le_antisymm (hcomm x y) (hcomm y x), dist_triangle := htri },rfl⟩

variable [Fintype I] [Nonempty I]

@[instance_reducible] def maxMetric (D : I → PseudoMetricSpace Y) : PseudoMetricSpace Y where
  dist u v := univ.sup' univ_nonempty fun i => pdist (D i) u v
  dist_self u := by
    simp
  dist_comm u v := by
    have hc (i : I) : pdist (D i) u v = pdist (D i) v u := @dist_comm Y (D i) u v
    exact congrArg (fun f : I → ℝ => univ.sup' univ_nonempty f) (funext hc)
  dist_triangle u v w := by
    apply sup'_le
    intro i hi
    exact (@dist_triangle Y (D i) u v w).trans
      (add_le_add (le_sup' (fun j => pdist (D j) u v) hi)
        (le_sup' (fun j => pdist (D j) v w) hi))

theorem commonMax_of_cost_eq {D : I → PseudoMetricSpace Y}
    {C : I → ChartCost X L} {x y : X} {p : Route L} {u v : Y}
    (h : ∀ i, (C i).cost x y p = pdist (D i) u v) :
    commonMax C x y p = pdist (maxMetric D) u v :=
  congrArg (fun f : I → ℝ => univ.sup' univ_nonempty f) (funext h)

/-- The coherent minimum over all lifts is a pseudometric, computed
by minimizing the maximum over the host-only list. In particular every
component on the same selected route is bounded by the quotient. -/
theorem coherent_quotient [Fintype L] [DecidableEq L] {G : Links B L}
    {tag : X → B} {proj : Y → X} {C : I → ChartCost X L}
    {D : I → PseudoMetricSpace Y} (h : Realizes G tag proj C D) :
    ∃ (Q : PseudoMetricSpace X) (best : X → X → Route L),
      (∀ x y, best x y ∈ Route.candidates L ∧ Route.valid G (tag x) (tag y) (best x y) ∧
        pdist Q x y = commonMax C x y (best x y) ∧
        (∀ i, (C i).cost x y (best x y) ≤ pdist Q x y) ∧
        ∀ p, Route.valid G (tag x) (tag y) p → pdist Q x y ≤ commonMax C x y p) ∧
      (∀ u v, pdist Q (proj u) (proj v) ≤ pdist (maxMetric D) u v) ∧
      ∀ u y, ∃ v, proj v = y ∧ pdist Q (proj u) y = pdist (maxMetric D) u v := by
  have path (x y : X) : ∃ p, Route.valid G (tag x) (tag y) p := by
    obtain ⟨u,rfl⟩ := h.onto x
    obtain ⟨v,rfl⟩ := h.onto y
    obtain ⟨p,hp,_⟩ := h.read u v
    exact ⟨p,hp⟩
  choose best hfinite hvalid hmin using fun x y => finite_common_min G C x y (path x y)
  let d (x y : X) := commonMax C x y (best x y)
  have hle (u v : Y) : d (proj u) (proj v) ≤ pdist (maxMetric D) u v := by
    obtain ⟨p,hp,he⟩ := h.read u v
    exact (hmin _ _ p hp).trans_eq (commonMax_of_cost_eq he)
  have hatt (u : Y) (y : X) :
      ∃ v, proj v = y ∧ d (proj u) y = pdist (maxMetric D) u v := by
    obtain ⟨v,hv,he⟩ := h.follow u y _ (hvalid _ _)
    exact ⟨v,hv,commonMax_of_cost_eq he⟩
  obtain ⟨Q,hQ⟩ := fibre_min_pseudometric proj h.onto (maxMetric D) d hle hatt
  refine ⟨Q,best,?_⟩
  rw [hQ]
  exact ⟨fun x y => ⟨hfinite x y,hvalid x y,rfl,cost_le_commonMax C x y _,hmin x y⟩,
    hle,hatt⟩

end KiwiLean.R412
