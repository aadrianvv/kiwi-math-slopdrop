import KiwiLean.R412.StarBalance
import KiwiLean.R412.TreePotential

/-!
# R412: actual tree projections certify all local transports

Index each finite split tree by the short edges of one cluster
and its outgoing links. A label projects to an endpoint on each
cut, except for its own edge when interior. The resulting
one-star potential identity certifies every stay and single hop
of the matrix, with no supplied waypoint order.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan
open Adaptive

variable {X B L E Y : Type*} [Fintype L] {A : Atlas X B L}
  [MetricSpace Y] {D : ℝ} (P : StarPlan A E) (T : Host Y E)
  (C : E → ProjectionAxis X D) (F : X → Y)

abbrev Active (c : B) := ↥(P.short c) ⊕ ↥(StarData.outgoing A c)

def baseEdge (c : B) : P.Active c → E
  | .inl e => e.val
  | .inr l => P.long l.val

def views (c : B) (x : X) (i : P.Active c) := P.place T C (P.baseEdge c i) x

theorem sum_views (φ : Y → ℝ) (c : B) (x : X) :
    ∑ i, φ (P.views T C c x i) = P.potential T C φ c x := by
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    ((P.short c).sum_coe_sort (fun e => φ (P.place T C e x)))
    ((StarData.outgoing A c).sum_coe_sort (fun l => φ (P.place T C (P.long l) x)))

structure Projections (V : B → Type*) where
  tree : ∀ c, SplitTree (V c) (P.Active c)
  vertex : ∀ c, V c → Y
  gate : ∀ l, P.place T C (P.long l) (A.gate l) = F (A.gate l)
  projected : ∀ c x, A.tag x = c → (tree c).Projected (vertex c) (F x) (P.views T C c x)

variable [DecidableEq L] {P T C F} {W : B → Type*}

omit [DecidableEq L] in
theorem Projections.centered (h : P.Projections T C F W) : P.Centered T C F := by
  refine ⟨h.gate,fun c x y hx hy φ => ?_⟩
  rw [← P.sum_views,← P.sum_views]
  exact (h.projected c x hx).difference φ (h.projected c y hy)

theorem Projections.carries (h : P.Projections T C F W) (x y : X) (o : Option L)
    (hp : A.path x y (localRoute o)) :
    (P.parts x y (localRoute o)).Carries T C (F x) (F y) :=
  h.centered.carries x y o hp

end KiwiLean.R412.StarPlan
