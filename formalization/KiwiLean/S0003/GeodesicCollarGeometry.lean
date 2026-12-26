import KiwiLean.S0003.BallMetricTargets
/-! Collars around different pairs of genuine metric centers are disjoint
from the actual inter-pair distances; no coordinate disjointness is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric Set

def twinCollar {X:Type*} [PseudoMetricSpace X] (a b:X) (t:ℝ):Set X :=
  closedBall a t ∪ closedBall b t

theorem twinCollar_mono {X:Type*} [PseudoMetricSpace X] (a b:X) {t u:ℝ} (h:t≤u):
    twinCollar a b t ⊆ twinCollar a b u :=
  union_subset_union (closedBall_subset_closedBall h) (closedBall_subset_closedBall h)

theorem true_geodesic_collar_disjoint {X:Type*} [PseudoMetricSpace X] {t:ℝ}
    (a b c d:X) (sep:∀x∈({a,b}:Set X),∀y∈({c,d}:Set X),2*t<dist x y):
    Disjoint (twinCollar a b t) (twinCollar c d t) :=by
  have pair (x y:X) (h:2*t<dist x y):Disjoint (closedBall x t) (closedBall y t):=
    Metric.closedBall_disjoint_closedBall (by linarith only [h])
  have ac:=pair a c (sep a (by simp) c (by simp))
  have ad:=pair a d (sep a (by simp) d (by simp))
  have bc:=pair b c (sep b (by simp) c (by simp))
  have bd:=pair b d (sep b (by simp) d (by simp))
  exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨ac,ad⟩,
    Set.disjoint_union_right.mpr ⟨bc,bd⟩⟩

/-- A single local Lipschitz chart upper pushes both genuine coordinate
collars into the corresponding physical metric collars. -/
theorem twinCollar_mapsTo {H X:Type*} [PseudoMetricSpace H] [PseudoMetricSpace X]
    (φ:H→X) (a b:H) {t u K:ℝ} (t0:0≤t) (sub:t≤u) (k0:0≤K)
    (lip:∀x∈twinCollar a b u,∀y∈twinCollar a b u,dist (φ x) (φ y)≤K*dist x y):
    MapsTo φ (twinCollar a b t) (twinCollar (φ a) (φ b) (K*t)) :=by
  have au:a∈twinCollar a b u:=Or.inl (mem_closedBall_self (t0.trans sub))
  have bu:b∈twinCollar a b u:=Or.inr (mem_closedBall_self (t0.trans sub))
  intro x hx
  have xu:=twinCollar_mono a b sub hx
  rcases hx with hx|hx
  · exact Or.inl (mem_closedBall.mpr ((lip x xu a au).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) k0)))
  · exact Or.inr (mem_closedBall.mpr ((lip x xu b bu).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) k0)))

#print axioms true_geodesic_collar_disjoint
#print axioms twinCollar_mapsTo
end KiwiLean.S0003
