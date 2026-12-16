import KiwiLean.R398.PeelPhysicalStep

/-!
# Choosing nearby vertices and reading off the white arc

A boundary vertex on the very same tile as an ideal marked point
automatically has a nearby angular offset. White-edge midpoints
on the white arc, in turn, supply the terminal gauge estimate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed

variable {V : Set Site} (D : Pointed V)

/-- The chosen vertex and the ideal mark lie on a common tile. -/
def Pins (a b : Triple) : Prop :=
  ∀ k, a k ∈ Icc 0 (2*π) ∧ ∃ x ∈ V, D.edge (a k) ∈ tile x ∧ D.edge (b k) ∈ tile x

theorem edge_dist (a b : ℝ) :
    dist (D.project (D.edge a)) (D.project (D.edge b)) = dist (direction a) (direction b) := by
  rw [← D.relative_dist,D.relative_edge,D.relative_edge]

theorem pins_near {a b : Triple} {r : ℝ} (m : D.Mesh r) (pos : 0 < r)
    (tiny : r ≤ 1/100) (pin : D.Pins a b) (central : Central b) : ‖a-b‖ ≤ 2*r := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*r)).mpr
  intro k
  obtain ⟨⟨al,ar⟩,x,hx,ax,bx⟩ := pin k
  obtain ⟨bl,br⟩ := le_min_iff.mp (central k)
  have close := m x hx _ ax _ bx
  rw [D.edge_dist] at close
  have cmp := no_wrap (u := 8*r) (b := a k) (a := b k) (by positivity)
    (by rw [abs_le];constructor <;> linarith only [al,ar,bl,br,tiny])
    (by linarith only [close])
  rw [Pi.sub_apply,Real.norm_eq_abs]
  linarith only [cmp]

def WhiteArc (W : Set Site) (x : ℝ) : Prop :=
  ∀ s ∈ V, ∀ t ∈ W, adjacent s t →
    ∃ a ∈ Icc 0 (2*π-x), middle s t = D.edge a

def coord (s : Site) := dist (D.project (center s)) D.d

def gauge {W : Set Site} {x ε r : ℝ} (fin : V.Finite) (arc : D.WhiteArc W x)
    (diameter : D.Mesh r) (small : r ≤ ε) (stop : 2*π-x ≤ ε) : Gauge V W ε where
  finite := fin
  chart := D.toDiskMap.chart
  project := D.project
  tip := D.d
  unit := D.unit
  inverse _ hz := D.left (ball_subset_closedBall hz)
  diameter _ hs _ hz _ hw := (diameter _ hs _ hz _ hw).trans small
  edge s hs t ht adj := by
    obtain ⟨a,⟨l,u⟩,eq⟩ := arc s hs t ht adj
    have z : D.project (D.edge 0) = D.d := by rw [D.edge_project,at_zero,mul_one]
    rw [eq,← z,D.edge_dist]
    exact (Boundary.upper _ _).trans (by rw [sub_zero,abs_of_nonneg l];exact u.trans stop)

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
