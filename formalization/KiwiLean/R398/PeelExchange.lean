import KiwiLean.R398.PeelNested

/-!
# Qualitative order across a tile replacement

An order correspondence matches identical physical boundary points.
On the replacement arc it may use any old boundary point on the
removed tile. It need not be continuous. The only quantitative
input is the diameter of individual tiles in the old disk chart.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Exchange {V W : Set Site} (D : Pointed V) (E : Pointed W) (p : Site) where
  finite : V.Finite
  zero : (0:Site) ∈ V
  member : p ∈ V
  kept : W = keep V p
  start : D.map D.d ∈ tile p
  finish : E.map E.d ∈ tile p
  A : ℝ → ℝ
  mono : Monotone A
  cycle : ∀ t, A (t+2*π) = A t + 2*π
  matchEdge : ∀ t, E.map (D.d * direction t) = D.edge (A t) ∨
    (E.map (D.d * direction t) ∈ tile p ∧ D.edge (A t) ∈ tile p)

namespace Exchange

variable {V W : Set Site} {p : Site} {D : Pointed V} {E : Pointed W}
    {r : ℝ} (B : Exchange D E p)

include B

theorem sub : W ⊆ V := by rw [B.kept];exact fun _ h => (keep_mem h).1

theorem lower (mesh : D.Mesh r) (rp : 0 ≤ r) (rs : r < 1) :
    (1-r)*radius V ≤ radius W := by
  rw [B.kept]
  exact D.toDiskMap.retain B.finite B.zero B.member mesh rp rs D.unit B.start

theorem replaced {t : ℝ} (small : ‖D.change E (direction t)‖ < 1) :
    E.map (D.d * direction t) ∈ tile p := by
  rw [D.change_norm] at small
  have new := E.toDiskMap.map_closure (D.closed t)
  have old := D.toDiskMap.inside (closure_mono (tileRegion_mono B.sub) new) small
  have border := E.toDiskMap.boundary
    (show ‖D.d * direction t‖ = 1 by rw [norm_mul,D.unit,Boundary.unit,one_mul])
  apply replacement_tile (p := p) B.finite old
  · rwa [← B.kept]
  · rwa [← B.kept]

theorem close (mesh : D.Mesh r) {t : ℝ} (hit : E.map (D.d * direction t) ∈ tile p) :
    dist (D.change E (direction t)) 1 ≤ r := by
  rw [Pointed.change,← at_zero,← D.relative_edge 0,D.relative_dist,D.edge_zero]
  exact mesh p B.member _ hit _ B.start

def move (mesh : D.Mesh r) (rp : 0 ≤ r) (rs : r < 1) : Move r where
  F := D.change E
  regular := D.smooth E B.sub
  zero := D.change_zero E
  boundary := D.change_boundary E B.sub
  defect := by
    rw [D.change_deriv,Complex.ofReal_re,sub_le_comm,le_div_iff₀ D.toDiskMap.pos]
    exact B.lower mesh rp rs

def matching (mesh : D.Mesh r) (rp : 0 ≤ r) (rs : r < 1) : (B.move mesh rp rs).Match where
  A := B.A
  mono := B.mono
  cycle := B.cycle
  agrees t := by
    change dist (D.relative (E.map (D.d * direction t))) (direction (B.A t)) ≤ r
    rw [← D.relative_edge (B.A t),D.relative_dist]
    rcases B.matchEdge t with eq|⟨a,b⟩
    · rwa [eq,dist_self]
    · exact mesh p B.member _ a _ b

end Exchange
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
