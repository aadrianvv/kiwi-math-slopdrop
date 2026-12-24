import KiwiLean.R398.PeelActualMark

/-!
# A single physical step has all seven transition laws

Inputs refer to actual marked points in pointed disk charts and the
order on the hexagonal boundary. The log clock is the only use of
the soundness of the frame. All angle estimates follow from the
old chart's tile mesh and the geometric step rules.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure PhysicalStep {ι : Type} (X : ι → Frame) (M : ∀ i, Pointed (X i).sites)
    (marked : ι → Quad → Quad → Prop) (i : ι) (Q R : Quad) where
  site : Site
  legal : available (X i).sites (X i).white site
  next : Bool → ι
  first : Bool → Quad
  second : Bool → Quad
  white : ∀ c, (X (next c)).white = advance (X i).white site c
  revealQ : ∀ c, Reveal Q (first c) site c
  revealR : ∀ c, Reveal R (second c) site c
  valid : ∀ c, marked (next c) (first c) (second c)
  change : ∀ c, Exchange (M i) (M (next c)) site
  other : ∀ c, MarkOrder (M i) (M (next c)) site (X i).state.angle (X (next c)).state.angle
    ((first c).offsets 0)
  reg : ∀ c k, (first c).offsets k ∈ Icc 0 (2*π) ∧
    (M (next c)).edge ((first c).offsets k) = (M i).edge (Q.offsets k)
  sk : ∀ c k, (second c).offsets k ∈ Icc 0 (2*π) ∧
    (M (next c)).edge ((second c).offsets k) = (M i).edge (R.offsets k)

theorem central_near {a b : Triple} (central : Central b) (near : ‖a-b‖ ≤ 1/8) (k : Fin 3) :
    1/2 ≤ distEnd (a k) := by
  apply half_dist (central k)
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (a-b) k).trans (near.trans (by norm_num))

namespace PhysicalStep

variable {ι : Type} {X : ι → Frame} {M : ∀ i, Pointed (X i).sites}
    {marked : ι → Quad → Quad → Prop} {i : ι} {Q R : Quad} {U : Set Site} {u r : ℝ}
    (S : PhysicalStep X M marked i Q R)

def zoom (sound : ∀ j, (X j).Sound U) (rp : 0 ≤ r) (tiny : Small r (u/100))
    (mesh : (M i).Mesh r) (c : Bool) :
    Zoom (M i) (M (S.next c)) S.site u (dt (X i).state (X (S.next c)).state) where
  toExchange := S.change c
  r := r
  rp := rp
  tiny := tiny
  diameter := mesh
  elapsed := by rw [dt,(sound i).clock,(sound _).clock];ring

def tileStep (sound : ∀ j, (X j).Sound U) (rp : 0 ≤ r) (tiny : Small r (u/100))
    (mesh : (M i).Mesh r) (small : u ≤ 1/100) (near : PairNear Q R (1/8))
    (wide : 2*u ≤ 2*π-(X i).state.angle) : TileStep X marked i Q R u where
  site := S.site
  legal := S.legal
  next := S.next
  first := S.first
  second := S.second
  sites c := (S.change c).kept
  white := S.white
  revealQ := S.revealQ
  revealR := S.revealR
  valid := S.valid
  change c := (S.zoom sound rp tiny mesh c).transition
  other c := by
    let Z := S.zoom sound rp tiny mesh c
    have low := (Z.auxiliary small (central_near regular_central near.reg 0)
      (S.reg c 0).1 (S.reg c 0).2).2
    exact Z.other small (X i).state.range.1 wide (X _).state.range low (S.other c)
  reg c k := ((S.zoom sound rp tiny mesh c).auxiliary small
    (central_near regular_central near.reg k) (S.reg c k).1 (S.reg c k).2).1
  sk c k := ((S.zoom sound rp tiny mesh c).auxiliary small
    (central_near skew_central near.sk k) (S.sk c k).1 (S.sk c k).2).1

end PhysicalStep
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
