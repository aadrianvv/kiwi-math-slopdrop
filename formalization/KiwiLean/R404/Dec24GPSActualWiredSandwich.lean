import KiwiLean.R404.Dec24GPSActualCircleShield
import KiwiLean.R398.WiredCore

/-! The two microscopic events (literal Euclidean GPS circle touch and
wired lattice-disk occupancy) are not equal by convention. The true event
is sandwiched pathwise between the two wired radii, with additive cost at
most two lattice units, even if the circle centre is not a lattice site. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real Metric KiwiLean.R398.Arm Pivotal
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile

def gpsCenterDisk (o : ℂ) (b : ℝ) : Set Site := {s | dist (center s) o≤b}

theorem actual_gate_wired_sandwich (o : ℂ) (B : ℝ) (w : Config)
    {z : Site} (near : dist (center z) o ≤ B) :
    (z∈wired (gpsCenterDisk o (B+2)) w → occupiedCircleGate o B w z) ∧
    (occupiedCircleGate o B w z → z∈wired (gpsCenterDisk o (B-2)) w) := by
  constructor
  · intro h
    obtain ⟨y,out,path⟩ := h
    have iz : z∈gpsCenterDisk o (B+2) := by
      change dist (center z) o ≤ B+2
      linarith only [near]
    obtain ⟨t,tm,p,q,nq,e⟩ := walk_to_exit iz (walk_reverse path) out
    have oq : B+2 < dist (center q) o := lt_of_not_ge nq
    have step := unit_distance (adjacent_symm e)
    have tr := dist_triangle (center q) (center t) o
    have far : B ≤ dist (center t) o := by linarith only [oq,tr,step]
    exact tile_walk_hits_physical_circle near far (p.mono (fun _ hz =>
      hz.1.resolve_right (fun k => k hz.2)))
  · rintro ⟨s,p,x,xT,hit⟩
    have tr := dist_triangle x (center s) o
    have far : s ∉ gpsCenterDisk o (B-2) := by
      intro below
      change dist (center s) o≤B-2 at below
      linarith only [tr,tile_bound xT,hit,below]
    exact ⟨s,far,(walk_reverse p).mono subset_union_left⟩

#print axioms actual_gate_wired_sandwich
end KiwiLean.R404.Triangular.RecordCross
end
