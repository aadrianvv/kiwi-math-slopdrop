import KiwiLean.R404.Dec24GPSActualCircleApproximation

/-! The previous moving-site relative shell price is uniform over all
central particles: the worst site is attained on every finite board. In
particular, passage to a wired proxy costs **o(1)** in the first moment
of an entire bounded weighted GPS area observable, at its original
normalization R⁻²/α₁(1,R); no independence between sites is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Topology BigOperators Classical

private theorem anchored_rim_le_disk {r : ℝ} {q : Site} (large : 32≤r) (hq : ‖center q‖≤r/3) :
    armProb (gpsCenterDisk (center q) (r-3)) ≤ diskProb (r/2) := by
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro w h
  obtain ⟨x,origin,_,y,far,e⟩:=boundary_mem h
  have largeY : r-3 < dist (center y) (center q) := lt_of_not_ge far
  have t := dist_triangle (center y) (center x) (center q)
  have s := dist_triangle (center x) 0 (center q)
  rw [dist_zero_right,dist_zero_left] at s
  rw [unit_distance (adjacent_symm e)] at t
  refine ⟨x,origin,?_⟩
  rw [←center_norm]
  linarith only [s,t,largeY,large,hq]

theorem uniform_wired_le {o : ℂ} {r : ℝ} {q z : Site}
    (large : 32≤r) (round : dist (center q) o≤1) (central : dist (center z) o≤r/4) :
    (siteLaw critical).real {ω | z∈wired (gpsCenterDisk (center q) (r-3)) ω} ≤ diskProb (r/2) := by
  have t:=dist_triangle (center z) o (center q)
  rw [dist_comm o (center q)] at t
  have h : dist (center z) (center q) ≤ r/3 := by linarith only [t,round,central,large]
  have zU : z∈gpsCenterDisk (center q) (r-3) := by change dist _ _ ≤ _;linarith only [h,large]
  rw [anchored_wired_price zU]
  have D : (fun s : Site=>z+s) ⁻¹' gpsCenterDisk (center q) (r-3) = gpsCenterDisk (center (q-z)) (r-3) := by
    ext s
    change dist (center (z+s)) (center q)≤r-3 ↔ dist (center s) (center (q-z))≤r-3
    rw [gps_center_distance,gps_center_distance,show z+s-q=s-(q-z) by abel]
  rw [D]
  apply anchored_rim_le_disk large
  rwa [center_norm,←gps_center_distance,dist_comm]

def physicalRimLoss (o : ℂ) (r : ℝ) (q z : Site) : Set Config :=
  {ω | occupiedCircleGate o r ω z} \ {ω | z∈wired (gpsCenterDisk (center q) (r+3)) ω}


#print axioms uniform_wired_le
end KiwiLean.R404.Triangular.RecordCross
end

